/*
  LunarBand v2 — a bracelet that keeps you quietly in touch with the Moon,
  wakes you gently, and runs a sleep-vs-tides experiment on you.

  Board: Seeed Studio XIAO nRF52840 Sense
  Arduino core: "Seeed nRF52 Boards" (the NON-mbed one; it includes Bluefruit)
  Library: "Seeed Arduino LSM6DS3"

  The Moon's haptic language (all soft; nothing fires while you sleep, the app
  filters events to your waking hours)
    moonrise        one swell that rises, then stops: the Moon coming up
    moonset         one swell that fades away
    new moon        one long, slow breath of vibration
    first quarter   small tap, then a bigger one (growing)
    full moon       four pulses that build
    last quarter    big tap, then a smaller one (shrinking)
    bedtime nudge   three soft taps; on high-gravity nights, three slow swells
    breathing pacer after the nudge: vibration rises as you breathe in, goes
                    still as you breathe out (4 s in / 6 s out; 5/7 on
                    high-gravity nights). Shake to skip.
    smart alarm     in the window before your wake time, waits for you to stir,
                    then taps that build over 3 minutes. Shake to stop.

  Wiring (see docs/wiring.svg)
    D0 --[1kΩ]--> base of 2N2222 (NPN); emitter -> GND; collector -> motor (−)
    motor (+) -> 3V3; 1N4148 across the motor, stripe toward 3V3
    LiPo -> BAT+ / BAT− pads on the back of the XIAO

  Bluetooth commands (one per line, from the app; Nordic UART service)
    T <utc_epoch_s> <tz_min>               set clock
    A <HH:MM> <window_min> <0|1>           alarm
    B <HH:MM> <0|1> <pacer_min>            bedtime nudge, breathing pacer minutes (0 = off)
    G <first_local_day> <o1,o2h,...>       per-night nudge offsets in minutes; "h" = high-gravity night
    E <reset 0|1> <base_utc_min> <d.t,...> moon events: minute offset d from base, type t (1-6)
    M <n>                                  preview: 1 rise 2 set 3 new 4 first 5 full 6 last 7 nudge 8 tide-nudge 9 pacer
    S  status   D <since_utc_min>  dump log   Z  test alarm ramp   Q  stop   X  clear log
*/

#include <bluefruit.h>
#include <LSM6DS3.h>
#include <Wire.h>

// ------------------------------------------------------------ pins & tuning
#define MOTOR_PIN        D0
#define SAMPLE_MS        100      // 10 Hz movement sampling
#define LOG_DAYS         14
#define RAMP_MS          180000UL // alarm: 3 min from barely-there to firm
#define MAX_RING_MS      600000UL // give up after 10 min
#define TEST_RAMP_MS     20000UL
#define TEST_MAX_MS      30000UL
#define MIN_SPIN         100      // PWM below this is treated as off (small ERMs stall)
#define SHAKE_G          0.20f
#define SHAKE_SCORE      6.0f     // ~1 s of vigorous movement
#define MISSING          255

LSM6DS3 imu(I2C_MODE, 0x6A);
BLEUart bleuart;
BLEDis  bledis;
BLEBas  blebas;

// ------------------------------------------------------------ settings
struct Config {
  int16_t alarmMin  = 7 * 60;
  uint8_t windowMin = 30;
  bool    alarmOn   = false;
  int16_t bedMin    = 23 * 60;
  bool    bedOn     = false;
  uint8_t pacerMin  = 5;
  uint8_t wakeAct   = 10;
} cfg;

const uint8_t MAX_OFFS = 45;
int32_t offDay0 = 0;
int8_t  offs[MAX_OFFS];
bool    highNight[MAX_OFFS];
uint8_t nOffs = 0;

struct MoonEv { int32_t m; uint8_t type; };   // UTC minute, type 1-6 (0 = done)
const uint8_t MAX_EV = 120;
MoonEv  ev[MAX_EV];
uint8_t nEv = 0;

// ------------------------------------------------------------ clock
bool     timeSet = false;
uint64_t utcMs   = 0;
uint32_t lastTickMs = 0;
int16_t  tzMin   = 0;

void tick() { uint32_t m = millis(); utcMs += (uint32_t)(m - lastTickMs); lastTickMs = m; }
int64_t utcMin()   { return (int64_t)(utcMs / 60000ULL); }
int64_t localMin() { return utcMin() + tzMin; }
int32_t floorDiv(int64_t a, int32_t b) { return (int32_t)((a >= 0) ? a / b : -((-a + b - 1) / b)); }

// ------------------------------------------------------------ activity log
const uint32_t LOG_CAP = LOG_DAYS * 1440UL;
uint8_t  logBuf[LOG_CAP];
uint32_t logHead = 0, logLen = 0;
int64_t  logLastMin = 0;

void logPush(int64_t minute, uint8_t v) {
  if (logLen > 0 && minute <= logLastMin) return;
  if (logLen > 0) {
    int64_t gap = minute - logLastMin - 1;
    if (gap > (int64_t)LOG_CAP) { logLen = 0; gap = 0; }
    while (gap-- > 0) { logBuf[logHead] = MISSING; logHead = (logHead + 1) % LOG_CAP; if (logLen < LOG_CAP) logLen++; }
  }
  logBuf[logHead] = v; logHead = (logHead + 1) % LOG_CAP;
  if (logLen < LOG_CAP) logLen++;
  logLastMin = minute;
}
uint8_t logAt(uint32_t i) { return logBuf[(logHead + LOG_CAP - logLen + i) % LOG_CAP]; }

// ------------------------------------------------------------ vibration engine
// A pattern is a list of segments: PWM glides from a to b over ms.
struct Seg { uint8_t a, b; uint16_t ms; };
#define OFF(ms) {0, 0, ms}
const Seg P_RISE[]   = { {100, 210, 1300}, OFF(20) };
const Seg P_SET[]    = { {210, 100, 1300}, OFF(20) };
const Seg P_NEW[]    = { {100, 170, 1600}, {170, 100, 1600}, OFF(20) };
const Seg P_FIRST[]  = { {160, 160, 110}, OFF(260), {210, 210, 240}, OFF(20) };
const Seg P_FULL[]   = { {130, 130, 140}, OFF(360), {165, 165, 190}, OFF(360), {200, 200, 250}, OFF(360), {240, 240, 520}, OFF(20) };
const Seg P_LAST[]   = { {210, 210, 240}, OFF(260), {160, 160, 110}, OFF(20) };
const Seg P_NUDGE[]  = { {150, 150, 140}, OFF(900), {150, 150, 140}, OFF(900), {150, 150, 140}, OFF(20) };
const Seg P_TIDE[]   = { {105, 190, 750}, {190, 105, 750}, OFF(700), {105, 190, 750}, {190, 105, 750}, OFF(700), {105, 190, 750}, {190, 105, 750}, OFF(20) };
#define PAT(p) p, (uint8_t)(sizeof(p) / sizeof(Seg))

enum VibMode { V_OFF, V_RAMP, V_PATTERN, V_PACER };
VibMode  vmode = V_OFF;
uint8_t  curPwm = 0;
uint32_t lastOnMs = 0;

// alarm ramp
uint32_t vStart = 0, pulseEnd = 0, nextPulse = 0, rampMs = RAMP_MS, maxMs = MAX_RING_MS;
bool     pulsing = false;
// pattern player
const Seg* pat = nullptr; uint8_t patN = 0, patI = 0; uint32_t segStart = 0;
bool     pacerAfter = false; bool pacerSlow = false;
// pacer
uint32_t pacerStart = 0, pacerLen = 0, inMs = 4000, outMs = 6000;

void setPwm(int v) {
  uint8_t p = v < MIN_SPIN ? 0 : (v > 255 ? 255 : (uint8_t)v);
  if (p == curPwm) return;
  if (p > 0 && curPwm == 0) { analogWrite(MOTOR_PIN, 255); delay(12); }   // kick so small ERMs always start
  analogWrite(MOTOR_PIN, p);
  curPwm = p;
}
void stopVib() { vmode = V_OFF; pulsing = false; pacerAfter = false; setPwm(0); }

void startRamp(bool test) {
  stopVib();
  vmode = V_RAMP; vStart = millis(); nextPulse = vStart;
  rampMs = test ? TEST_RAMP_MS : RAMP_MS; maxMs = test ? TEST_MAX_MS : MAX_RING_MS;
}
bool startPattern(const Seg* p, uint8_t n) {
  if (vmode == V_RAMP || vmode == V_PACER) return false;    // never interrupt the alarm or a breath session
  vmode = V_PATTERN; pat = p; patN = n; patI = 0; segStart = millis();
  return true;
}
void startPacer(uint8_t minutes, bool slow) {
  if (vmode == V_RAMP || minutes == 0) return;
  setPwm(0);
  vmode = V_PACER; pacerStart = millis(); pacerLen = (uint32_t)minutes * 60000UL;
  inMs = slow ? 5000 : 4000; outMs = slow ? 7000 : 6000;
}

void vibUpdate() {
  uint32_t now = millis();
  if (curPwm) lastOnMs = now;
  switch (vmode) {
    case V_OFF: return;

    case V_PATTERN: {
      while (patI < patN && now - segStart >= pat[patI].ms) { segStart += pat[patI].ms; patI++; }
      if (patI >= patN) {
        setPwm(0); vmode = V_OFF;
        if (pacerAfter) { pacerAfter = false; startPacer(cfg.pacerMin, pacerSlow); }
        return;
      }
      const Seg& s = pat[patI];
      float t = (float)(now - segStart) / (float)s.ms;
      setPwm((int)(s.a + (s.b - s.a) * t));
      return;
    }

    case V_PACER: {
      uint32_t t = now - pacerStart;
      if (t >= pacerLen) { stopVib(); return; }
      uint32_t ph = t % (inMs + outMs);
      setPwm(ph < inMs ? 105 + (int)(85.0f * ph / inMs) : 0);   // rises while you breathe in, still while you breathe out
      return;
    }

    case V_RAMP: {
      uint32_t t = now - vStart;
      if (pulsing && (int32_t)(now - pulseEnd) >= 0) { setPwm(0); pulsing = false; }
      if (pulsing || (int32_t)(now - nextPulse) < 0) return;
      if (t > maxMs) { stopVib(); return; }
      float p = t >= rampMs ? 1.0f : (float)t / (float)rampMs;
      p = p * p;                                           // ease in: very soft start
      uint16_t dur = 80 + (uint16_t)(p * 520);             // 80 ms → 600 ms
      int pwm = 130 + (int)(p * 125);                      // gentle → full
      uint32_t gap = 8000 - (uint32_t)(p * 6500);          // every 8 s → every 1.5 s
      setPwm(pwm); pulsing = true; pulseEnd = now + dur; nextPulse = now + dur + gap;
      return;
    }
  }
}

bool playMoon(uint8_t type) {
  switch (type) {
    case 1: return startPattern(PAT(P_RISE));
    case 2: return startPattern(PAT(P_SET));
    case 3: return startPattern(PAT(P_NEW));
    case 4: return startPattern(PAT(P_FIRST));
    case 5: return startPattern(PAT(P_FULL));
    case 6: return startPattern(PAT(P_LAST));
  }
  return false;
}

// ------------------------------------------------------------ movement state
float   prevMag = 1.0f, actAcc = 0, shake = 0;
int64_t accMinute = -1;
uint8_t lastMinuteAct = 0;

// ------------------------------------------------------------ schedule
int32_t lastAlarmInst = INT32_MIN, lastBedNight = INT32_MIN;

int idxFor(int32_t night) { return (night >= offDay0 && night < offDay0 + nOffs) ? (int)(night - offDay0) : -1; }

void checkSchedule() {
  int64_t lm = localMin(), um = utcMin();
  int32_t day = floorDiv(lm, 1440);
  int32_t mod = (int32_t)(lm - (int64_t)day * 1440);

  // smart alarm
  if (cfg.alarmOn && vmode != V_RAMP) {
    int32_t until = (cfg.alarmMin - mod + 1440) % 1440;
    int32_t inst  = floorDiv(lm + until, 1440);
    if (until <= cfg.windowMin && inst != lastAlarmInst && (until == 0 || lastMinuteAct >= cfg.wakeAct)) {
      lastAlarmInst = inst; startRamp(false);
    }
  }
  // bedtime nudge (a night is named by the date of its evening)
  if (cfg.bedOn) {
    for (int32_t night = day - 1; night <= day; night++) {
      int i = idxFor(night);
      int64_t target = (int64_t)night * 1440 + cfg.bedMin + (cfg.bedMin < 720 ? 1440 : 0) + (i >= 0 ? offs[i] : 0);
      if (lm == target && night != lastBedNight) {
        lastBedNight = night;
        bool high = i >= 0 && highNight[i];
        if (high ? startPattern(PAT(P_TIDE)) : startPattern(PAT(P_NUDGE))) { pacerAfter = cfg.pacerMin > 0; pacerSlow = high; }
      }
    }
  }
  // moon events: play when due; if the motor is busy, retry for up to 3 minutes
  for (uint8_t i = 0; i < nEv; i++) {
    if (!ev[i].type) continue;
    if (um > ev[i].m + 3) { ev[i].type = 0; continue; }
    if (um >= ev[i].m && playMoon(ev[i].type)) ev[i].type = 0;
  }
}

// ------------------------------------------------------------ sensing

void sample() {
  float x = imu.readFloatAccelX(), y = imu.readFloatAccelY(), z = imu.readFloatAccelZ();
  float mag = sqrtf(x * x + y * y + z * z);
  float d = fabsf(mag - prevMag);
  prevMag = mag;
  if (d > 0.004f) actAcc += d * 100.0f;

  // shake-to-stop works for anything buzzing, measured only while the motor is
  // still (so the motor can't stop itself)
  if (vmode != V_OFF && curPwm == 0 && millis() - lastOnMs > 150) {
    shake = shake * 0.9f + (d > SHAKE_G ? 1.0f : 0.0f);
    if (shake > SHAKE_SCORE) { stopVib(); shake = 0; }
  } else if (vmode == V_OFF) shake = 0;

  if (!timeSet) return;
  int64_t m = utcMin();
  if (accMinute < 0) { accMinute = m; actAcc = 0; return; }
  if (m != accMinute) {
    uint8_t v = actAcc > 254 ? 254 : (uint8_t)(actAcc + 0.5f);
    logPush(accMinute, v);
    lastMinuteAct = v; actAcc = 0; accMinute = m;
    checkSchedule();
  }
}

uint16_t batteryMv() {
#if defined(PIN_VBAT) && defined(VBAT_ENABLE)
  uint32_t raw = analogRead(PIN_VBAT);
  return (uint16_t)(raw * 3600UL / 4095UL * 1510UL / 510UL);
#else
  return 0;
#endif
}
uint8_t batteryPct(uint16_t mv) {
  if (mv == 0) return 0;
  if (mv >= 4150) return 100;
  if (mv <= 3400) return 0;
  return (uint8_t)((mv - 3400) * 100UL / 750UL);
}

// ------------------------------------------------------------ bluetooth
char   line[400];
size_t lineLen = 0;

void say(const char* s) { bleuart.write((const uint8_t*)s, strlen(s)); bleuart.write((const uint8_t*)"\n", 1); }

int parseHHMM(const char* s) {
  int h = 0, m = 0;
  if (sscanf(s, "%d:%d", &h, &m) != 2 || h < 0 || h > 23 || m < 0 || m > 59) return -1;
  return h * 60 + m;
}

void sendStatus() {
  char b[220];
  uint16_t mv = batteryMv();
  uint8_t pending = 0; for (uint8_t i = 0; i < nEv; i++) if (ev[i].type) pending++;
  snprintf(b, sizeof b, "S t=%lu tz=%d mv=%u bat=%u alarm=%d win=%u aon=%d bed=%d bon=%d pacer=%u len=%lu last=%ld offs=%u ev=%u",
           (unsigned long)(utcMs / 1000ULL), tzMin, mv, batteryPct(mv), cfg.alarmMin, cfg.windowMin, cfg.alarmOn,
           cfg.bedMin, cfg.bedOn, cfg.pacerMin, (unsigned long)logLen, (long)logLastMin, nOffs, pending);
  say(b);
}

void sendLog(int64_t since) {
  char b[160];
  if (logLen == 0) { say("D 0 0"); say("D END"); return; }
  int64_t first = logLastMin - (int64_t)logLen + 1;
  uint32_t start = 0;
  if (since > first) start = (uint32_t)((since - first) > (int64_t)logLen ? logLen : (since - first));
  uint32_t count = logLen - start;
  snprintf(b, sizeof b, "D %ld %lu", (long)(first + start), (unsigned long)count);
  say(b);
  static const char hex[] = "0123456789abcdef";
  for (uint32_t i = 0; i < count; i += 64) {
    uint32_t n = (count - i) < 64 ? (count - i) : 64, k = 0;
    for (uint32_t j = 0; j < n; j++) { uint8_t v = logAt(start + i + j); b[k++] = hex[v >> 4]; b[k++] = hex[v & 15]; }
    b[k] = 0; say(b); delay(4);
  }
  say("D END");
}

void handle(char* c) {
  char cmd = c[0];
  char* a = c + 1;
  while (*a == ' ') a++;
  if (cmd == 'T') {
    unsigned long e = 0; int tz = 0;
    if (sscanf(a, "%lu %d", &e, &tz) >= 1) {
      tick(); utcMs = (uint64_t)e * 1000ULL; tzMin = (int16_t)tz;
      if (!timeSet) accMinute = -1;
      timeSet = true; say("OK T");
    } else say("ERR T");
  } else if (cmd == 'A') {
    char hm[8]; int w = 30, on = 1;
    if (sscanf(a, "%7s %d %d", hm, &w, &on) >= 1 && parseHHMM(hm) >= 0) {
      cfg.alarmMin = parseHHMM(hm); cfg.windowMin = constrain(w, 0, 90); cfg.alarmOn = on;
      lastAlarmInst = INT32_MIN; say("OK A");
    } else say("ERR A");
  } else if (cmd == 'B') {
    char hm[8]; int on = 1, pm = cfg.pacerMin;
    if (sscanf(a, "%7s %d %d", hm, &on, &pm) >= 1 && parseHHMM(hm) >= 0) {
      cfg.bedMin = parseHHMM(hm); cfg.bedOn = on; cfg.pacerMin = constrain(pm, 0, 15); say("OK B");
    } else say("ERR B");
  } else if (cmd == 'G') {
    char* rest = nullptr;
    long d0 = strtol(a, &rest, 10);
    nOffs = 0; offDay0 = d0;
    char* tok = strtok(rest, " ,");
    while (tok && nOffs < MAX_OFFS) {
      offs[nOffs] = (int8_t)constrain(atoi(tok), -60, 60);
      highNight[nOffs] = strchr(tok, 'h') != nullptr;
      nOffs++; tok = strtok(nullptr, " ,");
    }
    say("OK G");
  } else if (cmd == 'E') {
    char* rest = nullptr;
    long reset = strtol(a, &rest, 10);
    long base = strtol(rest, &rest, 10);
    if (reset) nEv = 0;
    char* tok = strtok(rest, " ,");
    while (tok && nEv < MAX_EV) {
      char* dot = strchr(tok, '.');
      if (dot) { ev[nEv].m = (int32_t)(base + atol(tok)); ev[nEv].type = (uint8_t)constrain(atoi(dot + 1), 0, 6); nEv++; }
      tok = strtok(nullptr, " ,");
    }
    say("OK E");
  } else if (cmd == 'M') {
    int n = atoi(a);
    stopVib();
    if (n >= 1 && n <= 6) playMoon((uint8_t)n);
    else if (n == 7) startPattern(PAT(P_NUDGE));
    else if (n == 8) startPattern(PAT(P_TIDE));
    else if (n == 9) startPacer(1, false);
    say("OK M");
  } else if (cmd == 'S') {
    sendStatus();
  } else if (cmd == 'D') {
    sendLog(atoll(a));
  } else if (cmd == 'Z') {
    startRamp(true); say("OK Z");
  } else if (cmd == 'Q') {
    stopVib(); say("OK Q");
  } else if (cmd == 'X') {
    logLen = 0; logHead = 0; say("OK X");
  } else {
    say("ERR ?");
  }
}

void pollBle() {
  while (bleuart.available()) {
    char ch = (char)bleuart.read();
    if (ch == '\n' || ch == '\r') {
      if (lineLen) { line[lineLen] = 0; handle(line); lineLen = 0; }
    } else if (lineLen < sizeof(line) - 1) {
      line[lineLen++] = ch;
    }
  }
}

void setupBle() {
  Bluefruit.configPrphBandwidth(BANDWIDTH_MAX);
  Bluefruit.begin();
  Bluefruit.setTxPower(0);
  Bluefruit.setName("LunarBand");
  bledis.setManufacturer("DIY");
  bledis.setModel("LunarBand v2");
  bledis.begin();
  bleuart.begin();
  blebas.begin();
  blebas.write(batteryPct(batteryMv()));
  Bluefruit.Advertising.addFlags(BLE_GAP_ADV_FLAGS_LE_ONLY_GENERAL_DISC_MODE);
  Bluefruit.Advertising.addTxPower();
  Bluefruit.Advertising.addService(bleuart);
  Bluefruit.ScanResponse.addName();
  Bluefruit.Advertising.restartOnDisconnect(true);
  Bluefruit.Advertising.setInterval(32, 1636);   // fast for 30 s after boot, then ~1 s (saves power)
  Bluefruit.Advertising.setFastTimeout(30);
  Bluefruit.Advertising.start(0);
}

// ------------------------------------------------------------ main
void setup() {
  pinMode(MOTOR_PIN, OUTPUT);
  analogWrite(MOTOR_PIN, 0);
#if defined(PIN_VBAT) && defined(VBAT_ENABLE)
  pinMode(VBAT_ENABLE, OUTPUT);
  digitalWrite(VBAT_ENABLE, LOW);      // keep LOW: enables the battery divider and protects P0.31 while charging
  analogReference(AR_INTERNAL);        // 3.6 V full scale
  analogReadResolution(12);
#endif
#ifdef PIN_LSM6DS3TR_C_POWER
  pinMode(PIN_LSM6DS3TR_C_POWER, OUTPUT);
  digitalWrite(PIN_LSM6DS3TR_C_POWER, HIGH);
  delay(10);
#endif
  imu.settings.gyroEnabled     = 0;     // accelerometer only: saves power
  imu.settings.tempEnabled     = 0;
  imu.settings.accelRange      = 4;
  imu.settings.accelSampleRate = 26;
  imu.settings.accelBandWidth  = 50;
  bool imuOk = imu.begin() == 0;

  setupBle();
  lastTickMs = millis();

  // hello: the moonrise swell (one long buzz instead if the IMU failed)
  if (imuOk) startPattern(PAT(P_RISE));
  else { analogWrite(MOTOR_PIN, 255); delay(700); analogWrite(MOTOR_PIN, 0); }
}

uint32_t lastSample = 0, lastBat = 0;

void loop() {
  tick();
  pollBle();
  uint32_t now = millis();
  if (now - lastSample >= SAMPLE_MS) { lastSample = now; sample(); }
  vibUpdate();
  if (now - lastBat > 600000UL) { lastBat = now; blebas.write(batteryPct(batteryMv())); }
  delay(vmode == V_OFF ? 50 : 5);   // CPU sleeps between samples (FreeRTOS tickless idle)
}
