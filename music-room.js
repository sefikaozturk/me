
(()=>{
const music=document.getElementById('music')
if (!music) return
const $=s=>music.querySelector(s), all=s=>Array.from(music.querySelectorAll(s))
$('#stage').setAttribute('role','group')
$('#stage').setAttribute('aria-label','Record shelf overlooking the Golden Gate Bridge. Use the left and right arrow keys to browse, then Enter to select.')
const reduce=matchMedia('(prefers-reduced-motion: reduce)')
const tracks=[
  [
    "symptom of life",
    "WILLOW",
    "70nmpLYSyZ58QTUzUiB1VA"
  ],
  [
    "All Caps",
    "Madvillain",
    "21O0XXPEWPtePt5RMY93Ob"
  ],
  [
    "KILLING GOD WITH COMPUTERS",
    "Grimes",
    "45wasIhGDIplDfMXXAaiEJ"
  ],
  [
    "Don’t You Worry ’Bout a Thing",
    "Stevie Wonder",
    "1gJZJV0zWbCMHFSN5VB4xW"
  ],
  [
    "17 Pink Sugar Elephants",
    "Vashti Bunyan",
    "2daw9GHtxw2CdpsLkU8cfA"
  ],
  [
    "Heaven and Hell",
    "Black Sabbath",
    "6LtNEH08J18r4HLs4HzvqW"
  ],
  [
    "Ghost Town",
    "Kanye West feat. PARTYNEXTDOOR",
    "7vgTNTaEz3CsBZ1N4YQalM"
  ],
  [
    "The Days (NOTION Remix)",
    "Chrystal & NOTION",
    "2FAZskT9yRjp2Oow9szJD8"
  ],
  [
    "The Poet",
    "Tigran Hamasyan",
    "7oJgLeTIETiDEqRFaWbS3k"
  ],
  [
    "Above the Clouds",
    "Gang Starr feat. Inspectah Deck",
    "4Vi1f0folCetYT8QUfKCIn"
  ],
  [
    "IN A MOOD",
    "INJI",
    "6AJcN1KTHziyIBXF96l1CQ"
  ],
  [
    "Duvet",
    "bôa",
    "7urtwZEtOypb3r8HNi42dT"
  ],
  [
    "İki Parça Can",
    "Fikret Kızılok",
    "0YxVhnv6nZ6WNYXSDaAuuR"
  ],
  [
    "Cello Concerto in E Minor, Op. 85",
    "Edward Elgar · Jacqueline du Pré, London Symphony Orchestra & Sir John Barbirolli",
    "76bzcAMft1MGxK5BCjmA0T",
    "I. Adagio – Moderato"
  ],
  [
    "Abusey Junction",
    "KOKOROKO",
    "0NPvWgJrpskrhzAgMuq7L4"
  ],
  [
    "Les chemins de l’amour",
    "Francis Poulenc · Beverly Sills & André Kostelanetz",
    "3TXFCpCDpmRaUBfbrBWVp8",
    "From Léocadia"
  ],
  [
    "Olive Tree · 橄榄树",
    "Zhu Fengbo · 朱逢博",
    "0skJCz429p54Ezt4zx5Nk0",
    "Track 7 on the album"
  ],
  [
    "Butterflies",
    "Jacob Collier",
    "67fkcj4SLrWJ3XiCCMSffD"
  ],
  [
    "All of Me Wants All of You",
    "Sufjan Stevens",
    "4dl77NeP009biypEUuEs8u"
  ],
  [
    "The Moving Mansion, Op. 72a",
    "Fazıl Say · Yürüyen Köşk (Hommage à Atatürk)",
    "4JYjoJFrmsm9Xi6yYd85oZ",
    "I. Enlightenment"
  ],
  [
    "Other Side of the Game",
    "Erykah Badu",
    "6s4xndGKUhW0xXPYvFlwcL"
  ],
  [
    "Intergalactic Janet",
    "Ley Soul",
    "7JEBZ8IdRRE2FHcZITmgW2"
  ],
  [
    "BULLETS",
    "KAYTRANADA feat. Little Dragon",
    "4X7HJuBXDG7cC3O2hEYZmb"
  ],
  [
    "I Wish",
    "Skee-Lo",
    "1EvAHe0K76OnxYCWS5xzYg"
  ],
  [
    "Birds of Fire",
    "Mahavishnu Orchestra",
    "2VMu9l8AHdiTf1izAxnx5n"
  ],
  [
    "Entwined",
    "Sub Focus & Grimes",
    "4hphReh7hXDCFb14FfB7n1"
  ],
  [
    "Fleur de lune",
    "Françoise Hardy",
    "2iNeJ94SWbOdQKjiBIgw5D"
  ],
  [
    "Le tombeau de Couperin",
    "Maurice Ravel · Jean-Efflam Bavouzet",
    "1Ra8n559sWzKl85zUQQcfM",
    "I. Prélude"
  ],
  [
    "It Never Entered My Mind",
    "Miles Davis Quintet",
    "6QlkHjQmo2YncQN5MQXgPZ"
  ],
  [
    "Where You Are",
    "PinkPantheress feat. WILLOW",
    "4icnlpI5IbZcRO9mpixVVW"
  ]
],coords=[[157.5, 244.885, "#b7c8ab"], [271.0, 214.24, "#4a5365"], [304.875, 205.094, "#e3ae9d"], [338.75, 195.947, "#f3d28d"], [372.625, 186.801, "#e7afbc"], [406.5, 177.655, "#5b4849"], [440.375, 168.509, "#acbbcd"], [474.25, 159.363, "#e4c9a6"], [508.125, 150.216, "#50736a"], [542.0, 141.07, "#b2cddd"], [157.5, 385.885, "#da896e"], [271.0, 355.24, "#e7d5ab"], [304.875, 346.094, "#edc586"], [338.75, 336.947, "#785452"], [372.625, 327.801, "#b4c7a6"], [406.5, 318.655, "#f0bfac"], [440.375, 309.509, "#879464"], [474.25, 300.363, "#c5beda"], [508.125, 291.216, "#b8ced1"], [542.0, 282.07, "#bc7562"], [157.5, 526.885, "#604943"], [271.0, 496.24, "#edc882"], [304.875, 487.094, "#678391"], [338.75, 477.947, "#e4aca1"], [372.625, 468.801, "#9c4937"], [406.5, 459.655, "#b5b4ca"], [440.375, 450.509, "#ecdab9"], [474.25, 441.363, "#b7c6a8"], [508.125, 432.216, "#445d76"], [542.0, 423.07, "#f1bec9"]]
// Reuse the illustrated sleeve designs and give each record its own lettering.
const artwork=[
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#b9c9ac\"/><circle cx=\"98\" cy=\"117\" r=\"67\" fill=\"#ffedc5\"/><path d=\"M139.0 117.0L159.5 125.1L137.6 127.6L155.3 140.7L133.5 137.5L147.2 154.7L127.0 146.0L135.7 166.2L118.5 152.5L121.7 174.3L108.6 156.6L106.1 178.5L98.0 158.0L89.9 178.5L87.4 156.6L74.3 174.3L77.5 152.5L60.3 166.2L69.0 146.0L48.8 154.7L62.5 137.5L40.7 140.7L58.4 127.6L36.5 125.1L57.0 117.0L36.5 108.9L58.4 106.4L40.7 93.3L62.5 96.5L48.8 79.3L69.0 88.0L60.3 67.8L77.5 81.5L74.3 59.7L87.4 77.4L89.9 55.5L98.0 76.0L106.1 55.5L108.6 77.4L121.7 59.7L118.5 81.5L135.7 67.8L127.0 88.0L147.2 79.3L133.5 96.5L155.3 93.3L137.6 106.4L159.5 108.9Z\" fill=\"#e2b56f\" stroke=\"none\" stroke-width=\"1\"/><circle cx=\"98\" cy=\"117\" r=\"42\" fill=\"#f6d6ab\"/><g transform=\"translate(98 117) rotate(0.0)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(32.72727272727273)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(65.45454545454545)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(98.18181818181819)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(130.9090909090909)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(163.63636363636363)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(196.36363636363637)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(229.0909090909091)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(261.8181818181818)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(294.54545454545456)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><g transform=\"translate(98 117) rotate(327.27272727272725)\"><ellipse rx=\"7.5\" ry=\"21\" cy=\"-23\" fill=\"#fff5de\"/></g><circle cx=\"98\" cy=\"117\" r=\"14\" fill=\"#845a47\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#f4e0be\"/><circle cx=\"100\" cy=\"113\" r=\"68\" fill=\"#ecae95\"/><path d=\"M-8 85q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#a95442\" stroke-width=\"8\"/><path d=\"M-8 94q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#edcc8c\" stroke-width=\"8\"/><path d=\"M-8 103q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#445d68\" stroke-width=\"8\"/><path d=\"M-8 112q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#e3a378\" stroke-width=\"8\"/><path d=\"M-8 121q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#a95442\" stroke-width=\"8\"/><path d=\"M-8 130q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#edcc8c\" stroke-width=\"8\"/><path d=\"M-8 139q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#445d68\" stroke-width=\"8\"/><path d=\"M-8 148q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#e3a378\" stroke-width=\"8\"/><path d=\"M-8 157q48 -35 108 2t110 -4\" fill=\"none\" stroke=\"#a95442\" stroke-width=\"8\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#494f74\"/><circle cx=\"107\" cy=\"112\" r=\"60\" fill=\"#737da2\"/><path d=\"M119.0 109.0L152.3 127.8L115.5 117.5L125.8 154.3L107.0 121.0L88.2 154.3L98.5 117.5L61.7 127.8L95.0 109.0L61.7 90.2L98.5 100.5L88.2 63.7L107.0 97.0L125.8 63.7L115.5 100.5L152.3 90.2Z\" fill=\"#f7d49b\" stroke=\"none\" stroke-width=\"1\"/><circle cx=\"107\" cy=\"109\" r=\"10\" fill=\"#fcf2d9\"/><ellipse cx=\"107\" cy=\"110\" rx=\"76\" ry=\"21\" transform=\"rotate(-28 107 110)\" stroke=\"#f4dfc3\" fill=\"none\"/><ellipse cx=\"107\" cy=\"110\" rx=\"79\" ry=\"24\" transform=\"rotate(-28 107 110)\" stroke=\"#f4dfc3\" fill=\"none\"/><ellipse cx=\"107\" cy=\"110\" rx=\"82\" ry=\"27\" transform=\"rotate(-28 107 110)\" stroke=\"#f4dfc3\" fill=\"none\"/><ellipse cx=\"107\" cy=\"110\" rx=\"85\" ry=\"30\" transform=\"rotate(-28 107 110)\" stroke=\"#f4dfc3\" fill=\"none\"/><path d=\"M45.0 67.0L48.7 72.7L43.0 69.0L37.3 72.7L41.0 67.0L37.3 61.3L43.0 65.0L48.7 61.3Z\" fill=\"#fcf2d9\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M21.0 145.0L24.7 150.7L19.0 147.0L13.3 150.7L17.0 145.0L13.3 139.3L19.0 143.0L24.7 139.3Z\" fill=\"#fcf2d9\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M173.0 168.0L176.7 173.7L171.0 170.0L165.3 173.7L169.0 168.0L165.3 162.3L171.0 166.0L176.7 162.3Z\" fill=\"#fcf2d9\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M136.0 57.0L139.7 62.7L134.0 59.0L128.3 62.7L132.0 57.0L128.3 51.3L134.0 55.0L139.7 51.3Z\" fill=\"#fcf2d9\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M68.0 178.0L71.7 183.7L66.0 180.0L60.3 183.7L64.0 178.0L60.3 172.3L66.0 176.0L71.7 172.3Z\" fill=\"#fcf2d9\" stroke=\"none\" stroke-width=\"1\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#bacdd8\"/><circle cx=\"132\" cy=\"84\" r=\"33\" fill=\"#fcf2d9\"/><path d=\"M0 106Q34 85 61 97T122 94Q179 69 203 92V200H0Z\" fill=\"#95adbd\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M0 112L45 108V98H58V92H71V77H74V66H76V77H78V96H87V104H94V101H104V97H111L116 75L121 100H143V112L209 119V200H0Z\" fill=\"#7a95a9\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M-5 110Q23 104 64 112T135 110T205 112V200H-5Z\" fill=\"#c9d8db\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"0\" y=\"133\" width=\"200\" height=\"67\" fill=\"#7794a7\"/><rect x=\"187\" y=\"171\" width=\"3\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"1\" y=\"175\" width=\"8\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"127\" y=\"181\" width=\"21\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"139\" y=\"168\" width=\"18\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"102\" y=\"177\" width=\"21\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"32\" y=\"195\" width=\"3\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"11\" y=\"154\" width=\"3\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"135\" y=\"172\" width=\"19\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"3\" y=\"165\" width=\"8\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"34\" y=\"172\" width=\"5\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"30\" y=\"148\" width=\"19\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"119\" y=\"138\" width=\"6\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"181\" y=\"196\" width=\"2\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"154\" y=\"152\" width=\"19\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"157\" y=\"159\" width=\"7\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"47\" y=\"175\" width=\"13\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"78\" y=\"154\" width=\"17\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"44\" y=\"137\" width=\"4\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"121\" y=\"163\" width=\"21\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"22\" y=\"153\" width=\"15\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"165\" y=\"184\" width=\"14\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"158\" y=\"169\" width=\"13\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"167\" y=\"179\" width=\"10\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"1\" y=\"171\" width=\"21\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"177\" y=\"174\" width=\"20\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"145\" y=\"163\" width=\"14\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"151\" y=\"169\" width=\"12\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"67\" y=\"200\" width=\"10\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"0\" y=\"186\" width=\"2\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"27\" y=\"152\" width=\"9\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"184\" y=\"193\" width=\"7\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"61\" y=\"191\" width=\"21\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"31\" y=\"146\" width=\"4\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"45\" y=\"151\" width=\"9\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"109\" y=\"157\" width=\"12\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"10\" y=\"138\" width=\"20\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"28\" y=\"189\" width=\"13\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"171\" y=\"159\" width=\"13\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"4\" y=\"194\" width=\"19\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"71\" y=\"150\" width=\"12\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"0\" y=\"182\" width=\"20\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"90\" y=\"150\" width=\"21\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"158\" y=\"137\" width=\"16\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"114\" y=\"167\" width=\"18\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"29\" y=\"178\" width=\"11\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"78\" y=\"168\" width=\"9\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"40\" y=\"184\" width=\"17\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"119\" y=\"175\" width=\"19\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"178\" y=\"186\" width=\"13\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"123\" y=\"195\" width=\"22\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"75\" y=\"140\" width=\"3\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"22\" y=\"148\" width=\"5\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"99\" y=\"199\" width=\"12\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"124\" y=\"166\" width=\"18\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"140\" y=\"180\" width=\"16\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"163\" y=\"189\" width=\"19\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"99\" y=\"176\" width=\"11\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"144\" y=\"182\" width=\"2\" height=\"0.55\" fill=\"#a6bec8\"/><rect x=\"21\" y=\"181\" width=\"14\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"80\" y=\"198\" width=\"12\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"24\" y=\"136\" width=\"16\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"28\" y=\"152\" width=\"5\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"187\" y=\"161\" width=\"9\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"66\" y=\"153\" width=\"3\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"42\" y=\"177\" width=\"6\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"144\" y=\"172\" width=\"16\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"138\" y=\"160\" width=\"17\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"3\" y=\"170\" width=\"14\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"108\" y=\"141\" width=\"10\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"89\" y=\"147\" width=\"16\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"64\" y=\"190\" width=\"15\" height=\"0.75\" fill=\"#a6bec8\"/><rect x=\"63\" y=\"196\" width=\"5\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"159\" y=\"188\" width=\"11\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"185\" y=\"146\" width=\"20\" height=\"1.2\" fill=\"#a6bec8\"/><rect x=\"189\" y=\"187\" width=\"17\" height=\"0.55\" fill=\"#a6bec8\"/><path d=\"M42 150L45 57h2l3 93z\" fill=\"#465f76\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"45\" y=\"54\" width=\"2\" height=\"9\" fill=\"#465f76\"/><path d=\"M145 150L148 57h2l3 93z\" fill=\"#465f76\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"148\" y=\"54\" width=\"2\" height=\"9\" fill=\"#465f76\"/><path d=\"M-5 91Q18 86 46 60Q98 152 149 60Q172 87 210 96\" fill=\"none\" stroke=\"#425e78\" stroke-width=\"2\"/><path d=\"M50 66.9V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M55 74.7V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M60 81.6V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M65 87.7V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M70 92.9V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M75 97.2V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M80 100.7V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M85 103.3V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M90 105.0V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M95 105.9V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M100 105.9V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M105 105.0V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M110 103.3V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M115 100.7V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M120 97.2V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M125 92.9V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M130 87.7V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M135 81.6V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M140 74.7V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><path d=\"M145 66.9V118\" fill=\"none\" stroke=\"#435e78\" stroke-width=\"0.85\"/><rect x=\"0\" y=\"117\" width=\"200\" height=\"4\" fill=\"#465e74\"/><path d=\"M0 140L20 149L48 156L61 173L81 180L89 200H0ZM200 172L187 178L158 183L137 200H200Z\" fill=\"#405d6b\" stroke=\"none\" stroke-width=\"1\"/><g transform=\"translate(14 63)\"><path d=\"M0 0 q5 -1 9 4q4 -6 10 -6 M20 10q3 -1 6 3q3 -4 7 -4\" fill=\"none\" stroke=\"#385567\" stroke-width=\"1.6\"/></g>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#d3d9b9\"/><circle cx=\"74\" cy=\"78\" r=\"37\" fill=\"#fff0c8\"/><path d=\"M0 99Q60 78 98 96T200 88V200H0Z\" fill=\"#aab998\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M0 111Q45 90 113 108T200 89V200H0Z\" fill=\"#779886\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M0 132Q45 93 132 127T200 115V200H0Z\" fill=\"#bac285\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M0 171Q60 136 99 145T200 122V200H0Z\" fill=\"#829b6a\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M0 155Q37 137 106 177L206 189V205H0Z\" fill=\"#537968\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M37 204Q180 176 132 155Q90 142 123 126Q68 142 123 165Q138 175 -20 196Z\" fill=\"#ecd9a4\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"30.6\" y=\"126\" width=\"2.8\" height=\"13\" fill=\"#3d6150\"/><path d=\"M32 85 q-16 49 0 44 q15 2 0 -44Z\" fill=\"#335a4d\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"47.6\" y=\"123\" width=\"2.8\" height=\"13\" fill=\"#3d6150\"/><path d=\"M49 66 q-16 65 0 60 q15 2 0 -60Z\" fill=\"#335a4d\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"144.6\" y=\"122\" width=\"2.8\" height=\"13\" fill=\"#3d6150\"/><path d=\"M146 66 q-16 64 0 59 q15 2 0 -59Z\" fill=\"#335a4d\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"161.6\" y=\"123\" width=\"2.8\" height=\"13\" fill=\"#3d6150\"/><path d=\"M163 49 q-16 82 0 77 q15 2 0 -77Z\" fill=\"#335a4d\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"178.6\" y=\"128\" width=\"2.8\" height=\"13\" fill=\"#3d6150\"/><path d=\"M180 89 q-16 47 0 42 q15 2 0 -42Z\" fill=\"#335a4d\" stroke=\"none\" stroke-width=\"1\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#8596b4\"/><circle cx=\"128\" cy=\"89\" r=\"44\" fill=\"#ffedcf\"/><circle cx=\"145\" cy=\"72\" r=\"42\" fill=\"#8596b4\"/><path d=\"M185.6 120.0L187.5 123.5L184.0 121.6L180.5 123.5L182.4 120.0L180.5 116.5L184.0 118.4L187.5 116.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M65.6 78.0L67.5 81.5L64.0 79.6L60.5 81.5L62.4 78.0L60.5 74.5L64.0 76.4L67.5 74.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M181.6 132.0L183.5 135.5L180.0 133.6L176.5 135.5L178.4 132.0L176.5 128.5L180.0 130.4L183.5 128.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M198.6 102.0L200.5 105.5L197.0 103.6L193.5 105.5L195.4 102.0L193.5 98.5L197.0 100.4L200.5 98.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M18.6 139.0L20.5 142.5L17.0 140.6L13.5 142.5L15.4 139.0L13.5 135.5L17.0 137.4L20.5 135.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M21.6 113.0L23.5 116.5L20.0 114.6L16.5 116.5L18.4 113.0L16.5 109.5L20.0 111.4L23.5 109.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M20.6 138.0L22.5 141.5L19.0 139.6L15.5 141.5L17.4 138.0L15.5 134.5L19.0 136.4L22.5 134.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M31.6 124.0L33.5 127.5L30.0 125.6L26.5 127.5L28.4 124.0L26.5 120.5L30.0 122.4L33.5 120.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M60.6 75.0L62.5 78.5L59.0 76.6L55.5 78.5L57.4 75.0L55.5 71.5L59.0 73.4L62.5 71.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M13.6 108.0L15.5 111.5L12.0 109.6L8.5 111.5L10.4 108.0L8.5 104.5L12.0 106.4L15.5 104.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M38.6 48.0L40.5 51.5L37.0 49.6L33.5 51.5L35.4 48.0L33.5 44.5L37.0 46.4L40.5 44.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M189.6 134.0L191.5 137.5L188.0 135.6L184.5 137.5L186.4 134.0L184.5 130.5L188.0 132.4L191.5 130.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M75.6 96.0L77.5 99.5L74.0 97.6L70.5 99.5L72.4 96.0L70.5 92.5L74.0 94.4L77.5 92.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M47.6 129.0L49.5 132.5L46.0 130.6L42.5 132.5L44.4 129.0L42.5 125.5L46.0 127.4L49.5 125.5Z\" fill=\"#f9dfb3\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"0\" y=\"162\" width=\"15\" height=\"38\" fill=\"#414965\"/><rect x=\"3\" y=\"167\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"13\" y=\"155\" width=\"15\" height=\"45\" fill=\"#414965\"/><rect x=\"16\" y=\"160\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"26\" y=\"161\" width=\"15\" height=\"39\" fill=\"#414965\"/><rect x=\"29\" y=\"166\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"39\" y=\"145\" width=\"15\" height=\"55\" fill=\"#414965\"/><rect x=\"42\" y=\"150\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"52\" y=\"165\" width=\"15\" height=\"35\" fill=\"#414965\"/><rect x=\"55\" y=\"170\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"65\" y=\"170\" width=\"15\" height=\"30\" fill=\"#414965\"/><rect x=\"68\" y=\"175\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"78\" y=\"164\" width=\"15\" height=\"36\" fill=\"#414965\"/><rect x=\"81\" y=\"169\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"91\" y=\"137\" width=\"15\" height=\"63\" fill=\"#414965\"/><rect x=\"94\" y=\"142\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"104\" y=\"139\" width=\"15\" height=\"61\" fill=\"#414965\"/><rect x=\"107\" y=\"144\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"117\" y=\"166\" width=\"15\" height=\"34\" fill=\"#414965\"/><rect x=\"120\" y=\"171\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"130\" y=\"157\" width=\"15\" height=\"43\" fill=\"#414965\"/><rect x=\"133\" y=\"162\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"143\" y=\"157\" width=\"15\" height=\"43\" fill=\"#414965\"/><rect x=\"146\" y=\"162\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"156\" y=\"145\" width=\"15\" height=\"55\" fill=\"#414965\"/><rect x=\"159\" y=\"150\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"169\" y=\"172\" width=\"15\" height=\"28\" fill=\"#414965\"/><rect x=\"172\" y=\"177\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"182\" y=\"152\" width=\"15\" height=\"48\" fill=\"#414965\"/><rect x=\"185\" y=\"157\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><rect x=\"195\" y=\"154\" width=\"15\" height=\"46\" fill=\"#414965\"/><rect x=\"198\" y=\"159\" width=\"4\" height=\"8\" fill=\"#ffd895\"/><path d=\"M42 193L46 105L54 98L60 65L66 98L74 105L78 193Z\" fill=\"#343c58\" stroke=\"none\" stroke-width=\"1\"/><circle cx=\"60\" cy=\"118\" r=\"10\" fill=\"#fcf2d9\"/><path d=\"M60 110V118L66 122\" fill=\"none\" stroke=\"#353747\" stroke-width=\"2\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#f4d2b6\"/><circle cx=\"103\" cy=\"107\" r=\"55\" fill=\"#e78c69\"/><path d=\"M0 133Q67 118 115 129T200 111V200H0Z\" fill=\"#e7ab82\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M0 136Q48 128 105 134T200 124V200H0Z\" fill=\"#a4afab\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"54\" y=\"178\" width=\"16\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"154\" y=\"142\" width=\"12\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"115\" y=\"170\" width=\"11\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"3\" y=\"169\" width=\"3\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"124\" y=\"184\" width=\"6\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"90\" y=\"195\" width=\"15\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"88\" y=\"143\" width=\"15\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"167\" y=\"149\" width=\"6\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"80\" y=\"172\" width=\"18\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"3\" y=\"181\" width=\"20\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"141\" y=\"171\" width=\"6\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"53\" y=\"146\" width=\"7\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"14\" y=\"182\" width=\"22\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"122\" y=\"188\" width=\"12\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"11\" y=\"196\" width=\"6\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"117\" y=\"170\" width=\"7\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"62\" y=\"172\" width=\"12\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"125\" y=\"151\" width=\"21\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"74\" y=\"171\" width=\"17\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"165\" y=\"186\" width=\"22\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"161\" y=\"158\" width=\"8\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"97\" y=\"188\" width=\"11\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"191\" y=\"150\" width=\"5\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"112\" y=\"171\" width=\"20\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"34\" y=\"173\" width=\"6\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"38\" y=\"154\" width=\"8\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"43\" y=\"158\" width=\"13\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"186\" y=\"148\" width=\"18\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"192\" y=\"191\" width=\"12\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"177\" y=\"192\" width=\"19\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"135\" y=\"169\" width=\"10\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"59\" y=\"162\" width=\"4\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"61\" y=\"198\" width=\"14\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"47\" y=\"180\" width=\"18\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"22\" y=\"146\" width=\"3\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"19\" y=\"193\" width=\"8\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"187\" y=\"187\" width=\"13\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"46\" y=\"154\" width=\"19\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"52\" y=\"153\" width=\"9\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"195\" y=\"166\" width=\"8\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"192\" y=\"164\" width=\"5\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"135\" y=\"200\" width=\"6\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"46\" y=\"146\" width=\"4\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"139\" y=\"139\" width=\"17\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"104\" y=\"173\" width=\"13\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"96\" y=\"195\" width=\"16\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"111\" y=\"170\" width=\"15\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"29\" y=\"169\" width=\"9\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"188\" y=\"141\" width=\"13\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"9\" y=\"160\" width=\"22\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"60\" y=\"157\" width=\"21\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"89\" y=\"142\" width=\"2\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"97\" y=\"138\" width=\"11\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"85\" y=\"197\" width=\"17\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"187\" y=\"147\" width=\"2\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"58\" y=\"159\" width=\"12\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"85\" y=\"194\" width=\"8\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"60\" y=\"144\" width=\"7\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"74\" y=\"199\" width=\"22\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"16\" y=\"174\" width=\"17\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"109\" y=\"186\" width=\"17\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"131\" y=\"190\" width=\"8\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"37\" y=\"168\" width=\"9\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"173\" y=\"163\" width=\"9\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"152\" y=\"188\" width=\"4\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"29\" y=\"167\" width=\"22\" height=\"1.2\" fill=\"#f9d8ae\"/><rect x=\"26\" y=\"139\" width=\"17\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"167\" y=\"151\" width=\"14\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"92\" y=\"186\" width=\"7\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"9\" y=\"197\" width=\"7\" height=\"0.75\" fill=\"#f9d8ae\"/><rect x=\"99\" y=\"155\" width=\"18\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"155\" y=\"151\" width=\"22\" height=\"0.55\" fill=\"#f9d8ae\"/><rect x=\"92\" y=\"137\" width=\"46\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"88\" y=\"140\" width=\"54\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"93\" y=\"143\" width=\"44\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"104\" y=\"146\" width=\"22\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"90\" y=\"149\" width=\"50\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"98\" y=\"152\" width=\"34\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"101\" y=\"155\" width=\"28\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"86\" y=\"158\" width=\"58\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"104\" y=\"161\" width=\"22\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"105\" y=\"164\" width=\"20\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"88\" y=\"167\" width=\"54\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"95\" y=\"170\" width=\"40\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"97\" y=\"173\" width=\"36\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"100\" y=\"176\" width=\"30\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"103\" y=\"179\" width=\"24\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"98\" y=\"182\" width=\"34\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"105\" y=\"185\" width=\"20\" height=\"1.8\" fill=\"#fcf2d9\"/><rect x=\"101\" y=\"188\" width=\"28\" height=\"1.8\" fill=\"#fcf2d9\"/><path d=\"M-4 98Q28 97 50 119L75 132L36 136L27 143L0 145Z\" fill=\"#b7785f\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M200 152Q177 142 155 169T88 202H200Z\" fill=\"#986351\" stroke=\"none\" stroke-width=\"1\"/><g transform=\"translate(128 65)\"><path d=\"M0 0 q5 -1 9 4q4 -6 10 -6 M20 10q3 -1 6 3q3 -4 7 -4\" fill=\"none\" stroke=\"#744e49\" stroke-width=\"1.6\"/></g>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#efd19b\"/><rect x=\"0\" y=\"111\" width=\"200\" height=\"89\" fill=\"#b7755f\"/><rect x=\"30\" y=\"56\" width=\"18\" height=\"111\" fill=\"#334659\"/><circle cx=\"39\" cy=\"56\" r=\"9\" fill=\"#334659\"/><circle cx=\"39\" cy=\"167\" r=\"9\" fill=\"#334659\"/><rect x=\"54\" y=\"63\" width=\"18\" height=\"101\" fill=\"#334659\"/><circle cx=\"63\" cy=\"63\" r=\"9\" fill=\"#334659\"/><circle cx=\"63\" cy=\"164\" r=\"9\" fill=\"#334659\"/><rect x=\"78\" y=\"70\" width=\"18\" height=\"91\" fill=\"#334659\"/><circle cx=\"87\" cy=\"70\" r=\"9\" fill=\"#334659\"/><circle cx=\"87\" cy=\"161\" r=\"9\" fill=\"#334659\"/><rect x=\"102\" y=\"77\" width=\"18\" height=\"81\" fill=\"#334659\"/><circle cx=\"111\" cy=\"77\" r=\"9\" fill=\"#334659\"/><circle cx=\"111\" cy=\"158\" r=\"9\" fill=\"#334659\"/><rect x=\"126\" y=\"84\" width=\"18\" height=\"71\" fill=\"#334659\"/><circle cx=\"135\" cy=\"84\" r=\"9\" fill=\"#334659\"/><circle cx=\"135\" cy=\"155\" r=\"9\" fill=\"#334659\"/><rect x=\"150\" y=\"91\" width=\"18\" height=\"61\" fill=\"#334659\"/><circle cx=\"159\" cy=\"91\" r=\"9\" fill=\"#334659\"/><circle cx=\"159\" cy=\"152\" r=\"9\" fill=\"#334659\"/><path d=\"M18 158L150 92M175 168L94 66\" fill=\"none\" stroke=\"#fcdea7\" stroke-width=\"4\"/><circle cx=\"150\" cy=\"92\" r=\"12\" fill=\"#ebbb60\"/><circle cx=\"94\" cy=\"66\" r=\"12\" fill=\"#ebbb60\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#b5d2cf\"/><circle cx=\"103\" cy=\"112\" r=\"65\" fill=\"#e5a275\"/><rect x=\"0\" y=\"124\" width=\"200\" height=\"76\" fill=\"#688f93\"/><rect x=\"172\" y=\"200\" width=\"22\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"154\" y=\"187\" width=\"21\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"11\" y=\"199\" width=\"6\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"198\" y=\"195\" width=\"4\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"179\" y=\"175\" width=\"22\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"94\" y=\"133\" width=\"9\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"185\" y=\"187\" width=\"3\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"156\" y=\"126\" width=\"13\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"55\" y=\"197\" width=\"17\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"88\" y=\"197\" width=\"6\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"198\" y=\"191\" width=\"14\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"91\" y=\"140\" width=\"19\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"79\" y=\"146\" width=\"9\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"79\" y=\"164\" width=\"11\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"167\" y=\"163\" width=\"16\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"176\" y=\"135\" width=\"6\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"82\" y=\"197\" width=\"3\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"69\" y=\"189\" width=\"17\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"41\" y=\"168\" width=\"22\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"48\" y=\"129\" width=\"2\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"121\" y=\"166\" width=\"8\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"32\" y=\"160\" width=\"20\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"68\" y=\"151\" width=\"3\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"62\" y=\"141\" width=\"9\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"136\" y=\"175\" width=\"20\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"116\" y=\"126\" width=\"2\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"159\" y=\"136\" width=\"17\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"65\" y=\"141\" width=\"8\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"111\" y=\"167\" width=\"14\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"37\" y=\"180\" width=\"21\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"87\" y=\"139\" width=\"12\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"45\" y=\"136\" width=\"17\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"31\" y=\"125\" width=\"4\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"100\" y=\"176\" width=\"8\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"94\" y=\"185\" width=\"8\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"88\" y=\"140\" width=\"7\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"179\" y=\"173\" width=\"21\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"181\" y=\"162\" width=\"7\" height=\"1.2\" fill=\"#d7dfc5\"/><rect x=\"62\" y=\"130\" width=\"18\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"126\" y=\"188\" width=\"19\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"121\" y=\"150\" width=\"22\" height=\"0.75\" fill=\"#d7dfc5\"/><rect x=\"67\" y=\"168\" width=\"15\" height=\"0.55\" fill=\"#d7dfc5\"/><rect x=\"60\" y=\"196\" width=\"9\" height=\"0.75\" fill=\"#d7dfc5\"/><path d=\"M0 92H55V118H76V130H0ZM12 92V70Q24 42 36 70V92Z\" fill=\"#f9e4c1\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"17\" y=\"85\" width=\"16\" height=\"32\" fill=\"#44677a\"/><rect x=\"43\" y=\"100\" width=\"7\" height=\"10\" fill=\"#52647b\"/><g transform=\"translate(110 74)\"><path d=\"M0 0 q5 -1 9 4q4 -6 10 -6 M20 10q3 -1 6 3q3 -4 7 -4\" fill=\"none\" stroke=\"#614041\" stroke-width=\"1.6\"/></g><path d=\"M152 78V144H118ZM157 102L181 144H157Z\" fill=\"#fcf2d9\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M110 149H189L175 159H127Z\" fill=\"#5b4841\" stroke=\"none\" stroke-width=\"1\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#f0bdae\"/><circle cx=\"84\" cy=\"99\" r=\"56\" fill=\"#ead096\"/><path d=\"M0 115Q58 129 89 117T200 114V200H0Z\" fill=\"#7099a2\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"93\" y=\"142\" width=\"15\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"26\" y=\"196\" width=\"22\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"188\" y=\"140\" width=\"13\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"5\" y=\"130\" width=\"21\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"154\" y=\"155\" width=\"10\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"87\" y=\"181\" width=\"21\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"71\" y=\"124\" width=\"18\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"128\" y=\"161\" width=\"8\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"62\" y=\"141\" width=\"7\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"196\" y=\"147\" width=\"10\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"38\" y=\"141\" width=\"5\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"27\" y=\"162\" width=\"2\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"26\" y=\"150\" width=\"22\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"198\" y=\"129\" width=\"19\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"173\" y=\"192\" width=\"9\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"113\" y=\"156\" width=\"6\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"178\" y=\"132\" width=\"15\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"65\" y=\"139\" width=\"21\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"10\" y=\"169\" width=\"13\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"121\" y=\"125\" width=\"10\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"1\" y=\"162\" width=\"16\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"131\" y=\"159\" width=\"17\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"177\" y=\"125\" width=\"13\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"139\" y=\"139\" width=\"10\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"125\" y=\"180\" width=\"13\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"178\" y=\"167\" width=\"6\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"84\" y=\"176\" width=\"21\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"92\" y=\"149\" width=\"4\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"49\" y=\"163\" width=\"22\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"172\" y=\"178\" width=\"12\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"162\" y=\"196\" width=\"3\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"94\" y=\"175\" width=\"18\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"106\" y=\"172\" width=\"13\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"194\" y=\"144\" width=\"22\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"97\" y=\"146\" width=\"19\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"110\" y=\"134\" width=\"16\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"74\" y=\"154\" width=\"21\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"173\" y=\"200\" width=\"7\" height=\"1.2\" fill=\"#bdd4cc\"/><rect x=\"126\" y=\"132\" width=\"12\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"125\" y=\"183\" width=\"4\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"75\" y=\"150\" width=\"10\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"149\" y=\"157\" width=\"4\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"18\" y=\"161\" width=\"14\" height=\"0.55\" fill=\"#bdd4cc\"/><rect x=\"48\" y=\"197\" width=\"18\" height=\"0.75\" fill=\"#bdd4cc\"/><rect x=\"95\" y=\"129\" width=\"12\" height=\"0.55\" fill=\"#bdd4cc\"/><path d=\"M0 185 Q100 151 200 182V200H0Z\" fill=\"#fae4b2\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M148 68q-17 50 0 122\" fill=\"none\" stroke=\"#374e4a\" stroke-width=\"5\"/><g transform=\"translate(148 68) rotate(0)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(148 68) rotate(42)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(148 68) rotate(84)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(148 68) rotate(126)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(148 68) rotate(168)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(148 68) rotate(210)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(148 68) rotate(252)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(148 68) rotate(294)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(148 68) rotate(336)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><path d=\"M180 90q-17 50 0 116\" fill=\"none\" stroke=\"#374e4a\" stroke-width=\"5\"/><g transform=\"translate(180 90) rotate(0)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(180 90) rotate(42)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(180 90) rotate(84)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(180 90) rotate(126)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(180 90) rotate(168)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(180 90) rotate(210)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(180 90) rotate(252)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(180 90) rotate(294)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(180 90) rotate(336)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><path d=\"M37 91q-17 50 0 106\" fill=\"none\" stroke=\"#374e4a\" stroke-width=\"5\"/><g transform=\"translate(37 91) rotate(0)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(37 91) rotate(42)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(37 91) rotate(84)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(37 91) rotate(126)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(37 91) rotate(168)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(37 91) rotate(210)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(37 91) rotate(252)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(37 91) rotate(294)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g><g transform=\"translate(37 91) rotate(336)\"><path d=\"M0 0 Q18 -25 49 0Q21 -9 0 4Z\" fill=\"#374e4a\" stroke=\"none\" stroke-width=\"1\"/></g>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#dfb1a2\"/><circle cx=\"100\" cy=\"110\" r=\"66\" fill=\"#f5d8b1\"/><path d=\"M0 146Q43 122 83 147T200 130V200H0Z\" fill=\"#a67268\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"20\" y=\"119\" width=\"5\" height=\"68\" fill=\"#603e40\"/><circle cx=\"22\" cy=\"122\" r=\"24\" fill=\"#854c48\"/><circle cx=\"19\" cy=\"114\" r=\"19.44\" fill=\"#b25c44\"/><circle cx=\"17\" cy=\"110\" r=\"15.84\" fill=\"#d98757\"/><rect x=\"59\" y=\"103\" width=\"5\" height=\"68\" fill=\"#603e40\"/><circle cx=\"61\" cy=\"106\" r=\"31\" fill=\"#854c48\"/><circle cx=\"58\" cy=\"98\" r=\"25.110000000000003\" fill=\"#b25c44\"/><circle cx=\"56\" cy=\"94\" r=\"20.46\" fill=\"#d98757\"/><rect x=\"117\" y=\"117\" width=\"5\" height=\"68\" fill=\"#603e40\"/><circle cx=\"119\" cy=\"120\" r=\"26\" fill=\"#854c48\"/><circle cx=\"116\" cy=\"112\" r=\"21.060000000000002\" fill=\"#b25c44\"/><circle cx=\"114\" cy=\"108\" r=\"17.16\" fill=\"#d98757\"/><rect x=\"162\" y=\"91\" width=\"5\" height=\"68\" fill=\"#603e40\"/><circle cx=\"164\" cy=\"94\" r=\"36\" fill=\"#854c48\"/><circle cx=\"161\" cy=\"86\" r=\"29.160000000000004\" fill=\"#b25c44\"/><circle cx=\"159\" cy=\"82\" r=\"23.76\" fill=\"#d98757\"/><rect x=\"193\" y=\"123\" width=\"5\" height=\"68\" fill=\"#603e40\"/><circle cx=\"195\" cy=\"126\" r=\"22\" fill=\"#854c48\"/><circle cx=\"192\" cy=\"118\" r=\"17.82\" fill=\"#b25c44\"/><circle cx=\"190\" cy=\"114\" r=\"14.520000000000001\" fill=\"#d98757\"/><path d=\"M0 172Q28 144 123 164T200 155V200H0Z\" fill=\"#6b6054\" stroke=\"none\" stroke-width=\"1\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>",
 "<svg viewBox=\"0 0 200 200\" width=\"120\" height=\"120\" overflow=\"hidden\">\n<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"#c6bfd2\"/><circle cx=\"147\" cy=\"70\" r=\"25\" fill=\"#fff0cc\"/><circle cx=\"137\" cy=\"61\" r=\"24\" fill=\"#c6bfd2\"/><circle cx=\"106\" cy=\"57\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"112\" cy=\"80\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"48\" cy=\"112\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"130\" cy=\"81\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"66\" cy=\"59\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"26\" cy=\"46\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"31\" cy=\"43\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"178\" cy=\"49\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"170\" cy=\"98\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"105\" cy=\"70\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"59\" cy=\"66\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"109\" cy=\"112\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"76\" cy=\"43\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"162\" cy=\"97\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"99\" cy=\"69\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"192\" cy=\"95\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"183\" cy=\"48\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"88\" cy=\"44\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"90\" cy=\"71\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"194\" cy=\"97\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"27\" cy=\"53\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"49\" cy=\"85\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"192\" cy=\"62\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"157\" cy=\"86\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"33\" cy=\"59\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"186\" cy=\"84\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"85\" cy=\"43\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"32\" cy=\"76\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"67\" cy=\"79\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"128\" cy=\"94\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"26\" cy=\"98\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"22\" cy=\"75\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"52\" cy=\"58\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"57\" cy=\"53\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"18\" cy=\"47\" r=\"1\" fill=\"#fcf2d9\"/><circle cx=\"30\" cy=\"70\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"197\" cy=\"86\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"192\" cy=\"73\" r=\"0.5\" fill=\"#fcf2d9\"/><circle cx=\"109\" cy=\"112\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"59\" cy=\"62\" r=\"1.4\" fill=\"#fcf2d9\"/><circle cx=\"28\" cy=\"96\" r=\"1\" fill=\"#fcf2d9\"/><path d=\"M0 100Q32 77 89 103T203 91V200H0Z\" fill=\"#918fae\" stroke=\"none\" stroke-width=\"1\"/><path d=\"M0 118Q41 92 109 116T201 108V200H0Z\" fill=\"#676885\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"0\" y=\"129\" width=\"200\" height=\"71\" fill=\"#505979\"/><rect x=\"182\" y=\"140\" width=\"4\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"97\" y=\"188\" width=\"8\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"9\" y=\"156\" width=\"15\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"185\" y=\"188\" width=\"4\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"115\" y=\"180\" width=\"7\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"9\" y=\"179\" width=\"13\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"52\" y=\"160\" width=\"17\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"43\" y=\"143\" width=\"7\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"135\" y=\"160\" width=\"10\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"125\" y=\"157\" width=\"14\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"114\" y=\"178\" width=\"4\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"106\" y=\"182\" width=\"17\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"61\" y=\"195\" width=\"7\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"159\" y=\"174\" width=\"10\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"186\" y=\"192\" width=\"16\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"114\" y=\"191\" width=\"13\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"129\" y=\"196\" width=\"3\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"99\" y=\"143\" width=\"14\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"179\" y=\"165\" width=\"8\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"198\" y=\"149\" width=\"2\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"10\" y=\"134\" width=\"8\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"89\" y=\"137\" width=\"20\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"178\" y=\"138\" width=\"17\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"56\" y=\"142\" width=\"13\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"107\" y=\"147\" width=\"6\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"6\" y=\"148\" width=\"16\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"57\" y=\"193\" width=\"7\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"37\" y=\"199\" width=\"22\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"59\" y=\"189\" width=\"17\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"83\" y=\"176\" width=\"2\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"105\" y=\"198\" width=\"19\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"138\" y=\"154\" width=\"21\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"91\" y=\"194\" width=\"14\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"176\" y=\"200\" width=\"17\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"189\" y=\"175\" width=\"9\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"26\" y=\"163\" width=\"20\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"163\" y=\"199\" width=\"12\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"47\" y=\"188\" width=\"3\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"144\" y=\"172\" width=\"5\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"29\" y=\"159\" width=\"8\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"188\" y=\"193\" width=\"15\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"173\" y=\"175\" width=\"4\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"153\" y=\"172\" width=\"6\" height=\"1.2\" fill=\"#898eaf\"/><rect x=\"26\" y=\"174\" width=\"14\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"10\" y=\"172\" width=\"16\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"144\" y=\"190\" width=\"5\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"178\" y=\"183\" width=\"12\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"45\" y=\"197\" width=\"12\" height=\"0.75\" fill=\"#898eaf\"/><rect x=\"2\" y=\"178\" width=\"5\" height=\"0.55\" fill=\"#898eaf\"/><rect x=\"193\" y=\"174\" width=\"18\" height=\"0.55\" fill=\"#898eaf\"/><path d=\"M18 132L139 132L130 145H31Z\" fill=\"#292f4d\" stroke=\"none\" stroke-width=\"1\"/><rect x=\"33\" y=\"117\" width=\"92\" height=\"15\" fill=\"#eee0c8\"/><rect x=\"52\" y=\"104\" width=\"50\" height=\"12\" fill=\"#eee0c8\"/><rect x=\"44\" y=\"115\" width=\"67\" height=\"3\" fill=\"#34354f\"/><rect x=\"73\" y=\"91\" width=\"4\" height=\"14\" fill=\"#35364e\"/><rect x=\"71\" y=\"89\" width=\"8\" height=\"3\" fill=\"#c37663\"/><rect x=\"38\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"48\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"58\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"68\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"78\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"88\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"98\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"108\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"118\" y=\"121\" width=\"6\" height=\"6\" fill=\"#aa7960\"/><rect x=\"56\" y=\"107\" width=\"6\" height=\"5\" fill=\"#585977\"/><rect x=\"65\" y=\"107\" width=\"6\" height=\"5\" fill=\"#585977\"/><rect x=\"74\" y=\"107\" width=\"6\" height=\"5\" fill=\"#585977\"/><rect x=\"83\" y=\"107\" width=\"6\" height=\"5\" fill=\"#585977\"/><rect x=\"92\" y=\"107\" width=\"6\" height=\"5\" fill=\"#585977\"/><rect x=\"136\" y=\"139\" width=\"25\" height=\"1.6\" fill=\"#eaceac\"/><rect x=\"133\" y=\"146\" width=\"17\" height=\"1.6\" fill=\"#eaceac\"/><rect x=\"130\" y=\"153\" width=\"28\" height=\"1.6\" fill=\"#eaceac\"/><rect x=\"128\" y=\"160\" width=\"28\" height=\"1.6\" fill=\"#eaceac\"/><rect x=\"123\" y=\"167\" width=\"14\" height=\"1.6\" fill=\"#eaceac\"/><rect x=\"127\" y=\"174\" width=\"21\" height=\"1.6\" fill=\"#eaceac\"/><rect x=\"135\" y=\"181\" width=\"23\" height=\"1.6\" fill=\"#eaceac\"/><rect x=\"135\" y=\"188\" width=\"25\" height=\"1.6\" fill=\"#eaceac\"/>__title__<rect x=\"0\" y=\"0\" width=\"200\" height=\"200\" fill=\"url(#edgeFold)\" rx=\"0\"/></svg>"
]
const covers=[
 [
  0,
  "<text x=\"100\" y=\"33\" fill=\"#314a45\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">WILLOW</text>"
 ],
 [
  1,
  "<text x=\"100\" y=\"33\" fill=\"#6a3830\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">ALL CAPS</text>"
 ],
 [
  2,
  "<text x=\"100\" y=\"33\" fill=\"#fff3ce\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">GRIMES</text>"
 ],
 [
  3,
  "<text x=\"100\" y=\"33\" fill=\"#214965\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">STEVIE</text>"
 ],
 [
  4,
  "<text x=\"100\" y=\"33\" fill=\"#314f43\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">VASHTI</text>"
 ],
 [
  5,
  "<text x=\"100\" y=\"33\" fill=\"#fff0d9\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">SABBATH</text>"
 ],
 [
  6,
  "<text x=\"100\" y=\"33\" fill=\"#70392d\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"21.8\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">GHOST TOWN</text>"
 ],
 [
  7,
  "<text x=\"100\" y=\"33\" fill=\"#563b31\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">THE DAYS</text>"
 ],
 [
  8,
  "<text x=\"100\" y=\"33\" fill=\"#335059\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">THE POET</text>"
 ],
 [
  9,
  "<text x=\"100\" y=\"33\" fill=\"#693735\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"21.8\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">GANG STARR</text>"
 ],
 [
  1,
  "<text x=\"100\" y=\"33\" fill=\"#6a3830\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">INJI</text>"
 ],
 [
  10,
  "<text x=\"100\" y=\"33\" fill=\"#673937\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">DUVET</text>"
 ],
 [
  8,
  "<text x=\"100\" y=\"33\" fill=\"#335059\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"15.571428571428571\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">FİKRET KIZILOK</text>"
 ],
 [
  3,
  "<text x=\"100\" y=\"33\" fill=\"#214965\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">ELGAR</text>"
 ],
 [
  8,
  "<text x=\"100\" y=\"33\" fill=\"#335059\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">KOKOROKO</text>"
 ],
 [
  0,
  "<text x=\"100\" y=\"33\" fill=\"#314a45\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">POULENC</text>"
 ],
 [
  4,
  "<text x=\"100\" y=\"33\" fill=\"#314f43\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"21.8\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">OLIVE TREE</text>"
 ],
 [
  2,
  "<text x=\"100\" y=\"33\" fill=\"#fff3ce\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"19.818181818181817\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">BUTTERFLIES</text>"
 ],
 [
  9,
  "<text x=\"100\" y=\"33\" fill=\"#693735\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">SUFJAN</text>"
 ],
 [
  6,
  "<text x=\"100\" y=\"33\" fill=\"#70392d\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">FAZIL SAY</text>"
 ],
 [
  2,
  "<text x=\"100\" y=\"33\" fill=\"#fff3ce\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">BADU</text>"
 ],
 [
  11,
  "<text x=\"100\" y=\"33\" fill=\"#fff2d3\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">LEY SOUL</text>"
 ],
 [
  1,
  "<text x=\"100\" y=\"33\" fill=\"#6a3830\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">BULLETS</text>"
 ],
 [
  7,
  "<text x=\"100\" y=\"33\" fill=\"#563b31\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">I WISH</text>"
 ],
 [
  10,
  "<text x=\"100\" y=\"33\" fill=\"#673937\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"16.76923076923077\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">BIRDS OF FIRE</text>"
 ],
 [
  5,
  "<text x=\"100\" y=\"33\" fill=\"#fff0d9\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">ENTWINED</text>"
 ],
 [
  0,
  "<text x=\"100\" y=\"33\" fill=\"#314a45\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">HARDY</text>"
 ],
 [
  4,
  "<text x=\"100\" y=\"33\" fill=\"#314f43\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"23\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">RAVEL</text>"
 ],
 [
  3,
  "<text x=\"100\" y=\"33\" fill=\"#214965\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"19.818181818181817\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">MILES DAVIS</text>"
 ],
 [
  9,
  "<text x=\"100\" y=\"33\" fill=\"#693735\" font-family=\"Georgia,Times New Roman,serif\" font-size=\"15.571428571428571\" font-style=\"normal\" text-anchor=\"middle\" letter-spacing=\"1\">PINKPANTHERESS</text>"
 ]
].map(([index,title])=>artwork[index].replace('__title__',title))
const sleeves=all('.sleeve').sort((a,b)=>a.getAttribute('data-i')-b.getAttribute('data-i')), cover=$('#cover'), disc=$('#moving'), tip=$('#tip')
const num=i=>String(i+1).padStart(2,'0')
let current=0,placed=0,busy=false
// Load the optional player separately. Link-out and shelf controls stay independent.
let selectEmbed
import('./spotify-player.js').then(async ({ install }) => {
  selectEmbed = await install(music)
  selectEmbed(num(current))
}).catch(() => { /* Keep the direct Spotify link if setup is unavailable. */ })
function describe(i){
 const [name,artist,id,note]=tracks[i]
 $('#name').textContent=name
 $('#subtitle').textContent=artist
 $('#note').textContent=note||''
 $('#note').hidden=!note
 $('#pos').textContent=num(i)+' / '+tracks.length
 selectEmbed?.(num(i))
 $('#listen').href='https://open.spotify.com/'+(i===16?'album/':'track/')+id
 $('#listen').textContent=i===16?'Open album in Spotify ↗':'Open in Spotify ↗'
 sleeves.forEach((el,j)=>{
  el.setAttribute('aria-pressed',j===i)
  el.setAttribute('tabindex',j===i?'0':'-1')
  el.classList.toggle('selected',j===i)

 })
}
function dress(i){
 const color=coords[i][2]

 $('#paperLabel').setAttribute('fill',color)
 $('#side').textContent='A. '+num(i)
 $('#mark').innerHTML=covers[i]
 disc.setAttribute('visibility','visible')
}
const ease=x=>{x=Math.max(0,Math.min(1,x));return x*x*(3-2*x)}
const lerp=(x,y,a)=>x+(y-x)*a
function pose(i,t){
 const [x,y]=coords[i],out=ease(t/.32),slide=ease((t-.29)/.37),land=ease((t-.62)/.38)
 const open=out*(1-land)
 const cx=x+24*open,cy=y+Math.max(104-y,-18)*open
 cover.setAttribute('visibility',t<=0||t>=1?'hidden':'visible')
 cover.setAttribute('transform','matrix('+[.32+.96*open,-.09,0,.96+.32*open,cx,cy].join(' ')+')')
 const dx=lerp(cx+slide*162,762.82,land),dy=lerp(cy-18*slide,382.987,land)-Math.sin(land*Math.PI)*58
 const m=[lerp(.18+.55*out,.68,land),lerp(-.05,.34,land),-.82*land,lerp(.60+.13*out,.2214,land),dx,dy]
 disc.setAttribute('transform','matrix('+m.join(' ')+')')
 if(t===1)disc.setAttribute('transform','matrix(0.68 0.34 -0.82 0.2214 762.82 382.987)')
}
function move(i,reverse){
 dress(i)
 sleeves[i].classList.add('ondeck')
 return new Promise(resolve=>{
  let start
  function frame(now){
   start??=now
   const t=reduce.matches?1:Math.min(1,(now-start)/(reverse?740:1230))
   pose(i,reverse?1-t:t)
   if(t<1)requestAnimationFrame(frame)
   else {
    if(reverse)sleeves[i].classList.remove('ondeck')
    resolve()
   }
  }
  requestAnimationFrame(frame)
 })
}
async function pick(i){
 current=(i+tracks.length)%tracks.length
 describe(current);tip.hidden=true
 if(busy||current===placed)return
 busy=true
 while(placed!==current){
  music.classList.remove('lowered')
  if(!reduce.matches)await new Promise(r=>setTimeout(r,340))
  await move(placed,true)
  placed=current
  await move(placed,false)
 }
 music.classList.add('lowered')
 busy=false
}
function preview(i){
 const [x,y]=coords[i]
 tip.textContent=tracks[i][0]+' · '+tracks[i][1]
 tip.hidden=false
 const width=$('#stage').clientWidth
 const edge=tip.offsetWidth/2+2
 tip.style.left=Math.max(edge,Math.min(width-edge,x*width/1000))+'px'
 tip.style.top=($('#stage').offsetTop+Math.max(0,(y-62)*width/1000))+'px'
}
sleeves.forEach((el,i)=>{
 
 el.onclick=()=>pick(i)
 el.onpointerenter=e=>{if(e.pointerType==='mouse')preview(i)}
 el.onpointerleave=el.onblur=()=>{tip.hidden=true}
 el.onfocus=()=>{if(el.matches(':focus-visible'))preview(i)}
 el.onkeydown=e=>{
  if(e.key==='Enter'||e.key===' '){e.preventDefault();pick(i)}
  if(e.key==='Escape')tip.hidden=true
  if(e.key==='ArrowLeft'||e.key==='ArrowRight'){
   e.preventDefault();sleeves[(i+(e.key==='ArrowLeft'?-1:1)+tracks.length)%tracks.length].focus()
  }
 }

})
$('#mix').onclick=()=>pick(current+1+Math.floor(Math.random()*(tracks.length-1)))
$('#prev').onclick=()=>pick(current-1)
$('#next').onclick=()=>pick(current+1)
describe(0);sleeves[0].classList.add('ondeck');dress(0);pose(0,1);music.classList.add('lowered')
})()
