import Ta7M.Checker
import Ta7M.RescaleEnum
import Ta7M.Final
import Mathlib.Data.List.Dedup
open Ta7T Ta7K Ta7N Ta7R Ta7P

-- benchmark copies of the run-time definitions in Final.lean
def rescaleOKL' (lim n : ℕ) (hint : List ℕ) : Bool :=
  let K0 := icbrt ((lim - 1) / n)
  let X0 := icbrt n
  let Y0 := icbrt (4 * n) + 1
  decide (0 < n) && decide (lim ≤ (K0 + 1) ^ 3 * n) && decide (0 < X0) && decide (X0 ^ 3 ≤ n) &&
    decide (4 * n ≤ Y0 ^ 3) && countOK K0 (triples n K0 X0 Y0 (tsRange (3 * n) (X0 / K0 ^ 2) (3 * Y0 * K0) hint)).dedup

def okRescale (a b : ℕ) : Bool :=
  rescaleOKL' Ta7.T (a ^ 3 + b ^ 3) (3 :: (factorList (a + b) ++ factorList (a ^ 2 + b ^ 2 - a * b)))

def countTests (n K0 X0 Y0 : ℕ) (ts : List ℕ) : ℕ × ℕ :=
  ts.foldl (fun acc t => [1, 3].foldl (fun acc δ =>
    let alo := max 1 (Nat.sqrt (δ * X0 / t))
    (List.range' alo (alphaMax t δ Y0 K0 + 1 - alo)).foldl (fun acc α =>
      if t * α ^ 3 % δ ≠ 0 then acc else
      let s := t * α ^ 3 / δ
      let lo := s / (Y0 * α)
      let hi := min (K0 / α) (s / (X0 * α))
      (acc.1 + 1, acc.2 + (hi + 1 - lo))) acc) acc) (0, 0)


initialize cntRef : IO.Ref Nat ← IO.mkRef 0

@[noinline] unsafe def bumpU (g : ℤ × ℤ) : Bool :=
  let n : ℤ := unsafeBaseIO (cntRef.modifyGet fun n => (g.1 + g.2, n + 1))
  n != 987654321987 || g.1 != 123456789

@[noinline, implemented_by bumpU] def bump (g : ℤ × ℤ) : Bool := g.1 != 123456789

def main (args : List String) : IO Unit := do
  match args with
  | ["rescale", file, cnt] =>
    let lines ← IO.FS.lines file
    let lines := lines.toList.take cnt.toNat!
    let t0 ← IO.monoMsNow
    let mut bad := 0
    for l in lines do
      let ws := (l.splitOn " ").filter (· ≠ "") |>.map String.toNat!
      match ws with
      | [_, p, q, r, s] =>
        let xs := [p, q, r, s].mergeSort (· ≥ ·)
        if !(Ta7F.okFn xs[0]! xs[3]! xs[1]! xs[2]!) then bad := bad + 1
      | _ => pure ()
    let t1 ← IO.monoMsNow
    IO.println s!"rescale: {lines.length} equalities, {t1 - t0} ms, flagged {bad}"
  | "rowcount" :: vss =>
    let tab := buildTable
    let amax := (List.range 2048).foldl (fun m b => max m (tab.getD b default).area) 0
    for vs in vss do
      let v := vs.toNat!
      let gv := Ta7E.gens v
      let mut nd := 0
      let mut nl := 0
      for Δ in List.range' 1 (min (v - 1) (amax / (v * v))) do
        let u := v - Δ
        if Nat.gcd u v = 1 && hasSplit tab v Δ then
          let gu := Ta7E.gens u
          if gu.length > 0 then
            nd := nd + 1
            let Hs := divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))
            nl := nl + gv.length * gu.length * (Hs.filter (splitOK tab v Δ)).length
      IO.println s!"row {v}: gaps {nd} lattices {nl}"
      (← IO.getStdout).flush
  | "rows" :: vss =>
    let tab := buildTable
    let amax := (List.range 2048).foldl (fun m b => max m (tab.getD b default).area) 0
    let vm := (List.range 2048).foldl (fun m b => max m (tab.getD b default).vmax) 0
    IO.println s!"amax {amax} VM {vm}"
    (← IO.getStdout).flush
    for vs in vss do
      let v := vs.toNat!
      let t1 ← IO.monoMsNow
      let r := checkRow tab amax (fun a b c d => true) v
      let t2 ← IO.monoMsNow
      IO.println s!"row {v}: {r} in {t2 - t1} ms"
      (← IO.getStdout).flush
  | ["rowfind", vs, as, bs] =>
    let tab := buildTable
    let amax := (List.range 2048).foldl (fun m b => max m (tab.getD b default).area) 0
    let v := vs.toNat!
    let a0 := as.toNat!
    let b0 := bs.toNat!
    let t1 ← IO.monoMsNow
    let r := checkRow tab amax (fun a b _ _ => !(a == a0 && b == b0)) v
    let t2 ← IO.monoMsNow
    IO.println s!"row {v}: found ({a0},{b0}) = {!r} in {t2 - t1} ms"
  | ["row", vs] =>
    let t0 ← IO.monoMsNow
    let tab := buildTable
    IO.println s!"table vmax0 {(tab.getD 0 default).vmax}"
    let t1 ← IO.monoMsNow
    IO.println s!"table built in {t1 - t0} ms"
    let v := vs.toNat!
    let r := checkRow tab 10000000000000000000000 (fun a b c d => true) v
    let t2 ← IO.monoMsNow
    IO.println s!"row {v} search only: {r} in {t2 - t1} ms"
  | ["prof", file, cnt] =>
    let lines ← IO.FS.lines file
    let lines := lines.toList.take cnt.toNat!
    let mut tf := 0; let mut td := 0; let mut tt := 0; let mut nd := 0; let mut nt := 0
    for l in lines do
      let ws := (l.splitOn " ").filter (· ≠ "") |>.map String.toNat!
      match ws with
      | [_, p, q, r, s] =>
        let xs := [p, q, r, s].mergeSort (· ≥ ·)
        let a := xs[0]!; let b := xs[3]!
        let n := a^3+b^3
        let t0 ← IO.monoNanosNow
        let c := xs[1]!; let d := xs[2]!
        let A := Nat.gcd (a + b) (c + d)
        let h := 3 :: (factorList (a + b) ++ factorList ((c + d) / A) ++ factorList ((a ^ 2 + b ^ 2 - a * b) / ((c + d) / A)))
        let t1 ← IO.monoNanosNow
        let K0 := icbrt ((Ta7.T - 1) / n); let X0 := icbrt n; let Y0 := icbrt (4*n) + 1
        let ds := tsRange (3 * n) (X0 / K0 ^ 2) (3 * Y0 * K0) h
        let t2 ← IO.monoNanosNow
        let L := (triples n K0 X0 Y0 ds).dedup
        let c := countTests n K0 X0 Y0 ds
        if lines.length < 20 then IO.println s!"K0 {K0} ts {ds.length} alphas {c.1} tests~ {c.2 / 6}"
        let t3 ← IO.monoNanosNow
        tf := tf + (t1 - t0); td := td + (t2 - t1); tt := tt + (t3 - t2); nd := nd + ds.length; nt := nt + L.length
      | _ => pure ()
    IO.println s!"factorList {tf/1000000} ms, divisors+certify {td/1000000} ms, triples {tt/1000000} ms, avg #div {nd / lines.length}, triples {nt}"
  | ["rowprof", vs] =>
    let tab := buildTable
    let v := vs.toNat!
    let mut nΔ := 0; let mut nlat := 0; let mut npts := 0
    let mut tdiv := 0; let mut tlat := 0; let mut tpt := 0; let mut tguard := 0
    for Δ in List.range' 1 (v - 1) do
      let u := v - Δ
      let g0 ← IO.monoNanosNow
      let ok := decide (Nat.gcd u v = 1) && hasSplit tab v Δ
      let g1 ← IO.monoNanosNow
      tguard := tguard + (g1 - g0)
      if ok then
        nΔ := nΔ + 1
        let t0 ← IO.monoNanosNow
        let Hs := divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))
        let t1 ← IO.monoNanosNow
        tdiv := tdiv + (t1 - t0)
        for αs in Ta7E.gens v do
          for βs in Ta7E.gens u do
            for sg in [Ta7E.sgnOf (u : ℤ) (v : ℤ) αs βs] do
              for H in Hs do
                let α := Ta7E.toCore αs
                let β := Ta7E.toCore (Ta7E.E.ofInt sg * βs)
                let uz : ℤ := u; let vz : ℤ := v; let Hz : ℤ := H
                let D := 3 * (vz ^ 3 - uz ^ 3)
                let c1 := Ta7.Je uz vz α β ⟨1, 0⟩
                let c2 := Ta7.Je uz vz α β ⟨0, 1⟩
                let a0 ← IO.monoNanosNow
                let a1 ← IO.monoNanosNow
                let okp := Ta7.latticeAllS c1.x c2.x c1.y c2.y D Hz (Hz * (6 * vz * Rz)) (pointOK (fun _ _ _ _ => true) uz vz α β Hz c1 c2)
                nlat := nlat + 1
                let a2 ← IO.monoNanosNow
                npts := npts + (match Ta7.latticePointsR c1.x c2.x c1.y c2.y D Hz (Hz * (6 * vz * Rz)) with
                  | some L => L.length | none => 0)
                if !okp then IO.println "?"
                tlat := tlat + (a1 - a0); tpt := tpt + (a2 - a1)
    IO.println s!"Δ passing {nΔ}, lattices {nlat}, points {npts}"
    IO.println s!"guard {tguard/1000000} ms, divisors {tdiv/1000000} ms, lattice {tlat/1000000} ms, points {tpt/1000000} ms"
  | ["lstat", vs] =>
    let tab := buildTable
    let v := vs.toNat!
    let amax := 3507542873006439696
    let gv := Ta7E.gens v
    let mut t1 := 0; let mut t2 := 0; let mut t3 := 0; let mut t4 := 0; let mut t5 := 0; let mut nsp := 0
    for Δ in List.range' 1 (min (v - 1) (amax / (v * v))) do
      let u := v - Δ
      if decide (Nat.gcd u v = 1) && hasSplit tab v Δ then
        let gu := Ta7E.gens u
        if !gu.isEmpty then
        let Hs := (divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))).filter fun H => splitOK tab v Δ H
        let uz : ℤ := u; let vz : ℤ := v
        let Dz : ℤ := 3 * (vz ^ 3 - uz ^ 3)
        for αs in gv do
          for βs in gu do
            let α := Ta7E.toCore αs
            let β := Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf uz vz αs βs) * βs)
            let c1 := Ta7.Je uz vz α β ⟨1, 0⟩
            let c2 := Ta7.Je uz vz α β ⟨0, 1⟩
            for H in Hs do
              let Hz : ℤ := H
              let (m11, m12, m21, m22, K) := if Hz * Hz ≤ Dz then (c1.x, c2.x, c1.y, c2.y, Hz) else (c2.y, -c2.x, -c1.y, c1.x, Dz / Hz)
              let a0 ← IO.monoNanosNow
              let bq := Ta7.hnfQuick3 m11 m12 m21 m22 K
              let a1 ← IO.monoNanosNow
              let bb := Ta7.hnfBasis m11 m12 m21 m22 K
              let a2 ← IO.monoNanosNow
              let b0 := (match bq with | some b => some b | none => bb)
              let sp := match b0 with | some b => Ta7.sparseZero Dz K (6 * vz * Rz) b | none => false
              let a3 ← IO.monoNanosNow
              let r := latticeOKc (fun _ _ _ _ => true) uz vz α β c1 c2 Dz Hz
              let a4 ← IO.monoNanosNow
              t1 := t1 + (a1 - a0) + (if bq.isSome then 1 else 0)
              t2 := t2 + (a2 - a1) + (if bb.isSome then 1 else 0)
              t3 := t3 + (a3 - a2); t4 := t4 + (a4 - a3) + (if r then 1 else 0)
              if sp then nsp := nsp + 1
    IO.println s!"quick {t1/1000000} ms, hnfBasis {t2/1000000} ms, sparseZero {t3/1000000} ms (sparse {nsp}), latticeOKc {t4/1000000} ms"
  | ["jstat", vs] =>
    let tab := buildTable
    let v := vs.toNat!
    let amax := 3507542873006439696
    let gv := Ta7E.gens v
    let mut nj := 0; let mut n1 := 0; let mut n2 := 0; let mut n3 := 0; let mut nl := 0; let mut nlc := 0
    for Δ in List.range' 1 (min (v - 1) (amax / (v * v))) do
      let u := v - Δ
      if decide (Nat.gcd u v = 1) && hasSplit tab v Δ then
        let gu := Ta7E.gens u
        if !gu.isEmpty then
        let Hs := (divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))).filter fun H => splitOK tab v Δ H
        let uz : ℤ := u; let vz : ℤ := v
        let Dz : ℤ := 3 * (vz ^ 3 - uz ^ 3)
        for αs in gv do
          for βs in gu do
            let α := Ta7E.toCore αs
            let β := Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf uz vz αs βs) * βs)
            let c1 := Ta7.Je uz vz α β ⟨1, 0⟩
            let c2 := Ta7.Je uz vz α β ⟨0, 1⟩
            nj := nj + 1
            let g1 := Int.gcd c1.x Dz; let g2 := Int.gcd c2.y Dz
            let gall := Int.gcd (Int.gcd (Int.gcd (Int.gcd c1.x c2.x) c1.y) c2.y) Dz
            if g1 == 1 then n1 := n1 + 1
            if g2 == 1 then n2 := n2 + 1
            if gall == 1 then n3 := n3 + 1
            nl := nl + Hs.length
            if g1 == 1 && g2 == 1 then nlc := nlc + Hs.length
    IO.println s!"J {nj}: m11 inv {n1}, m22 inv {n2}, content1 {n3}; lattices {nl}, both-inv lattices {nlc}"
  | ["qstat", vs] =>
    let tab := buildTable
    let v := vs.toNat!
    let amax := 3507542873006439696
    let gv := Ta7E.gens v
    let mut nl := 0; let mut nq := 0; let mut ex : List (ℤ × ℤ × ℤ × ℤ × ℤ) := []
    for Δ in List.range' 1 (min (v - 1) (amax / (v * v))) do
      let u := v - Δ
      if decide (Nat.gcd u v = 1) && hasSplit tab v Δ then
        let gu := Ta7E.gens u
        if !gu.isEmpty then
        let Hs := (divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))).filter fun H => splitOK tab v Δ H
        let uz : ℤ := u; let vz : ℤ := v
        let Dz : ℤ := 3 * (vz ^ 3 - uz ^ 3)
        for αs in gv do
          for βs in gu do
            let α := Ta7E.toCore αs
            let β := Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf uz vz αs βs) * βs)
            let c1 := Ta7.Je uz vz α β ⟨1, 0⟩
            let c2 := Ta7.Je uz vz α β ⟨0, 1⟩
            for H in Hs do
              let Hz : ℤ := H
              let ok := if Hz * Hz ≤ Dz then (Ta7.hnfQuick3 c1.x c2.x c1.y c2.y Hz).isSome
                else (Ta7.hnfQuick3 c2.y (-c2.x) (-c1.y) c1.x (Dz / Hz)).isSome
              nl := nl + 1
              if ok then nq := nq + 1 else
                if ex.length < 12 then
                  let K := if Hz * Hz ≤ Dz then Hz else Dz / Hz
                  ex := (K, c1.x % K, c2.x % K, c1.y % K, c2.y % K) :: ex
    IO.println s!"lattices {nl}, quick {nq}"
    IO.println s!"{ex}"
  | ["prof3", vs] =>
    let tab := buildTable
    let v := vs.toNat!
    let amax := 3507542873006439696
    let gv := Ta7E.gens v
    let mut te := 0; let mut tp := 0; let mut tn := 0
    for Δ in List.range' 1 (min (v - 1) (amax / (v * v))) do
      let u := v - Δ
      if decide (Nat.gcd u v = 1) && hasSplit tab v Δ then
        let gu := Ta7E.gens u
        let Hs := (divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))).filter fun H => splitOK tab v Δ H
        let uz : ℤ := u; let vz : ℤ := v
        let Dz : ℤ := 3 * (vz ^ 3 - uz ^ 3)
        for αs in gv do
          for βs in gu do
            let α := Ta7E.toCore αs
            let β := Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf uz vz αs βs) * βs)
            let c1 := Ta7.Je uz vz α β ⟨1, 0⟩
            let c2 := Ta7.Je uz vz α β ⟨0, 1⟩
            for H in Hs do
              let Hz : ℤ := H
              let t0 ← IO.monoNanosNow
              let r0 := if Hz * Hz ≤ Dz then Ta7.latticeAllT c1.x c2.x c1.y c2.y Dz Hz (6 * vz * Rz) bump
                else Ta7.latticeAllT c2.y (-c2.x) (-c1.y) c1.x Dz (Dz / Hz) (6 * vz * Rz) bump
              let t1 ← IO.monoNanosNow
              let r1 := latticeOKc (fun _ _ _ _ => true) uz vz α β c1 c2 Dz Hz
              let t2 ← IO.monoNanosNow
              let r2 := if Hz * Hz ≤ Dz then Ta7.latticeAllT c1.x c2.x c1.y c2.y Dz Hz (6 * vz * Rz) (fun g => g.1 % 7 != 3)
                else true
              let t3 ← IO.monoNanosNow
              te := te + (t1 - t0) + (if r0 then 1 else 0); tp := tp + (t2 - t1) + (if r1 then 1 else 0)
              tn := tn + (t3 - t2) + (if r2 then 1 else 0)
    IO.println s!"enum-only {te/1000000} ms, full {tp/1000000} ms, points {← cntRef.get}"
  | ["prof2", vs] =>
    let tab := buildTable
    let v := vs.toNat!
    let amax := 3507542873006439696
    let gv := Ta7E.gens v
    let mut tg := 0; let mut td := 0; let mut ts := 0; let mut tl := 0; let mut nl := 0; let mut nd := 0
    let mut th := 0; let mut tr := 0; let mut tx := 0; let mut ty := 0; let mut tz := 0
    for Δ in List.range' 1 (min (v - 1) (amax / (v * v))) do
      let u := v - Δ
      let a0 ← IO.monoNanosNow
      let ok := decide (Nat.gcd u v = 1) && hasSplit tab v Δ
      let a1 ← IO.monoNanosNow
      tg := tg + (a1 - a0)
      if ok then
        nd := nd + 1
        let b0 ← IO.monoNanosNow
        let gu := Ta7E.gens u
        let e0 ← IO.monoNanosNow
        let fl1 := factorList Δ
        let e1 ← IO.monoNanosNow
        let fl2 := factorList (v ^ 2 + v * u + u ^ 2)
        let e2 ← IO.monoNanosNow
        tx := tx + (e0 - b0) + gu.length; ty := ty + (e1 - e0) + fl1.length; tz := tz + (e2 - e1) + fl2.length
        let Hs := divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))
        let b1 ← IO.monoNanosNow
        td := td + (b1 - b0) + Hs.length + gu.length
        let Hs2 := Hs.filter fun H => splitOK tab v Δ H
        let b2 ← IO.monoNanosNow
        ts := ts + (b2 - b1) + Hs2.length
        for αs in gv do
          for βs in gu do
            for H in Hs2 do
              let α := Ta7E.toCore αs
              let β := Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (v : ℤ) αs βs) * βs)
              let c0 ← IO.monoNanosNow
              let uz : ℤ := u; let vz : ℤ := v; let Hz : ℤ := H
              let D := 3*(vz^3-uz^3)
              let c1 := Ta7.Je uz vz α β ⟨1,0⟩; let c2 := Ta7.Je uz vz α β ⟨0,1⟩
              let cm ← IO.monoNanosNow
              tr := tr + (cm - c0) + (if c1.x + c2.y > 0 then 1 else 0)
              let hb := if Hz*Hz ≤ D then Ta7.hnfBasis c1.x c2.x c1.y c2.y Hz else Ta7.hnfBasis c2.y (-c2.x) (-c1.y) c1.x (D/Hz)
              let c1t ← IO.monoNanosNow
              th := th + (c1t - c0) + (match hb with | some _ => 1 | none => 0)
              let r := latticeOK (fun _ _ _ _ => true) u v α β H
              let c2t ← IO.monoNanosNow
              tl := tl + (c2t - c1t) + (if r then 1 else 0)
              nl := nl + 1
    IO.println s!"Δ {nd}, lattices {nl}; guard {tg/1000000} ms, gens+divisors {td/1000000} ms, splitOK {ts/1000000} ms, Je+hnf {th/1000000} ms, latticeOK(total) {tl/1000000} ms; Je {tr/1000000}; gens {tx/1000000} fΔ {ty/1000000} fN {tz/1000000}"
  | _ => IO.println "usage: ta7run rescale FILE N | row V"
