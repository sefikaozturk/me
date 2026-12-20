import Ta7M.RescaleEnum
import Ta7M.RescaleCount
import Mathlib.Data.List.Dedup
open Ta7N Ta7P Ta7R

-- a copy of `Ta7F.okFn` without importing the table (for profiling)
def rescaleOKL' (lim n : ℕ) (hint : List ℕ) : Bool :=
  let K0 := icbrt ((lim - 1) / n)
  let X0 := icbrt n
  let Y0 := icbrt (4 * n) + 1
  decide (0 < n) && decide (lim ≤ (K0 + 1) ^ 3 * n) && decide (0 < X0) && decide (X0 ^ 3 ≤ n) &&
    decide (4 * n ≤ Y0 ^ 3) && countOK K0 (triples n K0 X0 Y0 (tsRange (3 * n) (X0 / K0 ^ 2) (3 * Y0 * K0) hint)).dedup

def T7 : ℕ := 24885189317885898975235988544

def okFn' (a b c d : ℕ) : Bool :=
  let A := Nat.gcd (a + b) (c + d)
  rescaleOKL' T7 (a ^ 3 + b ^ 3) (3 :: (factorList (a + b) ++ factorList ((c + d) / A) ++
    factorList ((a ^ 2 + b ^ 2 - a * b) / ((c + d) / A))))

def countA (n K0 X0 Y0 : ℕ) (ts : List ℕ) : ℕ × ℕ × ℕ :=
  ts.foldl (fun acc t => [1, 3].foldl (fun acc δ =>
    let alo := max 1 (Nat.sqrt (δ * X0 / t))
    (List.range' alo (alphaMax t δ Y0 K0 + 1 - alo)).foldl (fun acc α =>
      if t * (α * α * α) % δ ≠ 0 ∨ (δ = 3) ≠ (α % 3 = 0) then (acc.1 + 1, acc.2) else
      let s := t * (α * α * α) / δ
      let lo := s / (Y0 * α)
      let hi := min (K0 / α) (s / (X0 * α))
      let lo' := lo + (7 - lo % 6) % 6
      (acc.1 + 1, acc.2.1 + 1, acc.2.2 + (if lo' ≤ hi then (hi - lo') / 6 + 1 else 0))) acc) acc) (0, 0, 0)

def main (args : List String) : IO Unit := do
  match args with
  | [file, cnt] =>
    let lines ← IO.FS.lines file
    let lines := lines.toList.take cnt.toNat!
    let t0 ← IO.monoMsNow
    let mut bad := 0
    for l in lines do
      let ws := (l.splitOn " ").filter (· ≠ "") |>.map String.toNat!
      match ws with
      | [_, p, q, r, s] =>
        let xs := [p, q, r, s].mergeSort (· ≥ ·)
        if !(okFn' xs[0]! xs[3]! xs[1]! xs[2]!) then bad := bad + 1
      | _ => pure ()
    let t1 ← IO.monoMsNow
    IO.println s!"rescale: {lines.length} equalities, {t1 - t0} ms, flagged {bad}"
  | ["count", file, cnt] =>
    let lines ← IO.FS.lines file
    let lines := lines.toList.take cnt.toNat!
    let mut ta := 0; let mut tb := 0; let mut tc := 0; let mut nt := 0
    for l in lines do
      let ws := (l.splitOn " ").filter (· ≠ "") |>.map String.toNat!
      match ws with
      | [_, p, q, r, s] =>
        let xs := [p, q, r, s].mergeSort (· ≥ ·)
        let a := xs[0]!; let b := xs[3]!; let c := xs[1]!; let d := xs[2]!
        let n := a^3+b^3
        let A := Nat.gcd (a + b) (c + d)
        let h := (3 :: (factorList (a + b) ++ factorList ((c + d) / A) ++ factorList ((a ^ 2 + b ^ 2 - a * b) / ((c + d) / A))))
        let K0 := icbrt ((T7 - 1) / n); let X0 := icbrt n; let Y0 := icbrt (4*n) + 1
        let ts := tsRange (3 * n) (X0 / K0 ^ 2) (3 * Y0 * K0) h
        let r := countA n K0 X0 Y0 ts
        ta := ta + r.1; tb := tb + r.2.1; tc := tc + r.2.2; nt := nt + ts.length
      | _ => pure ()
    IO.println s!"per eq: ts {nt / lines.length} alpha iters {ta / lines.length} alpha passing {tb / lines.length} tests {tc / lines.length}"
  | _ => IO.println "usage: ta7resc FILE N"
