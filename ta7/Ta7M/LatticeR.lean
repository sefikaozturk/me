import Ta7M.Core.Lattice
import Mathlib.Tactic.LinearCombination
/-!
# Faster lattice search: enumerate over a reduced basis

`latticePoints` enumerates the ellipse in coordinates of the raw kernel basis, which can be very
skewed. `latticePointsR` first applies an untrusted Lagrange reduction to the basis, checks only
that the change of basis has determinant ±1, and enumerates in the reduced coordinates. A
reduced basis makes the enumeration box hug the ellipse, so an empty small ellipse costs a
few steps instead of a scan. This is the role of Astra's Euclidean shortcuts (pages 13–14).
Completeness is proved exactly as before.
-/
namespace Ta7

/-- Untrusted Lagrange reduction for the form `Qform`; returns `(p,q,r,s)` with new basis
`b₁' = p b₁ + q b₂`, `b₂' = r b₁ + s b₂`. -/
def reduceBasis (m11 m12 m21 m22 D : Int) (b : (Int × Int) × (Int × Int)) : Int × Int × Int × Int :=
  go 200 1 0 0 1
where
  go : Nat → Int → Int → Int → Int → Int × Int × Int × Int
    | 0, p, q, r, s => (p, q, r, s)
    | fuel + 1, p, q, r, s =>
      let x1 := p * b.1.1 + q * b.2.1
      let y1 := p * b.1.2 + q * b.2.2
      let x2 := r * b.1.1 + s * b.2.1
      let y2 := r * b.1.2 + s * b.2.2
      let A := Qform m11 m12 m21 m22 D x1 y1
      let C := Qform m11 m12 m21 m22 D x2 y2
      let B := Qform m11 m12 m21 m22 D (x1 + x2) (y1 + y2) - A - C
      if A ≤ 0 then (p, q, r, s) else
      if C < A then go fuel r s p q else
      if 2 * A < B ∨ B < -2 * A ∨ (A < B ∨ B < -A) then
        let k := (B + A) / (2 * A)
        if k = 0 then (p, q, r, s) else go fuel p q (r - k * p) (s - k * q)
      else (p, q, r, s)

def latticePointsR (m11 m12 m21 m22 D H bound : Int) : Option (List (Int × Int)) :=
  let b0 := kernelBasis m11 m12 m21 m22 H
  let M := reduceBasis m11 m12 m21 m22 D b0
  let p := M.1
  let q := M.2.1
  let r := M.2.2.1
  let s := M.2.2.2
  if p * s - q * r = 1 ∨ p * s - q * r = -1 then
    let b : (Int × Int) × (Int × Int) :=
      ((p * b0.1.1 + q * b0.2.1, p * b0.1.2 + q * b0.2.2),
       (r * b0.1.1 + s * b0.2.1, r * b0.1.2 + s * b0.2.2))
    let A := Qform m11 m12 m21 m22 D b.1.1 b.1.2
    let C := Qform m11 m12 m21 m22 D b.2.1 b.2.2
    let B := Qform m11 m12 m21 m22 D (b.1.1 + b.2.1) (b.1.2 + b.2.2) - A - C
    if 0 < A ∧ 0 < 4 * A * C - B ^ 2 then
      some ((enum A B C bound).map fun w => (w.1 * b.1.1 + w.2 * b.2.1, w.1 * b.1.2 + w.2 * b.2.2))
    else latticePoints m11 m12 m21 m22 D H bound
  else latticePoints m11 m12 m21 m22 D H bound

theorem latticePointsR_complete (m11 m12 m21 m22 D H bound g0 g1 : Int) (hH : 0 < H)
    (L : List (Int × Int)) (hL : latticePointsR m11 m12 m21 m22 D H bound = some L)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1)
    (hq : Qform m11 m12 m21 m22 D g0 g1 ≤ bound) : (g0, g1) ∈ L := by
  obtain ⟨w0, w1, e0, e1⟩ := kernelBasis_complete m11 m12 m21 m22 H g0 g1 hH h1 h2
  unfold latticePointsR at hL
  simp only at hL
  generalize kernelBasis m11 m12 m21 m22 H = b0 at hL e0 e1
  generalize reduceBasis m11 m12 m21 m22 D b0 = M at hL
  obtain ⟨p, q, r, s⟩ := M
  simp only at hL
  split at hL
  · rename_i hdet
    split at hL
    · rename_i hpd
      obtain ⟨hA, hD⟩ := hpd
      simp only [Option.some.injEq] at hL
      subst hL
      set ε := p * s - q * r with hεdef
      have hε : ε * ε = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
      set v0 := ε * (w0 * s - w1 * r)
      set v1 := ε * (-(w0 * q) + w1 * p)
      have f0 : g0 = v0 * (p * b0.1.1 + q * b0.2.1) + v1 * (r * b0.1.1 + s * b0.2.1) := by
        rw [e0]; simp only [v0, v1]
        linear_combination (-(w0 * b0.1.1 + w1 * b0.2.1)) * hε
      have f1 : g1 = v0 * (p * b0.1.2 + q * b0.2.2) + v1 * (r * b0.1.2 + s * b0.2.2) := by
        rw [e1]; simp only [v0, v1]
        linear_combination (-(w0 * b0.1.2 + w1 * b0.2.2)) * hε
      have hc := Qform_coords m11 m12 m21 m22 D
        ((p * b0.1.1 + q * b0.2.1, p * b0.1.2 + q * b0.2.2),
         (r * b0.1.1 + s * b0.2.1, r * b0.1.2 + s * b0.2.2)) v0 v1
      simp only at hc
      rw [← f0, ← f1] at hc
      rw [hc] at hq
      rw [List.mem_map]
      exact ⟨(v0, v1), mem_enum hA hD hq, by simp [f0, f1]⟩
    · exact latticePoints_complete m11 m12 m21 m22 D H bound g0 g1 hH L hL h1 h2 hq
  · exact latticePoints_complete m11 m12 m21 m22 D H bound g0 g1 hH L hL h1 h2 hq

end Ta7
