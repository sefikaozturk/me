import Ta7M.FastSqrt
import Ta7M.LatticeR
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Order.Ring.Abs
/-!
# The lattice search without intermediate lists

`latticeAllR f` runs `f` on every point `latticePointsR` would list, without building the list.
`latticeAllR_eq` proves it equal to `all f` over that list.
-/
namespace Ta7

def allRangeN (lo : Int) (f : Int → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => f lo && allRangeN (lo + 1) f n

lemma allRangeN_eq (f : Int → Bool) : ∀ (n : Nat) (lo : Int),
    allRangeN lo f n = ((List.range n).map fun (i : Nat) => lo + (i : Int)).all f
  | 0, lo => by simp [allRangeN]
  | n + 1, lo => by
    rw [allRangeN, allRangeN_eq f n (lo + 1), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.all_cons, Nat.cast_zero, add_zero]
    congr 2
    apply List.map_congr_left; intro i _; simp only [Function.comp, Nat.cast_succ]; ring

def allRange (lo hi : Int) (f : Int → Bool) : Bool := allRangeN lo f (hi - lo + 1).toNat

lemma allRange_eq (lo hi : Int) (f : Int → Bool) : allRange lo hi f = (intRange lo hi).all f := by
  unfold allRange intRange; exact allRangeN_eq f _ lo

def enumAll (A B C L : Int) (f : Int × Int → Bool) : Bool :=
  let Y : Int := yBound A B C L
  allRange (-Y) Y fun y2 =>
    let s : Int := Nat.sqrt (4 * A * L - (4 * A * C - B ^ 2) * y2 ^ 2).toNat
    allRange (-((s + B * y2) / (2 * A))) ((s - B * y2) / (2 * A)) fun y1 => f (y1, y2)

def enumAllF (A B C L : Int) (f : Int × Int → Bool) : Bool :=
  let Y : Int := yBound A B C L
  let D4 := 4 * A * C - B * B
  allRange (-Y) Y fun y2 =>
    let s : Int := Nat.sqrt (4 * A * L - D4 * (y2 * y2)).toNat
    allRange (-((s + B * y2) / (2 * A))) ((s - B * y2) / (2 * A)) fun y1 => f (y1, y2)

@[csimp] theorem enumAll_eq_F : @enumAll = @enumAllF := by
  funext A B C L f; simp only [enumAll, enumAllF, Int.pow_succ, Int.pow_zero, Int.one_mul]

lemma enumAll_eq (A B C L : Int) (f : Int × Int → Bool) : enumAll A B C L f = (enum A B C L).all f := by
  unfold enumAll enum
  rw [allRange_eq, List.all_flatMap]
  congr 1; funext y2
  rw [allRange_eq, List.all_map]; rfl

def latticeAllR (m11 m12 m21 m22 D H bound : Int) (f : Int × Int → Bool) : Bool :=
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
      enumAll A B C bound fun w => f (w.1 * b.1.1 + w.2 * b.2.1, w.1 * b.1.2 + w.2 * b.2.2)
    else match latticePoints m11 m12 m21 m22 D H bound with
      | some L => L.all f
      | none => false
  else match latticePoints m11 m12 m21 m22 D H bound with
    | some L => L.all f
    | none => false

lemma latticeAllR_eq (m11 m12 m21 m22 D H bound : Int) (f : Int × Int → Bool) :
    latticeAllR m11 m12 m21 m22 D H bound f =
      (match latticePointsR m11 m12 m21 m22 D H bound with
       | some L => L.all f
       | none => false) := by
  unfold latticeAllR latticePointsR
  simp only
  split_ifs <;> simp [enumAll_eq, List.all_map, Function.comp_def]


/-! ## With a shortcut for lattices whose shortest vector is already too long -/

lemma reduced_min {A B C v0 v1 : Int} (hA : 0 < A) (hB1 : -A ≤ B) (hB2 : B ≤ A) (hAC : A ≤ C)
    (hv : v0 ≠ 0 ∨ v1 ≠ 0) : A ≤ Qf A B C v0 v1 := by
  unfold Qf
  have key : 1 ≤ v0 ^ 2 - |v0 * v1| + v1 ^ 2 := by
    rw [abs_mul]
    rcases hv with h | h
    · have h0 : 1 ≤ |v0| := Int.one_le_abs h
      nlinarith [abs_nonneg v1, sq_abs v0, sq_abs v1, sq_nonneg (|v0| - |v1|)]
    · have h1 : 1 ≤ |v1| := Int.one_le_abs h
      nlinarith [abs_nonneg v0, sq_abs v0, sq_abs v1, sq_nonneg (|v0| - |v1|)]
  have hb : -(A * |v0 * v1|) ≤ B * v0 * v1 := by
    rw [mul_assoc]
    have : |B * (v0 * v1)| ≤ A * |v0 * v1| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hB1, hB2⟩) (abs_nonneg _)
    linarith [neg_abs_le (B * (v0 * v1))]
  have hc : A * v1 ^ 2 ≤ C * v1 ^ 2 := mul_le_mul_of_nonneg_right hAC (sq_nonneg _)
  nlinarith

def latticeAllS (m11 m12 m21 m22 D H bound : Int) (f : Int × Int → Bool) : Bool :=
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
    if 0 < A ∧ 0 < 4 * A * C - B * B then
      if bound < A ∧ -A ≤ B ∧ B ≤ A ∧ A ≤ C then f (0, 0) else
      enumAll A B C bound fun w => f (w.1 * b.1.1 + w.2 * b.2.1, w.1 * b.1.2 + w.2 * b.2.2)
    else match latticePoints m11 m12 m21 m22 D H bound with
      | some L => L.all f
      | none => false
  else match latticePoints m11 m12 m21 m22 D H bound with
    | some L => L.all f
    | none => false

theorem latticeAllS_complete (m11 m12 m21 m22 D H bound g0 g1 : Int) (f : Int × Int → Bool)
    (hall : latticeAllS m11 m12 m21 m22 D H bound f = true) (hH : 0 < H)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1)
    (hq : Qform m11 m12 m21 m22 D g0 g1 ≤ bound) : f (g0, g1) = true := by
  have fallback : ∀ L, latticePoints m11 m12 m21 m22 D H bound = some L → L.all f = true →
      f (g0, g1) = true := by
    intro L hL hLa
    rw [List.all_eq_true] at hLa
    exact hLa _ (latticePoints_complete m11 m12 m21 m22 D H bound g0 g1 hH L hL h1 h2 hq)
  have fallback' : (match latticePoints m11 m12 m21 m22 D H bound with
      | some L => L.all f | none => false) = true → f (g0, g1) = true := by
    intro h
    split at h
    · rename_i L hL; exact fallback L hL h
    · exact absurd h (by simp)
  obtain ⟨w0, w1, e0, e1⟩ := kernelBasis_complete m11 m12 m21 m22 H g0 g1 hH h1 h2
  unfold latticeAllS at hall
  simp only at hall
  generalize kernelBasis m11 m12 m21 m22 H = b0 at hall e0 e1
  generalize reduceBasis m11 m12 m21 m22 D b0 = M at hall
  obtain ⟨p, q, r, s⟩ := M
  simp only at hall
  split at hall
  · rename_i hdet
    split at hall
    · rename_i hpd
      obtain ⟨hA, hD⟩ := hpd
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
      split at hall
      · rename_i hsc
        obtain ⟨hlt, hb1, hb2, hac⟩ := hsc
        by_cases hv : v0 ≠ 0 ∨ v1 ≠ 0
        · exfalso
          have := reduced_min hA hb1 hb2 hac hv
          omega
        · push_neg at hv
          rw [f0, f1, hv.1, hv.2]; simpa using hall
      · rw [enumAll_eq, List.all_eq_true] at hall
        have := hall _ (mem_enum hA (by rw [sq]; exact hD) hq)
        simpa [f0, f1] using this
    · exact fallback' hall
  · exact fallback' hall


end Ta7
