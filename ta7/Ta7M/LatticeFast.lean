import Ta7M.LatticeR
import Mathlib.Tactic.Ring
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

end Ta7
