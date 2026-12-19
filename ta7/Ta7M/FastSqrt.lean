import Mathlib.Data.Nat.Sqrt
import Ta7M.FastFloat
/-!
# Compiled `Nat.sqrt` from a floating-point guess

The guess is corrected by a few steps and then checked (`s² ≤ n < (s+1)²`); if the check fails,
the library `Nat.sqrt` is used. Proved equal to `Nat.sqrt`, so `csimp` substitutes it in
compiled code. No effect on proofs.
-/
namespace Ta7P

def sqrtUp (n : ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => c
  | f + 1 => if (c + 1) * (c + 1) ≤ n then sqrtUp n (c + 1) f else c

def sqrtDown (n : ℕ) (c : ℕ) : ℕ → ℕ
  | 0 => c
  | f + 1 => if n < c * c ∧ 0 < c then sqrtDown n (c - 1) f else c

def sqrtF (n : ℕ) : ℕ :=
  if n < 4503599627370496 then
    -- below 2⁵², the double square root is exact up to one unit
    let c0 := n.toUInt64.toFloat.sqrt.floor.toUInt64.toNat
    let c := sqrtDown n (sqrtUp n c0 2) 2
    if c * c ≤ n ∧ n < (c + 1) * (c + 1) then c else Nat.sqrt n
  else
    let c0 := (fofNat n).sqrt.floor.toUInt64.toNat
    let c := sqrtDown n (sqrtUp n c0 4) 4
    if c * c ≤ n ∧ n < (c + 1) * (c + 1) then c else Nat.sqrt n

@[csimp] theorem sqrt_eq_sqrtF : @Nat.sqrt = @sqrtF := by
  funext n
  unfold sqrtF
  simp only
  split_ifs with h0 h h
  · exact (Nat.eq_sqrt.mpr h).symm
  · rfl
  · exact (Nat.eq_sqrt.mpr h).symm
  · rfl

end Ta7P
