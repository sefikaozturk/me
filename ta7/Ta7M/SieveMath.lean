import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.FieldTheory.Finite.Basic
/-!
# Page 13: why the row sieve finds every prime factor of `v² + vu + u²`

For coprime `u, v` and a prime `p ≠ 3` dividing `v² + vu + u²`:
* `p ≡ 1 (mod 3)`, because `u/v` is then a nontrivial cube root of unity mod `p`;
* for any root `ω` of `x² + x + 1` mod `p`, the residue of `u` is `ωv` or `(−1−ω)v`.
So sieving the two residue classes for every prime `p ≡ 1 (mod 3)` up to a bound finds every
such prime factor up to that bound.
-/
namespace Ta7S

lemma root_split {p : ℕ} [Fact p.Prime] {ω u v : ZMod p} (hω : ω ^ 2 + ω + 1 = 0)
    (h : u ^ 2 + u * v + v ^ 2 = 0) : u = ω * v ∨ u = (-1 - ω) * v := by
  have key : (u - ω * v) * (u - (-1 - ω) * v) = 0 := by
    have : (u - ω * v) * (u - (-1 - ω) * v) = (u ^ 2 + u * v + v ^ 2) - (ω ^ 2 + ω + 1) * v ^ 2 := by ring
    rw [this, h, hω]; ring
  rcases mul_eq_zero.mp key with h1 | h1
  · left; exact sub_eq_zero.mp h1
  · right; exact sub_eq_zero.mp h1

/-- `x² + x + 1` has no root mod a prime `p ≡ 2 (mod 3)`. -/
lemma no_root {p : ℕ} [hp : Fact p.Prime] (h3 : p % 3 = 2) (x : ZMod p) : x ^ 2 + x + 1 ≠ 0 := by
  intro hx
  have hx3 : x ^ 3 = 1 := by
    have : x ^ 3 - 1 = (x - 1) * (x ^ 2 + x + 1) := by ring
    rw [hx, mul_zero, sub_eq_zero] at this; exact this
  have hx1 : x ≠ 1 := by
    intro h1; rw [h1] at hx
    have : ((3 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination hx
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp this
    omega
  have hx0 : x ≠ 0 := by intro h0; rw [h0] at hx3; simp at hx3
  have hord : orderOf x = 3 := orderOf_eq_prime hx3 hx1
  have hdvd : orderOf x ∣ p - 1 := by
    apply orderOf_dvd_of_pow_eq_one
    exact ZMod.pow_card_sub_one_eq_one hx0
  rw [hord] at hdvd
  have hp2 : 2 ≤ p := hp.out.two_le
  omega

/-- The sieve lemma in natural numbers. -/
theorem sieve_complete {p u v ω : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hcop : Nat.Coprime u v)
    (hdiv : p ∣ u ^ 2 + u * v + v ^ 2) :
    p % 3 = 1 ∧ (p ∣ ω ^ 2 + ω + 1 → (u % p = ω * v % p ∨ u % p = (p - 1 - ω % p) * v % p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hZ : ((u : ZMod p)) ^ 2 + (u : ZMod p) * v + (v : ZMod p) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv; push_cast at this; exact this
  have hv : (v : ZMod p) ≠ 0 := by
    intro hv0
    rw [hv0] at hZ; simp at hZ
    have hpu : p ∣ u := (ZMod.natCast_eq_zero_iff _ _).mp hZ
    have hpv : p ∣ v := (ZMod.natCast_eq_zero_iff _ _).mp hv0
    have : p ∣ 1 := by have := Nat.dvd_gcd hpu hpv; rwa [hcop] at this
    exact absurd (Nat.dvd_one.mp this) hp.one_lt.ne'
  refine ⟨?_, ?_⟩
  · -- `u/v` is a root of `x²+x+1`
    have hr : ((u : ZMod p) / v) ^ 2 + (u : ZMod p) / v + 1 = 0 := by
      field_simp; linear_combination hZ
    have h0 : p % 3 ≠ 0 := by
      intro h; have : 3 ∣ p := Nat.dvd_of_mod_eq_zero h
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp this).symm
    by_contra h1
    have h2 : p % 3 = 2 := by omega
    exact no_root h2 _ hr
  · intro hω
    have hωZ : ((ω : ZMod p)) ^ 2 + (ω : ZMod p) + 1 = 0 := by
      have := (ZMod.natCast_eq_zero_iff _ _).mpr hω; push_cast at this; exact this
    rcases root_split hωZ hZ with h | h
    · left
      rw [← ZMod.natCast_eq_natCast_iff']; push_cast; exact h
    · right
      rw [← ZMod.natCast_eq_natCast_iff']
      have hle : ω % p ≤ p - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt _ hp.pos)
      rw [Nat.cast_mul, Nat.cast_sub hle, Nat.cast_sub hp.one_lt.le]
      push_cast
      rw [ZMod.natCast_self, ZMod.natCast_mod]
      rw [h]; ring

end Ta7S
