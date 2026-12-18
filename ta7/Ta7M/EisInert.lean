import Ta7M.EisPrimes
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
/-!
# Primes `p ≡ 2 (mod 3)` are inert in ℤ[ρ]
-/
namespace Ta7E

theorem inert (p : ℕ) (hp : p.Prime) (h2 : p % 3 = 2) (x y : ℤ)
    (h : (p : ℤ) ∣ x ^ 2 + x * y + y ^ 2) : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
  haveI := Fact.mk hp
  have hZ : ((x ^ 2 + x * y + y ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at hZ
  set X : ZMod p := (x : ZMod p)
  set Y : ZMod p := (y : ZMod p)
  by_cases hY : Y = 0
  · rw [hY] at hZ
    have hX : X = 0 := by
      have : X ^ 2 = 0 := by simpa using hZ
      exact pow_eq_zero_iff (by norm_num) |>.mp this
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hX, (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hY⟩
  · exfalso
    set w := X * Y⁻¹ with hw
    have hw2 : w ^ 2 + w + 1 = 0 := by
      have : w ^ 2 + w + 1 = (X ^ 2 + X * Y + Y ^ 2) * (Y⁻¹) ^ 2 := by
        rw [hw]; field_simp
      rw [this, hZ, zero_mul]
    have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw2; simp at hw2
    have hw3 : w ^ 3 = 1 := by
      have : w ^ 3 - 1 = (w - 1) * (w ^ 2 + w + 1) := by ring
      rw [hw2, mul_zero] at this; exact sub_eq_zero.mp this
    have hw1 : w ≠ 1 := by
      intro h1; rw [h1] at hw2; norm_num at hw2
      have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast hw2
      rw [ZMod.natCast_eq_zero_iff] at this
      have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp this
      omega
    let u : (ZMod p)ˣ := Units.mk0 w hw0
    have hu3 : u ^ 3 = 1 := by ext; simp [u, hw3]
    have hu1 : u ≠ 1 := by intro h1; apply hw1; have := congrArg Units.val h1; simpa [u] using this
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hord : orderOf u = 3 := orderOf_eq_prime hu3 hu1
    have hdvd := orderOf_dvd_card (G := (ZMod p)ˣ) (x := u)
    rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hp] at hdvd
    have := hp.two_le
    omega

end Ta7E
