import Ta7M.EisArith
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
/-!
# Rational primes in ℤ[ρ]
-/
namespace Ta7E
namespace E

lemma ofInt_dvd_iff (m : ℤ) (Z : E) : ofInt m ∣' Z ↔ m ∣ Z.x ∧ m ∣ Z.y := by
  constructor
  · rintro ⟨c, rfl⟩; simp
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; exact ⟨⟨a, b⟩, by ext <;> simp [ha, hb]⟩

lemma conj_ofInt (m : ℤ) : conj (ofInt m) = ofInt m := by ext <;> simp

lemma ofInt_mul (a b : ℤ) : ofInt (a * b) = ofInt a * ofInt b := by ext <;> simp

/-- If a rational prime `p` divides `N(Z)` but not `Z`, then `gcd(Z, p)` has norm `p`. -/
theorem norm_gcd_prime (p : ℕ) (hp : p.Prime) (Z : E) (hN : (p : ℤ) ∣ norm Z)
    (hZ : ¬ ofInt p ∣' Z) : ∃ π : E, π ∣' Z ∧ π ∣' ofInt p ∧ norm π = p := by
  obtain ⟨g, s, t, hgZ, hgp, hg⟩ := bezout Z (ofInt p)
  refine ⟨g, hgZ, hgp, ?_⟩
  have hdiv := norm_dvd hgp
  rw [norm_ofInt] at hdiv
  have hg0 := norm_nonneg g
  -- the norm of g is a divisor of p^2 in ℕ
  have hnat : (norm g).toNat ∣ p ^ 2 := by
    have : ((norm g).toNat : ℤ) ∣ ((p ^ 2 : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hg0]; push_cast; exact hdiv
    exact_mod_cast this
  obtain ⟨i, hi, hgi⟩ := (Nat.dvd_prime_pow hp).mp hnat
  have hgN : norm g = (p : ℤ) ^ i := by
    have : ((norm g).toNat : ℤ) = ((p ^ i : ℕ) : ℤ) := by rw [hgi]
    rw [Int.toNat_of_nonneg hg0] at this; rw [this]; push_cast; ring
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · -- unit: then p is coprime to Z, so p ∣ conj Z, so p ∣ Z
    exfalso
    simp at hgN
    have hcop : Coprime' (ofInt p) Z := by
      refine ⟨conj g * t, conj g * s, ?_⟩
      have e : conj g * t * ofInt p + conj g * s * Z = conj g * g := by
        rw [hg]; ext <;> simp <;> ring
      rw [e, mul_comm', mul_conj, hgN]; rfl
    have h1 : ofInt p ∣' Z * conj Z := by
      rw [mul_conj]; obtain ⟨k, hk⟩ := hN; exact ⟨ofInt k, by rw [hk, ofInt_mul]⟩
    have h2 := dvd_of_dvd_mul_coprime hcop h1
    have h3 := conj_dvd h2
    rw [conj_conj, conj_ofInt] at h3
    exact hZ h3
  · simpa using hgN
  · -- g is p times a unit, so p ∣ Z
    exfalso
    obtain ⟨c, hc⟩ := hgp
    have hn := congrArg norm hc
    rw [norm_ofInt, norm_mul, hgN] at hn
    have hp0 : (0 : ℤ) < (p : ℤ) ^ 2 := by have := hp.pos; positivity
    have hc1 : norm c = 1 := by nlinarith
    -- p = g c and c conj c = 1, so g = p conj c
    have hgp' : g = ofInt p * conj c := by
      rw [hc, mul_assoc', mul_conj, hc1]; ext <;> simp
    apply hZ
    exact dvd_trans' ⟨conj c, hgp'⟩ hgZ

/-- The ramified prime: `π = 1 + ρ` has norm 3, and `3 ∣ N(Z)` iff `π ∣ Z`. -/
def piE : E := ⟨1, 1⟩
lemma norm_piE : norm piE = 3 := by simp [norm, piE]

theorem piE_dvd_of_three_dvd_norm (Z : E) (h : (3 : ℤ) ∣ norm Z) : piE ∣' Z := by
  -- 3 ∣ x^2 + x y + y^2  ⟹  x ≡ y (mod 3);  Z / π = Z conj(π) / 3 = ((2x+y)/3, (y-x)/3)
  have hxy : (3 : ℤ) ∣ Z.x - Z.y := by
    unfold norm at h
    have : (Z.x - Z.y) ^ 2 = Z.x ^ 2 + Z.x * Z.y + Z.y ^ 2 - 3 * (Z.x * Z.y) := by ring
    have h2 : (3 : ℤ) ∣ (Z.x - Z.y) ^ 2 := by rw [this]; exact dvd_sub h (dvd_mul_right _ _)
    exact Int.prime_three.dvd_of_dvd_pow h2
  obtain ⟨k, hk⟩ := hxy
  refine ⟨⟨Z.x - k, -k⟩, ?_⟩
  ext <;> simp [piE] <;> linarith

end E
end Ta7E
