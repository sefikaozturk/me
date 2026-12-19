import Ta7M.LocalRule
/-!
# Page 18: the cofactor `β` is `1 mod 6`

In the split `λ = αβ` with `β` coprime to `x + y`, every prime of `β` divides the coprime part of
`x² − xy + y²` and not `x + y`, so it is `1 mod 3`; hence `β ≡ 1 (mod 6)`.
-/
namespace Ta7N
open Ta7R

lemma prime_mod6 {p : ℕ} (hp : p.Prime) (h : p % 3 = 1) : p % 6 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one p with h0 | h0
  · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp (Nat.dvd_of_mod_eq_zero h0)
    subst this; norm_num at h
  · omega

lemma mod6_of_primes : ∀ b : ℕ, 0 < b → (∀ p, p.Prime → p ∣ b → p % 6 = 1) → b % 6 = 1 := by
  intro b
  induction b using induction_on_primes with
  | zero => intro h; omega
  | one => intro _ _; rfl
  | prime_mul p a hp ih =>
    intro hpa hall
    have ha : 0 < a := Nat.pos_of_mul_pos_left hpa
    have h1 := hall p hp (dvd_mul_right p a)
    have h2 := ih ha (fun q hq hqa => hall q hq (dvd_mul_of_dvd_right hqa p))
    rw [Nat.mul_mod, h1, h2]

theorem beta_mod6 {n lam x y α β : ℕ} (ht : IsTriple n lam x y) (hab : α * β = lam)
    (hcop : Nat.Coprime β (x + y)) : β % 6 = 1 := by
  obtain ⟨hx, hxy, hl, heq, hred⟩ := ht
  have hβ0 : 0 < β := Nat.pos_of_mul_pos_left (hab ▸ hl)
  apply mod6_of_primes β hβ0
  intro p hp hpb
  obtain ⟨x1, y1, hc, hx1, hy1⟩ := Nat.exists_coprime x y
  set g := Nat.gcd x y with hgdef
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ hx
  have hc1 : Nat.gcd x1 y1 = 1 := hc
  have hle1 : x1 * y1 ≤ x1 ^ 2 + y1 ^ 2 := by nlinarith [sq_nonneg ((x1 : ℤ) - y1)]
  have hs : x + y = g * (x1 + y1) := by rw [hx1, hy1]; ring
  have hQ : x ^ 3 + y ^ 3 = (g * (x1 + y1)) * (g ^ 2 * (x1 ^ 2 + y1 ^ 2 - x1 * y1)) := by
    rw [hx1, hy1]; zify [hle1]; ring
  have hns : ¬ p ∣ x + y := fun h => by
    have := Nat.dvd_gcd hpb h; rw [hcop] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have hpl : p ∣ n * lam ^ 3 := by
    rw [← hab]; exact Dvd.dvd.mul_left (dvd_pow (dvd_mul_of_dvd_right hpb α) (by norm_num)) n
  rw [← heq, hQ] at hpl
  have hng : ¬ p ∣ g := fun h => hns (hs ▸ dvd_mul_of_dvd_left h _)
  have hns1 : ¬ p ∣ x1 + y1 := fun h => hns (hs ▸ dvd_mul_of_dvd_right h _)
  have hpQ : p ∣ x1 ^ 2 + y1 ^ 2 - x1 * y1 := by
    rcases (Nat.Prime.dvd_mul hp).mp hpl with h | h
    · exfalso; rw [← hs] at h; exact hns h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h' | h'
      · exact absurd (hp.dvd_of_dvd_pow h') hng
      · exact h'
  have hp3 : p ≠ 3 := by
    rintro rfl
    apply hns1
    have e : (x1 + y1) ^ 2 = (x1 ^ 2 + y1 ^ 2 - x1 * y1) + 3 * (x1 * y1) := by zify [hle1]; ring
    have : 3 ∣ (x1 + y1) ^ 2 := by rw [e]; exact dvd_add hpQ (dvd_mul_right 3 _)
    exact Nat.prime_three.dvd_of_dvd_pow this
  exact prime_mod6 hp (Q_prime_mod3 hp hp3 hc1 hpQ)

end Ta7N
