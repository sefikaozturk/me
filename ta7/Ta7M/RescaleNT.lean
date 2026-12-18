import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
/-!
# Page 16: where the sum of a reduced triple can lie

For a reduced triple `x³+y³ = nλ³` with `s = x+y`, `Q = x²−xy+y²`, split `λ = αβ` with every
prime of `α` dividing `s` and `β` coprime to `s`. Put `δ = 3` if `3 ∣ α`, else `1`. Then
`α³ ∣ δs` and `t = δs/α³` divides `3n`. So `s = tα³/δ` with `t` running over the divisors of `3n`.
-/
namespace Ta7N

theorem split_exists (s : ℕ) : ∀ lam : ℕ, 0 < lam →
    ∃ α β : ℕ, α * β = lam ∧ Nat.Coprime β s ∧ ∀ p : ℕ, p.Prime → p ∣ α → p ∣ s := by
  intro lam
  induction lam using Nat.strong_induction_on with
  | _ lam ih =>
    intro hl
    by_cases h1 : lam = 1
    · exact ⟨1, 1, by simp [h1], Nat.coprime_one_left _, fun p hp hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)⟩
    obtain ⟨p, hp, hpl⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨l', rfl⟩ := hpl
    have hl' : 0 < l' := Nat.pos_of_mul_pos_left hl
    obtain ⟨α, β, hab, hcop, hpr⟩ := ih l' (by have := hp.two_le; nlinarith) hl'
    by_cases hps : p ∣ s
    · refine ⟨p * α, β, by rw [← hab]; ring, hcop, fun q hq hd => ?_⟩
      rcases (Nat.Prime.dvd_mul hq).mp hd with h | h
      · rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp h]; exact hps
      · exact hpr q hq h
    · refine ⟨α, p * β, by rw [← hab]; ring, ?_, hpr⟩
      exact Nat.Coprime.mul_left ((Nat.Prime.coprime_iff_not_dvd hp).mpr hps) hcop

variable {n lam x y : ℕ}

/-- At a prime of `α`, neither root is divisible. -/
lemma not_dvd_roots {α p : ℕ} (hred : Nat.gcd (Nat.gcd x y) lam = 1) (hα : α ∣ lam)
    (hp : p.Prime) (hpα : p ∣ α) (hps : p ∣ x + y) : ¬ p ∣ x ∧ ¬ p ∣ y := by
  have hpl : p ∣ lam := dvd_trans hpα hα
  have key : ¬ (p ∣ x ∧ p ∣ y) := by
    rintro ⟨h1, h2⟩
    have : p ∣ Nat.gcd (Nat.gcd x y) lam := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) hpl
    rw [hred] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  constructor
  · intro h1; exact key ⟨h1, (Nat.dvd_add_right h1).mp hps⟩
  · intro h2; exact key ⟨(Nat.dvd_add_left h2).mp hps, h2⟩

lemma Q_add (x y : ℕ) : (x ^ 2 + y ^ 2 - x * y) + 3 * (x * y) = (x + y) ^ 2 := by
  have : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y : ℤ)]
  zify [this]; ring

/-- `gcd(α³, Q)` divides `δ = (3 if 3 ∣ α else 1)`. -/
theorem gcd_cube_Q_dvd {α : ℕ} (hα0 : 0 < α) (hred : Nat.gcd (Nat.gcd x y) lam = 1) (hα : α ∣ lam)
    (hαs : ∀ p : ℕ, p.Prime → p ∣ α → p ∣ x + y) :
    Nat.gcd (α ^ 3) (x ^ 2 + y ^ 2 - x * y) ∣ (if 3 ∣ α then 3 else 1) := by
  set Q := x ^ 2 + y ^ 2 - x * y with hQ
  set g := Nat.gcd (α ^ 3) Q
  have hQs := Q_add x y
  -- every prime of g is 3
  have hprime3 : ∀ p : ℕ, p.Prime → p ∣ g → p = 3 ∧ 3 ∣ α := by
    intro p hp hpg
    have hpα : p ∣ α := hp.dvd_of_dvd_pow (dvd_trans hpg (Nat.gcd_dvd_left _ _))
    have hpQ : p ∣ Q := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    have hps := hαs p hp hpα
    obtain ⟨hx, hy⟩ := not_dvd_roots hred hα hp hpα hps
    have h3 : p ∣ 3 * (x * y) := by
      have : p ∣ (x + y) ^ 2 := dvd_pow hps (by norm_num)
      rw [← hQs] at this; exact (Nat.dvd_add_right hpQ).mp this
    rcases (Nat.Prime.dvd_mul hp).mp h3 with h | h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h; subst this; exact ⟨rfl, hpα⟩
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact absurd h hx
      · exact absurd h hy
  have hg0 : g ≠ 0 := (Nat.gcd_pos_of_pos_left _ (pow_pos hα0 3)).ne'
  split_ifs with h3
  · have hk := Nat.eq_prime_pow_of_unique_prime_dvd hg0 (fun {p} hp hpg => (hprime3 p hp hpg).1)
    set k := g.primeFactorsList.length
    have h3s : 3 ∣ x + y := hαs 3 Nat.prime_three h3
    obtain ⟨hx, hy⟩ := not_dvd_roots hred hα Nat.prime_three h3 h3s
    have h9 : ¬ 9 ∣ Q := by
      intro h9
      have hs2 : 9 ∣ (x + y) ^ 2 := by
        obtain ⟨m, hm⟩ := h3s; rw [hm]; exact ⟨m ^ 2, by ring⟩
      rw [← hQs] at hs2
      have : 9 ∣ 3 * (x * y) := (Nat.dvd_add_right h9).mp hs2
      have : 3 ∣ x * y := by omega
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h | h
      · exact hx h
      · exact hy h
    have hk1 : k ≤ 1 := by
      by_contra hk2
      have : 9 ∣ g := by rw [hk]; exact (pow_dvd_pow 3 (by omega : 2 ≤ k))
      exact h9 (dvd_trans this (Nat.gcd_dvd_right _ _))
    rw [hk]; interval_cases k <;> norm_num
  · have : g = 1 := by
      by_contra hne
      obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
      exact h3 (hprime3 p hp hpg).2
    rw [this]


lemma sQ (x y : ℕ) : (x + y) * (x ^ 2 + y ^ 2 - x * y) = x ^ 3 + y ^ 3 := by
  have : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y : ℤ)]
  zify [this]; ring

/-- **The divisor form of the sum.** -/
theorem sum_form (hl0 : 0 < lam) (heq : x ^ 3 + y ^ 3 = n * lam ^ 3) (hred : Nat.gcd (Nat.gcd x y) lam = 1)
    {α β : ℕ} (hα0 : 0 < α) (hab : α * β = lam) (hcop : Nat.Coprime β (x + y))
    (hαs : ∀ p : ℕ, p.Prime → p ∣ α → p ∣ x + y) :
    α ^ 3 ∣ (if 3 ∣ α then 3 else 1) * (x + y) ∧
    ((if 3 ∣ α then 3 else 1) * (x + y) / α ^ 3) ∣ 3 * n := by
  set Q := x ^ 2 + y ^ 2 - x * y
  set δ := if 3 ∣ α then 3 else 1 with hδ
  have hsQ : (x + y) * Q = n * lam ^ 3 := by rw [sQ]; exact heq
  have hα : α ∣ lam := ⟨β, hab.symm⟩
  have hg := gcd_cube_Q_dvd hα0 hred hα hαs
  -- (a) α³ ∣ δ s
  have ha : α ^ 3 ∣ δ * (x + y) := by
    set g := Nat.gcd (α ^ 3) Q
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_left _ (pow_pos hα0 3)
    have h1 : α ^ 3 ∣ (x + y) * Q := by
      rw [hsQ]; exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hα 3) n
    have hc := Nat.coprime_div_gcd_div_gcd (m := α ^ 3) (n := Q) hg0
    have e1 : α ^ 3 = g * (α ^ 3 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
    have e2 : Q = g * (Q / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    have h2 : α ^ 3 / g ∣ (x + y) * (Q / g) := by
      have : g * (α ^ 3 / g) ∣ g * ((x + y) * (Q / g)) := by
        rw [← e1, show g * ((x + y) * (Q / g)) = (x + y) * (g * (Q / g)) by ring, ← e2]; exact h1
      exact Nat.dvd_of_mul_dvd_mul_left hg0 this
    have h3 : α ^ 3 / g ∣ x + y := hc.dvd_of_dvd_mul_right h2
    rw [e1]; exact Nat.mul_dvd_mul hg h3
  refine ⟨ha, ?_⟩
  -- (b) t ∣ 3n
  obtain ⟨t, ht⟩ := ha
  have hα3 : 0 < α ^ 3 := pow_pos hα0 3
  rw [ht, Nat.mul_div_cancel_left t hα3]
  have hβQ : β ^ 3 ∣ Q := by
    have : β ^ 3 ∣ (x + y) * Q := by
      rw [hsQ, ← hab]; exact ⟨n * α ^ 3, by ring⟩
    exact (Nat.Coprime.pow_left 3 hcop).dvd_of_dvd_mul_left this
  obtain ⟨q, hq⟩ := hβQ
  have hβ0 : 0 < β := by
    rcases Nat.eq_zero_or_pos β with h | h
    · rw [h, mul_zero] at hab; omega
    · exact h
  have e1 : (x + y) * q = n * α ^ 3 := by
    have : β ^ 3 * ((x + y) * q) = β ^ 3 * (n * α ^ 3) := by
      have h := hsQ; rw [hq, ← hab] at h
      calc β ^ 3 * ((x + y) * q) = (x + y) * (β ^ 3 * q) := by ring
        _ = n * (α * β) ^ 3 := h
        _ = β ^ 3 * (n * α ^ 3) := by ring
    exact Nat.eq_of_mul_eq_mul_left (pow_pos hβ0 3) this
  have e2 : δ * n = t * q := by
    have : α ^ 3 * (δ * n) = α ^ 3 * (t * q) := by
      calc α ^ 3 * (δ * n) = δ * (n * α ^ 3) := by ring
        _ = δ * ((x + y) * q) := by rw [e1]
        _ = (δ * (x + y)) * q := by ring
        _ = α ^ 3 * (t * q) := by rw [ht]; ring
    exact Nat.eq_of_mul_eq_mul_left hα3 this
  have htd : t ∣ δ * n := ⟨q, e2⟩
  have hδ3 : δ ∣ 3 := by rw [hδ]; split_ifs <;> norm_num
  exact dvd_trans htd (Nat.mul_dvd_mul_right hδ3 n)

end Ta7N
