import Ta7M.Core.Projections
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
# Page 3: the gcd product `A₀ A₁ A₂ = h`

For a primitive equality `a³+b³ = c³+d³` with `a > c ≥ d > b > 0`, put `h = c+d-a-b`,
`x₀ = c+d`, `x₁ = d-b`, `x₂ = c-b`. Then `gcd(x₀,h) gcd(x₁,h) gcd(x₂,h) = h`.
-/
namespace Ta7G

/-- Valuation bookkeeping: if `f₀+f₁+f₂ = e+φ`, and `φ > 0` forces at most one `fᵢ > 0`
whenever `e > 0`, then `Σ min(fᵢ, e) = e`. -/
lemma val_combine (f0 f1 f2 e φ : ℕ) (hsum : f0 + f1 + f2 = e + φ)
    (htwo : 0 < e → 0 < φ → (f0 = 0 ∧ f1 = 0) ∨ (f0 = 0 ∧ f2 = 0) ∨ (f1 = 0 ∧ f2 = 0)) :
    min f0 e + min f1 e + min f2 e = e := by
  rcases Nat.eq_zero_or_pos e with he | he
  · subst he; simp
  rcases Nat.eq_zero_or_pos φ with hφ | hφ
  · subst hφ; omega
  · rcases htwo he hφ with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩ <;> omega

theorem gcd_product (a b c d : ℕ) (hb : 0 < b) (hbd : b < d) (hdc : d ≤ c) (hca : c < a)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3)
    (hprim : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → p ∣ c → p ∣ d → False) :
    Nat.gcd (c + d) (c + d - a - b) * Nat.gcd (d - b) (c + d - a - b) * Nat.gcd (c - b) (c + d - a - b)
      = c + d - a - b := by
  have hlt := Ta7.sum_lt_of_eq hbd hdc hca heq
  have h3 := Ta7.three_dvd_h heq hlt
  obtain ⟨k, hk⟩ := h3
  have hk' : c + d - a - b = 3 * k := by omega
  obtain ⟨Φ, hΦ⟩ : ∃ Φ, Φ = a ^ 2 + 3 * a * k + 3 * k ^ 2 := ⟨_, rfl⟩
  -- casts
  have ch : ((c + d - a - b : ℕ) : ℤ) = (c : ℤ) + d - a - b := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have c1 : ((d - b : ℕ) : ℤ) = (d : ℤ) - b := Nat.cast_sub hbd.le
  have c2 : ((c - b : ℕ) : ℤ) = (c : ℤ) - b := Nat.cast_sub (by omega)
  have hkz : (c : ℤ) + d - a - b = 3 * (k : ℤ) := by rw [← ch, hk']; push_cast; ring
  -- the identity x₀x₁x₂ = h Φ
  have hid : (c + d) * (d - b) * (c - b) = (c + d - a - b) * Φ := by
    have hz := Ta7.product_identity (a : ℤ) b c d (by exact_mod_cast heq)
    have : (((c + d) * (d - b) * (c - b) : ℕ) : ℤ) = (((c + d - a - b) * Φ : ℕ) : ℤ) := by
      push_cast [c1, c2, ch]
      rw [hΦ]; push_cast
      have h3z : (3 : ℤ) * (((c : ℤ) + d) * ((d : ℤ) - b) * ((c : ℤ) - b))
          = 3 * (((c : ℤ) + d - a - b) * ((a : ℤ) ^ 2 + 3 * a * k + 3 * k ^ 2)) := by
        rw [hz, hkz]; ring
      linarith
    exact_mod_cast this
  generalize hhd : c + d - a - b = h at hid hk' ⊢
  generalize hx0d : c + d = x0 at hid ⊢
  generalize hx1d : d - b = x1 at hid ⊢
  generalize hx2d : c - b = x2 at hid ⊢
  have hx0 : x0 ≠ 0 := by omega
  have hx1 : x1 ≠ 0 := by omega
  have hx2 : x2 ≠ 0 := by omega
  have hh0 : h ≠ 0 := by omega
  have hΦ0 : Φ ≠ 0 := by
    have : 0 < a := by omega
    rw [hΦ]; positivity
  -- a prime dividing h, Φ and two of the xᵢ divides all four roots
  have key : ∀ p : ℕ, p.Prime → p ∣ h → p ∣ Φ →
      (p ∣ x0 ∧ p ∣ x1) ∨ (p ∣ x0 ∧ p ∣ x2) ∨ (p ∣ x1 ∧ p ∣ x2) → False := by
    intro p hp hph hpΦ hpair
    -- p ∣ a
    have hpa : p ∣ a := by
      have hk3 : p ∣ 3 * k := hk' ▸ hph
      rcases (Nat.Prime.dvd_mul hp).mp hk3 with h3' | hpk
      · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3'
        subst hp3
        have : 3 ∣ a ^ 2 := by
          have : a ^ 2 = Φ - 3 * (a * k + k ^ 2) := by rw [hΦ]; ring_nf; omega
          rw [this]; exact Nat.dvd_sub hpΦ (dvd_mul_right 3 _)
        exact Nat.prime_three.dvd_of_dvd_pow this
      · have : p ∣ a ^ 2 := by
          have : a ^ 2 = Φ - (3 * a * k + 3 * k ^ 2) := by rw [hΦ]; omega
          rw [this]; apply Nat.dvd_sub hpΦ
          exact dvd_add (dvd_mul_of_dvd_right hpk _) (dvd_mul_of_dvd_right (dvd_pow hpk (by norm_num)) _)
        exact hp.dvd_of_dvd_pow this
    -- work over ℤ
    have z : ∀ n : ℕ, (p ∣ n ↔ (p : ℤ) ∣ (n : ℤ)) := fun n => Int.natCast_dvd_natCast.symm
    have zh : (p : ℤ) ∣ (c : ℤ) + d - a - b := by
      have := (z h).mp hph; rw [← hhd, ch] at this; exact this
    have za : (p : ℤ) ∣ a := (z a).mp hpa
    have z0 : p ∣ x0 → (p : ℤ) ∣ (c : ℤ) + d := fun h => by
      have := (z x0).mp h; rw [← hx0d] at this; push_cast at this; exact this
    have z1 : p ∣ x1 → (p : ℤ) ∣ (d : ℤ) - b := fun h => by
      have := (z x1).mp h; rw [← hx1d, c1] at this; exact this
    have z2 : p ∣ x2 → (p : ℤ) ∣ (c : ℤ) - b := fun h => by
      have := (z x2).mp h; rw [← hx2d, c2] at this; exact this
    have fin : (p : ℤ) ∣ b → (p : ℤ) ∣ c → (p : ℤ) ∣ d → False := fun hb' hc' hd' =>
      hprim p hp hpa ((z b).mpr hb') ((z c).mpr hc') ((z d).mpr hd')
    rcases hpair with ⟨h0, h1⟩ | ⟨h0, h2⟩ | ⟨h1, h2⟩
    · have e0 := z0 h0; have e1 := z1 h1
      -- b = (c+d) - a - h ; then d = (d-b) + b ; c = (c+d) - d
      have hb' : (p : ℤ) ∣ b := by
        have : (b : ℤ) = ((c : ℤ) + d) - a - ((c : ℤ) + d - a - b) := by ring
        rw [this]; exact dvd_sub (dvd_sub e0 za) zh
      have hd' : (p : ℤ) ∣ d := by
        have : (d : ℤ) = ((d : ℤ) - b) + b := by ring
        rw [this]; exact dvd_add e1 hb'
      have hc' : (p : ℤ) ∣ c := by
        have : (c : ℤ) = ((c : ℤ) + d) - d := by ring
        rw [this]; exact dvd_sub e0 hd'
      exact fin hb' hc' hd'
    · have e0 := z0 h0; have e2 := z2 h2
      have hb' : (p : ℤ) ∣ b := by
        have : (b : ℤ) = ((c : ℤ) + d) - a - ((c : ℤ) + d - a - b) := by ring
        rw [this]; exact dvd_sub (dvd_sub e0 za) zh
      have hc' : (p : ℤ) ∣ c := by
        have : (c : ℤ) = ((c : ℤ) - b) + b := by ring
        rw [this]; exact dvd_add e2 hb'
      have hd' : (p : ℤ) ∣ d := by
        have : (d : ℤ) = ((c : ℤ) + d) - c := by ring
        rw [this]; exact dvd_sub e0 hc'
      exact fin hb' hc' hd'
    · have e1 := z1 h1; have e2 := z2 h2
      -- h = (c-b) + (d-b) - a + b, so b = h - (c-b) - (d-b) + a
      have hb' : (p : ℤ) ∣ b := by
        have : (b : ℤ) = ((c : ℤ) + d - a - b) - ((c : ℤ) - b) - ((d : ℤ) - b) + a := by ring
        rw [this]; exact dvd_add (dvd_sub (dvd_sub zh e2) e1) za
      have hc' : (p : ℤ) ∣ c := by
        have : (c : ℤ) = ((c : ℤ) - b) + b := by ring
        rw [this]; exact dvd_add e2 hb'
      have hd' : (p : ℤ) ∣ d := by
        have : (d : ℤ) = ((d : ℤ) - b) + b := by ring
        rw [this]; exact dvd_add e1 hb'
      exact fin hb' hc' hd'
  -- compare factorizations prime by prime
  apply Nat.eq_of_factorization_eq
  · simp [Nat.gcd_eq_zero_iff, hx0, hx1, hx2, hh0]
  · exact hh0
  intro p
  rw [Nat.factorization_mul (by simp [Nat.gcd_eq_zero_iff, hx0, hh0]) (by simp [Nat.gcd_eq_zero_iff, hx2, hh0]),
      Nat.factorization_mul (by simp [Nat.gcd_eq_zero_iff, hx0, hh0]) (by simp [Nat.gcd_eq_zero_iff, hx1, hh0])]
  rw [Nat.factorization_gcd hx0 hh0, Nat.factorization_gcd hx1 hh0, Nat.factorization_gcd hx2 hh0]
  simp only [Finsupp.add_apply, Finsupp.inf_apply]
  have hsum := congrArg (fun n => n.factorization p) hid
  rw [Nat.factorization_mul (by positivity) hx2, Nat.factorization_mul hx0 hx1,
      Nat.factorization_mul hh0 hΦ0] at hsum
  simp only [Finsupp.add_apply] at hsum
  apply val_combine _ _ _ _ (Φ.factorization p) hsum
  intro he hφ
  have hp : p.Prime := by
    by_contra hnp
    have := Nat.factorization_eq_zero_of_not_prime h hnp
    omega
  have hph : p ∣ h := Nat.dvd_of_factorization_pos (by omega)
  have hpΦ : p ∣ Φ := Nat.dvd_of_factorization_pos (by omega)
  by_contra hcon
  simp only [not_or, not_and_or] at hcon
  obtain ⟨c01, c02, c12⟩ := hcon
  have d : ∀ n, n ≠ 0 → n.factorization p ≠ 0 → p ∣ n := fun n _ hn => Nat.dvd_of_factorization_pos hn
  apply key p hp hph hpΦ
  rcases c01 with h0 | h1 <;> rcases c02 with h0' | h2 <;> rcases c12 with h1' | h2'
  all_goals first
    | exact Or.inl ⟨d _ hx0 ‹_›, d _ hx1 ‹_›⟩
    | exact Or.inr (Or.inl ⟨d _ hx0 ‹_›, d _ hx2 ‹_›⟩)
    | exact Or.inr (Or.inr ⟨d _ hx1 ‹_›, d _ hx2 ‹_›⟩)
    | omega

end Ta7G

namespace Ta7G
/-- Page 3: the product of the three reduced larger sums `vᵢ = xᵢ / Aᵢ` is
`Φ = a² + a h + h²/3`; written with `h = 3k` as `a² + 3ak + 3k²`. -/
theorem v_product (a b c d k : ℕ) (hb : 0 < b) (hbd : b < d) (hdc : d ≤ c) (hca : c < a)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3)
    (hprim : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → p ∣ c → p ∣ d → False)
    (hk : c + d - a - b = 3 * k) :
    ((c + d) / Nat.gcd (c + d) (c + d - a - b)) * ((d - b) / Nat.gcd (d - b) (c + d - a - b)) *
      ((c - b) / Nat.gcd (c - b) (c + d - a - b)) = a ^ 2 + 3 * a * k + 3 * k ^ 2 := by
  have hg := gcd_product a b c d hb hbd hdc hca heq hprim
  have hlt := Ta7.sum_lt_of_eq hbd hdc hca heq
  -- the identity (c+d)(d-b)(c-b) = h Φ, recomputed over ℤ
  have hz := Ta7.product_identity (a : ℤ) b c d (by exact_mod_cast heq)
  have ch : ((c + d - a - b : ℕ) : ℤ) = (c : ℤ) + d - a - b := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hkz : (c : ℤ) + d - a - b = 3 * (k : ℤ) := by rw [← ch, hk]; push_cast; ring
  have hid : (c + d) * (d - b) * (c - b) = (c + d - a - b) * (a ^ 2 + 3 * a * k + 3 * k ^ 2) := by
    have : (((c + d) * (d - b) * (c - b) : ℕ) : ℤ) = (((c + d - a - b) * (a ^ 2 + 3 * a * k + 3 * k ^ 2) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hbd.le, Nat.cast_sub (by omega : b ≤ c), ch]
      have : (3 : ℤ) * (((c : ℤ) + d) * ((d : ℤ) - b) * ((c : ℤ) - b))
          = 3 * (((c : ℤ) + d - a - b) * ((a : ℤ) ^ 2 + 3 * a * k + 3 * k ^ 2)) := by rw [hz, hkz]; ring
      linarith
    exact_mod_cast this
  set h := c + d - a - b
  have hh0 : 0 < h := by omega
  have d0 := Nat.gcd_dvd_left (c + d) h
  have d1 := Nat.gcd_dvd_left (d - b) h
  have d2 := Nat.gcd_dvd_left (c - b) h
  -- divide hid by hg
  have hmul : (Nat.gcd (c + d) h * Nat.gcd (d - b) h * Nat.gcd (c - b) h) *
      (((c + d) / Nat.gcd (c + d) h) * ((d - b) / Nat.gcd (d - b) h) * ((c - b) / Nat.gcd (c - b) h))
      = (c + d) * (d - b) * (c - b) := by
    rw [show (c + d) * (d - b) * (c - b) =
        (Nat.gcd (c + d) h * ((c + d) / Nat.gcd (c + d) h)) * (Nat.gcd (d - b) h * ((d - b) / Nat.gcd (d - b) h)) *
        (Nat.gcd (c - b) h * ((c - b) / Nat.gcd (c - b) h)) by
      rw [Nat.mul_div_cancel' d0, Nat.mul_div_cancel' d1, Nat.mul_div_cancel' d2]]
    ring
  rw [hg, hid] at hmul
  exact Nat.eq_of_mul_eq_mul_left hh0 hmul
end Ta7G
