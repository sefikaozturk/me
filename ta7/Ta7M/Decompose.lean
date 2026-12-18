import Ta7M.Extract
/-!
# The decomposition `Z₁ = α η γ`, `Z₂ = β η γ̄` (proof.txt, page 6)
-/
namespace Ta7E
open E

lemma ne_zero_of_norm_pos {a : E} (h : 0 < norm a) : a ≠ 0 := by
  rintro rfl; simp [norm] at h

/-- No rational prime divides both coordinates ⇒ coordinates are coprime. -/
lemma gcd_eq_one_of_no_prime (a : E) (h : ∀ q : ℕ, q.Prime → ¬ ofInt q ∣' a) : Int.gcd a.x a.y = 1 := by
  by_contra hne
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hne
  apply h q hq
  rw [ofInt_dvd_iff]
  constructor
  · exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr hqd) (Int.gcd_dvd_left _ _)
  · exact Int.dvd_trans (Int.natCast_dvd_natCast.mpr hqd) (Int.gcd_dvd_right _ _)

theorem decompose (v u W : ℕ) (Z1 Z2 : E) (hcop : Nat.Coprime u v) (hv : 0 < v) (hu : 0 < u)
    (hW : 0 < W) (h1 : norm Z1 = (v : ℤ) * W) (h2 : norm Z2 = (u : ℤ) * W)
    (hprim : ∀ p : ℕ, p.Prime → ofInt p ∣' Z1 → ofInt p ∣' Z2 → False) :
    ∃ α β η γ : E, norm α = v ∧ norm β = u ∧ Z1 = α * η * γ ∧ Z2 = β * η * conj γ ∧
      Int.gcd η.x η.y = 1 ∧ Int.gcd γ.x γ.y = 1 := by
  obtain ⟨α, hαn, R1, hR1⟩ := extract v u W Z1 Z2 hcop hW h1 h2 hprim
  obtain ⟨β, hβn, R2, hR2⟩ := extract u v W Z2 Z1 hcop.symm hW h2 h1
    (fun p hp a b => hprim p hp b a)
  have hvpos : (0 : ℤ) < v := by exact_mod_cast hv
  have hupos : (0 : ℤ) < u := by exact_mod_cast hu
  have hNR1 : norm R1 = W := by
    have := h1; rw [hR1, norm_mul, hαn] at this
    exact mul_left_cancel₀ hvpos.ne' this
  have hNR2 : norm R2 = W := by
    have := h2; rw [hR2, norm_mul, hβn] at this
    exact mul_left_cancel₀ hupos.ne' this
  have hWpos : (0 : ℤ) < W := by exact_mod_cast hW
  obtain ⟨g, s, t, ⟨γ1, hγ1⟩, ⟨γ2, hγ2⟩, hg⟩ := bezout R1 R2
  have hR1ne : R1 ≠ 0 := ne_zero_of_norm_pos (by rw [hNR1]; exact hWpos)
  have hgne : g ≠ 0 := by rintro rfl; apply hR1ne; rw [hγ1]; ext <;> simp
  have hgN := norm_pos hgne
  -- γ1, γ2 coprime
  have hcopγ : Coprime' γ1 γ2 := by
    refine ⟨s, t, ?_⟩
    apply mul_left_cancel' hgne
    have : g * (s * γ1 + t * γ2) = s * (g * γ1) + t * (g * γ2) := by ext <;> simp <;> ring
    rw [this, ← hγ1, ← hγ2, ← hg, mul_one']
  -- equal norms
  have hNγ : norm γ1 = norm γ2 := by
    have e1 : norm g * norm γ1 = W := by rw [← norm_mul, ← hγ1, hNR1]
    have e2 : norm g * norm γ2 = W := by rw [← norm_mul, ← hγ2, hNR2]
    exact mul_left_cancel₀ hgN.ne' (e1.trans e2.symm)
  -- γ1 ∣ conj γ2
  have hdiv : γ1 ∣' γ2 * conj γ2 := by
    rw [mul_conj, ← hNγ, ← mul_conj]; exact dvd_mul_right' _ _
  obtain ⟨c, hc⟩ := dvd_of_dvd_mul_coprime hcopγ hdiv
  have hγ1ne : γ1 ≠ 0 := by rintro rfl; apply hR1ne; rw [hγ1]; ext <;> simp
  have hNγ1 := norm_pos hγ1ne
  have hc1 : norm c = 1 := by
    have := congrArg norm hc
    rw [norm_conj, norm_mul, ← hNγ] at this
    nlinarith
  -- γ2 = conj γ1 * conj c
  have hγ2' : γ2 = conj γ1 * conj c := by rw [← conj_mul, ← hc, conj_conj]
  refine ⟨α, β * conj c, g, γ1, hαn, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_conj, hc1, hβn, mul_one]
  · rw [hR1, hγ1, mul_assoc']
  · rw [hR2, hγ2, hγ2']; ext <;> simp <;> ring
  · apply gcd_eq_one_of_no_prime
    intro q hq hqd
    obtain ⟨k, hk⟩ := hqd
    apply hprim q hq
    · rw [hR1, hγ1, hk]; exact ⟨α * k * γ1, by ext <;> simp <;> ring⟩
    · rw [hR2, hγ2, hk]; exact ⟨β * k * γ2, by ext <;> simp <;> ring⟩
  · apply gcd_eq_one_of_no_prime
    intro q hq hqd
    obtain ⟨k, hk⟩ := hqd
    apply hprim q hq
    · rw [hR1, hγ1, hk]; exact ⟨α * g * k, by ext <;> simp <;> ring⟩
    · rw [hR2, hγ2, hγ2', hk]; exact ⟨β * g * conj k * conj c, by ext <;> simp <;> ring⟩

end Ta7E
