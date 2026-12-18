import Ta7M.EisInert
/-!
# Extracting a factor of prescribed norm (proof.txt, page 5)

If `N(Z₁) = v W`, `N(Z₂) = u W` with `gcd(u, v) = 1`, and no rational prime divides both
`Z₁` and `Z₂`, then `Z₁` has a divisor of norm exactly `v`.
-/
namespace Ta7E
open E

lemma norm_cancel {d v : ℕ} {W : ℕ} {a b : ℤ} (hd : 0 < d) (hdv : d ∣ v) (h1 : a = d * b)
    (h2 : a = (v : ℤ) * W) : b = ((v / d : ℕ) : ℤ) * W := by
  obtain ⟨k, rfl⟩ := hdv
  rw [Nat.mul_div_cancel_left k hd]
  have : (d : ℤ) * b = (d : ℤ) * ((k : ℤ) * W) := by rw [← h1, h2]; push_cast; ring
  exact mul_left_cancel₀ (by exact_mod_cast hd.ne') this

/-- A prime dividing `v` whose square does not divide `v` divides `W` when `p² ∣ v W`. -/
lemma dvd_W {p v W : ℕ} (hp : p.Prime) (hpv : p ∣ v) (hsq : ¬ p ^ 2 ∣ v) (h : p ^ 2 ∣ v * W) : p ∣ W := by
  obtain ⟨m, rfl⟩ := hpv
  have hm : ¬ p ∣ m := by
    intro hpm; apply hsq; obtain ⟨k, rfl⟩ := hpm; exact ⟨k, by ring⟩
  have : p ∣ m * W := by
    have h' : p * p ∣ p * (m * W) := by rw [← pow_two, ← mul_assoc]; exact h
    exact Nat.dvd_of_mul_dvd_mul_left hp.pos h'
  exact (hp.dvd_mul.mp this).resolve_left hm

lemma ofInt_dvd_norm {p : ℕ} {Z : E} (h : ofInt p ∣' Z) : ((p ^ 2 : ℕ) : ℤ) ∣ norm Z := by
  obtain ⟨c, rfl⟩ := h; rw [norm_mul, norm_ofInt]; push_cast; exact dvd_mul_right _ _

theorem extract : ∀ (v u W : ℕ) (Z1 Z2 : E), Nat.Coprime u v → 0 < W →
    norm Z1 = (v : ℤ) * W → norm Z2 = (u : ℤ) * W →
    (∀ p : ℕ, p.Prime → ofInt p ∣' Z1 → ofInt p ∣' Z2 → False) →
    ∃ α : E, norm α = v ∧ α ∣' Z1 := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro u W Z1 Z2 hcop hW h1 h2 hprim
  rcases Nat.lt_trichotomy v 1 with hv | hv | hv
  · -- v = 0: Z1 = 0
    have hv0 : v = 0 := by omega
    subst hv0
    have hZ : Z1 = 0 := norm_eq_zero (by simpa using h1)
    exact ⟨0, by simp [norm], ⟨0, by rw [hZ]; ext <;> simp⟩⟩
  · subst hv; exact ⟨1, by simp [norm], ⟨Z1, (one_mul' Z1).symm⟩⟩
  -- v ≥ 2: take its least prime factor
  set p := v.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpv : p ∣ v := Nat.minFac_dvd v
  have hp2 := hp.two_le
  -- generic step: if Z1 = δ * Z1' with N δ = d ∣ v, recurse on v / d
  have step : ∀ (δ Z1' : E) (d : ℕ), 1 < d → d ∣ v → norm δ = d → Z1 = δ * Z1' →
      ∃ α : E, norm α = v ∧ α ∣' Z1 := by
    intro δ Z1' d hd hdv hδ hZ
    have hn : norm Z1' = ((v / d : ℕ) : ℤ) * W := by
      apply norm_cancel (by omega) hdv _ h1
      rw [hZ, norm_mul, hδ]
    have hlt : v / d < v := Nat.div_lt_self (by omega) hd
    have hcop' : Nat.Coprime u (v / d) := Nat.Coprime.coprime_dvd_right (Nat.div_dvd_of_dvd hdv) hcop
    have hprim' : ∀ q : ℕ, q.Prime → ofInt q ∣' Z1' → ofInt q ∣' Z2 → False := by
      intro q hq hq1 hq2; exact hprim q hq (by rw [hZ, mul_comm']; exact dvd_mul_of_dvd_left' hq1 δ) hq2
    obtain ⟨α', hα'n, hα'd⟩ := ih (v / d) hlt u W Z1' Z2 hcop' hW hn h2 hprim'
    refine ⟨δ * α', ?_, ?_⟩
    · rw [norm_mul, hδ, hα'n]; exact_mod_cast Nat.mul_div_cancel' hdv
    · obtain ⟨c, hc⟩ := hα'd; exact ⟨c, by rw [hZ, hc, mul_assoc']⟩
  -- p divides N(Z1)
  have hpN : (p : ℤ) ∣ norm Z1 := by rw [h1]; exact dvd_mul_of_dvd_left (by exact_mod_cast hpv) _
  -- p does not divide u
  have hpu : ¬ p ∣ u := by
    intro hpu
    have := Nat.Coprime.coprime_dvd_left hpu hcop
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hpv)
  -- if p ∣ W then p ∣ N(Z2)
  have hW2 : p ∣ W → (p : ℤ) ∣ norm Z2 := fun h => by
    rw [h2]; exact dvd_mul_of_dvd_right (by exact_mod_cast h) _
  -- divisibility of Z1 by p forces p^2 ∣ v W
  have hsqvW : ofInt p ∣' Z1 → p ^ 2 ∣ v * W := fun hd => by
    have := ofInt_dvd_norm hd; rw [h1] at this; exact_mod_cast this
  rcases (show p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 by omega) with h3 | h3 | h3
  · -- p = 3: ramified
    have hp3 : p = 3 := by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h3)
      omega
    obtain ⟨Z1', hZ'⟩ := piE_dvd_of_three_dvd_norm Z1 (by have := hpN; rw [hp3] at this; exact_mod_cast this)
    exact step piE Z1' 3 (by norm_num) (hp3 ▸ hpv) norm_piE hZ'
  · -- p ≡ 1 (mod 3): split
    by_cases hpz : ofInt p ∣' Z1
    · by_cases hsq : p ^ 2 ∣ v
      · obtain ⟨Z1', hZ'⟩ := hpz
        exact step (ofInt p) Z1' (p ^ 2) (by nlinarith) hsq (by rw [norm_ofInt]; push_cast; ring) hZ'
      · have hpW := dvd_W hp hpv hsq (hsqvW hpz)
        have hnz2 : ¬ ofInt p ∣' Z2 := fun hz2 => hprim p hp hpz hz2
        obtain ⟨π, hπZ2, hπp, hπn⟩ := norm_gcd_prime p hp Z2 (hW2 hpW) hnz2
        obtain ⟨Z1', hZ'⟩ := dvd_trans' hπp hpz
        exact step π Z1' p hp.one_lt hpv hπn hZ'
    · obtain ⟨π, hπZ1, _, hπn⟩ := norm_gcd_prime p hp Z1 hpN hpz
      obtain ⟨Z1', hZ'⟩ := hπZ1
      exact step π Z1' p hp.one_lt hpv hπn hZ'
  · -- p ≡ 2 (mod 3): inert
    have hpz : ofInt p ∣' Z1 := (ofInt_dvd_iff _ _).mpr (inert p hp h3 Z1.x Z1.y (by unfold norm at hpN; exact hpN))
    have hsq : p ^ 2 ∣ v := by
      by_contra hsq
      have hpW := dvd_W hp hpv hsq (hsqvW hpz)
      have hz2 : ofInt p ∣' Z2 := (ofInt_dvd_iff _ _).mpr
        (inert p hp h3 Z2.x Z2.y (by have := hW2 hpW; unfold norm at this; exact this))
      exact hprim p hp hpz hz2
    obtain ⟨Z1', hZ'⟩ := hpz
    exact step (ofInt p) Z1' (p ^ 2) (by nlinarith) hsq (by rw [norm_ofInt]; push_cast; ring) hZ'

end Ta7E
