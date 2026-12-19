import Ta7M.LocalRule
/-!
# Page 17: the local rule at 3

With `N = v₃(n)` and `h = v₃(t)` (where `t = δ(x+y)/α³`, `δ = 3` exactly when `3 ∣ α`):
`3h = N`, or `h = N − 2G − 1` with `3G + 2 ≤ N`, or `h = N`.
-/
namespace Ta7N

open Ta7R in
theorem local_rule3 {n lam x y α β t : ℕ} (ht : IsTriple n lam x y)
    (hab : α * β = lam) (hcop : Nat.Coprime β (x + y)) (hαs : ∀ q : ℕ, q.Prime → q ∣ α → q ∣ x + y)
    (htα : t * α ^ 3 = (if 3 ∣ α then 3 else 1) * (x + y)) :
    3 * t.factorization 3 = n.factorization 3 ∨
      (∃ G, 3 * G + 2 ≤ n.factorization 3 ∧ t.factorization 3 + 2 * G + 1 = n.factorization 3) ∨
      t.factorization 3 = n.factorization 3 := by
  obtain ⟨hx, hxy, hl, heq, hred⟩ := ht
  obtain ⟨x1, y1, hc, hx1, hy1⟩ := Nat.exists_coprime x y
  have hg0 : 0 < Nat.gcd x y := Nat.gcd_pos_of_pos_left _ hx
  set g := Nat.gcd x y with hgdef
  have hc1 : Nat.gcd x1 y1 = 1 := hc
  set s1 := x1 + y1
  set Q1 := x1 ^ 2 + y1 ^ 2 - x1 * y1
  have hle1 : x1 * y1 ≤ x1 ^ 2 + y1 ^ 2 := by nlinarith [sq_nonneg ((x1 : ℤ) - y1)]
  have hx1p : 0 < x1 := by
    rcases Nat.eq_zero_or_pos x1 with h | h
    · rw [h, zero_mul] at hx1; omega
    · exact h
  have hs : x + y = g * s1 := by rw [hx1, hy1]; simp only [s1]; ring
  have hQ : x ^ 3 + y ^ 3 = (g * s1) * (g ^ 2 * Q1) := by
    rw [hx1, hy1]; simp only [s1, Q1]; zify [hle1]; ring
  have hs10 : 0 < s1 := by simp only [s1]; omega
  have hQ10 : 0 < Q1 := by
    simp only [Q1]; zify [hle1]; nlinarith [sq_nonneg ((x1 : ℤ) - y1), sq_pos_of_pos (show (0:ℤ) < x1 by exact_mod_cast hx1p)]
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h, zero_mul] at heq; have : 0 < x ^ 3 := by positivity
      omega
    · exact h
  have hα0 : 0 < α := Nat.pos_of_mul_pos_right (hab ▸ hl)
  have hβ0 : 0 < β := Nat.pos_of_mul_pos_left (hab ▸ hl)
  have hδ0 : 0 < (if 3 ∣ α then 3 else 1) := by split_ifs <;> norm_num
  have ht0 : 0 < t := by
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, zero_mul] at htα; have : 0 < (if 3 ∣ α then 3 else 1) * (x + y) := by positivity
      omega
    · exact h
  -- factorization equations at 3
  set f := fun m : ℕ => m.factorization 3
  set D := (if 3 ∣ α then 3 else 1).factorization 3 with hDdef
  have E1 : f t + 3 * f α = D + f g + f s1 := by
    have := congrArg (fun m => m.factorization 3) htα
    rw [Nat.factorization_mul ht0.ne' (by positivity), Nat.factorization_mul hδ0.ne' (by positivity),
      Nat.factorization_pow, hs, Nat.factorization_mul hg0.ne' hs10.ne'] at this
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    simp only [f]; omega
  have E2 : f n + 3 * (f α + f β) = 3 * f g + f s1 + f Q1 := by
    have h' : n * lam ^ 3 = (g * s1) * (g ^ 2 * Q1) := by rw [← heq, hQ]
    have := congrArg (fun m => m.factorization 3) h'
    rw [← hab, Nat.factorization_mul hn0.ne' (by positivity), Nat.factorization_pow,
      Nat.factorization_mul hα0.ne' hβ0.ne', Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul hg0.ne' hs10.ne', Nat.factorization_mul (by positivity) hQ10.ne',
      Nat.factorization_pow] at this
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    simp only [f]; omega
  have pos_iff : ∀ m, 0 < m → (0 < f m ↔ 3 ∣ m) := fun m hm => by
    simp only [f]; rw [Nat.prime_three.dvd_iff_one_le_factorization hm.ne']; omega
  -- facts
  have F1 : 0 < f β → f g + f s1 = 0 := by
    intro hb
    have hpb : 3 ∣ β := (pos_iff β hβ0).mp hb
    have hns : ¬ 3 ∣ x + y := fun h => by
      have := Nat.dvd_gcd hpb h; rw [hcop] at this; exact Nat.prime_three.one_lt.ne' (Nat.dvd_one.mp this)
    rw [hs] at hns
    have h1 : ¬ 0 < f g := fun h => hns (dvd_mul_of_dvd_left ((pos_iff g hg0).mp h) _)
    have h2 : ¬ 0 < f s1 := fun h => hns (dvd_mul_of_dvd_right ((pos_iff s1 hs10).mp h) _)
    omega
  have F2 : 0 < f α → 0 < f g + f s1 := by
    intro ha
    have hps : 3 ∣ g * s1 := hs ▸ hαs 3 Nat.prime_three ((pos_iff α hα0).mp ha)
    rcases (Nat.Prime.dvd_mul Nat.prime_three).mp hps with h | h
    · have := (pos_iff g hg0).mpr h; omega
    · have := (pos_iff s1 hs10).mpr h; omega
  have F3 : ¬ (0 < f g ∧ 0 < f α + f β) := by
    rintro ⟨h1, h2⟩
    have hpg : 3 ∣ g := (pos_iff g hg0).mp h1
    have hpl : 3 ∣ lam := by
      rcases Nat.lt_or_ge 0 (f α) with h | h
      · exact dvd_trans ((pos_iff α hα0).mp h) ⟨β, hab.symm⟩
      · exact dvd_trans ((pos_iff β hβ0).mp (by omega)) ⟨α, by rw [← hab, mul_comm]⟩
    have := Nat.dvd_gcd hpg hpl
    rw [hred] at this; exact Nat.prime_three.one_lt.ne' (Nat.dvd_one.mp this)
  have hD1 : 0 < f α → D = 1 := by
    intro ha
    have h3 : 3 ∣ α := (pos_iff α hα0).mp ha
    rw [hDdef, if_pos h3]; exact Nat.Prime.factorization_self Nat.prime_three
  have hD0 : f α = 0 → D = 0 := by
    intro ha
    have h3 : ¬ 3 ∣ α := fun h => by have := (pos_iff α hα0).mpr h; omega
    rw [hDdef, if_neg h3]; simp
  have hadd := Q_add x1 y1
  have F4a : 0 < f s1 → f Q1 = 1 := by
    intro hσ
    have hps : 3 ∣ s1 := (pos_iff s1 hs10).mp hσ
    have hx3 : ¬ 3 ∣ x1 := fun h => by
      have hy : 3 ∣ y1 := (Nat.dvd_add_right h).mp hps
      have := Nat.dvd_gcd h hy; rw [hc1] at this; norm_num at this
    have hy3 : ¬ 3 ∣ y1 := fun h => by
      have hx' : 3 ∣ x1 := (Nat.dvd_add_left h).mp hps
      exact hx3 hx'
    have h9 : 9 ∣ (x1 + y1) ^ 2 := by
      obtain ⟨k, hk⟩ := hps; refine ⟨k ^ 2, ?_⟩
      have e : (x1 + y1) ^ 2 = s1 ^ 2 := rfl
      rw [e, hk]; ring
    rw [← hadd] at h9
    have hQ3 : 3 ∣ Q1 := by
      have : 3 ∣ Q1 + 3 * (x1 * y1) := dvd_trans ⟨3, rfl⟩ h9
      exact (Nat.dvd_add_left (dvd_mul_right 3 _)).mp this
    have hQ9 : ¬ 9 ∣ Q1 := by
      intro h
      have : 9 ∣ 3 * (x1 * y1) := (Nat.dvd_add_right h).mp h9
      have : 3 ∣ x1 * y1 := by omega
      rcases (Nat.Prime.dvd_mul Nat.prime_three).mp this with h | h
      · exact hx3 h
      · exact hy3 h
    have l1 : 1 ≤ f Q1 := (pos_iff Q1 hQ10).mpr hQ3
    have l2 : f Q1 < 2 := by
      by_contra hc2
      apply hQ9
      have := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three hQ10.ne' (k := 2)).mpr (by simp only [f] at hc2; omega)
      simpa using this
    omega
  have F4b : f s1 = 0 → f Q1 = 0 := by
    intro hσ
    by_contra hq
    have hpQ : 3 ∣ Q1 := (pos_iff Q1 hQ10).mp (by omega)
    have : 3 ∣ (x1 + y1) ^ 2 := by rw [← hadd]; exact dvd_add hpQ (dvd_mul_right 3 _)
    have := (pos_iff s1 hs10).mpr (Nat.prime_three.dvd_of_dvd_pow this)
    omega
  show 3 * f t = f n ∨ (∃ G, 3 * G + 2 ≤ f n ∧ f t + 2 * G + 1 = f n) ∨ f t = f n
  by_cases hb : 0 < f β
  · have h1 := F1 hb
    have := F4b (by omega)
    exfalso; omega
  · by_cases ha : 0 < f α
    · have : f g = 0 := by by_contra h; exact F3 ⟨by omega, by omega⟩
      have h2 := F2 ha
      have := F4a (by omega)
      have := hD1 ha
      right; right; omega
    · have := hD0 (by omega)
      by_cases hσ : 0 < f s1
      · have := F4a hσ
        right; left; exact ⟨f g, by omega, by omega⟩
      · have := F4b (by omega)
        left; omega

end Ta7N
