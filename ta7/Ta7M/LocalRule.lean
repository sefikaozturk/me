import Ta7M.RescaleNT
import Ta7M.SieveMath
import Ta7M.Rescale
/-!
# Page 17: the local rule

For a reduced triple `x³+y³ = nλ³`, its split `λ = αβ` and `t = δ(x+y)/α³`, and every prime
`p ≠ 3`, with `e = v_p(n)` and `h = v_p(t)`, one of the following holds:
* `h = e − 2j` for some `j` with `3j < e`,
* `3h = e`,
* `p ≡ 1 (mod 3)` and `3h ≤ e`.
The enumeration of `t` therefore needs only these exponents.
-/
namespace Ta7N

/-- A prime dividing `x² − xy + y²` for coprime `x, y`, but not `x + y`, is `1 mod 3`. -/
lemma Q_prime_mod3 {p x y : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (hcop : Nat.Coprime x y)
    (hQ : p ∣ x ^ 2 + y ^ 2 - x * y) : p % 3 = 1 := by
  have hf : Fact p.Prime := ⟨hp⟩
  have hle : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg ((x : ℤ) - y)]
  have hZ : ((x : ZMod p)) ^ 2 + (y : ZMod p) ^ 2 - (x : ZMod p) * y = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ _).mpr hQ
    rw [Nat.cast_sub hle] at this; push_cast at this; exact this
  have hy : (y : ZMod p) ≠ 0 := by
    intro hy0
    rw [hy0] at hZ; simp at hZ
    have hpx : p ∣ x := (ZMod.natCast_eq_zero_iff _ _).mp hZ
    have hpy : p ∣ y := (ZMod.natCast_eq_zero_iff _ _).mp hy0
    have : p ∣ 1 := by have := Nat.dvd_gcd hpx hpy; rwa [hcop] at this
    exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have h0 : p % 3 ≠ 0 := by
    intro h; exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)).symm
  by_contra h1
  have h2 : p % 3 = 2 := by omega
  apply Ta7S.no_root h2 (-((x : ZMod p) / y))
  field_simp
  linear_combination hZ


open Ta7R in
theorem local_rule {n lam x y α β t p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) (ht : IsTriple n lam x y)
    (hab : α * β = lam) (hcop : Nat.Coprime β (x + y)) (hαs : ∀ q : ℕ, q.Prime → q ∣ α → q ∣ x + y)
    (htα : t * α ^ 3 = (if 3 ∣ α then 3 else 1) * (x + y)) :
    (∃ j, 3 * j < n.factorization p ∧ t.factorization p + 2 * j = n.factorization p) ∨
      3 * t.factorization p = n.factorization p ∨
      (p % 3 = 1 ∧ 3 * t.factorization p ≤ n.factorization p) := by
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
  -- factorization equations at p
  set f := fun m : ℕ => m.factorization p
  have fδ : (if 3 ∣ α then 3 else 1).factorization p = 0 := by
    split_ifs
    · exact Nat.factorization_eq_zero_of_not_dvd (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h))
    · simp
  have E1 : f t + 3 * f α = f g + f s1 := by
    have := congrArg (fun m => m.factorization p) htα
    rw [Nat.factorization_mul ht0.ne' (by positivity), Nat.factorization_mul hδ0.ne' (by positivity),
      Nat.factorization_pow, hs, Nat.factorization_mul hg0.ne' hs10.ne'] at this
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, fδ] at this
    simp only [f]; omega
  have E2 : f n + 3 * (f α + f β) = 3 * f g + f s1 + f Q1 := by
    have h' : n * lam ^ 3 = (g * s1) * (g ^ 2 * Q1) := by rw [← heq, hQ]
    have := congrArg (fun m => m.factorization p) h'
    rw [← hab, Nat.factorization_mul hn0.ne' (by positivity), Nat.factorization_pow,
      Nat.factorization_mul hα0.ne' hβ0.ne', Nat.factorization_mul (by positivity) (by positivity),
      Nat.factorization_mul hg0.ne' hs10.ne', Nat.factorization_mul (by positivity) hQ10.ne',
      Nat.factorization_pow] at this
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at this
    simp only [f]; omega
  have pos_iff : ∀ m, 0 < m → (0 < f m ↔ p ∣ m) := fun m hm => by
    simp only [f]; rw [hp.dvd_iff_one_le_factorization hm.ne']; omega
  -- facts
  have F1 : 0 < f β → f g + f s1 = 0 := by
    intro hb
    have hpb : p ∣ β := (pos_iff β hβ0).mp hb
    have hns : ¬ p ∣ x + y := fun h => by
      have := Nat.dvd_gcd hpb h; rw [hcop] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    rw [hs] at hns
    have h1 : ¬ 0 < f g := fun h => hns (dvd_mul_of_dvd_left ((pos_iff g hg0).mp h) _)
    have h2 : ¬ 0 < f s1 := fun h => hns (dvd_mul_of_dvd_right ((pos_iff s1 hs10).mp h) _)
    omega
  have F2 : 0 < f α → 0 < f g + f s1 := by
    intro ha
    have hps : p ∣ g * s1 := hs ▸ hαs p hp ((pos_iff α hα0).mp ha)
    rcases (Nat.Prime.dvd_mul hp).mp hps with h | h
    · have := (pos_iff g hg0).mpr h; omega
    · have := (pos_iff s1 hs10).mpr h; omega
  have F3 : ¬ (0 < f g ∧ 0 < f α + f β) := by
    rintro ⟨h1, h2⟩
    have hpg : p ∣ g := (pos_iff g hg0).mp h1
    have hpl : p ∣ lam := by
      rcases Nat.lt_or_ge 0 (f α) with h | h
      · exact dvd_trans ((pos_iff α hα0).mp h) ⟨β, hab.symm⟩
      · exact dvd_trans ((pos_iff β hβ0).mp (by omega)) ⟨α, by rw [← hab, mul_comm]⟩
    have := Nat.dvd_gcd hpg hpl
    rw [hred] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have F4 : 0 < f s1 → f Q1 = 0 := by
    intro hσ
    have hps : p ∣ s1 := (pos_iff s1 hs10).mp hσ
    by_contra hq
    have hpQ : p ∣ Q1 := (pos_iff Q1 hQ10).mp (by omega)
    have hadd := Q_add x1 y1
    have h3 : p ∣ 3 * (x1 * y1) := by
      have : p ∣ (x1 + y1) ^ 2 := dvd_pow hps (by norm_num)
      rw [← hadd] at this; exact (Nat.dvd_add_right hpQ).mp this
    rcases (Nat.Prime.dvd_mul hp).mp h3 with h | h
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · have hy : p ∣ y1 := (Nat.dvd_add_right h).mp hps
        have := Nat.dvd_gcd h hy; rw [hc1] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
      · have hx' : p ∣ x1 := (Nat.dvd_add_left h).mp hps
        have := Nat.dvd_gcd hx' h; rw [hc1] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)
  have F5 : 0 < f Q1 → p % 3 = 1 :=
    fun hq => Q_prime_mod3 hp hp3 hc ((pos_iff Q1 hQ10).mp hq)
  -- case analysis
  show (∃ j, 3 * j < f n ∧ f t + 2 * j = f n) ∨ 3 * f t = f n ∨ (p % 3 = 1 ∧ 3 * f t ≤ f n)
  by_cases hb : 0 < f β
  · have h1 := F1 hb
    have ha : f α = 0 := by by_contra h; have := F2 (by omega); omega
    right; right
    refine ⟨F5 (by omega), by omega⟩
  · by_cases hσ : 0 < f s1
    · have hq := F4 hσ
      by_cases ha : 0 < f α
      · have : f g = 0 := by by_contra h; exact F3 ⟨by omega, by omega⟩
        by_cases he : 0 < f n
        · left; exact ⟨0, by omega, by omega⟩
        · right; left; omega
      · left; exact ⟨f g, by omega, by omega⟩
    · have ha : f α = 0 := by
        by_contra h
        have := F2 (by omega)
        exact F3 ⟨by omega, by omega⟩
      by_cases hq : 0 < f Q1
      · right; right; exact ⟨F5 hq, by omega⟩
      · right; left; omega

end Ta7N
