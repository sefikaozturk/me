import Ta7M.PiFacts
import Ta7M.Cover
/-!
# Page 7: one sign is enough

`sgnOf u v α β` is `1` when `3 ∤ v−u`, and otherwise the sign `s` with `α ≡ sβ (mod π)`.
`sign_choice`: every decomposition `Z₁ = αηγ`, `Z₂ = (±β)ηγ̄` of a primitive equality can be
replaced by one with the prescribed sign `sgnOf u v α β`, keeping `η`, `γ` primitive.
-/
namespace Ta7E
open E

def rr (a : E) : ℤ := a.x - a.y

def sgnOf (u v : ℤ) (α β : E) : ℤ :=
  if (3 : ℤ) ∣ v - u then (if (3 : ℤ) ∣ rr α - rr β then 1 else -1) else 1

lemma rr_mul (a b : E) : (3 : ℤ) ∣ rr (a * b) - rr a * rr b :=
  ⟨-(a.y * b.y), by simp [rr]; ring⟩

lemma rr_conj (a : E) : (3 : ℤ) ∣ rr (conj a) - rr a := ⟨a.y, by simp [rr, conj]; ring⟩

lemma rr_ofInt_mul (s : ℤ) (b : E) : rr (ofInt s * b) = s * rr b := by simp [rr, ofInt]; ring

lemma rr_pairE' (x y : ℤ) : rr (pairE' x y) = 3 * y - (x + y) := by simp [rr, pairE']; ring

lemma pi_dvd_rr (a : E) : piE' ∣' a ↔ (3 : ℤ) ∣ rr a := pi_dvd_iff a

lemma pi_mul {a b : E} (h : piE' ∣' a * b) : piE' ∣' a ∨ piE' ∣' b := by
  rw [pi_dvd_iff_norm, norm_mul] at h
  rcases Int.prime_three.dvd_mul.mp h with h | h
  · exact Or.inl ((pi_dvd_iff_norm a).mpr h)
  · exact Or.inr ((pi_dvd_iff_norm b).mpr h)

lemma pi_conj {a : E} : piE' ∣' conj a ↔ piE' ∣' a := by
  rw [pi_dvd_iff_norm, pi_dvd_iff_norm, norm_conj]

lemma prim_of_pi_mul {a : E} (h : Int.gcd (piE' * a).x (piE' * a).y = 1) : Int.gcd a.x a.y = 1 := by
  have h1 : (Int.gcd a.x a.y : ℤ) ∣ (piE' * a).x := by
    have e : (piE' * a).x = -a.x - 2 * a.y := by simp [piE']; try ring
    rw [e]; exact dvd_sub (dvd_neg.mpr (Int.gcd_dvd_left _ _)) (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)
  have h2 : (Int.gcd a.x a.y : ℤ) ∣ (piE' * a).y := by
    have e : (piE' * a).y = 2 * a.x + a.y := by simp [piE']; try ring
    rw [e]; exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _) (Int.gcd_dvd_right _ _)
  have := Int.dvd_gcd h1 h2
  rw [h] at this
  have : Int.gcd a.x a.y ∣ 1 := by exact_mod_cast this
  exact Nat.dvd_one.mp this

lemma prim_pi_mul {a : E} (ha : Int.gcd a.x a.y = 1) (hna : ¬ piE' ∣' a) :
    Int.gcd (piE' * a).x (piE' * a).y = 1 := by
  set p := (piE' * a).x
  set q := (piE' * a).y
  have ep : p = -a.x - 2 * a.y := by simp [p, piE']; try ring
  have eq : q = 2 * a.x + a.y := by simp [q, piE']; try ring
  set d := (Int.gcd p q : ℤ)
  have dp : d ∣ p := Int.gcd_dvd_left _ _
  have dq : d ∣ q := Int.gcd_dvd_right _ _
  -- d ∣ 3 a.x and d ∣ 3 a.y
  have d1 : d ∣ 3 * a.x := by
    rw [show 3 * a.x = p + 2 * q by rw [ep, eq]; ring]
    exact dvd_add dp (dvd_mul_of_dvd_right dq _)
  have d2 : d ∣ 3 * a.y := by
    rw [show 3 * a.y = -(2 * p + q) by rw [ep, eq]; ring]
    exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right dp _) dq)
  have d3 : d ∣ 3 := by
    have := Int.dvd_gcd d1 d2
    simp [Int.gcd_mul_left, ha] at this
    show ((p.gcd q : ℕ) : ℤ) ∣ ((3 : ℕ) : ℤ)
    exact Int.natCast_dvd_natCast.mpr this
  have dpos : 0 < d := by
    have : d ≠ 0 := by
      intro h0
      have : (3 : ℤ) = 0 := by simpa [h0] using d3
      omega
    exact lt_of_le_of_ne (by positivity) (Ne.symm this)
  have dle : d ≤ 3 := Int.le_of_dvd (by norm_num) d3
  rcases (show d = 1 ∨ d = 2 ∨ d = 3 by omega) with h | h | h
  · have : ((Int.gcd p q : ℕ) : ℤ) = ((1 : ℕ) : ℤ) := h
    exact_mod_cast this
  · exfalso; rw [h] at d3; omega
  · exfalso; apply hna
    rw [pi_dvd_rr]
    rw [h] at dp dq
    have : 3 * rr a = 3 * (p + q) := by simp only [rr]; rw [ep, eq]; ring
    have : rr a = p + q := by omega
    rw [this]; exact dvd_add dp dq


/-- Changing the sign by moving a factor `π`. -/
theorem sign_fix {α β η γ W1 W2 : E} {s : ℤ} (hs : s = 1 ∨ s = -1) (h1 : W1 = α * η * γ)
    (h2 : W2 = (ofInt s * β) * η * conj γ) (hη : Int.gcd η.x η.y = 1) (hγ : Int.gcd γ.x γ.y = 1)
    (hnot : ¬ (piE' ∣' η ∧ piE' ∣' γ)) {s' : ℤ} (hs' : s' = 1 ∨ s' = -1)
    (hc : s' = s ∨ piE' ∣' η ∨ piE' ∣' γ) :
    ∃ η' γ' : E, W1 = α * η' * γ' ∧ W2 = (ofInt s' * β) * η' * conj γ' ∧
      Int.gcd η'.x η'.y = 1 ∧ Int.gcd γ'.x γ'.y = 1 := by
  by_cases hss : s' = s
  · subst hss; exact ⟨η, γ, h1, h2, hη, hγ⟩
  have hneg : s' = -s := by rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl <;> simp_all
  rcases hc with hc | hc | hc
  · exact absurd hc hss
  · obtain ⟨η1, rfl⟩ := hc
    have hγn : ¬ piE' ∣' γ := fun h => hnot ⟨⟨η1, rfl⟩, h⟩
    refine ⟨η1, piE' * γ, ?_, ?_, prim_of_pi_mul hη, prim_pi_mul hγ hγn⟩
    · rw [h1]; ext <;> simp [piE'] <;> ring
    · rw [h2, hneg]; ext <;> simp [piE', ofInt, conj] <;> ring
  · obtain ⟨γ1, rfl⟩ := hc
    have hηn : ¬ piE' ∣' η := fun h => hnot ⟨h, ⟨γ1, rfl⟩⟩
    refine ⟨piE' * η, γ1, ?_, ?_, prim_pi_mul hη hηn, prim_of_pi_mul hγ⟩
    · rw [h1]; ext <;> simp [piE'] <;> ring
    · rw [h2, hneg]; ext <;> simp [piE', ofInt, conj] <;> ring

lemma three_dvd_or_pi {a : E} (h : ¬ (3 : ℤ) ∣ norm a) : ¬ piE' ∣' a := by
  rw [pi_dvd_iff_norm]; exact h

lemma rr_triple (a b c : E) : (3 : ℤ) ∣ rr (a * b * c) - rr a * rr b * rr c := by
  have h1 := rr_mul (a * b) c
  have h2 := rr_mul a b
  have : rr (a * b * c) - rr a * rr b * rr c =
      (rr (a * b * c) - rr (a * b) * rr c) + (rr (a * b) - rr a * rr b) * rr c := by ring
  rw [this]; exact dvd_add h1 (dvd_mul_of_dvd_left h2 _)

/-- The prescribed sign is available. -/
theorem prescribed_ok {x y z w A u v : ℤ} {α β η γ : E} {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hs1 : x + y = A * u) (hs2 : z + w = A * v) (h3 : (3 : ℤ) ∣ (z + w) - (x + y))
    (hcop : Int.gcd u v = 1) (hαn : norm α = v) (hβn : norm β = u)
    (h1 : pairE' x y = α * η * γ) (h2 : pairE' z w = (ofInt s * β) * η * conj γ) :
    sgnOf u v α β = s ∨ piE' ∣' η ∨ piE' ∣' γ := by
  have hA : (3 : ℤ) ∣ A * (v - u) := by
    have : (z + w) - (x + y) = A * (v - u) := by rw [hs1, hs2]; ring
    rwa [this] at h3
  have hβs : norm (ofInt s * β) = u := by
    rw [norm_mul, norm_ofInt, hβn]; rcases hs with rfl | rfl <;> ring
  have not_both : ¬ ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v) := by
    rintro ⟨hu, hv⟩
    have := Int.dvd_gcd hu hv
    rw [hcop] at this; norm_num at this
  by_cases hk : (3 : ℤ) ∣ v - u
  · -- k = 3
    by_cases hπ : piE' ∣' η ∨ piE' ∣' γ
    · exact Or.inr hπ
    left
    push_neg at hπ
    obtain ⟨hη, hγ⟩ := hπ
    have hv3 : ¬ (3 : ℤ) ∣ v := fun hv => not_both ⟨by
      have : u = v - (v - u) := by ring
      rw [this]; exact dvd_sub hv hk, hv⟩
    have hu3 : ¬ (3 : ℤ) ∣ u := fun hu => not_both ⟨hu, by
      have : v = (v - u) + u := by ring
      rw [this]; exact dvd_add hk hu⟩
    have hα : ¬ (3 : ℤ) ∣ rr α := by rw [← pi_dvd_rr, pi_dvd_iff_norm, hαn]; exact hv3
    have hβ : ¬ (3 : ℤ) ∣ rr β := by
      rw [← pi_dvd_rr, pi_dvd_iff_norm, hβn]; exact hu3
    have hη' : ¬ (3 : ℤ) ∣ rr η := by rw [← pi_dvd_rr]; exact hη
    have hγ' : ¬ (3 : ℤ) ∣ rr γ := by rw [← pi_dvd_rr]; exact hγ
    -- residues of both sides
    have r1 := rr_triple α η γ
    have r2 := rr_triple (ofInt s * β) η (conj γ)
    rw [rr_ofInt_mul] at r2
    have rc := rr_conj γ
    rw [← h1, rr_pairE'] at r1
    rw [← h2, rr_pairE'] at r2
    -- r(W1) - r(W2) ≡ 0
    have hdiff : (3 : ℤ) ∣ (3 * y - (x + y)) - (3 * w - (z + w)) := by
      have : (3 * y - (x + y)) - (3 * w - (z + w)) = 3 * (y - w) + ((z + w) - (x + y)) := by ring
      rw [this]; exact dvd_add (dvd_mul_right 3 _) h3
    have key : (3 : ℤ) ∣ rr η * rr γ * (rr α - s * rr β) := by
      have e : rr η * rr γ * (rr α - s * rr β) =
          -((3 * y - (x + y) - rr α * rr η * rr γ)) + ((3 * w - (z + w)) - s * rr β * rr η * rr (conj γ))
          + ((3 * y - (x + y)) - (3 * w - (z + w))) + s * rr β * rr η * (rr (conj γ) - rr γ) := by ring
      rw [e]
      exact dvd_add (dvd_add (dvd_add (dvd_neg.mpr r1) r2) hdiff) (dvd_mul_of_dvd_right rc _)
    have hηγ : ¬ (3 : ℤ) ∣ rr η * rr γ := by
      intro h; rcases Int.prime_three.dvd_mul.mp h with h | h
      · exact hη' h
      · exact hγ' h
    have hres : (3 : ℤ) ∣ rr α - s * rr β := by
      rcases Int.prime_three.dvd_mul.mp key with h | h
      · exact absurd h hηγ
      · exact h
    unfold sgnOf
    rw [if_pos hk]
    rcases hs with rfl | rfl
    · rw [if_pos (by simpa using hres)]
    · rw [if_neg]
      intro h
      have : (3 : ℤ) ∣ 2 * rr α := by
        have e : 2 * rr α = (rr α - rr β) + (rr α - -1 * rr β) := by ring
        rw [e]; exact dvd_add h hres
      rcases Int.prime_three.dvd_mul.mp this with h | h
      · norm_num at h
      · exact hα h
  · -- k = 1
    right
    have hA3 : (3 : ℤ) ∣ A := by
      rcases Int.prime_three.dvd_mul.mp hA with h | h
      · exact h
      · exact absurd h hk
    have hW1 : piE' ∣' pairE' x y := by
      rw [pi_dvd_rr, rr_pairE', hs1]; exact dvd_sub (dvd_mul_right 3 _) (dvd_mul_of_dvd_left hA3 _)
    have hW2 : piE' ∣' pairE' z w := by
      rw [pi_dvd_rr, rr_pairE', hs2]; exact dvd_sub (dvd_mul_right 3 _) (dvd_mul_of_dvd_left hA3 _)
    by_cases hv3 : (3 : ℤ) ∣ v
    · have hu3 : ¬ (3 : ℤ) ∣ u := fun hu => not_both ⟨hu, hv3⟩
      have hb : ¬ piE' ∣' (ofInt s * β) := by rw [pi_dvd_iff_norm, hβs]; exact hu3
      rw [h2] at hW2
      rcases pi_mul hW2 with h | h
      · rcases pi_mul h with h | h
        · exact absurd h hb
        · exact Or.inl h
      · exact Or.inr (pi_conj.mp h)
    · have ha : ¬ piE' ∣' α := by rw [pi_dvd_iff_norm, hαn]; exact hv3
      rw [h1] at hW1
      rcases pi_mul hW1 with h | h
      · rcases pi_mul h with h | h
        · exact absurd h ha
        · exact Or.inl h
      · exact Or.inr h
end Ta7E
