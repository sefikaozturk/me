import Ta7M.Cover
import Ta7M.Core.Projections
/-!
# The three projections of a primitive equality satisfy the coverage hypotheses
-/
namespace Ta7E

/-- The reduced sums of a projection with first sum `s` and gap `h`. -/
lemma reduced_coprime (s h : ℤ) (hh : 0 < h) :
    Int.gcd (s / (Int.gcd s h : ℤ)) ((s + h) / (Int.gcd s h : ℤ)) = 1 := by
  have hg : 0 < Int.gcd s h := Int.gcd_pos_of_ne_zero_right _ hh.ne'
  have hd : ((Int.gcd s h : ℤ)) ∣ s := Int.gcd_dvd_left s h
  have hd2 : ((Int.gcd s h : ℤ)) ∣ h := Int.gcd_dvd_right s h
  have h1 : (s + h) / (Int.gcd s h : ℤ) = s / (Int.gcd s h : ℤ) + h / (Int.gcd s h : ℤ) :=
    Int.add_ediv_of_dvd_right hd2
  rw [h1]
  have := Int.gcd_ediv_gcd_ediv_gcd (i := s) (j := h) (by exact_mod_cast hg)
  rw [add_comm, Int.gcd_add_self_right]; exact this

/-- Data of one projection of `a³+b³ = c³+d³`, `a > c ≥ d > b > 0`. -/
structure Proj where
  x : ℤ
  y : ℤ
  z : ℤ
  w : ℤ

def proj (a b c d : ℤ) : Fin 3 → Proj
  | 0 => ⟨a, b, c, d⟩
  | 1 => ⟨a, -c, d, -b⟩
  | 2 => ⟨a, -d, c, -b⟩

theorem proj_facts (a b c d R : ℤ) (hb : 0 < b) (hbd : b < d) (hdc : d ≤ c) (hca : c < a)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) (haR : a ≤ R)
    (hprim : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d) → False)
    (i : Fin 3) :
    let P := proj a b c d i
    let s := P.x + P.y
    let h := (P.z + P.w) - (P.x + P.y)
    let A : ℤ := Int.gcd s h
    P.x ^ 3 + P.y ^ 3 = P.z ^ 3 + P.w ^ 3 ∧ 0 < A ∧ 0 < s / A ∧ s / A < (s + h) / A ∧
    P.x + P.y = A * (s / A) ∧ P.z + P.w = A * ((s + h) / A) ∧
    Int.gcd (s / A) ((s + h) / A) = 1 ∧
    (∀ p : ℕ, p.Prime → ((p : ℤ) ∣ P.x ∧ (p : ℤ) ∣ P.y ∧ (p : ℤ) ∣ P.z ∧ (p : ℤ) ∣ P.w) → False) ∧
    |P.x - P.y| ≤ 2 * R := by
  intro P s h A
  -- h is the same for all three projections: c + d - a - b > 0
  have hlt : a + b < c + d := by
    have := Ta7.sum_lt_of_eq (a := a.toNat) (b := b.toNat) (c := c.toNat) (d := d.toNat)
      (by omega) (by omega) (by omega) (by
        have e : ((a.toNat ^ 3 + b.toNat ^ 3 : ℕ) : ℤ) = ((c.toNat ^ 3 + d.toNat ^ 3 : ℕ) : ℤ) := by
          push_cast; rw [Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega), Int.toNat_of_nonneg (by omega)]; exact heq
        exact_mod_cast e)
    omega
  have hh : h = c + d - a - b := by
    simp only [h, P, s]; fin_cases i <;> simp [proj] <;> ring
  have hhpos : 0 < h := by rw [hh]; omega
  have hspos : 0 < s := by simp only [s, P]; fin_cases i <;> simp [proj] <;> omega
  have hApos : 0 < A := by simp only [A]; exact_mod_cast Int.gcd_pos_of_ne_zero_right _ hhpos.ne'
  have hAs : A ∣ s := Int.gcd_dvd_left s h
  have hAh : A ∣ h := Int.gcd_dvd_right s h
  have hAsh : A ∣ s + h := dvd_add hAs hAh
  refine ⟨?_, hApos, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [P]; fin_cases i <;> simp [proj] <;> linarith [heq]
  · exact Int.ediv_pos_of_pos_of_dvd hspos hApos.le hAs
  · obtain ⟨k1, hk1⟩ := hAs
    obtain ⟨k2, hk2⟩ := hAsh
    have e1 : s / A = k1 := by rw [hk1]; exact Int.mul_ediv_cancel_left _ hApos.ne'
    have e2 : (s + h) / A = k2 := by rw [hk2]; exact Int.mul_ediv_cancel_left _ hApos.ne'
    rw [e1, e2]
    by_contra hc
    have := Int.mul_le_mul_of_nonneg_left (not_lt.mp hc) hApos.le
    omega
  · exact (Int.mul_ediv_cancel' hAs).symm
  · have : P.z + P.w = s + h := by simp only [s, h]; ring
    rw [this]; exact (Int.mul_ediv_cancel' hAsh).symm
  · exact reduced_coprime s h hhpos
  · intro p hp hdiv
    obtain ⟨h1, h2, h3, h4⟩ := hdiv
    apply hprim p hp
    simp only [P] at h1 h2 h3 h4
    fin_cases i <;> simp [proj] at h1 h2 h3 h4
    · exact ⟨h1, h2, h3, h4⟩
    · exact ⟨h1, h4, h2, h3⟩
    · exact ⟨h1, h4, h3, h2⟩
  · simp only [P]
    fin_cases i <;> simp [proj] <;> rw [abs_le] <;> constructor <;> omega

end Ta7E
