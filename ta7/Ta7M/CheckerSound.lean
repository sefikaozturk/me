import Ta7M.Checker
import Ta7M.Split8
import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-! Soundness of the row checker (see Checker.lean). -/
set_option linter.unusedSectionVars false
namespace Ta7E
theorem found_in_latticePointsR (u v R D : ℤ) (α β γ η : Ta7.E) (t : ℤ) (ht : t ≠ 0)
    (hJ : Ta7.Je u v α β γ = ⟨t * η.x, t * η.y⟩) (hD : (t.natAbs : ℤ) ∣ D)
    (hb : D / t.natAbs * γ.norm + t.natAbs * η.norm ≤ 6 * v * R)
    (L : List (ℤ × ℤ))
    (hL : Ta7.latticePointsR (Ta7.Je u v α β ⟨1, 0⟩).x (Ta7.Je u v α β ⟨0, 1⟩).x
            (Ta7.Je u v α β ⟨1, 0⟩).y (Ta7.Je u v α β ⟨0, 1⟩).y D t.natAbs (t.natAbs * (6 * v * R)) = some L) :
    (γ.x, γ.y) ∈ L := by
  have hlin := Ta7.Je_linear u v α β γ
  rw [hJ] at hlin
  simp only [Ta7.E.mk.injEq] at hlin
  obtain ⟨l1, l2⟩ := hlin
  have hH : (0 : ℤ) < t.natAbs := by have := Int.natAbs_pos.mpr ht; exact_mod_cast this
  have hHt : (t.natAbs : ℤ) ∣ t := Int.natAbs_dvd.mpr (dvd_refl t)
  apply Ta7.latticePointsR_complete _ _ _ _ D t.natAbs _ γ.x γ.y hH L hL
  · rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).x, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).x, ← l1]
    exact dvd_mul_of_dvd_left hHt _
  · rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).y, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).y, ← l2]
    exact dvd_mul_of_dvd_left hHt _
  · unfold Ta7.Qform
    rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).x, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).x, ← l1,
        mul_comm (Ta7.Je u v α β ⟨1, 0⟩).y, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).y, ← l2]
    obtain ⟨q, hq⟩ := hD
    have hqd : D / (t.natAbs : ℤ) = q := by rw [hq]; exact Int.mul_ediv_cancel_left q hH.ne'
    rw [hqd] at hb
    have ht2 : (t.natAbs : ℤ) * t.natAbs = t * t := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    have key : D * Ta7.E.norm ⟨γ.x, γ.y⟩ + Ta7.E.norm ⟨t * η.x, t * η.y⟩
        = t.natAbs * (q * γ.norm + t.natAbs * η.norm) := by
      have n1 : Ta7.E.norm ⟨t * η.x, t * η.y⟩ = (t * t) * η.norm := by simp only [Ta7.E.norm]; ring
      have n2 : Ta7.E.norm ⟨γ.x, γ.y⟩ = γ.norm := rfl
      rw [n1, n2, hq, ← ht2]; ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hb hH.le
theorem found_in_latticeAllS (u v R D : ℤ) (α β γ η : Ta7.E) (t : ℤ) (ht : t ≠ 0)
    (hJ : Ta7.Je u v α β γ = ⟨t * η.x, t * η.y⟩) (hD : (t.natAbs : ℤ) ∣ D)
    (hb : D / t.natAbs * γ.norm + t.natAbs * η.norm ≤ 6 * v * R)
    (f : ℤ × ℤ → Bool)
    (hL : Ta7.latticeAllS (Ta7.Je u v α β ⟨1, 0⟩).x (Ta7.Je u v α β ⟨0, 1⟩).x
            (Ta7.Je u v α β ⟨1, 0⟩).y (Ta7.Je u v α β ⟨0, 1⟩).y D t.natAbs (t.natAbs * (6 * v * R)) f = true) :
    f (γ.x, γ.y) = true := by
  have hlin := Ta7.Je_linear u v α β γ
  rw [hJ] at hlin
  simp only [Ta7.E.mk.injEq] at hlin
  obtain ⟨l1, l2⟩ := hlin
  have hH : (0 : ℤ) < t.natAbs := by have := Int.natAbs_pos.mpr ht; exact_mod_cast this
  have hHt : (t.natAbs : ℤ) ∣ t := Int.natAbs_dvd.mpr (dvd_refl t)
  apply Ta7.latticeAllS_complete _ _ _ _ D t.natAbs _ γ.x γ.y f hL hH
  · rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).x, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).x, ← l1]
    exact dvd_mul_of_dvd_left hHt _
  · rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).y, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).y, ← l2]
    exact dvd_mul_of_dvd_left hHt _
  · unfold Ta7.Qform
    rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).x, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).x, ← l1,
        mul_comm (Ta7.Je u v α β ⟨1, 0⟩).y, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).y, ← l2]
    obtain ⟨q, hq⟩ := hD
    have hqd : D / (t.natAbs : ℤ) = q := by rw [hq]; exact Int.mul_ediv_cancel_left q hH.ne'
    rw [hqd] at hb
    have ht2 : (t.natAbs : ℤ) * t.natAbs = t * t := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    have key : D * Ta7.E.norm ⟨γ.x, γ.y⟩ + Ta7.E.norm ⟨t * η.x, t * η.y⟩
        = t.natAbs * (q * γ.norm + t.natAbs * η.norm) := by
      have n1 : Ta7.E.norm ⟨t * η.x, t * η.y⟩ = (t * t) * η.norm := by simp only [Ta7.E.norm]; ring
      have n2 : Ta7.E.norm ⟨γ.x, γ.y⟩ = γ.norm := rfl
      rw [n1, n2, hq, ← ht2]; ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hb hH.le
theorem found_in_latticeAllT (u v R D : ℤ) (α β γ η : Ta7.E) (t : ℤ) (ht : t ≠ 0)
    (hJ : Ta7.Je u v α β γ = ⟨t * η.x, t * η.y⟩) (hD : (t.natAbs : ℤ) ∣ D)
    (hb : D / t.natAbs * γ.norm + t.natAbs * η.norm ≤ 6 * v * R)
    (f : ℤ × ℤ → Bool)
    (hL : Ta7.latticeAllT (Ta7.Je u v α β ⟨1, 0⟩).x (Ta7.Je u v α β ⟨0, 1⟩).x
            (Ta7.Je u v α β ⟨1, 0⟩).y (Ta7.Je u v α β ⟨0, 1⟩).y D t.natAbs (6 * v * R) f = true) :
    f (γ.x, γ.y) = true := by
  have hlin := Ta7.Je_linear u v α β γ
  rw [hJ] at hlin
  simp only [Ta7.E.mk.injEq] at hlin
  obtain ⟨l1, l2⟩ := hlin
  have hH : (0 : ℤ) < t.natAbs := by have := Int.natAbs_pos.mpr ht; exact_mod_cast this
  have hHt : (t.natAbs : ℤ) ∣ t := Int.natAbs_dvd.mpr (dvd_refl t)
  apply Ta7.latticeAllT_complete _ _ _ _ D t.natAbs _ γ.x γ.y f hL hH
  · rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).x, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).x, ← l1]
    exact dvd_mul_of_dvd_left hHt _
  · rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).y, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).y, ← l2]
    exact dvd_mul_of_dvd_left hHt _
  · unfold Ta7.Qform
    rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).x, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).x, ← l1,
        mul_comm (Ta7.Je u v α β ⟨1, 0⟩).y, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).y, ← l2]
    obtain ⟨q, hq⟩ := hD
    have hqd : D / (t.natAbs : ℤ) = q := by rw [hq]; exact Int.mul_ediv_cancel_left q hH.ne'
    rw [hqd] at hb
    have ht2 : (t.natAbs : ℤ) * t.natAbs = t * t := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    have key : D * Ta7.E.norm ⟨γ.x, γ.y⟩ + Ta7.E.norm ⟨t * η.x, t * η.y⟩
        = t.natAbs * (q * γ.norm + t.natAbs * η.norm) := by
      have n1 : Ta7.E.norm ⟨t * η.x, t * η.y⟩ = (t * t) * η.norm := by simp only [Ta7.E.norm]; ring
      have n2 : Ta7.E.norm ⟨γ.x, γ.y⟩ = γ.norm := rfl
      rw [n1, n2, hq, ← ht2]; ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hb hH.le

/-- Both orientations of `latticeOK`: the point `γ` of a primitive equality is checked. -/
theorem found_in_latticeOK (ok : ℕ → ℕ → ℕ → ℕ → Bool) (u v : ℤ) (α β γ η : Ta7.E) (t : ℤ)
    (ht : t ≠ 0)
    (hJ : Ta7.Je u v α β γ = ⟨t * η.x, t * η.y⟩) (hD : (t.natAbs : ℤ) ∣ 3 * (v ^ 3 - u ^ 3))
    (hb : 3 * (v ^ 3 - u ^ 3) / t.natAbs * γ.norm + t.natAbs * η.norm ≤ 6 * v * Ta7K.Rz)
    (hdet : (Ta7.Je u v α β ⟨1, 0⟩).x * (Ta7.Je u v α β ⟨0, 1⟩).y -
      (Ta7.Je u v α β ⟨0, 1⟩).x * (Ta7.Je u v α β ⟨1, 0⟩).y = -(3 * (v ^ 3 - u ^ 3)))
    (hDpos : 0 < 3 * (v ^ 3 - u ^ 3))
    (hl : Ta7K.latticeOK ok u v α β (t.natAbs : ℤ) = true) :
    Ta7K.pointOK ok u v α β (t.natAbs : ℤ) (Ta7.Je u v α β ⟨1, 0⟩) (Ta7.Je u v α β ⟨0, 1⟩)
      (γ.x, γ.y) = true := by
  unfold Ta7K.latticeOK at hl
  simp only at hl
  split at hl
  · exact found_in_latticeAllT u v Ta7K.Rz _ α β γ η t ht hJ hD hb _ hl
  -- adjugate side
  set D := 3 * (v ^ 3 - u ^ 3)
  set c1 := Ta7.Je u v α β ⟨1, 0⟩
  set c2 := Ta7.Je u v α β ⟨0, 1⟩
  have hlin := Ta7.Je_linear u v α β γ
  rw [hJ] at hlin
  simp only [Ta7.E.mk.injEq] at hlin
  obtain ⟨l1, l2⟩ := hlin
  have hH : (0 : ℤ) < t.natAbs := by have := Int.natAbs_pos.mpr ht; exact_mod_cast this
  obtain ⟨K, hK⟩ := hD
  have hKd : D / (t.natAbs : ℤ) = K := by rw [hK]; exact Int.mul_ediv_cancel_left K hH.ne'
  rw [hKd] at hl hb
  have hD0 : 0 < D := hDpos
  have hK0 : 0 < K := by
    rcases lt_trichotomy K 0 with h | h | h
    · nlinarith
    · rw [h] at hK; omega
    · exact h
  set s := t.sign
  have hst : s * (t.natAbs : ℤ) = t := Int.sign_mul_natAbs t
  have hs2 : s * s = 1 := by
    rcases Int.sign_trichotomy t with h | h | h
    · simp [s, h]
    · exact absurd (Int.sign_eq_zero_iff_zero.mp h) ht
    · simp [s, h]
  -- adj(J)(sη) = −Kγ
  have a1 : t * (c2.y * η.x - c2.x * η.y) = -(D * γ.x) := by
    linear_combination c2.y * l1 - c2.x * l2 + γ.x * hdet
  have a2 : t * (-(c1.y * η.x) + c1.x * η.y) = -(D * γ.y) := by
    linear_combination -(c1.y) * l1 + c1.x * l2 + γ.y * hdet
  have b1 : c2.y * (s * η.x) + -c2.x * (s * η.y) = -(K * γ.x) := by
    have : (t.natAbs : ℤ) * (c2.y * (s * η.x) + -c2.x * (s * η.y)) = (t.natAbs : ℤ) * (-(K * γ.x)) := by
      have e : (t.natAbs : ℤ) * (c2.y * (s * η.x) + -c2.x * (s * η.y)) = t * (c2.y * η.x - c2.x * η.y) := by
        calc _ = (s * (t.natAbs : ℤ)) * (c2.y * η.x - c2.x * η.y) := by ring
          _ = _ := by rw [hst]
      rw [e, a1, hK]; ring
    exact mul_left_cancel₀ hH.ne' this
  have b2 : -c1.y * (s * η.x) + c1.x * (s * η.y) = -(K * γ.y) := by
    have : (t.natAbs : ℤ) * (-c1.y * (s * η.x) + c1.x * (s * η.y)) = (t.natAbs : ℤ) * (-(K * γ.y)) := by
      have e : (t.natAbs : ℤ) * (-c1.y * (s * η.x) + c1.x * (s * η.y)) = t * (-(c1.y * η.x) + c1.x * η.y) := by
        calc _ = (s * (t.natAbs : ℤ)) * (-(c1.y * η.x) + c1.x * η.y) := by ring
          _ = _ := by rw [hst]
      rw [e, a2, hK]; ring
    exact mul_left_cancel₀ hH.ne' this
  have hp := Ta7.latticeAllT_complete _ _ _ _ D K _ (s * η.x) (s * η.y) _ hl hK0
    (by rw [b1]; exact ⟨-γ.x, by ring⟩) (by rw [b2]; exact ⟨-γ.y, by ring⟩)
    (by
      unfold Ta7.Qform
      rw [b1, b2]
      have n1 : Ta7.E.norm ⟨s * η.x, s * η.y⟩ = η.norm := by
        simp only [Ta7.E.norm]; linear_combination (η.x ^ 2 + η.x * η.y + η.y ^ 2) * hs2
      have n2 : Ta7.E.norm ⟨-(K * γ.x), -(K * γ.y)⟩ = K * K * γ.norm := by
        simp only [Ta7.E.norm]; ring
      rw [n1, n2, hK]
      have : (t.natAbs : ℤ) * K * η.norm + K * K * γ.norm = K * (K * γ.norm + t.natAbs * η.norm) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hb hK0.le)
  unfold Ta7K.adjPoint at hp
  simp only at hp
  rw [b1, b2, show -(K * γ.x) = K * (-γ.x) by ring, show -(K * γ.y) = K * (-γ.y) by ring,
    Int.mul_ediv_cancel_left _ hK0.ne', Int.mul_ediv_cancel_left _ hK0.ne', neg_neg, neg_neg] at hp
  rw [Ta7K.pointOK_eq_E]
  have l1' : t * η.x = γ.x * c1.x + γ.y * c2.x := l1
  have l2' : t * η.y = γ.x * c1.y + γ.y * c2.y := l2
  have e1 : (c1.x * γ.x + c2.x * γ.y) / (t.natAbs : ℤ) = s * η.x := by
    rw [show c1.x * γ.x + c2.x * γ.y = (t.natAbs : ℤ) * (s * η.x) by linear_combination -l1' - η.x * hst]
    exact Int.mul_ediv_cancel_left _ hH.ne'
  have e2 : (c1.y * γ.x + c2.y * γ.y) / (t.natAbs : ℤ) = s * η.y := by
    rw [show c1.y * γ.x + c2.y * γ.y = (t.natAbs : ℤ) * (s * η.y) by linear_combination -l2' - η.y * hst]
    exact Int.mul_ediv_cancel_left _ hH.ne'
  simp only
  rw [e1, e2]
  exact hp

end Ta7E

namespace Ta7K
open Ta7T Ta7C Ta7P

lemma eta_sign {t : ℤ} (ht : t ≠ 0) (η J : Ta7.E) (hJ : J = ⟨t * η.x, t * η.y⟩) :
    (⟨J.x / (t.natAbs : ℤ), J.y / (t.natAbs : ℤ)⟩ : Ta7.E) = η ∨
    (⟨J.x / (t.natAbs : ℤ), J.y / (t.natAbs : ℤ)⟩ : Ta7.E) = Ta7.E.neg η := by
  subst hJ
  obtain ⟨n, hn⟩ : ∃ n, t.natAbs = n := ⟨_, rfl⟩
  have hn0 : (n : ℤ) ≠ 0 := by have := Int.natAbs_pos.mpr ht; omega
  rw [hn]
  rcases Int.natAbs_eq_iff.mp hn with h | h <;> subst h
  · left; ext <;> simp only <;> exact Int.mul_ediv_cancel_left _ hn0
  · right; ext <;> simp only [Ta7.E.neg]
    · rw [show -(n : ℤ) * η.x = n * (-η.x) by ring]; exact Int.mul_ediv_cancel_left _ hn0
    · rw [show -(n : ℤ) * η.y = n * (-η.y) by ring]; exact Int.mul_ediv_cancel_left _ hn0

lemma mul_neg_mid (α η γ : Ta7.E) :
    Ta7.E.mul (Ta7.E.mul α (Ta7.E.neg η)) γ = Ta7.E.neg (Ta7.E.mul (Ta7.E.mul α η) γ) := by
  ext <;> simp only [Ta7.E.mul, Ta7.E.neg] <;> ring

lemma dec_neg (Z : Ta7.E) : (decX (Ta7.E.neg Z)).natAbs = (decX Z).natAbs ∧
    (decY (Ta7.E.neg Z)).natAbs = (decY Z).natAbs := by
  simp only [decX, decY, Ta7.E.neg]
  constructor
  · rw [show -Z.y + -Z.x = -(Z.y + Z.x) by ring, Int.natAbs_neg]
  · exact Int.natAbs_neg _

lemma dec_pair (x y : ℤ) : decX (Ta7.pairE x y) = x ∧ decY (Ta7.pairE x y) = y := by
  simp [decX, decY, Ta7.pairE]

/-- The four absolute values decoded at a point, up to the sign of `η`. -/
lemma decoded_abs {α β η γ : Ta7.E} {t : ℤ} (ht : t ≠ 0) (J : Ta7.E) (hJ : J = ⟨t * η.x, t * η.y⟩)
    {x y z w : ℤ} (h1 : Ta7.E.mul (Ta7.E.mul α η) γ = Ta7.pairE x y)
    (h2 : Ta7.E.mul (Ta7.E.mul β η) (Ta7.E.conj γ) = Ta7.pairE z w) :
    let η' : Ta7.E := ⟨J.x / (t.natAbs : ℤ), J.y / (t.natAbs : ℤ)⟩
    (decX (Ta7.E.mul (Ta7.E.mul α η') γ)).natAbs = x.natAbs ∧
    (decY (Ta7.E.mul (Ta7.E.mul α η') γ)).natAbs = y.natAbs ∧
    (decX (Ta7.E.mul (Ta7.E.mul β η') (Ta7.E.conj γ))).natAbs = z.natAbs ∧
    (decY (Ta7.E.mul (Ta7.E.mul β η') (Ta7.E.conj γ))).natAbs = w.natAbs := by
  intro η'
  have p1 := dec_pair x y
  have p2 := dec_pair z w
  rcases eta_sign ht η J hJ with h | h
  · simp only [η'] at h ⊢; rw [h, h1, h2, p1.1, p1.2, p2.1, p2.2]; simp
  · simp only [η'] at h ⊢
    rw [h, mul_neg_mid, mul_neg_mid, h1, h2]
    rw [(dec_neg _).1, (dec_neg _).2, (dec_neg _).1, (dec_neg _).2, p1.1, p1.2, p2.1, p2.2]
    simp


lemma comb_dvd {B Y h e : ℤ} (hY : B ∣ Y) (hH : B ∣ h) (m n : ℤ) (he : e = m * Y + n * h) : B ∣ e := by
  rw [he]; exact dvd_add (dvd_mul_of_dvd_right hY _) (dvd_mul_of_dvd_right hH _)

section bridge
variable {a b c d : ℕ} (hb : 0 < b) (hbd : b < d) (hdc : d ≤ c) (hca : c < a)
  (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3)
include hb hbd hdc hca heq

lemma zw_cast (i : Fin 3) : (Ta7E.proj (a : ℤ) b c d i).z + (Ta7E.proj (a : ℤ) b c d i).w = (Y b c d i : ℤ) ∧
    ((Ta7E.proj (a : ℤ) b c d i).z + (Ta7E.proj (a : ℤ) b c d i).w) -
      ((Ta7E.proj (a : ℤ) b c d i).x + (Ta7E.proj (a : ℤ) b c d i).y) = (hgap a b c d : ℤ) := by
  have := Ta7.sum_lt_of_eq hbd hdc hca heq
  have hg : (hgap a b c d : ℤ) = (c : ℤ) + d - a - b := by
    unfold hgap; rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  fin_cases i <;> simp only [Ta7E.proj, Y, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    refine ⟨?_, ?_⟩ <;> push_cast [Nat.cast_sub hbd.le, Nat.cast_sub (show b ≤ c by omega)] <;>
    (try rw [hg]) <;> ring

lemma proj_bridge (i : Fin 3) :
    let P := Ta7E.proj (a : ℤ) b c d i
    let s := P.x + P.y
    let h := (P.z + P.w) - s
    (s + h) / (Int.gcd s h : ℤ) = (v a b c d i : ℤ) ∧
    s / (Int.gcd s h : ℤ) = ((v a b c d i - Δ a b c d i : ℕ) : ℤ) := by
  intro P s h
  obtain ⟨hz, hh⟩ := zw_cast hb hbd hdc hca heq i
  have hsh : s + h = (Y b c d i : ℤ) := by simp only [h, s, P]; rw [← hz]; ring
  have hh' : h = (hgap a b c d : ℤ) := hh
  have hs : s = (Y b c d i : ℤ) - (hgap a b c d : ℤ) := by rw [← hh', ← hsh]; ring
  have hgcd : (Int.gcd s h : ℤ) = (A a b c d i : ℤ) := by
    rw [hs, hh', Int.gcd_sub_self_left, Int.gcd_natCast_natCast]; rfl
  have hAv := A_mul_v a b c d i
  have hAD := A_mul_Δ a b c d i
  have hpos := pos_facts hb hbd hdc hca heq i
  have hA0 : (A a b c d i : ℤ) ≠ 0 := by have := hpos.2.1; omega
  have hY : (Y b c d i : ℤ) = (A a b c d i : ℤ) * (v a b c d i : ℤ) := by exact_mod_cast hAv.symm
  have hH : (hgap a b c d : ℤ) = (A a b c d i : ℤ) * (Δ a b c d i : ℤ) := by exact_mod_cast hAD.symm
  -- Δ ≤ v
  have hΔv : Δ a b c d i ≤ v a b c d i := by
    have hYh : hgap a b c d ≤ Y b c d i := by
      have := Ta7.sum_lt_of_eq hbd hdc hca heq
      fin_cases i <;> simp [Y, hgap] <;> omega
    rw [← hAv, ← hAD] at hYh
    exact Nat.le_of_mul_le_mul_left hYh hpos.2.1
  refine ⟨?_, ?_⟩
  · rw [hsh, hgcd, hY]; exact Int.mul_ediv_cancel_left _ hA0
  · rw [hgcd, hs, hY, hH, Nat.cast_sub hΔv, ← mul_sub]; exact Int.mul_ediv_cancel_left _ hA0


/-- Page 8: the two cross sums are divisible by the table's two gcds, in some order. -/
lemma cross_split (i : Fin 3) (c1 c2 : Bool) :
    ∃ B C : ℕ,
      ((B : ℤ) ∣ (if c1 then (Ta7E.proj (a : ℤ) b c d i).y else (Ta7E.proj (a : ℤ) b c d i).x) -
        (if c2 then (Ta7E.proj (a : ℤ) b c d i).w else (Ta7E.proj (a : ℤ) b c d i).z)) ∧
      ((C : ℤ) ∣ (if c1 then (Ta7E.proj (a : ℤ) b c d i).y else (Ta7E.proj (a : ℤ) b c d i).x) -
        (if c2 then (Ta7E.proj (a : ℤ) b c d i).z else (Ta7E.proj (a : ℤ) b c d i).w)) ∧
      min B C = min (A a b c d (i + 1)) (A a b c d (i + 2)) ∧
      max B C = max (A a b c d (i + 1)) (A a b c d (i + 2)) := by
  have hg : (hgap a b c d : ℤ) = (c : ℤ) + d - a - b := by
    have := (zw_cast hb hbd hdc hca heq 0).2
    simp [Ta7E.proj] at this; linarith
  have dY : ∀ j : Fin 3, (A a b c d j : ℤ) ∣ (Y b c d j : ℤ) := fun j =>
    Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)
  have dH : ∀ j : Fin 3, (A a b c d j : ℤ) ∣ (c : ℤ) + d - a - b := fun j => by
    rw [← hg]; exact Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _)
  have y0 : (Y b c d 0 : ℤ) = (c : ℤ) + d := by simp [Y]
  have y1 : (Y b c d 1 : ℤ) = (d : ℤ) - b := by simp [Y]; push_cast [Nat.cast_sub hbd.le]; ring
  have y2 : (Y b c d 2 : ℤ) = (c : ℤ) - b := by
    simp [Y]; push_cast [Nat.cast_sub (show b ≤ c by omega)]; ring
  have d0 := dY 0; rw [y0] at d0
  have d1 := dY 1; rw [y1] at d1
  have d2 := dY 2; rw [y2] at d2
  have e0 := dH 0
  have e1 := dH 1
  have e2 := dH 2
  have mm : ∀ p q : ℕ, min q p = min p q ∧ max q p = max p q := fun p q => ⟨min_comm _ _, max_comm _ _⟩
  fin_cases i <;> cases c1 <;> cases c2 <;> simp only [Ta7E.proj, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Bool.false_eq_true, ite_false, ite_true, Fin.isValue] <;>
    first
    | (refine ⟨A a b c d 1, A a b c d 2, comb_dvd d1 e1 1 (-1) ?_, comb_dvd d2 e2 1 (-1) ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 2, A a b c d 1, comb_dvd d2 e2 1 (-1) ?_, comb_dvd d1 e1 1 (-1) ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 2, A a b c d 1, comb_dvd d2 e2 (-1) 0 ?_, comb_dvd d1 e1 (-1) 0 ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 1, A a b c d 2, comb_dvd d1 e1 (-1) 0 ?_, comb_dvd d2 e2 (-1) 0 ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 2, A a b c d 0, comb_dvd d2 e2 1 (-1) ?_, comb_dvd d0 e0 1 (-1) ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 0, A a b c d 2, comb_dvd d0 e0 1 (-1) ?_, comb_dvd d2 e2 1 (-1) ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 0, A a b c d 2, comb_dvd d0 e0 (-1) 0 ?_, comb_dvd d2 e2 (-1) 0 ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 2, A a b c d 0, comb_dvd d2 e2 (-1) 0 ?_, comb_dvd d0 e0 (-1) 0 ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 1, A a b c d 0, comb_dvd d1 e1 1 (-1) ?_, comb_dvd d0 e0 1 (-1) ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 0, A a b c d 1, comb_dvd d0 e0 1 (-1) ?_, comb_dvd d1 e1 1 (-1) ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 0, A a b c d 1, comb_dvd d0 e0 (-1) 0 ?_, comb_dvd d1 e1 (-1) 0 ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)
    | (refine ⟨A a b c d 1, A a b c d 0, comb_dvd d1 e1 (-1) 0 ?_, comb_dvd d0 e0 (-1) 0 ?_, ?_, ?_⟩ <;> first | ring1 | (simp; done) | exact (mm _ _).1 | exact (mm _ _).2)

end bridge

lemma perms_mem (a b c d : ℕ) (i : Fin 3) (c1 c2 : Bool) :
    let P := Ta7E.proj (a : ℤ) b c d i
    (a, b, c, d) ∈ perms4 (if c1 then P.y else P.x).natAbs (if c1 then P.x else P.y).natAbs
      (if c2 then P.w else P.z).natAbs (if c2 then P.z else P.w).natAbs := by
  intro P
  fin_cases i <;> cases c1 <;> cases c2 <;> simp [P, Ta7E.proj, perms4]

lemma abs_le_a {a b c d : ℕ} (hbd : b < d) (hdc : d ≤ c) (hca : c < a) (i : Fin 3) (c1 c2 : Bool) :
    let P := Ta7E.proj (a : ℤ) b c d i
    max (max (if c1 then P.y else P.x).natAbs (if c1 then P.x else P.y).natAbs)
      (max (if c2 then P.w else P.z).natAbs (if c2 then P.z else P.w).natAbs) ≤ a := by
  intro P
  fin_cases i <;> cases c1 <;> cases c2 <;> simp [P, Ta7E.proj] <;> omega

lemma sort_mem (a b c d : ℕ) (hbd : b < d) (hdc : d ≤ c) (hca : c < a) (i : Fin 3) (c1 c2 : Bool) :
    let P := Ta7E.proj (a : ℤ) b c d i
    let q1 := (if c1 then P.y else P.x).natAbs
    let q2 := (if c1 then P.x else P.y).natAbs
    let q3 := (if c2 then P.w else P.z).natAbs
    let q4 := (if c2 then P.z else P.w).natAbs
    max (max q1 q2) (max q3 q4) = a ∧ min (min q1 q2) (min q3 q4) = b ∧
    max (min (max q1 q2) (max q3 q4)) (max (min q1 q2) (min q3 q4)) = c ∧
    min (min (max q1 q2) (max q3 q4)) (max (min q1 q2) (min q3 q4)) = d := by
  intro P q1 q2 q3 q4
  fin_cases i <;> cases c1 <;> cases c2 <;>
    simp only [P, q1, q2, q3, q4, Ta7E.proj, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Int.natAbs_neg,
      Int.natAbs_natCast, Bool.false_eq_true, ite_false, ite_true] <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [max_def, min_def] <;> split_ifs <;> omega

/-- **Soundness of the row checker.** -/
theorem search_sound (tab : Array Ent) (amax VM : ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Bool)
    (hT : tableOK tab = true) (hA : areaOK tab amax VM = true)
    (hrows : ∀ v, v ≤ VM → checkRow tab amax ok v = true)
    {a b c d : ℕ} (hP : Ta7.IsPrimEq a b c d) (hn : a ^ 3 + b ^ 3 < Ta7.T) : ok a b c d = true := by
  -- a real cube root of n
  set n := a ^ 3 + b ^ 3 with hndef
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := by positivity
  set X : ℝ := (n : ℝ) ^ ((3 : ℕ)⁻¹ : ℝ) with hXdef
  have hX3' : X ^ 3 = (n : ℝ) := Real.rpow_inv_natCast_pow hn0 (by norm_num)
  have hbpos : 0 < b := hP.1
  have hnpos : (0 : ℝ) < n := by have : 0 < n := by positivity
                                 exact_mod_cast this
  have hX : 0 < X := Real.rpow_pos_of_pos hnpos _
  have hX3 : X ^ 3 = (a : ℝ) ^ 3 + (b : ℝ) ^ 3 := by rw [hX3', hndef]; push_cast; ring
  obtain ⟨i, hi, hsplit, hadm⟩ := table_sound tab hT hP hn hX hX3
  obtain ⟨hb, hbd, hdc, hca, heq, hgcd, hbin⟩ := hP
  have hprim := prim_of_gcd hgcd
  set vv := Ta7C.v a b c d i with hvdef
  set DD := Ta7C.Δ a b c d i with hΔdef
  have hpos := pos_facts hb hbd hdc hca heq i
  have hadm0 := hadm
  -- facts from the admissibility test
  unfold admissible at hadm
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hadm
  obtain ⟨⟨⟨⟨hbk, hv1⟩, -⟩, -⟩, harea⟩ := hadm
  unfold areaOK at hA
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hA
  obtain ⟨hA1, hA2⟩ := hA _ hbk
  have hvVM : vv ≤ VM := hv1.trans hA2
  have hrow := hrows vv hvVM
  -- DD is in the gap range
  have hΔpos : 0 < DD := by
    rw [hsplit]
    exact Nat.mul_pos (pos_facts hb hbd hdc hca heq _).2.1 (pos_facts hb hbd hdc hca heq _).2.1
  have hbr := proj_bridge hb hbd hdc hca heq i
  have hΔv : DD < vv := by
    have hYh : hgap a b c d < Y b c d i := by
      have := Ta7.sum_lt_of_eq hbd hdc hca heq
      fin_cases i <;> simp [Y, hgap] <;> omega
    rw [← A_mul_v a b c d i, ← A_mul_Δ a b c d i] at hYh
    exact Nat.lt_of_mul_lt_mul_left hYh
  have hvv : 0 < vv * vv := Nat.mul_pos hpos.2.2 hpos.2.2
  have hΔa : DD ≤ amax / (vv * vv) := by
    rw [Nat.le_div_iff_mul_le hvv]; rw [mul_comm]; exact harea.trans hA1
  unfold checkRow at hrow
  -- projection facts and coverage
  have hRz : (a : ℤ) ≤ Rz := by
    have : a < 2919534756 := by
      by_contra hc
      have : 2919534756 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (not_lt.mp hc) 3
      have : Ta7.T ≤ a ^ 3 := le_trans Rc_cube (by unfold Rc; exact this)
      omega
    unfold Rz; omega
  have hprimZ : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ a ∧ (p : ℤ) ∣ b ∧ (p : ℤ) ∣ c ∧ (p : ℤ) ∣ d) → False := by
    intro p hp ⟨h1, h2, h3, h4⟩
    exact hprim p hp (Int.natCast_dvd_natCast.mp h1) (Int.natCast_dvd_natCast.mp h2)
      (Int.natCast_dvd_natCast.mp h3) (Int.natCast_dvd_natCast.mp h4)
  have hpf := Ta7E.proj_facts (a : ℤ) b c d Rz (by exact_mod_cast hb) (by exact_mod_cast hbd)
    (by exact_mod_cast hdc) (by exact_mod_cast hca) (by exact_mod_cast heq) hRz hprimZ i
  simp only at hpf hbr
  obtain ⟨pe, pA, pu, puv, ps1, ps2, pcop, pprim, pR⟩ := hpf
  obtain ⟨bv, bu⟩ := hbr
  simp only [bv, bu] at puv ps2 pcop pu ps1
  set u := vv - DD with hudef
  have hcov := Ta7E.covered_signed _ _ _ _ _ _ _ Rz pe pA pu puv ps1 ps2 pcop pprim pR
  obtain ⟨c1, c2, αs, βs, η, γ, hα, hβ, hnα, hnβ, t, ht, hZ1, hZ2, htD, htx, hty, hbd6, hJ, hηp, hγp⟩ := hcov
  have hne : (Ta7E.gens vv).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem (Ta7E.mem_gens hα hnα)
  simp only [hne, Bool.false_or, List.all_eq_true] at hrow
  have hr := hrow DD (List.mem_range'_1.mpr ⟨hΔpos, by omega⟩)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.all_eq_true] at hr
  -- the guard of the gap loop is passed
  have hguard : Nat.gcd u vv = 1 ∧ hasSplit tab vv DD = true := by
    refine ⟨?_, ?_⟩
    · have := pcop; rw [Int.gcd_natCast_natCast] at this; exact this
    · unfold hasSplit
      rw [Bool.and_eq_true, List.any_eq_true]
      refine ⟨bucketOK_of_admissible hadm0, ?_⟩
      set B := min (A a b c d (i + 1)) (A a b c d (i + 2))
      set C := max (A a b c d (i + 1)) (A a b c d (i + 2))
      have hBC : B * C = DD := by
        rw [hsplit]; simp only [B, C]
        rcases le_total (A a b c d (i + 1)) (A a b c d (i + 2)) with h | h
        · rw [min_eq_left h, max_eq_right h]
        · rw [min_eq_right h, max_eq_left h, mul_comm]
      have hB0 : 0 < B := lt_min (pos_facts hb hbd hdc hca heq _).2.1 (pos_facts hb hbd hdc hca heq _).2.1
      have hBC' : B ≤ C := min_le_max
      refine ⟨B, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr ?_)), ?_⟩
      · rw [← hBC]; exact Nat.mul_le_mul_left _ hBC'
      · simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨hB0, ?_⟩, ?_⟩
        · rw [← hBC]; simp
        · have hCeq : DD / B = C := by rw [← hBC]; exact Nat.mul_div_cancel_left C hB0
          rw [hCeq]; exact hadm0
  have hr2 := hr.resolve_left (by
    intro h; rcases h with h | h
    · exact h hguard.1
    · rw [hguard.2] at h; exact absurd h (by decide))
  have hneu : (Ta7E.gens u).isEmpty = false := by
    rw [List.isEmpty_eq_false_iff]; exact List.ne_nil_of_mem (Ta7E.mem_gens hβ hnβ)
  replace hr2 := hr2.resolve_left (by rw [hneu]; simp)
  have hDpos : 0 < 3 * (vv ^ 3 - u ^ 3) := by
    have : u ^ 3 < vv ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  have hDcast : ((3 * (vv ^ 3 - u ^ 3) : ℕ) : ℤ) = 3 * ((vv : ℤ) ^ 3 - (u : ℤ) ^ 3) := by
    have : u ^ 3 ≤ vv ^ 3 := Nat.pow_le_pow_left (by omega) 3
    push_cast [Nat.cast_sub this]; ring
  have hHmem : t.natAbs ∈ divisorsOfH (3 * (vv ^ 3 - u ^ 3)) (3 :: (factorList DD ++ factorList (vv ^ 2 + vv * u + u ^ 2))) := by
    apply mem_divisorsOfH _ hDpos
    rw [← Int.natCast_dvd_natCast, hDcast]; exact htD
  -- page 8: this H passes the split test
  have hsplitOK : splitOK tab vv DD t.natAbs = true := by
    obtain ⟨B, C, hB, hC, hmin, hmax⟩ := cross_split hb hbd hdc hca heq i c1 c2
    have hBC : B * C = DD := by
      rw [hsplit, ← min_mul_max B C, hmin, hmax, min_mul_max]
    have hB0 : 0 < B := by
      rcases Nat.eq_zero_or_pos B with h | h
      · rw [h] at hBC; omega
      · exact h
    have huvD : (vv : ℤ) - (u : ℤ) = (DD : ℤ) := by rw [hudef]; push_cast [Nat.cast_sub hΔv.le]; ring
    have hsc := Ta7S8.split_core (B := B) (C := C) pA pu puv pcop
      (x := if c1 then (Ta7E.proj (a : ℤ) b c d i).y else (Ta7E.proj (a : ℤ) b c d i).x)
      (y := if c1 then (Ta7E.proj (a : ℤ) b c d i).x else (Ta7E.proj (a : ℤ) b c d i).y)
      (z := if c2 then (Ta7E.proj (a : ℤ) b c d i).w else (Ta7E.proj (a : ℤ) b c d i).z)
      (w := if c2 then (Ta7E.proj (a : ℤ) b c d i).z else (Ta7E.proj (a : ℤ) b c d i).w)
      (by cases c1 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
          · exact ps1
          · rw [add_comm]; exact ps1)
      (by cases c2 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
          · exact ps2
          · rw [add_comm]; exact ps2)
      (by
        intro p hp ⟨h1, h2, h3, h4⟩
        apply pprim p hp
        cases c1 <;> cases c2 <;> simp at h1 h2 h3 h4 <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩)
      (by rw [Ta7E.toCore_norm, hnα])
      (by
        rw [Ta7E.toCore_norm, Ta7E.E.norm_mul, Ta7E.E.norm_ofInt, hnβ]
        unfold Ta7E.sgnOf; split_ifs <;> ring)
      hZ1 hZ2 ht hJ hηp hγp
      (fun h3 => Ta7E.sgn_rr (by exact hnα) (by exact hnβ) h3)
      hB hC (by rw [huvD]; exact_mod_cast hBC)
    have hDDeq : ((vv : ℤ) - (u : ℤ)).toNat = DD := by rw [huvD]; simp
    rw [hDDeq] at hsc
    obtain ⟨hk, hg⟩ := hsc
    unfold splitOK
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨hk, ?_⟩
    rw [hg]
    have hCeq : DD / B = C := by rw [← hBC]; exact Nat.mul_div_cancel_left C hB0
    rw [hCeq, hmin, hmax]; exact hadm0
  have hl0 := hr2 αs (Ta7E.mem_gens hα hnα) βs (Ta7E.mem_gens hβ hnβ) t.natAbs
    (List.mem_filter.mpr ⟨hHmem, hsplitOK⟩)
  have hl : latticeOK ok (u : ℤ) (vv : ℤ) (Ta7E.toCore αs)
      (Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (vv : ℤ) αs βs) * βs)) (t.natAbs : ℤ) = true := by
    rw [latticeOK_eq]
    have hDz : (3 * ((vv : ℤ) ^ 3 - (u : ℤ) ^ 3)) = 3 * ((vv : ℤ) ^ 3 - (u : ℤ) ^ 3) := rfl
    simpa using hl0
  have hdet := Ta7.Je_det (Ta7E.toCore αs) (Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (vv : ℤ) αs βs) * βs))
  rw [Ta7E.toCore_norm, Ta7E.toCore_norm, hnα, Ta7E.E.norm_mul, Ta7E.E.norm_ofInt, hnβ] at hdet
  have hsg1 : Ta7E.sgnOf (u : ℤ) (vv : ℤ) αs βs ^ 2 * (u : ℤ) = u := by
    unfold Ta7E.sgnOf; split_ifs <;> ring
  rw [hsg1] at hdet
  have hp := Ta7E.found_in_latticeOK ok (u : ℤ) (vv : ℤ) (Ta7E.toCore αs) (Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (vv : ℤ) αs βs) * βs)) (Ta7E.toCore γ) (Ta7E.toCore η) t ht hJ htD hbd6 hdet (by rw [← hDcast]; exact_mod_cast hDpos) hl
  unfold pointOK at hp
  rw [Jlin_eq] at hp
  have hγ : (⟨(Ta7E.toCore γ).x, (Ta7E.toCore γ).y⟩ : Ta7.E) = Ta7E.toCore γ := rfl
  rw [hγ] at hp
  have hnp : npr (Ta7E.toCore γ).x (Ta7E.toCore γ).y
      ((Ta7.Je (u : ℤ) (vv : ℤ) (Ta7E.toCore αs) (Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (vv : ℤ) αs βs) * βs))
        (Ta7E.toCore γ)).x / (t.natAbs : ℤ))
      ((Ta7.Je (u : ℤ) (vv : ℤ) (Ta7E.toCore αs) (Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (vv : ℤ) αs βs) * βs))
        (Ta7E.toCore γ)).y / (t.natAbs : ℤ)) = false := by
    rcases eta_sign ht (Ta7E.toCore η) _ hJ with h | h
    · have hx := congrArg Ta7.E.x h
      have hy := congrArg Ta7.E.y h
      simp only at hx hy
      rw [hx, hy]; exact npr_prim hγp hηp
    · have hx := congrArg Ta7.E.x h
      have hy := congrArg Ta7.E.y h
      simp only [Ta7.E.neg] at hx hy
      rw [hx, hy]; apply npr_prim hγp; rw [Int.gcd_neg, Int.neg_gcd]; exact hηp
  simp only [hnp, Bool.false_eq_true, if_false] at hp
  have hdec := decoded_abs (α := Ta7E.toCore αs) (β := Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (vv : ℤ) αs βs) * βs))
    (η := Ta7E.toCore η) (γ := Ta7E.toCore γ) ht _ hJ hZ1 hZ2
  simp only at hdec
  rw [hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2] at hp
  have haR : a < 2919534756 := by
    by_contra hc
    have : 2919534756 ^ 3 ≤ a ^ 3 := Nat.pow_le_pow_left (not_lt.mp hc) 3
    have : Ta7.T ≤ a ^ 3 := le_trans Rc_cube (by unfold Rc; exact this)
    omega
  have hmax := abs_le_a hbd hdc hca i c1 c2
  simp only at hmax
  rw [if_neg (by omega)] at hp
  obtain ⟨s0, s3, s1, s2⟩ := sort_mem a b c d hbd hdc hca i c1 c2
  try dsimp only at s0 s3 s1 s2 hp
  rw [s0, s3, s1, s2] at hp
  exact hp

end Ta7K
