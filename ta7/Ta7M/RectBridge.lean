import Ta7M.RectReal
import Ta7M.Choose
/-!
# From a primitive equality to a normalized point, and the page-4 bounds in normalized form

Given a primitive equality `a³+b³ = c³+d³` (`a > c ≥ d > b > 0`) and `X > 0` with `X³ = a³+b³`
in an ordered field, the four normalized quantities form an `NPoint`. Its gap, larger sums and
ratios are `h/X`, `Yⱼ/X` and `Δⱼ/vⱼ`. Combined with `page4` this bounds `vAⱼ`, `v` and
`v²Δ` by `X` times rational constants that depend only on the rectangle.
-/
set_option linter.unusedSectionVars false

namespace Ta7R
open Ta7C

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

section
variable {a b c d : ℕ} (hb : 0 < b) (hbd : b < d) (hdc : d ≤ c) (hca : c < a)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) {X : K} (hX : 0 < X)
    (hX3 : X ^ 3 = (a : K) ^ 3 + (b : K) ^ 3)

include hb hbd hdc hca heq hX hX3 in
/-- The normalized point of a primitive equality. -/
def np : NPoint K where
  x1 := ((c : K) + d) / X
  y1 := ((c : K) - d) / X
  x2 := ((a : K) + b) / X
  y2 := ((a : K) - b) / X
  c1 := by
    have heqK : (a : K) ^ 3 + (b : K) ^ 3 = (c : K) ^ 3 + (d : K) ^ 3 := by exact_mod_cast heq
    field_simp
    have : ((c : K) + d) ^ 3 + 3 * ((c : K) + d) * ((c : K) - d) ^ 2 = 4 * X ^ 3 := by
      rw [hX3, heqK]; ring
    linarith
  c2 := by
    field_simp
    have : ((a : K) + b) ^ 3 + 3 * ((a : K) + b) * ((a : K) - b) ^ 2 = 4 * X ^ 3 := by
      rw [hX3]; ring
    linarith
  hx1 := by
    have : (0 : K) < d := by exact_mod_cast (hb.trans hbd)
    exact div_pos (by positivity) hX
  hx2 := by
    have : (0 : K) < b := by exact_mod_cast hb
    exact div_pos (by positivity) hX
  hy1 := by
    have : (d : K) ≤ c := by exact_mod_cast hdc
    exact div_nonneg (by linarith) hX.le
  hy12 := by
    have : (c : K) < a := by exact_mod_cast hca
    have : (b : K) < d := by exact_mod_cast hbd
    exact div_lt_div_of_pos_right (by linarith) hX

include hbd hdc hca heq in
lemma hgap_cast : ((hgap a b c d : ℕ) : K) = (c : K) + d - a - b := by
  have hlt := Ta7.sum_lt_of_eq hbd hdc hca heq
  unfold hgap
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring

include hbd hdc hca in
lemma Y_cast (j : Fin 3) : ((Y b c d j : ℕ) : K) =
    match j with | 0 => (c : K) + d | 1 => (d : K) - b | 2 => (c : K) - b := by
  fin_cases j
  · simp [Y]
  · simp only [Y]; exact Nat.cast_sub hbd.le
  · simp only [Y]; exact Nat.cast_sub (by omega)

include hb hbd hdc hca heq hX hX3 in
lemma np_z : X * (np hb hbd hdc hca heq hX hX3).z = ((hgap a b c d : ℕ) : K) := by
  rw [hgap_cast hbd hdc hca heq]
  simp only [NPoint.z, np]; field_simp; ring

include hb hbd hdc hca heq hX hX3 in
lemma np_X (j : Fin 3) : X * (np hb hbd hdc hca heq hX hX3).X j = ((Y b c d j : ℕ) : K) := by
  rw [Y_cast hbd hdc hca j]
  fin_cases j <;> simp only [NPoint.X, NPoint.z, np] <;> field_simp <;> ring

include hb hbd hdc hca heq hX hX3 in
/-- `wⱼ = Δⱼ/vⱼ`. -/
lemma np_w (j : Fin 3) : (np hb hbd hdc hca heq hX hX3).w j = ((Δ a b c d j : ℕ) : K) / (v a b c d j : ℕ) := by
  have hXj := (np hb hbd hdc hca heq hX hX3).X_pos j
  have e1 := np_z hb hbd hdc hca heq hX hX3
  have e2 := np_X hb hbd hdc hca heq hX hX3 j
  have hA := A_mul_v a b c d j
  have hD := A_mul_Δ a b c d j
  have hpos := pos_facts hb hbd hdc hca heq j
  have hA0 : (0 : K) < (A a b c d j : ℕ) := by exact_mod_cast hpos.2.1
  have hv0 : (0 : K) < (v a b c d j : ℕ) := by exact_mod_cast hpos.2.2
  have hAK : ((A a b c d j : ℕ) : K) * (v a b c d j : ℕ) = (Y b c d j : ℕ) := by exact_mod_cast hA
  have hDK : ((A a b c d j : ℕ) : K) * (Δ a b c d j : ℕ) = (hgap a b c d : ℕ) := by exact_mod_cast hD
  simp only [NPoint.w]
  rw [div_eq_div_iff hXj.ne' hv0.ne']
  have : X * ((np hb hbd hdc hca heq hX hX3).z * (v a b c d j : ℕ)) * (A a b c d j : ℕ)
      = X * (((Δ a b c d j : ℕ) : K) * (np hb hbd hdc hca heq hX hX3).X j) * (A a b c d j : ℕ) := by
    have l : X * ((np hb hbd hdc hca heq hX hX3).z * (v a b c d j : ℕ)) * (A a b c d j : ℕ)
        = (X * (np hb hbd hdc hca heq hX hX3).z) * ((A a b c d j : ℕ) * (v a b c d j : ℕ)) := by ring
    have r : X * (((Δ a b c d j : ℕ) : K) * (np hb hbd hdc hca heq hX hX3).X j) * (A a b c d j : ℕ)
        = (X * (np hb hbd hdc hca heq hX hX3).X j) * ((A a b c d j : ℕ) * (Δ a b c d j : ℕ)) := by ring
    rw [l, r, e1, e2, hAK, hDK]; ring
  have hXA : X * (A a b c d j : ℕ) ≠ 0 := (mul_pos hX hA0).ne'
  have := mul_right_cancel₀ (hA0.ne') this
  exact mul_left_cancel₀ hX.ne' this


section page4K
variable (hprim : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → p ∣ c → p ∣ d → False)
include hb hbd hdc hca heq hX hX3 hprim

/-- `score = v²(13 + 250 w)` in `K`. -/
lemma score_K (i : Fin 3) : ((score a b c d i : ℕ) : K) =
    ((v a b c d i : ℕ) : K) ^ 2 * (13 + 250 * (np hb hbd hdc hca heq hX hX3).w i) := by
  rw [np_w hb hbd hdc hca heq hX hX3 i]
  have hv0 : (0 : K) < (v a b c d i : ℕ) := by exact_mod_cast (pos_facts hb hbd hdc hca heq i).2.2
  unfold score; push_cast; field_simp

/-- `wt = (X Xⱼ)²(13 + 250 wⱼ)` in `K`. -/
lemma wt_K (j : Fin 3) : ((wt a b c d j : ℕ) : K) =
    X ^ 2 * (np hb hbd hdc hca heq hX hX3).X j ^ 2 * (13 + 250 * (np hb hbd hdc hca heq hX hX3).w j) := by
  have e1 := np_z hb hbd hdc hca heq hX hX3
  have e2 := np_X hb hbd hdc hca heq hX hX3 j
  have hXj := (np hb hbd hdc hca heq hX hX3).X_pos j
  unfold wt; push_cast
  rw [← e1, ← e2]; simp only [NPoint.w]; field_simp

/-- Page 4, first inequality in `K`. -/
theorem first_K (i j : Fin 3) (hi : ∀ t, score a b c d i ≤ score a b c d t) :
    (((v a b c d i : ℕ) : K) * (A a b c d j : ℕ)) ^ 2 * (13 + 250 * (np hb hbd hdc hca heq hX hX3).w i)
      ≤ X ^ 2 * (np hb hbd hdc hca heq hX hX3).X j ^ 2 * (13 + 250 * (np hb hbd hdc hca heq hX hX3).w j) := by
  have h := first_ineq a b c d i j (hi j)
  have hK : ((score a b c d i * A a b c d j ^ 2 : ℕ) : K) ≤ ((wt a b c d j : ℕ) : K) := by exact_mod_cast h
  push_cast at hK
  rw [score_K hb hbd hdc hca heq hX hX3 hprim, wt_K hb hbd hdc hca heq hX hX3 hprim] at hK
  calc _ = ((v a b c d i : ℕ) : K) ^ 2 * (13 + 250 * (np hb hbd hdc hca heq hX hX3).w i)
        * ((A a b c d j : ℕ) : K) ^ 2 := by ring
    _ ≤ _ := hK

/-- `Φ = a² + ah + h²/3` in `K`. -/
def PhiK : K := (a : K) ^ 2 + a * (hgap a b c d : ℕ) + ((hgap a b c d : ℕ) : K) ^ 2 / 3

/-- Page 4, product inequality in `K`: `v⁶ sᵢ³ ≤ Φ² s₀s₁s₂` with `sₜ = 13 + 250wₜ`. -/
theorem vbound_K (i : Fin 3) (hi : ∀ t, score a b c d i ≤ score a b c d t) :
    ((v a b c d i : ℕ) : K) ^ 6 * (13 + 250 * (np hb hbd hdc hca heq hX hX3).w i) ^ 3
      ≤ (PhiK (a := a) (b := b) (c := c) (d := d) (K := K)) ^ 2 *
        ((13 + 250 * (np hb hbd hdc hca heq hX hX3).w 0) * (13 + 250 * (np hb hbd hdc hca heq hX hX3).w 1)
          * (13 + 250 * (np hb hbd hdc hca heq hX hX3).w 2)) := by
  set p := np hb hbd hdc hca heq hX hX3
  have h := min_cube hb hbd hdc hca heq hprim i hi
  have hK : (((score a b c d i ^ 3 * hgap a b c d ^ 2) : ℕ) : K)
      ≤ ((wt a b c d 0 * wt a b c d 1 * wt a b c d 2 : ℕ) : K) := by exact_mod_cast h
  push_cast at hK
  rw [score_K hb hbd hdc hca heq hX hX3 hprim, wt_K hb hbd hdc hca heq hX hX3 hprim,
    wt_K hb hbd hdc hca heq hX hX3 hprim, wt_K hb hbd hdc hca heq hX hX3 hprim] at hK
  -- product identity: X³ X₀X₁X₂ = Y₀Y₁Y₂ = hΦ
  have hprod : X * p.X 0 * (X * p.X 1) * (X * p.X 2) = ((hgap a b c d : ℕ) : K) * PhiK (a := a) (b := b) (c := c) (d := d) := by
    rw [np_X hb hbd hdc hca heq hX hX3 0, np_X hb hbd hdc hca heq hX hX3 1, np_X hb hbd hdc hca heq hX hX3 2,
      Y_cast hbd hdc hca 0, Y_cast hbd hdc hca 1, Y_cast hbd hdc hca 2, PhiK, hgap_cast hbd hdc hca heq]
    have heqK : (a : K) ^ 3 + (b : K) ^ 3 = (c : K) ^ 3 + (d : K) ^ 3 := by exact_mod_cast heq
    have e : 3 * (((c : K) + d) * ((d : K) - b) * ((c : K) - b))
        - ((c : K) + d - a - b) * (3 * (a : K) ^ 2 + 3 * a * ((c : K) + d - a - b) + ((c : K) + d - a - b) ^ 2)
        = ((a : K) ^ 3 + (b : K) ^ 3) - ((c : K) ^ 3 + (d : K) ^ 3) := by ring
    rw [heqK, sub_self] at e
    simp only
    field_simp
    linarith
  have hh0 : (0 : K) < ((hgap a b c d : ℕ) : K) := by exact_mod_cast (pos_facts hb hbd hdc hca heq 0).1
  have hsi : 0 < 13 + 250 * p.w i := by have := p.w_pos i; linarith
  -- rewrite the right side through `hprod`
  have hR : X ^ 2 * p.X 0 ^ 2 * (13 + 250 * p.w 0) * (X ^ 2 * p.X 1 ^ 2 * (13 + 250 * p.w 1)) *
      (X ^ 2 * p.X 2 ^ 2 * (13 + 250 * p.w 2))
      = ((hgap a b c d : ℕ) : K) ^ 2 * (PhiK (a := a) (b := b) (c := c) (d := d) (K := K)) ^ 2 *
        ((13 + 250 * p.w 0) * (13 + 250 * p.w 1) * (13 + 250 * p.w 2)) := by
    calc _ = (X * p.X 0 * (X * p.X 1) * (X * p.X 2)) ^ 2 *
          ((13 + 250 * p.w 0) * (13 + 250 * p.w 1) * (13 + 250 * p.w 2)) := by ring
      _ = _ := by rw [hprod]; ring
  rw [hR] at hK
  have : ((hgap a b c d : ℕ) : K) ^ 2 * (((v a b c d i : ℕ) : K) ^ 6 * (13 + 250 * p.w i) ^ 3)
      ≤ ((hgap a b c d : ℕ) : K) ^ 2 * ((PhiK (a := a) (b := b) (c := c) (d := d) (K := K)) ^ 2 *
        ((13 + 250 * p.w 0) * (13 + 250 * p.w 1) * (13 + 250 * p.w 2))) := by
    calc _ = (((v a b c d i : ℕ) : K) ^ 2 * (13 + 250 * p.w i)) ^ 3 * ((hgap a b c d : ℕ) : K) ^ 2 := by ring
      _ ≤ _ := hK
      _ = _ := by ring
  exact le_of_mul_le_mul_left this (by positivity)

/-- `Φ = X²(α² + αz + z²/3)` with `α = (x₂+y₂)/2 = a/X`. -/
lemma Phi_norm : PhiK (a := a) (b := b) (c := c) (d := d) (K := K) =
    X ^ 2 * ((((np hb hbd hdc hca heq hX hX3).x2 + (np hb hbd hdc hca heq hX hX3).y2) / 2) ^ 2
      + (((np hb hbd hdc hca heq hX hX3).x2 + (np hb hbd hdc hca heq hX hX3).y2) / 2) * (np hb hbd hdc hca heq hX hX3).z
      + (np hb hbd hdc hca heq hX hX3).z ^ 2 / 3) := by
  have e1 := np_z hb hbd hdc hca heq hX hX3
  unfold PhiK; rw [← e1]
  simp only [np]
  field_simp; ring


section rect
variable {r : Rect} (hv : r.valid = true) (hin : (np hb hbd hdc hca heq hX hX3).InRect r)
include hv hin

/-- Page 4, first inequality on a rectangle. -/
theorem first_rect (i j : Fin 3) (hi : ∀ t, score a b c d i ≤ score a b c d t) (hw : 0 ≤ r.wlo i) :
    (((v a b c d i : ℕ) : K) * (A a b c d j : ℕ)) ^ 2 ≤ X ^ 2 * (r.Qf i j : K) := by
  set p := np hb hbd hdc hca heq hX hX3
  have h := first_K hb hbd hdc hca heq hX hX3 hprim i j hi
  obtain ⟨wl, -⟩ := NPoint.w_in hv hin i
  obtain ⟨-, wh⟩ := NPoint.w_in hv hin j
  obtain ⟨-, Xh⟩ := NPoint.X_in hv hin j
  have hXj := p.X_pos j
  have hwj := p.w_pos j
  have hw' : (0 : K) ≤ r.wlo i := by exact_mod_cast hw
  have hslo : (0 : K) < 13 + 250 * (r.wlo i : K) := by linarith
  unfold Rect.Qf; push_cast
  rw [mul_div_assoc', le_div_iff₀ hslo]
  have hsq : p.X j ^ 2 ≤ (r.Xhi j : K) ^ 2 := pow_le_pow_left₀ hXj.le Xh 2
  calc (((v a b c d i : ℕ) : K) * (A a b c d j : ℕ)) ^ 2 * (13 + 250 * (r.wlo i : K))
      ≤ (((v a b c d i : ℕ) : K) * (A a b c d j : ℕ)) ^ 2 * (13 + 250 * p.w i) := by
        apply mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    _ ≤ X ^ 2 * p.X j ^ 2 * (13 + 250 * p.w j) := h
    _ ≤ X ^ 2 * (r.Xhi j : K) ^ 2 * (13 + 250 * (r.whi j : K)) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left hsq (sq_nonneg X)) (by linarith) (by linarith) (by positivity)
    _ = _ := by ring

/-- Page 4, product inequality on a rectangle. -/
theorem v_rect (i : Fin 3) (hi : ∀ t, score a b c d i ≤ score a b c d t) (hw : 0 ≤ r.wlo i) :
    ((v a b c d i : ℕ) : K) ^ 6 ≤ X ^ 4 * (r.Qv i : K) := by
  set p := np hb hbd hdc hca heq hX hX3
  have h := vbound_K hb hbd hdc hca heq hX hX3 hprim i hi
  have hw' : (0 : K) ≤ r.wlo i := by exact_mod_cast hw
  have hslo : (0 : K) < 13 + 250 * (r.wlo i : K) := by linarith
  obtain ⟨wl, -⟩ := NPoint.w_in hv hin i
  have hsi : 0 < 13 + 250 * p.w i := by linarith
  -- s₀s₁s₂ = sᵢ s_{i+1} s_{i+2}
  have hperm : (13 + 250 * p.w 0) * (13 + 250 * p.w 1) * (13 + 250 * p.w 2)
      = (13 + 250 * p.w i) * ((13 + 250 * p.w (i + 1)) * (13 + 250 * p.w (i + 2))) := by
    fin_cases i <;> simp <;> ring
  rw [hperm] at h
  have h2 : ((v a b c d i : ℕ) : K) ^ 6 * (13 + 250 * p.w i) ^ 2
      ≤ (PhiK (a := a) (b := b) (c := c) (d := d) (K := K)) ^ 2 *
        ((13 + 250 * p.w (i + 1)) * (13 + 250 * p.w (i + 2))) := by
    have : (13 + 250 * p.w i) * (((v a b c d i : ℕ) : K) ^ 6 * (13 + 250 * p.w i) ^ 2)
        ≤ (13 + 250 * p.w i) * ((PhiK (a := a) (b := b) (c := c) (d := d) (K := K)) ^ 2 *
          ((13 + 250 * p.w (i + 1)) * (13 + 250 * p.w (i + 2)))) := by
      calc _ = ((v a b c d i : ℕ) : K) ^ 6 * (13 + 250 * p.w i) ^ 3 := by ring
        _ ≤ _ := h
        _ = _ := by ring
    exact le_of_mul_le_mul_left this hsi
  -- Φ ≤ X² Φhi
  obtain ⟨a1, a2, a3, a4⟩ := NPoint.sums_in hv hin
  obtain ⟨z1, z2⟩ := NPoint.z_in hv hin
  have i4 := hin.2.2.2
  have hz := p.z_pos
  have hα0 : 0 ≤ (p.x2 + p.y2) / 2 := by have := p.hx2; have := p.hy1; have := p.hy12; linarith
  have hαh : (p.x2 + p.y2) / 2 ≤ (r.ahi : K) := by simp only [Rect.ahi]; push_cast; linarith
  have hPhi : PhiK (a := a) (b := b) (c := c) (d := d) (K := K) ≤ X ^ 2 * (r.Phihi : K) := by
    rw [Phi_norm hb hbd hdc hca heq hX hX3 hprim]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg X)
    simp only [Rect.Phihi]; push_cast
    have := mul_le_mul hαh z2 hz.le (hα0.trans hαh)
    have := pow_le_pow_left₀ hα0 hαh 2
    have := pow_le_pow_left₀ hz.le z2 2
    linarith
  have hPhi0 : 0 ≤ PhiK (a := a) (b := b) (c := c) (d := d) (K := K) := by
    unfold PhiK; positivity
  obtain ⟨-, wh1⟩ := NPoint.w_in hv hin (i + 1)
  obtain ⟨-, wh2⟩ := NPoint.w_in hv hin (i + 2)
  have hw1 := p.w_pos (i + 1)
  have hw2 := p.w_pos (i + 2)
  unfold Rect.Qv; push_cast
  rw [mul_div_assoc', le_div_iff₀ (by positivity)]
  calc ((v a b c d i : ℕ) : K) ^ 6 * (13 + 250 * (r.wlo i : K)) ^ 2
      ≤ ((v a b c d i : ℕ) : K) ^ 6 * (13 + 250 * p.w i) ^ 2 := by
        apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hslo.le (by linarith) 2) (by positivity)
    _ ≤ _ := h2
    _ ≤ (X ^ 2 * (r.Phihi : K)) ^ 2 * ((13 + 250 * (r.whi (i + 1) : K)) * (13 + 250 * (r.whi (i + 2) : K))) := by
        apply mul_le_mul (pow_le_pow_left₀ hPhi0 hPhi 2) _ (by positivity) (by positivity)
        apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    _ = _ := by ring

end rect
end page4K
end

end Ta7R
