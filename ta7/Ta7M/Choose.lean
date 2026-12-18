import Ta7M.GcdProduct
import Mathlib.Tactic.FinCases
/-!
# Page 4: choosing one projection

For a primitive equality `a³+b³ = c³+d³`, `a > c ≥ d > b > 0`, let `h = c+d-a-b` and
`Y₀ = c+d`, `Y₁ = d-b`, `Y₂ = c-b` (the larger sums `sᵢ+h` of the three projections).
Put `Aᵢ = gcd(Yᵢ, h)`, `vᵢ = Yᵢ/Aᵢ`, `Δᵢ = h/Aᵢ` (so `wᵢ = Δᵢ/vᵢ = h/Yᵢ`).

The score of a projection, scaled by 250, is `vᵢ(13vᵢ + 250Δᵢ) = 250·vᵢ²(wᵢ + 13/250)`.
Everything here is stated with integers only.
-/
namespace Ta7C

variable (a b c d : ℕ)

def hgap : ℕ := c + d - a - b
def Y : Fin 3 → ℕ
  | 0 => c + d
  | 1 => d - b
  | 2 => c - b
def A (i : Fin 3) : ℕ := Nat.gcd (Y b c d i) (hgap a b c d)
def v (i : Fin 3) : ℕ := Y b c d i / A a b c d i
def Δ (i : Fin 3) : ℕ := hgap a b c d / A a b c d i
def score (i : Fin 3) : ℕ := v a b c d i * (13 * v a b c d i + 250 * Δ a b c d i)

/-- The weight `13Y + 250h` of a projection (the score with the gcd cleared). -/
def wt (i : Fin 3) : ℕ := Y b c d i * (13 * Y b c d i + 250 * hgap a b c d)

lemma A_mul_v (i : Fin 3) : A a b c d i * v a b c d i = Y b c d i :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

lemma A_mul_Δ (i : Fin 3) : A a b c d i * Δ a b c d i = hgap a b c d :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)

/-- Clearing the gcd from a score. -/
theorem score_mul (i : Fin 3) : score a b c d i * A a b c d i ^ 2 = wt a b c d i := by
  unfold score wt
  rw [← A_mul_v a b c d i, ← A_mul_Δ a b c d i]
  ring

/-- Page 4, first inequality (integer form): if projection `i` scores no worse than `j`, then
`(vᵢAⱼ)²(13vᵢ+250Δᵢ)/vᵢ ≤ Yⱼ(13Yⱼ+250h)`, i.e. `scoreᵢ · Aⱼ² ≤ wtⱼ`. -/
theorem first_ineq (i j : Fin 3) (hij : score a b c d i ≤ score a b c d j) :
    score a b c d i * A a b c d j ^ 2 ≤ wt a b c d j := by
  rw [← score_mul a b c d j]; exact Nat.mul_le_mul_right _ hij

/-- Every equality has a projection of minimal score. -/
theorem exists_min : ∃ i : Fin 3, ∀ j, score a b c d i ≤ score a b c d j := by
  set f := score a b c d
  by_cases h01 : f 0 ≤ f 1
  · by_cases h02 : f 0 ≤ f 2
    · exact ⟨0, fun j => by fin_cases j <;> simp <;> omega⟩
    · exact ⟨2, fun j => by fin_cases j <;> simp <;> omega⟩
  · by_cases h12 : f 1 ≤ f 2
    · exact ⟨1, fun j => by fin_cases j <;> simp <;> omega⟩
    · exact ⟨2, fun j => by fin_cases j <;> simp <;> omega⟩

section prim
variable {a b c d}
variable (hb : 0 < b) (hbd : b < d) (hdc : d ≤ c) (hca : c < a)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3)
    (hprim : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → p ∣ c → p ∣ d → False)
include hb hbd hdc hca heq hprim

lemma A_prod : A a b c d 0 * A a b c d 1 * A a b c d 2 = hgap a b c d :=
  Ta7G.gcd_product a b c d hb hbd hdc hca heq hprim

/-- Page 4, product of the scores (integer form):
`score₀ score₁ score₂ · h = Φ · wt₀ wt₁ wt₂ / h` … written without division as
`score₀ score₁ score₂ · h² = (wt₀ wt₁ wt₂)` and `wt₀wt₁wt₂ = h·Φ·Π(13Yᵢ+250h)`. -/
theorem score_prod :
    score a b c d 0 * score a b c d 1 * score a b c d 2 * hgap a b c d ^ 2
      = wt a b c d 0 * wt a b c d 1 * wt a b c d 2 := by
  rw [← score_mul a b c d 0, ← score_mul a b c d 1, ← score_mul a b c d 2,
    ← A_prod hb hbd hdc hca heq hprim]
  ring

/-- Page 4, second inequality (integer form): the minimal score satisfies
`score³ · h² ≤ wt₀ wt₁ wt₂`. -/
theorem min_cube (i : Fin 3) (hi : ∀ j, score a b c d i ≤ score a b c d j) :
    score a b c d i ^ 3 * hgap a b c d ^ 2 ≤ wt a b c d 0 * wt a b c d 1 * wt a b c d 2 := by
  rw [← score_prod hb hbd hdc hca heq hprim]
  apply Nat.mul_le_mul_right
  calc score a b c d i ^ 3 = score a b c d i * score a b c d i * score a b c d i := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (hi 0) (hi 1)) (hi 2)

/-- `v₀v₁v₂ = Φ` restated with these definitions. -/
theorem v_prod (k : ℕ) (hk : hgap a b c d = 3 * k) :
    v a b c d 0 * v a b c d 1 * v a b c d 2 = a ^ 2 + 3 * a * k + 3 * k ^ 2 :=
  Ta7G.v_product a b c d k hb hbd hdc hca heq hprim hk

omit hprim in
/-- `h > 0` and every `vᵢ, Aᵢ > 0`. -/
lemma pos_facts (i : Fin 3) : 0 < hgap a b c d ∧ 0 < A a b c d i ∧ 0 < v a b c d i := by
  have hlt := Ta7.sum_lt_of_eq hbd hdc hca heq
  have hh : 0 < hgap a b c d := by unfold hgap; omega
  have hY : 0 < Y b c d i := by fin_cases i <;> simp [Y] <;> omega
  have hA : 0 < A a b c d i := Nat.gcd_pos_of_pos_right _ hh
  refine ⟨hh, hA, ?_⟩
  exact Nat.div_pos (Nat.le_of_dvd hY (Nat.gcd_dvd_left _ _)) hA

/-- Combining the page-4 inequalities: for the minimizing projection, the row value `v` and gap
`Δ` satisfy `(v(13v+250Δ))³ · h² ≤ Π Yⱼ(13Yⱼ+250h)`, and for each other `j`,
`v(13v+250Δ) · Aⱼ² ≤ Yⱼ(13Yⱼ+250h)`. -/
theorem page4 : ∃ i : Fin 3,
    score a b c d i ^ 3 * hgap a b c d ^ 2 ≤ wt a b c d 0 * wt a b c d 1 * wt a b c d 2 ∧
    ∀ j, score a b c d i * A a b c d j ^ 2 ≤ wt a b c d j := by
  obtain ⟨i, hi⟩ := exists_min a b c d
  exact ⟨i, min_cube hb hbd hdc hca heq hprim i hi, fun j => first_ineq a b c d i j (hi j)⟩

end prim
end Ta7C
