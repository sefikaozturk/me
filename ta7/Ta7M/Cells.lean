import Ta7M.Core.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
/-!
# Cells: refining each sixth into 128 parts

The cell of a normalized difference `t = y/X` is `⌊768 t⌋`, computed with integers as the largest
`k ≤ 767` with `k³n ≤ (768y)³`. Its sixth (`bin` on page 1) is `cell / 128`.
-/
namespace Ta7Cell

def cell (n y : ℕ) : ℕ := Nat.findGreatest (fun k => k ^ 3 * n ≤ (768 * y) ^ 3) 767

lemma cell_le (n y : ℕ) : cell n y ≤ 767 := Nat.findGreatest_le _

lemma cell_spec (n y : ℕ) : cell n y ^ 3 * n ≤ (768 * y) ^ 3 :=
  Nat.findGreatest_spec (P := fun k => k ^ 3 * n ≤ (768 * y) ^ 3) (Nat.zero_le 767) (by simp)

lemma cell_next {n y : ℕ} (hy : y ^ 3 < n) : (768 * y) ^ 3 < (cell n y + 1) ^ 3 * n := by
  by_cases h : cell n y < 767
  · have := Nat.findGreatest_is_greatest (P := fun k => k ^ 3 * n ≤ (768 * y) ^ 3)
      (Nat.lt_succ_self (cell n y)) h
    simpa using this
  · have h' : cell n y = 767 := le_antisymm (cell_le n y) (not_lt.mp h)
    rw [h']
    have : (768 * y) ^ 3 = 768 ^ 3 * y ^ 3 := by ring
    rw [this]; norm_num; omega

lemma le_cell {n y k : ℕ} (hk : k ≤ 767) (h : k ^ 3 * n ≤ (768 * y) ^ 3) : k ≤ cell n y :=
  Nat.le_findGreatest (P := fun k => k ^ 3 * n ≤ (768 * y) ^ 3) hk h

lemma count_blocks (k : ℕ) (hk : k ≤ 767) :
    ((List.range 5).filter fun j => decide (128 * (j + 1) ≤ k)).length = k / 128 := by
  have hq : k / 128 ≤ 5 := by omega
  obtain ⟨q, hq'⟩ : ∃ q, q = k / 128 := ⟨_, rfl⟩
  have e : ∀ j, (decide (128 * (j + 1) ≤ k)) = decide (j < q) := by
    intro j; simp only [decide_eq_decide]; omega
  simp only [e]
  rw [← hq']
  have hq5 : q ≤ 5 := by omega
  clear e hq' hq hk
  interval_cases q <;> decide

/-- The sixth of a pair is its cell divided by 128. -/
theorem bin_eq (n : ℕ) (p : ℕ × ℕ) :
    Ta7.bin n p = cell n (p.2 - p.1) / 128 := by
  unfold Ta7.bin
  set y := p.2 - p.1
  have key : ∀ j, j < 5 → ((j + 1) ^ 3 * n ≤ (6 * y) ^ 3 ↔ 128 * (j + 1) ≤ cell n y) := by
    intro j hj
    constructor
    · intro h
      apply le_cell (by omega)
      have : (128 * (j + 1)) ^ 3 * n = 128 ^ 3 * ((j + 1) ^ 3 * n) := by ring
      have e2 : (768 * y) ^ 3 = 128 ^ 3 * (6 * y) ^ 3 := by ring
      rw [this, e2]; exact Nat.mul_le_mul_left _ h
    · intro h
      have h1 : (128 * (j + 1)) ^ 3 * n ≤ cell n y ^ 3 * n :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 3)
      have h2 := cell_spec n y
      have : (128 * (j + 1)) ^ 3 * n = 128 ^ 3 * ((j + 1) ^ 3 * n) := by ring
      have e2 : (768 * y) ^ 3 = 128 ^ 3 * (6 * y) ^ 3 := by ring
      rw [this] at h1; rw [e2] at h2
      exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by norm_num)
  have hf : (List.range 5).filter (fun j => decide ((j + 1) ^ 3 * n ≤ (6 * y) ^ 3))
      = (List.range 5).filter (fun j => decide (128 * (j + 1) ≤ cell n y)) := by
    apply List.filter_congr
    intro j hj
    simp only [List.mem_range] at hj
    simp only [decide_eq_decide]; exact key j hj
  rw [hf, count_blocks _ (cell_le n y)]

/-- In an ordered field with `X³ = n`, the cell brackets `y/X`. -/
theorem cell_brackets {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {n y : ℕ} {X : K} (hX : 0 < X) (hX3 : X ^ 3 = n) (hy : y ^ 3 < n) :
    ((cell n y : K) / 768 ≤ y / X) ∧ ((y : K) / X ≤ (cell n y + 1) / 768) := by
  have h1 := cell_spec n y
  have h2 := cell_next hy
  have h1K : ((cell n y : K) * X) ^ 3 ≤ (768 * (y : K)) ^ 3 := by
    rw [show ((cell n y : K) * X) ^ 3 = (cell n y : K) ^ 3 * X ^ 3 by ring, hX3]; exact_mod_cast h1
  have h2K : (768 * (y : K)) ^ 3 < (((cell n y : K) + 1) * X) ^ 3 := by
    rw [show (((cell n y : K) + 1) * X) ^ 3 = ((cell n y : K) + 1) ^ 3 * X ^ 3 by ring, hX3]
    exact_mod_cast h2
  have p1 : (0 : K) ≤ 768 * y := by positivity
  have p2 : (0 : K) ≤ ((cell n y : K) + 1) * X := by positivity
  have h1' : (cell n y : K) * X ≤ 768 * y := (pow_le_pow_iff_left₀ (by positivity) p1 (by norm_num)).mp h1K
  have h2' : 768 * (y : K) < ((cell n y : K) + 1) * X := (pow_lt_pow_iff_left₀ p1 p2 (by norm_num)).mp h2K
  constructor
  · rw [div_le_div_iff₀ (by norm_num) hX]; linarith
  · rw [div_le_div_iff₀ hX (by norm_num)]; linarith

end Ta7Cell
