import Ta7M.RescaleEnum
import Ta7M.CheckerSound
import Mathlib.Data.List.Dedup
/-!
# Assembly: Ta(7) from the run-time checks

`rescaleOK n`: the complete multiples test for one primitive sum `n`.
`okFn`: the test the row checker applies to each decoded quadruple.
`ta7_of_checks`: if the table check, the area check and every row check return `true`,
then `T` is the seventh taxicab number. What remains is to evaluate those checks.
-/
namespace Ta7F
open Ta7T Ta7K Ta7N Ta7R Ta7P

def rescaleOKL (lim n : ℕ) (hint : List ℕ := []) : Bool :=
  let K0 := icbrt ((lim - 1) / n)
  let X0 := icbrt n
  let Y0 := icbrt (4 * n) + 1
  decide (0 < n) && decide (lim ≤ (K0 + 1) ^ 3 * n) && decide (0 < X0) && decide (X0 ^ 3 ≤ n) &&
    decide (4 * n ≤ Y0 ^ 3) && countOK K0 (triples n K0 X0 Y0 (tsRange (3 * n) (X0 / K0 ^ 2) (3 * Y0 * K0) hint)).dedup

def rescaleOK (n : ℕ) (hint : List ℕ := []) : Bool := rescaleOKL Ta7.T n hint

lemma tripleTest_pos {n lam s : ℕ} {p : ℕ × ℕ} (h : tripleTest n lam s = some p) : 0 < p.1 := by
  unfold tripleTest at h
  simp only at h
  split_ifs at h with h1 h2 h3 h4 h5
  simp only [Option.some.injEq] at h
  rw [← h]; simp only; omega

lemma triples_pos {n K0 X0 Y0 : ℕ} {ts : List ℕ} : ∀ p ∈ triples n K0 X0 Y0 ts, 0 < p.1 := by
  intro p hp
  unfold triples at hp
  simp only [List.mem_flatMap] at hp
  obtain ⟨t, -, δ, -, α, -, hp⟩ := hp
  by_cases hc : (t * α ^ 3 % δ ≠ 0 ∨ (δ = 3) ≠ (α % 3 = 0))
  · rw [if_pos hc] at hp; simp at hp
  · rw [if_neg hc] at hp
    obtain ⟨β, -, hβ⟩ := List.mem_filterMap.mp hp
    split at hβ
    · exact tripleTest_pos hβ
    · simp at hβ

theorem rescale_soundL {lim n : ℕ} {hint : List ℕ} (h : rescaleOKL lim n hint = true) :
    ∀ g, 0 < g → g ^ 3 * n < lim → ¬ Ta7.HasReps (g ^ 3 * n) 7 := by
  unfold rescaleOKL at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hn, hK⟩, hX0⟩, hX⟩, hY⟩, hc⟩ := h
  intro g hg hgT
  apply count_sound n _ _ (fun lam x y ht hl => List.mem_dedup.mpr (mem_triples hn hX0 (by omega) hX hY
    (fun d hd hall hlo hhi => mem_tsRange hint (by omega) hd hall hlo hhi) ht hl)) (fun p hp => triples_pos p (List.mem_dedup.mp hp)) hc g hg
  by_contra hgK
  push Not at hgK
  have : (icbrt ((lim - 1) / n) + 1) ^ 3 * n ≤ g ^ 3 * n :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hgK 3)
  omega

theorem rescale_sound {n : ℕ} {hint : List ℕ} (h : rescaleOK n hint = true) :
    ∀ g, 0 < g → g ^ 3 * n < Ta7.T → ¬ Ta7.HasReps (g ^ 3 * n) 7 := rescale_soundL h

def guard (a b c d : ℕ) : Bool :=
  decide (0 < b) && decide (b < d) && decide (d ≤ c) && decide (c < a) &&
    decide (a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) && decide (a ^ 3 + b ^ 3 < Ta7.T)

def okFn (a b c d : ℕ) : Bool := !(guard a b c d) ||
  rescaleOK (a ^ 3 + b ^ 3) (3 :: (factorList (a + b) ++ factorList (a ^ 2 + b ^ 2 - a * b)))

/-- **Ta(7) from the checks.** -/
theorem ta7_of_checks (tab : Array Ent) (amax VM : ℕ) (hT : tableOK tab = true)
    (hA : areaOK tab amax VM = true) (hrows : ∀ v, v ≤ VM → checkRow tab amax okFn v = true) :
    Ta7.HasReps Ta7.T 7 ∧ ∀ n, n < Ta7.T → ¬ Ta7.HasReps n 7 := by
  apply Ta7.ta7_of_search
  intro a b c d g hP hg hgT
  have hn : a ^ 3 + b ^ 3 < Ta7.T := by
    have : 1 ≤ g ^ 3 := Nat.one_le_pow _ _ hg
    nlinarith
  have hok := search_sound tab amax VM okFn hT hA hrows hP hn
  obtain ⟨hb, hbd, hdc, hca, heq, -, -⟩ := hP
  have hg' : guard a b c d = true := by
    simp only [guard, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨⟨⟨⟨hb, hbd⟩, hdc⟩, hca⟩, heq⟩, hn⟩
  unfold okFn at hok
  rw [hg'] at hok
  simp only [Bool.not_true, Bool.false_or] at hok
  exact rescale_sound hok g hg hgT

end Ta7F
