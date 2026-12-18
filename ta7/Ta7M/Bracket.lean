import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
# Page 10: bracketing the normalized sum by integer arithmetic

For a pair `c ≥ d` with `c³+d³ = n`, put `x = c+d`, `y = c-d`. Then `x³ + 3xy² = 4n`;
with `X = n^{1/3}` the normalized sum `S = x/X` and difference `t = y/X` satisfy `S³+3St² = 4`.

The checker never computes cube roots. A statement `t ≤ L` with `L = ℓ/D` is the integer
inequality `(Dy)³ ≤ ℓ³n`, and `S ≥ r/D` is `r³n ≤ (Dx)³`. The two lemmas below turn a rational
bound on `t` and a rational point on the correct side of the curve `S³+3St² = 4` into a
rational bound on `S`. These are the only facts about `S` the bound table needs.
-/
namespace Ta7B

lemma cube_identity (c d : ℤ) :
    (c + d) ^ 3 + 3 * (c + d) * (c - d) ^ 2 = 4 * (c ^ 3 + d ^ 3) := by ring

lemma lt_of_cube_lt {a b : ℕ} (h : a ^ 3 < b ^ 3) : a < b := by
  by_contra hc; push Not at hc
  exact absurd h (not_lt.mpr (Nat.pow_le_pow_left hc 3))

lemma le_of_cube_le {a b : ℕ} (h : a ^ 3 ≤ b ^ 3) : a ≤ b := by
  by_contra hc; push Not at hc
  exact absurd h (not_le.mpr (Nat.pow_lt_pow_left hc (by norm_num)))

/-- Lower bound on the normalized sum. If `t ≤ ℓ/D` and `r/D` lies on or below the curve at
`ℓ/D` (`r³ + 3rℓ² ≤ 4D³`), then `S ≥ r/D`. -/
theorem sum_lower (x y n D r ℓ : ℕ) (hc : x ^ 3 + 3 * x * y ^ 2 = 4 * n)
    (ht : (D * y) ^ 3 ≤ ℓ ^ 3 * n) (hq : r ^ 3 + 3 * r * ℓ ^ 2 ≤ 4 * D ^ 3) :
    r ^ 3 * n ≤ (D * x) ^ 3 := by
  by_contra hcon
  push Not at hcon
  -- (Dx)·(Dy)² ≤ r ℓ² n
  have hmix : D * x * (D * y) ^ 2 ≤ r * ℓ ^ 2 * n := by
    apply le_of_cube_le
    have e1 : (D * x * (D * y) ^ 2) ^ 3 = (D * x) ^ 3 * ((D * y) ^ 3) ^ 2 := by ring
    have e2 : (r * ℓ ^ 2 * n) ^ 3 = (r ^ 3 * n) * (ℓ ^ 3 * n) ^ 2 := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul hcon.le (Nat.pow_le_pow_left ht 2)
  have : D ^ 3 * (4 * n) < 4 * D ^ 3 * n := by
    calc D ^ 3 * (4 * n) = (D * x) ^ 3 + 3 * (D * x * (D * y) ^ 2) := by rw [← hc]; ring
      _ < r ^ 3 * n + 3 * (r * ℓ ^ 2 * n) := by omega
      _ = (r ^ 3 + 3 * r * ℓ ^ 2) * n := by ring
      _ ≤ 4 * D ^ 3 * n := Nat.mul_le_mul_right _ hq
  have e : D ^ 3 * (4 * n) = 4 * D ^ 3 * n := by ring
  omega

/-- Upper bound on the normalized sum. If `t ≥ ℓ/D` and `r/D` lies on or above the curve at
`ℓ/D` (`r³ + 3rℓ² ≥ 4D³`), then `S ≤ r/D`. -/
theorem sum_upper (x y n D r ℓ : ℕ) (hc : x ^ 3 + 3 * x * y ^ 2 = 4 * n)
    (ht : ℓ ^ 3 * n ≤ (D * y) ^ 3) (hq : 4 * D ^ 3 ≤ r ^ 3 + 3 * r * ℓ ^ 2) :
    (D * x) ^ 3 ≤ r ^ 3 * n := by
  by_contra hcon
  push Not at hcon
  have hmix : r * ℓ ^ 2 * n ≤ D * x * (D * y) ^ 2 := by
    apply le_of_cube_le
    have e1 : (D * x * (D * y) ^ 2) ^ 3 = (D * x) ^ 3 * ((D * y) ^ 3) ^ 2 := by ring
    have e2 : (r * ℓ ^ 2 * n) ^ 3 = (r ^ 3 * n) * (ℓ ^ 3 * n) ^ 2 := by ring
    rw [e1, e2]
    exact Nat.mul_le_mul hcon.le (Nat.pow_le_pow_left ht 2)
  have : 4 * D ^ 3 * n < D ^ 3 * (4 * n) := by
    calc 4 * D ^ 3 * n ≤ (r ^ 3 + 3 * r * ℓ ^ 2) * n := Nat.mul_le_mul_right _ hq
      _ = r ^ 3 * n + 3 * (r * ℓ ^ 2 * n) := by ring
      _ < (D * x) ^ 3 + 3 * (D * x * (D * y) ^ 2) := by omega
      _ = D ^ 3 * (4 * n) := by rw [← hc]; ring
  have e : D ^ 3 * (4 * n) = 4 * D ^ 3 * n := by ring
  omega

/-- The bin test of page 1 in the same form: `t < j/6` iff `(6y)³ < j³n`. Two pairs of one
equality lie in bin `j` exactly when both satisfy `j³n ≤ (6y)³ < (j+1)³n`. Refining a bin into
128 parts gives the rectangles of page 10 with `D = 768`. -/
theorem sum_bounds (c d n D rlo rhi ℓ L : ℕ) (hdc : d ≤ c) (hn : c ^ 3 + d ^ 3 = n)
    (hlo : ℓ ^ 3 * n ≤ (D * (c - d)) ^ 3) (hhi : (D * (c - d)) ^ 3 ≤ L ^ 3 * n)
    (hr1 : rlo ^ 3 + 3 * rlo * L ^ 2 ≤ 4 * D ^ 3) (hr2 : 4 * D ^ 3 ≤ rhi ^ 3 + 3 * rhi * ℓ ^ 2) :
    rlo ^ 3 * n ≤ (D * (c + d)) ^ 3 ∧ (D * (c + d)) ^ 3 ≤ rhi ^ 3 * n := by
  have hc : (c + d) ^ 3 + 3 * (c + d) * (c - d) ^ 2 = 4 * n := by
    have := cube_identity c d
    have e : ((c - d : ℕ) : ℤ) = (c : ℤ) - d := Nat.cast_sub hdc
    rw [← hn]; zify; rw [e]; linarith
  exact ⟨sum_lower _ _ _ _ _ _ hc hhi hr1, sum_upper _ _ _ _ _ _ hc hlo hr2⟩

end Ta7B
