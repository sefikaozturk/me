import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Abs
/-!
# Page 14: deciding a small square from a reduced basis

Most of the search proves that a small square `|x|,|y| ≤ ℓ` holds no nonzero point of a lattice
of index `H`. Untrusted code computes a Lagrange-reduced basis `b₁ = (a,b)`, `b₂ = (c,d)`; the
checker only verifies `|det| = H`, `|b₁|² ≤ |b₂|²` and `2|b₁·b₂| ≤ |b₁|²`.

* `reduced_shortest`: then `b₁` is a shortest nonzero lattice vector.
* `square_points`: if moreover `2ℓ² < H`, every nonzero lattice point in the square is a
  multiple of `b₁`. In particular, if `b₁` itself is outside the square, the square is empty.

This replaces enumeration by a constant-time test after reduction, the role of Astra's
Euclidean shortcuts on pages 13–14.
-/
namespace Ta7Q

lemma key_ineq (m n : ℤ) (h : m ≠ 0 ∨ n ≠ 0) : 1 ≤ m ^ 2 - |m * n| + n ^ 2 := by
  rcases le_total |m| |n| with hmn | hmn
  · have hn : 1 ≤ |n| := by
      rcases h with h | h
      · exact le_trans (Int.one_le_abs h) hmn
      · exact Int.one_le_abs h
    have e1 : |m * n| = |m| * |n| := abs_mul m n
    have e2 : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    have e3 : n ^ 2 = |n| ^ 2 := (sq_abs n).symm
    rw [e1, e2, e3]
    nlinarith [abs_nonneg m]
  · have hm : 1 ≤ |m| := by
      rcases h with h | h
      · exact Int.one_le_abs h
      · exact le_trans (Int.one_le_abs h) hmn
    have e1 : |m * n| = |m| * |n| := abs_mul m n
    have e2 : m ^ 2 = |m| ^ 2 := (sq_abs m).symm
    have e3 : n ^ 2 = |n| ^ 2 := (sq_abs n).symm
    rw [e1, e2, e3]
    nlinarith [abs_nonneg n]

/-- A Lagrange-reduced basis: its first vector is shortest. -/
theorem reduced_shortest {a b c d : ℤ} (h1 : a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2)
    (h2 : 2 * |a * c + b * d| ≤ a ^ 2 + b ^ 2) (m n : ℤ) (hmn : m ≠ 0 ∨ n ≠ 0) :
    a ^ 2 + b ^ 2 ≤ (m * a + n * c) ^ 2 + (m * b + n * d) ^ 2 := by
  have k := key_ineq m n hmn
  set N1 := a ^ 2 + b ^ 2
  set D := a * c + b * d
  have e : (m * a + n * c) ^ 2 + (m * b + n * d) ^ 2
      = m ^ 2 * N1 + 2 * (m * n) * D + n ^ 2 * (c ^ 2 + d ^ 2) := by simp only [N1, D]; ring
  rw [e]
  have hN1 : 0 ≤ N1 := by positivity
  have hD : -(|m * n| * N1) ≤ 2 * (m * n) * D := by
    have h3 : |2 * (m * n) * D| ≤ |m * n| * N1 := by
      rw [show 2 * (m * n) * D = (m * n) * (2 * D) by ring, abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [abs_mul]; simpa using h2
    linarith [neg_abs_le (2 * (m * n) * D)]
  have hn2 : n ^ 2 * N1 ≤ n ^ 2 * (c ^ 2 + d ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg n)
  nlinarith

/-- Small squares: with `2ℓ² < H`, a nonzero lattice point in the square is a multiple of `b₁`. -/
theorem square_points {a b c d m n ℓ H : ℤ} (hdet : |a * d - b * c| = H) (hH : 2 * ℓ ^ 2 < H)
    (h1 : a ^ 2 + b ^ 2 ≤ c ^ 2 + d ^ 2) (h2 : 2 * |a * c + b * d| ≤ a ^ 2 + b ^ 2)
    (hx : |m * a + n * c| ≤ ℓ) (hy : |m * b + n * d| ≤ ℓ) (hmn : m ≠ 0 ∨ n ≠ 0) : n = 0 := by
  set x := m * a + n * c
  set y := m * b + n * d
  have hs := reduced_shortest h1 h2 m n hmn
  -- |det(b₁, p)| = |n| H
  have hdp : a * y - b * x = n * (a * d - b * c) := by simp only [x, y]; ring
  have hx2 : x ^ 2 ≤ ℓ ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) hx 2
  have hy2 : y ^ 2 ≤ ℓ ^ 2 := by rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  -- Cauchy–Schwarz: det² ≤ |b₁|²|p|² ≤ |p|⁴ ≤ (2ℓ²)²
  have cs : (a * y - b * x) ^ 2 ≤ (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
    nlinarith [sq_nonneg (a * x + b * y)]
  have hp : x ^ 2 + y ^ 2 ≤ 2 * ℓ ^ 2 := by linarith
  have hb : a ^ 2 + b ^ 2 ≤ 2 * ℓ ^ 2 := le_trans hs hp
  have hdet2 : (a * y - b * x) ^ 2 ≤ (2 * ℓ ^ 2) ^ 2 := by
    have := mul_le_mul hb hp (by positivity) (by positivity : (0:ℤ) ≤ 2 * ℓ ^ 2)
    nlinarith
  by_contra hn
  have hn1 : 1 ≤ |n| := Int.one_le_abs hn
  have hH0 : 0 ≤ H := le_trans (by positivity) hH
  have : H ^ 2 ≤ (a * y - b * x) ^ 2 := by
    rw [hdp, mul_pow, ← sq_abs (a * d - b * c), hdet, ← sq_abs n]
    have h1n : 1 ≤ |n| ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1n (sq_nonneg H)]
  have hl : 0 ≤ 2 * ℓ ^ 2 := by positivity
  nlinarith

end Ta7Q
