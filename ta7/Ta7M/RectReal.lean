import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
/-!
# Page 10: interval bounds on one rectangle

Work in any ordered field `K` (later `ℝ`). A primitive equality normalized by `X = n^{1/3}`
gives two points `(x₁,y₁)` (pair `c,d`) and `(x₂,y₂)` (pair `a,b`) on the curve
`x³ + 3xy² = 4`, with `0 ≤ y₁ < y₂`. Here `x` is a normalized sum and `y` a normalized difference.

A rectangle gives rational bounds on `y₁, y₂`, and rational brackets for the sums that are
certified by the curve inequalities alone. From these we derive rational intervals for
* the normalized gap `z = x₁ - x₂ = h/X`,
* the normalized larger sums `X₀ = x₁`, `X₁ = (y₂-y₁+z)/2`, `X₂ = (y₁+y₂+z)/2`,
* the ratios `wⱼ = z/Xⱼ = Δⱼ/vⱼ`, including the secant bound near the diagonal, which comes from
  the exact identity `z(x₁²+x₁x₂+x₂²+3y₁²) = 3x₂(y₁+y₂)(y₂-y₁)`.
-/
namespace Ta7R

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-! ## Brackets for a normalized sum -/

theorem S_lower {x y q t : K} (hx : 0 ≤ x) (hy : 0 ≤ y) (hq : 0 ≤ q)
    (hc : x ^ 3 + 3 * x * y ^ 2 = 4) (hyt : y ≤ t) (hqt : q ^ 3 + 3 * q * t ^ 2 ≤ 4) : q ≤ x := by
  by_contra h
  have h' : x < q := not_le.mp h
  have h1 : x ^ 3 < q ^ 3 := by
    have := pow_lt_pow_left₀ h' hx (by norm_num : (3 : ℕ) ≠ 0); exact this
  have h2 : y ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hy hyt 2
  have h3 : x * y ^ 2 ≤ q * t ^ 2 := mul_le_mul h'.le h2 (sq_nonneg y) hq
  linarith

theorem S_upper {x y q t : K} (hx : 0 ≤ x) (ht : 0 ≤ t) (hq : 0 ≤ q)
    (hc : x ^ 3 + 3 * x * y ^ 2 = 4) (hty : t ≤ y) (hqt : 4 ≤ q ^ 3 + 3 * q * t ^ 2) : x ≤ q := by
  by_contra h
  have h' : q < x := not_le.mp h
  have h1 : q ^ 3 < x ^ 3 := pow_lt_pow_left₀ h' hq (by norm_num)
  have h2 : t ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ ht hty 2
  have h3 : q * t ^ 2 ≤ x * y ^ 2 := mul_le_mul h'.le h2 (sq_nonneg t) hx
  linarith

/-! ## Elementary interval facts -/

/-- `2z/(D+z)` is increasing in `z` and decreasing in `D`: lower bound. -/
lemma frac_lower {z D zl Dh : K} (hzl : 0 ≤ zl) (hz : zl ≤ z) (hD0 : 0 ≤ D) (hD : D ≤ Dh)
    (hpos : 0 < D + z) : 2 * zl / (Dh + zl) ≤ 2 * z / (D + z) := by
  rcases eq_or_lt_of_le (add_nonneg (hD0.trans hD) hzl) with h0 | h0
  · rw [← h0, div_zero]; exact div_nonneg (by linarith) hpos.le
  · rw [div_le_div_iff₀ h0 hpos]
    nlinarith [mul_le_mul hz hD hD0 (hzl.trans hz)]

/-- Upper bound for `2z/(D+z)`. -/
lemma frac_upper {z D zh Dl : K} (hz0 : 0 ≤ z) (hz : z ≤ zh) (hDl : 0 ≤ Dl) (hD : Dl ≤ D)
    (hpos : 0 < D + z) (hpos' : 0 < Dl + zh) : 2 * z / (D + z) ≤ 2 * zh / (Dl + zh) := by
  rw [div_le_div_iff₀ hpos hpos']
  nlinarith [mul_le_mul hz hD hDl (hz0.trans hz)]

/-- `ρ ↦ 2ρ/(1+ρ)` is monotone on `ρ ≥ 0`. -/
lemma f_mono {a b : K} (ha : 0 ≤ a) (hab : a ≤ b) : 2 * a / (1 + a) ≤ 2 * b / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- The secant identity relating the gap to the difference of the `y`'s. -/
theorem secant_identity {x₁ y₁ x₂ y₂ : K} (h1 : x₁ ^ 3 + 3 * x₁ * y₁ ^ 2 = 4)
    (h2 : x₂ ^ 3 + 3 * x₂ * y₂ ^ 2 = 4) :
    (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 3 * y₁ ^ 2) = 3 * x₂ * (y₁ + y₂) * (y₂ - y₁) := by
  have e : (x₁ - x₂) * (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2 + 3 * y₁ ^ 2) - 3 * x₂ * (y₁ + y₂) * (y₂ - y₁)
      = (x₁ ^ 3 + 3 * x₁ * y₁ ^ 2) - (x₂ ^ 3 + 3 * x₂ * y₂ ^ 2) := by ring
  rw [h1, h2] at e; linarith

/-- If `z·D = N·dt` then `2z/(dt+z) = 2(N/D)/(1+N/D)`. -/
lemma secant_form {z D N dt : K} (hD : 0 < D) (hdt : 0 < dt) (hz : 0 < z) (hN : 0 ≤ N)
    (h : z * D = N * dt) : 2 * z / (dt + z) = 2 * (N / D) / (1 + N / D) := by
  have h1 : 1 + N / D = (D + N) / D := by field_simp
  have e2 : 2 * (N / D) / (1 + N / D) = 2 * N / (D + N) := by rw [h1]; field_simp
  rw [e2, div_eq_div_iff (by positivity) (by positivity)]
  have : 2 * z * (D + N) - 2 * N * (dt + z) = 2 * (z * D - N * dt) := by ring
  linarith

/-! ## Rectangles -/

/-- A rectangle with bracket data, all rational. `t₁ ∈ [t1lo,t1hi]`, `t₂ ∈ [t2lo,t2hi]`,
and the claimed brackets for the two normalized sums. -/
structure Rect where
  t1lo : ℚ
  t1hi : ℚ
  t2lo : ℚ
  t2hi : ℚ
  s1lo : ℚ
  s1hi : ℚ
  s2lo : ℚ
  s2hi : ℚ
deriving Repr

namespace Rect
variable (r : Rect)

/-- The bracket certificate, checked by computation. -/
def valid : Bool :=
  decide (0 ≤ r.t1lo) && decide (0 ≤ r.t2lo) && decide (0 < r.s1lo) && decide (0 < r.s2lo) &&
  decide (r.s1lo ^ 3 + 3 * r.s1lo * r.t1hi ^ 2 ≤ 4) && decide (4 ≤ r.s1hi ^ 3 + 3 * r.s1hi * r.t1lo ^ 2) &&
  decide (r.s2lo ^ 3 + 3 * r.s2lo * r.t2hi ^ 2 ≤ 4) && decide (4 ≤ r.s2hi ^ 3 + 3 * r.s2hi * r.t2lo ^ 2)

def zlo : ℚ := max 0 (r.s1lo - r.s2hi)
def zhi : ℚ := r.s1hi - r.s2lo
def dtlo : ℚ := max 0 (r.t2lo - r.t1hi)
def dthi : ℚ := r.t2hi - r.t1lo
def stlo : ℚ := r.t1lo + r.t2lo
def sthi : ℚ := r.t1hi + r.t2hi

/-- Normalized larger root sums `X₀ = x₁`, `X₁ = (dt+z)/2`, `X₂ = (st+z)/2`. -/
def Xlo : Fin 3 → ℚ
  | 0 => r.s1lo
  | 1 => (r.dtlo + r.zlo) / 2
  | 2 => (r.stlo + r.zlo) / 2
def Xhi : Fin 3 → ℚ
  | 0 => r.s1hi
  | 1 => (r.dthi + r.zhi) / 2
  | 2 => (r.sthi + r.zhi) / 2

def rholo : ℚ := 3 * r.s2lo * (r.t1lo + r.t2lo) /
  (r.s1hi ^ 2 + r.s1hi * r.s2hi + r.s2hi ^ 2 + 3 * r.t1hi ^ 2)
def rhohi : ℚ := 3 * r.s2hi * (r.t1hi + r.t2hi) /
  (r.s1lo ^ 2 + r.s1lo * r.s2lo + r.s2lo ^ 2 + 3 * r.t1lo ^ 2)

/-- Safe upper bound for `2z/(D+z)`. -/
def fracUp (zh Dl : ℚ) : ℚ := if 0 < Dl + zh then min 1 (2 * zh / (Dl + zh)) else 1

def wlo : Fin 3 → ℚ
  | 0 => r.zlo / r.s1hi
  | 1 => max (2 * r.rholo / (1 + r.rholo)) (2 * r.zlo / (r.dthi + r.zlo))
  | 2 => 2 * r.zlo / (r.sthi + r.zlo)
def whi : Fin 3 → ℚ
  | 0 => min 1 (r.zhi / r.s1lo)
  | 1 => min (min 1 (2 * r.rhohi / (1 + r.rhohi))) (fracUp r.zhi r.dtlo)
  | 2 => min (min (min 1 (2 * r.rhohi / (1 + r.rhohi))) (fracUp r.zhi r.dtlo)) (fracUp r.zhi r.stlo)

/-- Bounds for `a/X = (x₂+y₂)/2`. -/
def alo : ℚ := (r.s2lo + r.t2lo) / 2
def ahi : ℚ := (r.s2hi + r.t2hi) / 2

/-- Page-4 constants of a rectangle: `(vAⱼ)² ≤ X² Qf i j`, `v⁶ ≤ X⁴ Qv i`. -/
def Qf (i j : Fin 3) : ℚ := r.Xhi j ^ 2 * (13 + 250 * r.whi j) / (13 + 250 * r.wlo i)
def Phihi : ℚ := r.ahi ^ 2 + r.ahi * r.zhi + r.zhi ^ 2 / 3
def Qv (i : Fin 3) : ℚ :=
  r.Phihi ^ 2 * ((13 + 250 * r.whi (i + 1)) * (13 + 250 * r.whi (i + 2))) / (13 + 250 * r.wlo i) ^ 2

end Rect

/-- A normalized primitive equality: two curve points with `0 ≤ y₁ < y₂` and positive sums. -/
structure NPoint (K : Type*) [Field K] [LinearOrder K] [IsStrictOrderedRing K] where
  x1 : K
  y1 : K
  x2 : K
  y2 : K
  c1 : x1 ^ 3 + 3 * x1 * y1 ^ 2 = 4
  c2 : x2 ^ 3 + 3 * x2 * y2 ^ 2 = 4
  hx1 : 0 < x1
  hx2 : 0 < x2
  hy1 : 0 ≤ y1
  hy12 : y1 < y2

namespace NPoint
variable (p : NPoint K)

def z : K := p.x1 - p.x2
def X : Fin 3 → K
  | 0 => p.x1
  | 1 => (p.y2 - p.y1 + p.z) / 2
  | 2 => (p.y1 + p.y2 + p.z) / 2
def w (j : Fin 3) : K := p.z / p.X j

def InRect (r : Rect) : Prop :=
  (r.t1lo : K) ≤ p.y1 ∧ p.y1 ≤ r.t1hi ∧ (r.t2lo : K) ≤ p.y2 ∧ p.y2 ≤ r.t2hi

/-- `x₁ > x₂`: the pair with the smaller difference has the larger sum. -/
lemma x2_lt_x1 : p.x2 < p.x1 := by
  by_contra h
  have h' : p.x1 ≤ p.x2 := not_lt.mp h
  have hy2 : 0 < p.y2 := lt_of_le_of_lt p.hy1 p.hy12
  have e1 : p.x1 ^ 3 ≤ p.x2 ^ 3 := pow_le_pow_left₀ p.hx1.le h' 3
  have e2 : p.y1 ^ 2 < p.y2 ^ 2 := pow_lt_pow_left₀ p.hy12 p.hy1 (by norm_num)
  have e3 : p.x1 * p.y1 ^ 2 < p.x2 * p.y2 ^ 2 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right h' (sq_nonneg _)) (mul_lt_mul_of_pos_left e2 p.hx2)
  have := p.c1; have := p.c2; linarith

lemma z_pos : 0 < p.z := by unfold z; linarith [p.x2_lt_x1]

lemma X_pos (j : Fin 3) : 0 < p.X j := by
  have := p.z_pos; have := p.hy12; have := p.hy1
  fin_cases j <;> simp [X] <;> first | exact p.hx1 | linarith

/-- `z < Xⱼ`, i.e. `wⱼ < 1` (since `Δⱼ < vⱼ`). -/
lemma z_lt_X (j : Fin 3) : p.z < p.X j := by
  have hdiff := p.hy12
  have hz := p.z_pos
  -- `z < y₂ - y₁` because `x₁ + y₁ < x₂ + y₂`, i.e. `2c < 2a` after scaling
  have key : p.x1 + p.y1 < p.x2 + p.y2 := by
    -- (x+y)/2 is the larger root of the pair; it is strictly larger for the second pair.
    -- From the curve: with u = (x+y)/2, v' = (x-y)/2, u³+v'³ = 1.
    have e1 : ((p.x1 + p.y1) / 2) ^ 3 + ((p.x1 - p.y1) / 2) ^ 3 = 1 := by
      have e : ((p.x1 + p.y1) / 2) ^ 3 + ((p.x1 - p.y1) / 2) ^ 3
          = (p.x1 ^ 3 + 3 * p.x1 * p.y1 ^ 2) / 4 := by ring
      rw [e, p.c1]; norm_num
    have e2 : ((p.x2 + p.y2) / 2) ^ 3 + ((p.x2 - p.y2) / 2) ^ 3 = 1 := by
      have e : ((p.x2 + p.y2) / 2) ^ 3 + ((p.x2 - p.y2) / 2) ^ 3
          = (p.x2 ^ 3 + 3 * p.x2 * p.y2 ^ 2) / 4 := by ring
      rw [e, p.c2]; norm_num
    by_contra hc
    have hc' : p.x2 + p.y2 ≤ p.x1 + p.y1 := not_lt.mp hc
    -- then x₂ - y₂ < x₁ - y₁ as well, so both cubes are smaller: contradiction unless equal
    have hlt : p.x2 - p.y2 < p.x1 - p.y1 := by have := p.x2_lt_x1; linarith
    have hm : p.x2 - p.y2 < p.x1 - p.y1 := hlt
    have hpos : 0 ≤ (p.x2 + p.y2) / 2 := by have := p.hx2; have := p.hy1; linarith
    have q1 : ((p.x2 + p.y2) / 2) ^ 3 ≤ ((p.x1 + p.y1) / 2) ^ 3 :=
      pow_le_pow_left₀ hpos (by linarith) 3
    have q2 : ((p.x2 - p.y2) / 2) ^ 3 < ((p.x1 - p.y1) / 2) ^ 3 := by
      have : (p.x2 - p.y2) / 2 < (p.x1 - p.y1) / 2 := by linarith
      exact Odd.strictMono_pow (by decide : Odd 3) this
    linarith
  have key2 : p.x1 - p.y1 < p.x2 + p.y2 := by have := p.hy1; linarith
  have := p.hx2
  fin_cases j <;> simp [X, z] <;> unfold z at hz <;> linarith

lemma w_pos (j : Fin 3) : 0 < p.w j := div_pos p.z_pos (p.X_pos j)
lemma w_lt_one (j : Fin 3) : p.w j < 1 := (div_lt_one (p.X_pos j)).mpr (p.z_lt_X j)

/-- The secant form of `w₁`: `w₁ = 2ρ/(1+ρ)` with `ρ = 3x₂(y₁+y₂)/(x₁²+x₁x₂+x₂²+3y₁²)`. -/
lemma w1_secant : p.w 1 = 2 * (3 * p.x2 * (p.y1 + p.y2) / (p.x1 ^ 2 + p.x1 * p.x2 + p.x2 ^ 2 + 3 * p.y1 ^ 2)) /
    (1 + 3 * p.x2 * (p.y1 + p.y2) / (p.x1 ^ 2 + p.x1 * p.x2 + p.x2 ^ 2 + 3 * p.y1 ^ 2)) := by
  have hx1 := p.hx1; have hx2 := p.hx2; have hy1 := p.hy1; have hy12 := p.hy12
  have hD : 0 < p.x1 ^ 2 + p.x1 * p.x2 + p.x2 ^ 2 + 3 * p.y1 ^ 2 := by positivity
  have hdt : 0 < p.y2 - p.y1 := by linarith
  have hN : 0 ≤ 3 * p.x2 * (p.y1 + p.y2) := by
    apply mul_nonneg (by linarith) (by linarith)
  have e : p.w 1 = 2 * p.z / ((p.y2 - p.y1) + p.z) := by
    simp only [w, X]; field_simp
  rw [e]
  exact secant_form hD hdt p.z_pos hN (by unfold z; exact secant_identity p.c1 p.c2)


section bounds
variable {p} {r : Rect}

lemma valid_facts (hv : r.valid = true) :
    0 ≤ r.t1lo ∧ 0 ≤ r.t2lo ∧ 0 < r.s1lo ∧ 0 < r.s2lo ∧
    r.s1lo ^ 3 + 3 * r.s1lo * r.t1hi ^ 2 ≤ 4 ∧ 4 ≤ r.s1hi ^ 3 + 3 * r.s1hi * r.t1lo ^ 2 ∧
    r.s2lo ^ 3 + 3 * r.s2lo * r.t2hi ^ 2 ≤ 4 ∧ 4 ≤ r.s2hi ^ 3 + 3 * r.s2hi * r.t2lo ^ 2 := by
  simp only [Rect.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
  tauto

/-- The sums lie in their brackets. -/
theorem sums_in (hv : r.valid = true) (hin : p.InRect r) :
    (r.s1lo : K) ≤ p.x1 ∧ p.x1 ≤ r.s1hi ∧ (r.s2lo : K) ≤ p.x2 ∧ p.x2 ≤ r.s2hi := by
  obtain ⟨h0, h0', h1, h2, h3, h4, h5, h6⟩ := valid_facts hv
  obtain ⟨i1, i2, i3, i4⟩ := hin
  have hy2 : 0 ≤ p.y2 := (p.hy1.trans p.hy12.le)
  have q1 : (0 : K) ≤ r.t1lo := by exact_mod_cast h0
  have q2 : (0 : K) ≤ r.t2lo := by exact_mod_cast h0'
  have q3 : (0 : K) < r.s1lo := by exact_mod_cast h1
  have q4 : (0 : K) < r.s2lo := by exact_mod_cast h2
  have q5 : (r.s1lo : K) ^ 3 + 3 * r.s1lo * r.t1hi ^ 2 ≤ 4 := by exact_mod_cast h3
  have q6 : (4 : K) ≤ r.s1hi ^ 3 + 3 * r.s1hi * r.t1lo ^ 2 := by exact_mod_cast h4
  have q7 : (r.s2lo : K) ^ 3 + 3 * r.s2lo * r.t2hi ^ 2 ≤ 4 := by exact_mod_cast h5
  have q8 : (4 : K) ≤ r.s2hi ^ 3 + 3 * r.s2hi * r.t2lo ^ 2 := by exact_mod_cast h6
  have a1 := S_lower p.hx1.le p.hy1 q3.le p.c1 i2 q5
  have a3 := S_lower p.hx2.le hy2 q4.le p.c2 i4 q7
  -- upper brackets: `s_hi ≥ 0` follows from `4 ≤ s_hi³ + 3 s_hi t²`
  have s1hi0 : (0 : K) ≤ r.s1hi := by
    by_contra hc; have hc' : (r.s1hi : K) < 0 := not_le.mp hc
    nlinarith [sq_nonneg (r.t1lo : K), sq_nonneg (r.s1hi : K)]
  have s2hi0 : (0 : K) ≤ r.s2hi := by
    by_contra hc; have hc' : (r.s2hi : K) < 0 := not_le.mp hc
    nlinarith [sq_nonneg (r.t2lo : K), sq_nonneg (r.s2hi : K)]
  have a2 := S_upper p.hx1.le q1 s1hi0 p.c1 i1 q6
  have a4 := S_upper p.hx2.le q2 s2hi0 p.c2 i3 q8
  exact ⟨a1, a2, a3, a4⟩

theorem z_in (hv : r.valid = true) (hin : p.InRect r) :
    (r.zlo : K) ≤ p.z ∧ p.z ≤ r.zhi := by
  obtain ⟨a1, a2, a3, a4⟩ := sums_in hv hin
  have hz := p.z_pos
  constructor
  · simp only [Rect.zlo, Rat.cast_max, Rat.cast_zero, Rat.cast_sub]
    exact max_le hz.le (by unfold z; linarith)
  · simp only [Rect.zhi, Rat.cast_sub]; unfold z; linarith

theorem X_in (hv : r.valid = true) (hin : p.InRect r) (j : Fin 3) :
    (r.Xlo j : K) ≤ p.X j ∧ p.X j ≤ r.Xhi j := by
  obtain ⟨a1, a2, a3, a4⟩ := sums_in hv hin
  obtain ⟨z1, z2⟩ := z_in hv hin
  obtain ⟨i1, i2, i3, i4⟩ := hin
  have hd := p.hy12
  fin_cases j
  · exact ⟨a1, a2⟩
  · simp only [Rect.Xlo, Rect.Xhi, Rect.dtlo, Rect.dthi, X, Rat.cast_div, Rat.cast_add,
      Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_ofNat]
    constructor
    · have : (max 0 ((r.t2lo : K) - r.t1hi)) ≤ p.y2 - p.y1 := max_le (by linarith) (by linarith)
      linarith
    · linarith
  · simp only [Rect.Xlo, Rect.Xhi, Rect.stlo, Rect.sthi, X, Rat.cast_div, Rat.cast_add,
      Rat.cast_ofNat]
    constructor <;> linarith

/-- Bounds on the secant ratio `ρ`. -/
theorem rho_in (hv : r.valid = true) (hin : p.InRect r) :
    let ρ := 3 * p.x2 * (p.y1 + p.y2) / (p.x1 ^ 2 + p.x1 * p.x2 + p.x2 ^ 2 + 3 * p.y1 ^ 2)
    (r.rholo : K) ≤ ρ ∧ ρ ≤ r.rhohi := by
  intro ρ
  obtain ⟨a1, a2, a3, a4⟩ := sums_in hv hin
  obtain ⟨h0, h0', h1, h2, -, -, -, -⟩ := valid_facts hv
  obtain ⟨i1, i2, i3, i4⟩ := hin
  have q1 : (0 : K) ≤ r.t1lo := by exact_mod_cast h0
  have q2 : (0 : K) ≤ r.t2lo := by exact_mod_cast h0'
  have q3 : (0 : K) < r.s1lo := by exact_mod_cast h1
  have q4 : (0 : K) < r.s2lo := by exact_mod_cast h2
  have hx1 := p.hx1; have hx2 := p.hx2; have hy1 := p.hy1; have hy12 := p.hy12
  have hD : 0 < p.x1 ^ 2 + p.x1 * p.x2 + p.x2 ^ 2 + 3 * p.y1 ^ 2 := by positivity
  set D := p.x1 ^ 2 + p.x1 * p.x2 + p.x2 ^ 2 + 3 * p.y1 ^ 2 with hDdef
  set N := 3 * p.x2 * (p.y1 + p.y2) with hNdef
  -- numerator and denominator brackets
  have Nlo : 3 * (r.s2lo : K) * (r.t1lo + r.t2lo) ≤ N := by
    rw [hNdef]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have Nhi : N ≤ 3 * (r.s2hi : K) * (r.t1hi + r.t2hi) := by
    rw [hNdef]; apply mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
  have sq_mono : ∀ a b : K, 0 ≤ a → a ≤ b → a ^ 2 ≤ b ^ 2 := fun a b ha hab => pow_le_pow_left₀ ha hab 2
  have Dlo : (r.s1lo : K) ^ 2 + r.s1lo * r.s2lo + r.s2lo ^ 2 + 3 * r.t1lo ^ 2 ≤ D := by
    rw [hDdef]
    have := sq_mono _ _ q3.le a1; have := sq_mono _ _ q4.le a3; have := sq_mono _ _ q1 i1
    have := mul_le_mul a1 a3 q4.le hx1.le
    linarith
  have Dhi : D ≤ (r.s1hi : K) ^ 2 + r.s1hi * r.s2hi + r.s2hi ^ 2 + 3 * r.t1hi ^ 2 := by
    rw [hDdef]
    have := sq_mono _ _ hx1.le a2; have := sq_mono _ _ hx2.le a4; have := sq_mono _ _ hy1 i2
    have := mul_le_mul a2 a4 hx2.le (q3.le.trans a1 |>.trans a2)
    linarith
  have Dlo0 : 0 < (r.s1lo : K) ^ 2 + r.s1lo * r.s2lo + r.s2lo ^ 2 + 3 * r.t1lo ^ 2 := by positivity
  have Nlo0 : 0 ≤ 3 * (r.s2lo : K) * (r.t1lo + r.t2lo) := by positivity
  constructor
  · simp only [Rect.rholo]; push_cast
    calc 3 * (r.s2lo : K) * (r.t1lo + r.t2lo) / (r.s1hi ^ 2 + r.s1hi * r.s2hi + r.s2hi ^ 2 + 3 * r.t1hi ^ 2)
        ≤ 3 * (r.s2lo : K) * (r.t1lo + r.t2lo) / D := div_le_div_of_nonneg_left Nlo0 hD Dhi
      _ ≤ N / D := div_le_div_of_nonneg_right Nlo hD.le
  · simp only [Rect.rhohi]; push_cast
    calc N / D ≤ 3 * (r.s2hi : K) * (r.t1hi + r.t2hi) / D := div_le_div_of_nonneg_right Nhi hD.le
      _ ≤ 3 * (r.s2hi : K) * (r.t1hi + r.t2hi) / ((r.s1lo : K) ^ 2 + r.s1lo * r.s2lo + r.s2lo ^ 2 + 3 * r.t1lo ^ 2) :=
          div_le_div_of_nonneg_left (by have := Nlo0.trans (Nlo.trans Nhi); exact this) Dlo0 Dlo


lemma w1_eq : p.w 1 = 2 * p.z / ((p.y2 - p.y1) + p.z) := by
  simp only [w, X]; field_simp
lemma w2_eq : p.w 2 = 2 * p.z / ((p.y1 + p.y2) + p.z) := by
  simp only [w, X]; field_simp

lemma rholo_nonneg (hv : r.valid = true) : 0 ≤ r.rholo := by
  obtain ⟨h0, h0', h1, h2, -, -, -, -⟩ := valid_facts hv
  unfold Rect.rholo
  apply div_nonneg (mul_nonneg (mul_nonneg (by norm_num) h2.le) (add_nonneg h0 h0'))
  nlinarith [sq_nonneg (r.s1hi + r.s2hi), sq_nonneg r.s1hi, sq_nonneg r.s2hi, sq_nonneg r.t1hi]

lemma fracUp_ge {z D zh Dl : K} (hz0 : 0 ≤ z) (hz : z ≤ zh) (hDl : 0 ≤ Dl) (hD : Dl ≤ D)
    (hpos : 0 < D + z) (hlt1 : 2 * z / (D + z) ≤ 1) (zq Dq : ℚ) (hzq : (zq : K) = zh) (hDq : (Dq : K) = Dl) :
    2 * z / (D + z) ≤ (Rect.fracUp zq Dq : K) := by
  unfold Rect.fracUp
  split_ifs with h
  · have h' : (0 : K) < Dl + zh := by rw [← hzq, ← hDq]; exact_mod_cast h
    rw [Rat.cast_min, Rat.cast_one]
    refine le_min hlt1 ?_
    push_cast; rw [hzq, hDq]
    exact frac_upper hz0 hz hDl hD hpos h'
  · simpa using hlt1

theorem w_in (hv : r.valid = true) (hin : p.InRect r) (j : Fin 3) :
    (r.wlo j : K) ≤ p.w j ∧ p.w j ≤ r.whi j := by
  obtain ⟨a1, a2, a3, a4⟩ := sums_in hv hin
  obtain ⟨z1, z2⟩ := z_in hv hin
  obtain ⟨h0, h0', h1, h2, -, -, -, -⟩ := valid_facts hv
  obtain ⟨rl, rh⟩ := rho_in hv hin
  have hin' := hin
  obtain ⟨i1, i2, i3, i4⟩ := hin'
  have hz := p.z_pos
  have hx1 := p.hx1; have hy1 := p.hy1; have hy12 := p.hy12
  have q1 : (0 : K) ≤ r.t1lo := by exact_mod_cast h0
  have q2 : (0 : K) ≤ r.t2lo := by exact_mod_cast h0'
  have q3 : (0 : K) < r.s1lo := by exact_mod_cast h1
  have zlo0 : (0 : K) ≤ r.zlo := by
    have : (0 : ℚ) ≤ r.zlo := le_max_left _ _
    exact_mod_cast this
  have w1lt := p.w_lt_one 1
  have w2lt := p.w_lt_one 2
  have w0lt := p.w_lt_one 0
  have hρ := p.w1_secant
  have rl0 : (0 : K) ≤ r.rholo := by exact_mod_cast rholo_nonneg hv
  have dtlo_c : ((r.dtlo : ℚ) : K) = max 0 ((r.t2lo : K) - r.t1hi) := by
    simp [Rect.dtlo]
  have dtlo_le : ((r.dtlo : ℚ) : K) ≤ p.y2 - p.y1 := by
    rw [dtlo_c]; exact max_le (by linarith) (by linarith)
  have dtlo0 : (0 : K) ≤ ((r.dtlo : ℚ) : K) := by rw [dtlo_c]; exact le_max_left _ _
  have dthi_c : ((r.dthi : ℚ) : K) = r.t2hi - r.t1lo := by simp [Rect.dthi]
  have sthi_c : ((r.sthi : ℚ) : K) = r.t1hi + r.t2hi := by simp [Rect.sthi]
  have stlo_c : ((r.stlo : ℚ) : K) = r.t1lo + r.t2lo := by simp [Rect.stlo]
  -- `w₁` bounds via the secant form
  set ρ := 3 * p.x2 * (p.y1 + p.y2) / (p.x1 ^ 2 + p.x1 * p.x2 + p.x2 ^ 2 + 3 * p.y1 ^ 2) with hρdef
  have w1_lo : (r.wlo 1 : K) ≤ p.w 1 := by
    simp only [Rect.wlo, Rat.cast_max]
    refine max_le ?_ ?_
    · rw [hρ]; push_cast; exact f_mono rl0 rl
    · rw [w1_eq]; push_cast
      exact frac_lower zlo0 z1 (by linarith) (by rw [dthi_c]; linarith) (by linarith)
  have w1_hi : p.w 1 ≤ (r.whi 1 : K) := by
    simp only [Rect.whi, Rat.cast_min, Rat.cast_one]
    refine le_min (le_min w1lt.le ?_) ?_
    · rw [hρ]; push_cast
      exact f_mono (rl0.trans rl) rh
    · rw [w1_eq]
      exact fracUp_ge hz.le z2 dtlo0 dtlo_le (by linarith) (by rw [← w1_eq]; exact w1lt.le) _ _ rfl rfl
  fin_cases j
  · simp only [Rect.wlo, Rect.whi, Rat.cast_min, Rat.cast_div, Rat.cast_one, w, X]
    constructor
    · exact div_le_div₀ hz.le z1 hx1 a2
    · exact le_min (by simpa [w, X] using w0lt.le) (div_le_div₀ (hz.le.trans z2) z2 q3 a1)
  · exact ⟨w1_lo, w1_hi⟩
  · show (r.wlo 2 : K) ≤ p.w 2 ∧ p.w 2 ≤ r.whi 2
    constructor
    · simp only [Rect.wlo]; rw [w2_eq]; push_cast
      exact frac_lower zlo0 z1 (by linarith) (by rw [sthi_c]; linarith) (by linarith)
    · simp only [Rect.whi, Rat.cast_min, Rat.cast_one]
      have w21 : p.w 2 ≤ p.w 1 := by
        simp only [w]
        exact div_le_div_of_nonneg_left hz.le (p.X_pos 1) (by simp [X]; linarith)
      refine le_min ?_ ?_
      · have := w1_hi; simp only [Rect.whi, Rat.cast_min, Rat.cast_one] at this
        exact w21.trans this
      · rw [w2_eq]
        exact fracUp_ge hz.le z2 (by rw [stlo_c]; linarith) (by rw [stlo_c]; linarith) (by linarith)
          (by rw [← w2_eq]; exact w2lt.le) _ _ rfl rfl

end bounds
end NPoint
end Ta7R
