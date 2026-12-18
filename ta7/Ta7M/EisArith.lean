import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Data.ZMod.Basic
/-!
# Arithmetic in ℤ[ρ], ρ² = ρ - 1 (for proof.txt pages 5–6)

Euclidean division, Bézout, Euclid's lemma, and the norm of gcd(Z, p).
-/
namespace Ta7E

@[ext] structure E where
  x : ℤ
  y : ℤ
deriving DecidableEq

namespace E
instance : Mul E := ⟨fun a b => ⟨a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x + a.y * b.y⟩⟩
instance : Add E := ⟨fun a b => ⟨a.x + b.x, a.y + b.y⟩⟩
instance : Sub E := ⟨fun a b => ⟨a.x - b.x, a.y - b.y⟩⟩
instance : Neg E := ⟨fun a => ⟨-a.x, -a.y⟩⟩
instance : One E := ⟨⟨1, 0⟩⟩
instance : Zero E := ⟨⟨0, 0⟩⟩
def ofInt (n : ℤ) : E := ⟨n, 0⟩
def conj (a : E) : E := ⟨a.x + a.y, -a.y⟩
def norm (a : E) : ℤ := a.x ^ 2 + a.x * a.y + a.y ^ 2

@[simp] lemma mul_x (a b : E) : (a * b).x = a.x * b.x - a.y * b.y := rfl
@[simp] lemma mul_y (a b : E) : (a * b).y = a.x * b.y + a.y * b.x + a.y * b.y := rfl
@[simp] lemma add_x (a b : E) : (a + b).x = a.x + b.x := rfl
@[simp] lemma add_y (a b : E) : (a + b).y = a.y + b.y := rfl
@[simp] lemma sub_x (a b : E) : (a - b).x = a.x - b.x := rfl
@[simp] lemma sub_y (a b : E) : (a - b).y = a.y - b.y := rfl
@[simp] lemma neg_x (a : E) : (-a).x = -a.x := rfl
@[simp] lemma neg_y (a : E) : (-a).y = -a.y := rfl
@[simp] lemma one_x : (1 : E).x = 1 := rfl
@[simp] lemma one_y : (1 : E).y = 0 := rfl
@[simp] lemma zero_x : (0 : E).x = 0 := rfl
@[simp] lemma zero_y : (0 : E).y = 0 := rfl
@[simp] lemma ofInt_x (n : ℤ) : (ofInt n).x = n := rfl
@[simp] lemma ofInt_y (n : ℤ) : (ofInt n).y = 0 := rfl
@[simp] lemma conj_x (a : E) : (conj a).x = a.x + a.y := rfl
@[simp] lemma conj_y (a : E) : (conj a).y = -a.y := rfl

lemma mul_comm' (a b : E) : a * b = b * a := by ext <;> simp <;> ring
lemma mul_assoc' (a b c : E) : a * b * c = a * (b * c) := by ext <;> simp <;> ring
lemma mul_one' (a : E) : a * 1 = a := by ext <;> simp
lemma one_mul' (a : E) : 1 * a = a := by ext <;> simp
lemma mul_add' (a b c : E) : a * (b + c) = a * b + a * c := by ext <;> simp <;> ring
lemma mul_sub' (a b c : E) : a * (b - c) = a * b - a * c := by ext <;> simp <;> ring
lemma norm_mul (a b : E) : norm (a * b) = norm a * norm b := by simp [norm]; ring
lemma norm_conj (a : E) : norm (conj a) = norm a := by simp [norm]; ring
lemma conj_mul (a b : E) : conj (a * b) = conj a * conj b := by ext <;> simp <;> ring
lemma conj_conj (a : E) : conj (conj a) = a := by ext <;> simp
lemma mul_conj (a : E) : a * conj a = ofInt (norm a) := by ext <;> simp [norm] <;> ring
lemma norm_nonneg (a : E) : 0 ≤ norm a := by
  unfold norm; nlinarith [sq_nonneg (2 * a.x + a.y), sq_nonneg a.y]
lemma norm_eq_zero {a : E} (h : norm a = 0) : a = 0 := by
  unfold norm at h
  have h1 : a.y = 0 := by nlinarith [sq_nonneg (2 * a.x + a.y), sq_nonneg a.y]
  have h2 : a.x = 0 := by rw [h1] at h; nlinarith
  ext <;> simp [h1, h2]
lemma norm_pos {a : E} (h : a ≠ 0) : 0 < norm a :=
  lt_of_le_of_ne (norm_nonneg a) (fun h' => h (norm_eq_zero h'.symm))
lemma norm_ofInt (n : ℤ) : norm (ofInt n) = n ^ 2 := by simp [norm]

/-- Divisibility in ℤ[ρ]. -/
def Dvd' (a b : E) : Prop := ∃ c, b = a * c
infix:50 " ∣' " => Dvd'

lemma dvd_refl' (a : E) : a ∣' a := ⟨1, (mul_one' a).symm⟩
lemma dvd_mul_right' (a b : E) : a ∣' a * b := ⟨b, rfl⟩
lemma dvd_trans' {a b c : E} (h1 : a ∣' b) (h2 : b ∣' c) : a ∣' c := by
  obtain ⟨d, rfl⟩ := h1; obtain ⟨e, rfl⟩ := h2; exact ⟨d * e, mul_assoc' a d e⟩
lemma dvd_mul_of_dvd_left' {a b : E} (h : a ∣' b) (c : E) : a ∣' b * c := by
  obtain ⟨d, rfl⟩ := h; exact ⟨d * c, mul_assoc' a d c⟩
lemma dvd_add' {a b c : E} (h1 : a ∣' b) (h2 : a ∣' c) : a ∣' b + c := by
  obtain ⟨d, rfl⟩ := h1; obtain ⟨e, rfl⟩ := h2; exact ⟨d + e, (mul_add' a d e).symm⟩
lemma dvd_sub' {a b c : E} (h1 : a ∣' b) (h2 : a ∣' c) : a ∣' b - c := by
  obtain ⟨d, rfl⟩ := h1; obtain ⟨e, rfl⟩ := h2; exact ⟨d - e, (mul_sub' a d e).symm⟩
lemma norm_dvd {a b : E} (h : a ∣' b) : norm a ∣ norm b := by
  obtain ⟨c, rfl⟩ := h; rw [norm_mul]; exact dvd_mul_right _ _
lemma conj_dvd {a b : E} (h : a ∣' b) : conj a ∣' conj b := by
  obtain ⟨c, rfl⟩ := h; exact ⟨conj c, conj_mul a c⟩

/-- Cancellation. -/
lemma mul_left_cancel' {a b c : E} (ha : a ≠ 0) (h : a * b = a * c) : b = c := by
  have h2 : conj a * (a * b) = conj a * (a * c) := by rw [h]
  rw [← mul_assoc', ← mul_assoc', mul_comm' (conj a) a, mul_conj] at h2
  have hn := norm_pos ha
  ext
  · have := congrArg E.x h2; simp at this
    rcases this with h | h
    · exact h
    · omega
  · have := congrArg E.y h2; simp at this
    rcases this with h | h
    · exact h
    · omega

/-- Units are exactly the elements of norm 1. -/
lemma isUnit_of_norm_one {c : E} (h : norm c = 1) : ∃ d, c * d = 1 :=
  ⟨conj c, by rw [mul_conj, h]; rfl⟩

/-! ## Euclidean division -/

/-- Rounded quotient `⌊(2z + n) / (2n)⌋`. -/
def rnd (z n : ℤ) : ℤ := (2 * z + n) / (2 * n)

lemma rnd_bound (z n : ℤ) (hn : 0 < n) : -n ≤ 2 * (z - n * rnd z n) ∧ 2 * (z - n * rnd z n) ≤ n := by
  unfold rnd
  have h1 := Int.ediv_mul_le (2 * z + n) (show (2 * n) ≠ 0 by omega)
  have h2 := Int.lt_ediv_add_one_mul_self (2 * z + n) (show 0 < 2 * n by omega)
  constructor <;> nlinarith

theorem divmod (a b : E) (hb : b ≠ 0) : ∃ q r : E, a = q * b + r ∧ norm r < norm b := by
  have hnpos : 0 < norm b := norm_pos hb
  obtain ⟨n, hn⟩ : ∃ n, n = norm b := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, p = a * conj b := ⟨_, rfl⟩
  obtain ⟨rx, hrx⟩ : ∃ r, r = rnd p.x n := ⟨_, rfl⟩
  obtain ⟨ry, hry⟩ : ∃ r, r = rnd p.y n := ⟨_, rfl⟩
  rw [← hn] at hnpos
  refine ⟨⟨rx, ry⟩, a - ⟨rx, ry⟩ * b, by ext <;> simp, ?_⟩
  have key : (a - ⟨rx, ry⟩ * b) * conj b = ⟨p.x - n * rx, p.y - n * ry⟩ := by
    rw [hp, hn]; ext <;> simp [norm] <;> ring
  have hN := congrArg norm key
  rw [norm_mul, norm_conj, ← hn] at hN
  obtain ⟨e1, e2⟩ := rnd_bound p.x n hnpos
  obtain ⟨f1, f2⟩ := rnd_bound p.y n hnpos
  rw [← hrx] at e1 e2
  rw [← hry] at f1 f2
  have hbound : 4 * norm (⟨p.x - n * rx, p.y - n * ry⟩ : E) ≤ 3 * n ^ 2 := by
    simp only [norm]; nlinarith
  have hr := norm_nonneg (a - ⟨rx, ry⟩ * b)
  rw [← hn]
  by_contra hcon
  have hcon' : n ≤ norm (a - ⟨rx, ry⟩ * b) := by omega
  nlinarith

/-! ## Bézout -/

theorem bezout (a b : E) : ∃ g s t : E, g ∣' a ∧ g ∣' b ∧ g = s * a + t * b := by
  induction h : (norm b).toNat using Nat.strong_induction_on generalizing a b with
  | _ k ih =>
    by_cases hb : b = 0
    · subst hb
      exact ⟨a, 1, 0, dvd_refl' a, ⟨0, by ext <;> simp⟩, by ext <;> simp⟩
    · obtain ⟨q, r, hqr, hlt⟩ := divmod a b hb
      have hk : (norm r).toNat < k := by
        have := norm_nonneg r; rw [← h]; omega
      obtain ⟨g, s, t, hgb, hgr, hg⟩ := ih _ hk b r rfl
      refine ⟨g, t, s - t * q, ?_, hgb, ?_⟩
      · rw [hqr]; exact dvd_add' (dvd_mul_of_dvd_left' hgb q |> fun h => by
          rw [mul_comm' q b]; exact dvd_mul_of_dvd_left' hgb q) hgr
      · rw [hg, hqr]; ext <;> simp <;> ring

/-- Coprime: some combination equals 1. -/
def Coprime' (a b : E) : Prop := ∃ s t : E, s * a + t * b = 1

/-- Euclid's lemma. -/
theorem dvd_of_dvd_mul_coprime {a b c : E} (hc : Coprime' a b) (h : a ∣' b * c) : a ∣' c := by
  obtain ⟨s, t, hst⟩ := hc
  have e2 : a * (s * c) + b * c * t = (s * a + t * b) * c := by ext <;> simp <;> ring
  rw [hst, one_mul'] at e2
  rw [← e2]
  exact dvd_add' (dvd_mul_right' a _) (dvd_mul_of_dvd_left' h t)

end E
end Ta7E
