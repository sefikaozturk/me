import Ta7M.Decompose
import Ta7M.Core.Lattice
/-!
# Coverage of one projection by the lattice search
-/
namespace Ta7E
open E

def toCore (a : E) : Ta7.E := ⟨a.x, a.y⟩
lemma toCore_mul (a b : E) : toCore (a * b) = Ta7.E.mul (toCore a) (toCore b) := rfl
lemma toCore_conj (a : E) : toCore (conj a) = Ta7.E.conj (toCore a) := rfl
lemma toCore_norm (a : E) : (toCore a).norm = norm a := rfl

/-- The signed pair `(x, y)` as `y + (x - y) ρ`. -/
def pairE' (x y : ℤ) : E := ⟨y, x - y⟩
lemma pairE'_norm (x y : ℤ) : norm (pairE' x y) = x ^ 2 - x * y + y ^ 2 := by simp [pairE', norm]; ring
lemma pairE'_core (x y : ℤ) : toCore (pairE' x y) = Ta7.pairE x y := rfl

/-- A rational prime dividing `pairE' x y` divides both `x` and `y`. -/
lemma dvd_of_ofInt_dvd_pair {p : ℤ} {x y : ℤ} (h : ofInt p ∣' pairE' x y) : p ∣ x ∧ p ∣ y := by
  rw [ofInt_dvd_iff] at h
  obtain ⟨h1, h2⟩ := h
  simp [pairE'] at h1 h2
  exact ⟨by have := dvd_add h2 h1; simpa using this, h1⟩

theorem projection_covered (x y z w A u v : ℤ) (R : ℤ)
    (heq : x ^ 3 + y ^ 3 = z ^ 3 + w ^ 3) (hA : 0 < A) (hu : 0 < u) (huv : u < v)
    (hs1 : x + y = A * u) (hs2 : z + w = A * v) (hcop : Int.gcd u v = 1)
    (hprim : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z ∧ (p : ℤ) ∣ w) → False)
    (hR : |x - y| ≤ 2 * R) :
    ∃ α β γ η : Ta7.E, ∃ t : ℤ, t ≠ 0 ∧ α.norm = v ∧ β.norm = u ∧
      Ta7.E.mul (Ta7.E.mul α η) γ = Ta7.pairE x y ∧
      Ta7.E.mul (Ta7.E.mul β η) (Ta7.E.conj γ) = Ta7.pairE z w ∧
      (t.natAbs : ℤ) ∣ 3 * (v ^ 3 - u ^ 3) ∧
      (t.natAbs : ℤ) ∣ (Ta7.Je u v α β γ).x ∧ (t.natAbs : ℤ) ∣ (Ta7.Je u v α β γ).y ∧
      (3 * (v ^ 3 - u ^ 3)) / t.natAbs * γ.norm + t.natAbs * η.norm ≤ 6 * v * R := by
  set Z1 := pairE' x y
  set Z2 := pairE' z w
  have hN1 : norm Z1 = x ^ 2 - x * y + y ^ 2 := pairE'_norm x y
  have hN2 : norm Z2 = z ^ 2 - z * w + w ^ 2 := pairE'_norm z w
  -- u N1 = v N2
  have hkey : u * norm Z1 = v * norm Z2 := by
    have c1 : x ^ 3 + y ^ 3 = (x + y) * norm Z1 := by rw [hN1]; ring
    have c2 : z ^ 3 + w ^ 3 = (z + w) * norm Z2 := by rw [hN2]; ring
    rw [c1, c2, hs1, hs2] at heq
    have : A * (u * norm Z1) = A * (v * norm Z2) := by linarith
    exact mul_left_cancel₀ hA.ne' this
  -- v ∣ N1
  have hv0 : 0 < v := by omega
  have hvN1 : v ∣ norm Z1 := by
    have : v ∣ u * norm Z1 := ⟨norm Z2, by rw [hkey]⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rw [Int.gcd_comm]; exact hcop)
  obtain ⟨Wz, hW⟩ := hvN1
  have hN2' : norm Z2 = u * Wz := by
    have : v * norm Z2 = v * (u * Wz) := by rw [← hkey, hW]; ring
    exact mul_left_cancel₀ hv0.ne' this
  -- W > 0
  have hZ1ne : Z1 ≠ 0 := by
    intro h0
    have hx : y = 0 ∧ x - y = 0 := by
      have := congrArg E.x h0; have h2 := congrArg E.y h0; simp [Z1, pairE'] at this h2; exact ⟨this, h2⟩
    have : x + y = 0 := by omega
    rw [hs1] at this
    have := mul_pos hA hu; omega
  have hWpos : 0 < Wz := by
    have := norm_pos hZ1ne; rw [hW] at this; exact pos_of_mul_pos_right this hv0.le
  -- apply the decomposition
  have hcopN : Nat.Coprime u.toNat v.toNat := by
    have hu' : u.natAbs = u.toNat := by omega
    have hv' : v.natAbs = v.toNat := by omega
    show Nat.gcd u.toNat v.toNat = 1
    rw [← hu', ← hv']; exact hcop
  obtain ⟨α, β, η, γ, hαn, hβn, hZ1, hZ2, hηp, hγp⟩ :=
    decompose v.toNat u.toNat Wz.toNat Z1 Z2 hcopN (by omega) (by omega) (by omega)
      (by rw [hW]; push_cast; rw [Int.toNat_of_nonneg hv0.le, Int.toNat_of_nonneg hWpos.le])
      (by rw [hN2']; push_cast; rw [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hWpos.le])
      (by
        intro p hp h1 h2
        obtain ⟨a1, a2⟩ := dvd_of_ofInt_dvd_pair h1
        obtain ⟨b1, b2⟩ := dvd_of_ofInt_dvd_pair h2
        exact hprim p hp ⟨a1, a2, b1, b2⟩)
  rw [Int.toNat_of_nonneg hv0.le] at hαn
  rw [Int.toNat_of_nonneg hu.le] at hβn
  -- move to the core representation
  set α' := toCore α
  set β' := toCore β
  set γ' := toCore γ
  set η' := toCore η
  have hα' : α'.norm = v := hαn
  have hβ' : β'.norm = u := hβn
  have hZ1' : Ta7.E.mul (Ta7.E.mul α' η') γ' = Ta7.pairE x y := by
    show toCore (α * η * γ) = toCore (pairE' x y); rw [← hZ1]
  have hZ2' : Ta7.E.mul (Ta7.E.mul β' η') (Ta7.E.conj γ') = Ta7.pairE z w := by
    show toCore (β * η * conj γ) = toCore (pairE' z w); rw [← hZ2]
  -- trace condition: Tr(η L) = 0
  have htr : (Ta7.E.mul η' (Ta7.Lmap u v α' β' γ')).tr = 0 := by
    rw [Ta7.trace_eta_L, hZ1', hZ2', Ta7.pairE_tr, Ta7.pairE_tr, hs1, hs2]; ring
  have hcol := Ta7.collinear_of_trace u v α' β' γ' η' htr
  obtain ⟨t, ht1, ht2⟩ := Ta7.multiple_of_parallel (a := η'.x) (b := η'.y)
    (p := (Ta7.Jraw u v α' β' γ').1) (q := (Ta7.Jraw u v α' β' γ').2) hηp hcol
  -- J γ = t η
  have hJ : Ta7.Je β'.norm α'.norm α' β' γ' = ⟨t * η'.x, t * η'.y⟩ := by
    rw [hα', hβ']; simp only [Ta7.Je]; rw [← ht1, ← ht2]
  -- t ≠ 0: otherwise J γ = 0, contradicting det J ≠ 0 and γ ≠ 0
  have ht0 : t ≠ 0 := by
    intro h0
    have hlin := Ta7.Je_linear β'.norm α'.norm α' β' γ'
    have hdet := Ta7.Je_det α' β'
    rw [hJ, h0] at hlin
    simp only [zero_mul, Ta7.E.mk.injEq] at hlin
    obtain ⟨l1, l2⟩ := hlin
    have hγne : γ' ≠ ⟨0, 0⟩ := by
      intro hg
      have hx : γ.x = 0 := congrArg Ta7.E.x hg
      have hy : γ.y = 0 := congrArg Ta7.E.y hg
      rw [hx, hy] at hγp; simp at hγp
    have hDne : 3 * (α'.norm ^ 3 - β'.norm ^ 3) ≠ 0 := by
      rw [hα', hβ']
      have : 0 < v ^ 3 - u ^ 3 := by nlinarith [sq_nonneg (v - u), sq_nonneg v, sq_nonneg u]
      omega
    apply hγne
    generalize (Ta7.Je β'.norm α'.norm α' β' ⟨1, 0⟩).x = m11 at l1 l2 hdet
    generalize (Ta7.Je β'.norm α'.norm α' β' ⟨0, 1⟩).x = m12 at l1 l2 hdet
    generalize (Ta7.Je β'.norm α'.norm α' β' ⟨1, 0⟩).y = m21 at l1 l2 hdet
    generalize (Ta7.Je β'.norm α'.norm α' β' ⟨0, 1⟩).y = m22 at l1 l2 hdet
    have e1 : (m11 * m22 - m12 * m21) * γ'.x = m22 * (γ'.x * m11 + γ'.y * m12) - m12 * (γ'.x * m21 + γ'.y * m22) := by ring
    have e2 : (m11 * m22 - m12 * m21) * γ'.y = m11 * (γ'.x * m21 + γ'.y * m22) - m21 * (γ'.x * m11 + γ'.y * m12) := by ring
    rw [← l1, ← l2] at e1 e2
    simp at e1 e2
    have hd : m11 * m22 - m12 * m21 ≠ 0 := by rw [hdet]; exact neg_ne_zero.mpr hDne
    ext
    · exact e1.resolve_left hd
    · exact e2.resolve_left hd
  have hγ'p : Int.gcd γ'.x γ'.y = 1 := hγp
  have huv' : β'.norm < α'.norm := by rw [hα', hβ']; exact huv
  obtain ⟨d1, d2, d3, d4⟩ := Ta7.lattice_coverage α' β' γ' η' t ht0 huv' hJ hγ'p
  rw [hα', hβ'] at d1 d2 d3 d4
  refine ⟨α', β', γ', η', t, ht0, hα', hβ', hZ1', hZ2', d1, d2, d3, ?_⟩
  rw [d4]
  -- 3 v |P1| ≤ 6 v R, with P1 = x - y
  have hP : (Ta7.E.mul (Ta7.E.mul α' η') γ').y = x - y := by rw [hZ1']; simp [Ta7.pairE]
  rw [hP]
  have : ((x - y).natAbs : ℤ) = |x - y| := Int.natCast_natAbs _
  rw [this]; nlinarith [abs_nonneg (x - y)]

end Ta7E
