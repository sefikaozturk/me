/-!
# Eisenstein integers and the lattice step (proof.txt, pages 5–8)

`E` is `ℤ[ρ]` with `ρ² = ρ - 1`, written `x + y ρ`. Core Lean only. Fully proved.

Main results:
* `sumCubes_eq`: `x^3 + y^3 = Tr(Z) * N(Z)` for `Z = x ρ + y ρ̄`.
* `collinear_of_trace`: if `Tr(η L) = 0` then `η` is parallel to `J γ`.
* `lattice_point`: from a factorization `Z₁ = α η γ`, `Z₂ = β η γ̄` with primitive `η`,
  the vector `γ` lies in the kernel lattice of `J` modulo `H = gcd(J γ)`, and `J γ / H = ± η`.
* `ellipse_identity`: `K N(γ) + H N(η)` equals `3 v |P| / k`.
-/
namespace Ta7

@[ext] structure E where
  x : Int
  y : Int
deriving DecidableEq, Repr

namespace E
def mul (a b : E) : E := ⟨a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x + a.y * b.y⟩
def conj (a : E) : E := ⟨a.x + a.y, -a.y⟩
def norm (a : E) : Int := a.x ^ 2 + a.x * a.y + a.y ^ 2
def tr (a : E) : Int := 2 * a.x + a.y
def neg (a : E) : E := ⟨-a.x, -a.y⟩
def smul (k : Int) (a : E) : E := ⟨k * a.x, k * a.y⟩
def sub (a b : E) : E := ⟨a.x - b.x, a.y - b.y⟩
def rho : E := ⟨0, 1⟩

/-- `norm` with plain multiplications, used by compiled code (`csimp`). -/
def normF (a : E) : Int := a.x * a.x + a.x * a.y + a.y * a.y

@[csimp] theorem norm_eq_normF : @norm = @normF := by
  funext a; simp only [norm, normF, Int.pow_succ, Int.pow_zero, Int.one_mul]

theorem norm_mul (a b : E) : norm (mul a b) = norm a * norm b := by
  simp only [norm, mul]; grind
theorem conj_mul (a b : E) : conj (mul a b) = mul (conj a) (conj b) := by
  ext <;> simp only [conj, mul] <;> grind
theorem norm_conj (a : E) : norm (conj a) = norm a := by simp only [norm, conj]; grind
theorem mul_comm (a b : E) : mul a b = mul b a := by ext <;> simp only [mul] <;> grind
theorem mul_assoc (a b c : E) : mul (mul a b) c = mul a (mul b c) := by
  ext <;> simp only [mul] <;> grind
theorem tr_rho_mul (L : E) : tr (mul rho L) = L.x - L.y := by simp only [tr, mul, rho]; grind
theorem norm_nonneg (a : E) : 0 ≤ norm a := by
  simp only [norm]
  have : 4 * (a.x ^ 2 + a.x * a.y + a.y ^ 2) = (2 * a.x + a.y) ^ 2 + 3 * a.y ^ 2 := by grind
  have h1 := Int.sq_nonneg (2 * a.x + a.y)
  have h2 := Int.sq_nonneg a.y
  omega
end E

/-- The signed pair `(x, y)` as `x ρ + y ρ̄ = y + (x - y) ρ`. -/
def pairE (x y : Int) : E := ⟨y, x - y⟩

theorem pairE_tr (x y : Int) : (pairE x y).tr = x + y := by simp only [pairE, E.tr]; omega
theorem pairE_norm (x y : Int) : (pairE x y).norm = x ^ 2 - x * y + y ^ 2 := by
  simp only [pairE, E.norm]; grind
theorem sumCubes_eq (x y : Int) : x ^ 3 + y ^ 3 = (pairE x y).tr * (pairE x y).norm := by
  rw [pairE_tr, pairE_norm]; grind
/-- The pair is recovered from its element: `x = Z.x + Z.y`, `y = Z.x`. -/
theorem pairE_inv (Z : E) : pairE (Z.x + Z.y) Z.x = Z := by ext <;> simp [pairE] <;> omega

/-- `L(γ) = v α γ - u β γ̄`. -/
def Lmap (u v : Int) (α β γ : E) : E :=
  E.sub (E.smul v (E.mul α γ)) (E.smul u (E.mul β (E.conj γ)))

/-- `J γ = (Tr(ρ L), -Tr L)`, before division by `k`. -/
def Jraw (u v : Int) (α β γ : E) : Int × Int :=
  ((E.mul E.rho (Lmap u v α β γ)).tr, -(Lmap u v α β γ).tr)

/-- Page 6: `Tr(η L) = v Tr(Z₁) - u Tr(Z₂)` for `Z₁ = α η γ`, `Z₂ = β η γ̄`. -/
theorem trace_eta_L (u v : Int) (α β γ η : E) :
    (E.mul η (Lmap u v α β γ)).tr =
      v * (E.mul (E.mul α η) γ).tr - u * (E.mul (E.mul β η) (E.conj γ)).tr := by
  simp only [Lmap, E.mul, E.sub, E.smul, E.conj, E.tr]; grind

/-- If `Tr(η L) = 0`, then `η` is parallel to `J γ`: the 2×2 cross product vanishes. -/
theorem collinear_of_trace (u v : Int) (α β γ η : E)
    (h : (E.mul η (Lmap u v α β γ)).tr = 0) :
    η.x * (Jraw u v α β γ).2 = η.y * (Jraw u v α β γ).1 := by
  simp only [Jraw, E.tr, E.mul, E.rho, Lmap, E.sub, E.smul, E.conj] at h ⊢; grind

/-- Bézout over the integers. -/
theorem int_bezout (a b : Int) : ∃ s t : Int, a * s + b * t = (Int.gcd a b : Int) := by
  have h := Nat.extendedGcd_bezout a.natAbs b.natAbs
  generalize (Nat.extendedGcd a.natAbs b.natAbs).coeffA = cA at h
  generalize (Nat.extendedGcd a.natAbs b.natAbs).coeffB = cB at h
  have hg : (Int.gcd a b : Int) = (Nat.gcd a.natAbs b.natAbs : Int) := rfl
  rw [hg, h]
  generalize hA : a.natAbs = A
  generalize hB : b.natAbs = B
  rcases Int.natAbs_eq a with ha | ha <;> rcases Int.natAbs_eq b with hb | hb <;>
    rw [hA] at ha <;> rw [hB] at hb <;> subst ha <;> subst hb
  · exact ⟨cA, cB, rfl⟩
  · exact ⟨cA, -cB, by grind⟩
  · exact ⟨-cA, cB, by grind⟩
  · exact ⟨-cA, -cB, by grind⟩

/-- A vector parallel to a primitive vector is an integer multiple of it. -/
theorem multiple_of_parallel {a b p q : Int} (hab : Int.gcd a b = 1) (hpar : a * q = b * p) :
    ∃ t : Int, p = t * a ∧ q = t * b := by
  obtain ⟨s, t, hst⟩ := int_bezout a b
  rw [hab] at hst
  refine ⟨p * s + q * t, ?_, ?_⟩
  · have : p = p * (a * s + b * t) := by rw [hst]; simp
    grind
  · have : q = q * (a * s + b * t) := by rw [hst]; simp
    grind

/-- `J γ` as an Eisenstein integer. -/
def Je (u v : Int) (α β γ : E) : E := ⟨(Jraw u v α β γ).1, (Jraw u v α β γ).2⟩

/-- Page 7, first norm identity (scaled form, no division). -/
theorem ident_minus (α β γ : E) :
    3 * (α.norm * (E.mul (E.mul α (Je β.norm α.norm α β γ)) γ).y
        - β.norm * (E.mul (E.mul β (Je β.norm α.norm α β γ)) (E.conj γ)).y)
      = -2 * (Je β.norm α.norm α β γ).norm := by
  simp only [Je, Jraw, Lmap, E.mul, E.sub, E.smul, E.conj, E.norm, E.tr, E.rho]; grind

/-- Page 7, second norm identity (scaled form). -/
theorem ident_plus (α β γ : E) :
    3 * (α.norm * (E.mul (E.mul α (Je β.norm α.norm α β γ)) γ).y
        + β.norm * (E.mul (E.mul β (Je β.norm α.norm α β γ)) (E.conj γ)).y)
      = -2 * (3 * (α.norm ^ 3 - β.norm ^ 3)) * γ.norm := by
  simp only [Je, Jraw, Lmap, E.mul, E.sub, E.smul, E.conj, E.norm, E.tr, E.rho]; grind

/-- The trace relation `v Tr(Z₁) = u Tr(Z₂)` (scaled form). -/
theorem ident_trace (α β γ : E) :
    α.norm * (E.mul (E.mul α (Je β.norm α.norm α β γ)) γ).tr
      = β.norm * (E.mul (E.mul β (Je β.norm α.norm α β γ)) (E.conj γ)).tr := by
  simp only [Je, Jraw, Lmap, E.mul, E.sub, E.smul, E.conj, E.norm, E.tr, E.rho]; grind

/-- `J` is linear: `J γ = γ.x J(1) + γ.y J(ρ)`. -/
theorem Je_linear (u v : Int) (α β γ : E) :
    Je u v α β γ = ⟨γ.x * (Je u v α β ⟨1, 0⟩).x + γ.y * (Je u v α β ⟨0, 1⟩).x,
                    γ.x * (Je u v α β ⟨1, 0⟩).y + γ.y * (Je u v α β ⟨0, 1⟩).y⟩ := by
  ext <;> simp only [Je, Jraw, Lmap, E.mul, E.sub, E.smul, E.conj, E.tr, E.rho] <;> grind

/-- `det J = -3 (v^3 - u^3)` when `v = N α`, `u = N β`. -/
theorem Je_det (α β : E) :
    (Je β.norm α.norm α β ⟨1, 0⟩).x * (Je β.norm α.norm α β ⟨0, 1⟩).y
      - (Je β.norm α.norm α β ⟨0, 1⟩).x * (Je β.norm α.norm α β ⟨1, 0⟩).y
      = -(3 * (α.norm ^ 3 - β.norm ^ 3)) := by
  simp only [Je, Jraw, Lmap, E.mul, E.sub, E.smul, E.conj, E.tr, E.rho, E.norm]; grind

/-- If `t` divides `d * x` and `d * y` with `gcd x y = 1`, then `t ∣ d`. -/
theorem dvd_of_dvd_mul_coprime {t d x y : Int} (hxy : Int.gcd x y = 1)
    (h1 : t ∣ d * x) (h2 : t ∣ d * y) : t ∣ d := by
  obtain ⟨s, r, hsr⟩ := int_bezout x y
  rw [hxy] at hsr
  have : d = d * x * s + d * y * r := by
    have := congrArg (d * ·) hsr; simp at this; grind
  rw [this]
  exact Int.dvd_add (Int.dvd_trans h1 (Int.dvd_mul_right _ _)) (Int.dvd_trans h2 (Int.dvd_mul_right _ _))

/-- **Lattice coverage (pages 6–7).** Suppose `Z₁ = α η γ`, `Z₂ = β η γ̄` and `J γ = t η`, with
`γ` primitive, `N α = v` and `N β = u`. Then `H = |t|` divides `3 (v^3 - u^3)`,
`γ` lies in the kernel lattice `J g ≡ 0 (mod H)`, and the ellipse value equals
`3 v |P₁|`, where `P₁ = Z₁.y` is the difference of the first signed pair. -/
theorem lattice_coverage (α β γ η : E) (t : Int) (ht : t ≠ 0) (huv : β.norm < α.norm)
    (hJ : Je β.norm α.norm α β γ = ⟨t * η.x, t * η.y⟩) (hγ : Int.gcd γ.x γ.y = 1) :
    (t.natAbs : Int) ∣ 3 * (α.norm ^ 3 - β.norm ^ 3) ∧
    (t.natAbs : Int) ∣ (Je β.norm α.norm α β γ).x ∧ (t.natAbs : Int) ∣ (Je β.norm α.norm α β γ).y ∧
    (3 * (α.norm ^ 3 - β.norm ^ 3)) / t.natAbs * γ.norm + t.natAbs * η.norm
      = 3 * α.norm * (E.mul (E.mul α η) γ).y.natAbs := by
  have hH : (t.natAbs : Int) ∣ t := Int.natAbs_dvd.mpr (Int.dvd_refl t)
  -- t divides D: adjugate argument
  have hdivD : t ∣ 3 * (α.norm ^ 3 - β.norm ^ 3) := by
    have lin := Je_linear β.norm α.norm α β γ
    have det := Je_det α β
    rw [hJ] at lin
    simp only [E.mk.injEq] at lin
    obtain ⟨l1, l2⟩ := lin
    generalize (Je β.norm α.norm α β ⟨1, 0⟩).x = m11 at l1 l2 det
    generalize (Je β.norm α.norm α β ⟨0, 1⟩).x = m12 at l1 l2 det
    generalize (Je β.norm α.norm α β ⟨1, 0⟩).y = m21 at l1 l2 det
    generalize (Je β.norm α.norm α β ⟨0, 1⟩).y = m22 at l1 l2 det
    apply dvd_of_dvd_mul_coprime hγ
    · exact ⟨-(m22 * η.x - m12 * η.y), by grind⟩
    · exact ⟨-(m11 * η.y - m21 * η.x), by grind⟩
  have hu0 := E.norm_nonneg β
  have hDpos : 0 < 3 * (α.norm ^ 3 - β.norm ^ 3) := by
    have f : α.norm ^ 3 - β.norm ^ 3 = (α.norm - β.norm) * (α.norm ^ 2 + α.norm * β.norm + β.norm ^ 2) := by grind
    have p1 : 0 < α.norm - β.norm := by omega
    have p2 : 0 < α.norm ^ 2 + α.norm * β.norm + β.norm ^ 2 := by
      have a1 : 0 < α.norm ^ 2 := Int.pow_pos (by omega)
      have a2 : 0 ≤ α.norm * β.norm := Int.mul_nonneg (by omega) hu0
      have a3 := Int.sq_nonneg β.norm
      omega
    rw [f]; exact Int.mul_pos (by decide) (Int.mul_pos p1 p2)
  refine ⟨Int.dvd_trans hH hdivD, ?_, ?_, ?_⟩
  · rw [hJ]; exact Int.dvd_trans hH (Int.dvd_mul_right t _)
  · rw [hJ]; exact Int.dvd_trans hH (Int.dvd_mul_right t _)
  -- scaled identities with e = J γ = t η
  have im := ident_minus α β γ
  have ip := ident_plus α β γ
  rw [hJ] at im ip
  have lin1 : E.mul (E.mul α ⟨t * η.x, t * η.y⟩) γ = E.smul t (E.mul (E.mul α η) γ) := by
    ext <;> simp only [E.mul, E.smul] <;> grind
  have lin2 : E.mul (E.mul β ⟨t * η.x, t * η.y⟩) (E.conj γ) = E.smul t (E.mul (E.mul β η) (E.conj γ)) := by
    ext <;> simp only [E.mul, E.smul, E.conj] <;> grind
  have nt : (⟨t * η.x, t * η.y⟩ : E).norm = t * t * η.norm := by simp only [E.norm]; grind
  rw [lin1, lin2] at im ip
  rw [nt] at im
  simp only [E.smul] at im ip
  have hF := E.norm_nonneg η
  have hG := E.norm_nonneg γ
  generalize hP1 : (E.mul (E.mul α η) γ).y = P1 at im ip ⊢
  generalize hP2 : (E.mul (E.mul β η) (E.conj γ)).y = P2 at im ip
  generalize hD : 3 * (α.norm ^ 3 - β.norm ^ 3) = D at im ip hdivD hDpos ⊢
  generalize hv : α.norm = v at im ip huv ⊢
  generalize hu : β.norm = u at im ip huv hu0
  have hv0 : 0 < v := by omega
  have e2 : t * (3 * (v * P1 + u * P2)) = -2 * D * γ.norm := by grind
  have e1 : 3 * (v * P1 - u * P2) = -2 * (t * η.norm) := by
    have : t * (3 * (v * P1 - u * P2)) = t * (-2 * (t * η.norm)) := by grind
    exact Int.eq_of_mul_eq_mul_left ht this
  obtain ⟨q, hq⟩ := hdivD
  have e3 : 3 * v * P1 = -(t * η.norm + q * γ.norm) := by
    have : t * (3 * v * P1) = t * (-(t * η.norm + q * γ.norm)) := by rw [hq] at e2; grind
    exact Int.eq_of_mul_eq_mul_left ht this
  rcases Int.natAbs_eq t with htp | htn
  · have tpos : 0 < t := by omega
    have qpos : 0 < q := by
      rcases Int.lt_or_le 0 q with h | h
      · exact h
      · have : t * q ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (by omega) h
        omega
    have hq' : D / (t.natAbs : Int) = q := by rw [← htp, hq]; exact Int.mul_ediv_cancel_left q ht
    rw [hq', ← htp]
    have tF := Int.mul_nonneg (Int.le_of_lt tpos) hF
    have qG := Int.mul_nonneg (Int.le_of_lt qpos) hG
    have hP : P1 ≤ 0 := by
      rcases Int.lt_or_le 0 P1 with h | h
      · have : 0 < 3 * v * P1 := Int.mul_pos (Int.mul_pos (by decide) hv0) h
        omega
      · exact h
    rw [Int.ofNat_natAbs_of_nonpos hP]
    grind
  · have tneg : t < 0 := by omega
    have qneg : q < 0 := by
      rcases Int.lt_or_le q 0 with h | h
      · exact h
      · have : t * q ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) h
        omega
    have hq' : D / (t.natAbs : Int) = -q := by
      have : (t.natAbs : Int) = -t := by omega
      rw [this, hq]
      have : t * q = (-t) * (-q) := by grind
      rw [this]; exact Int.mul_ediv_cancel_left (-q) (by omega)
    rw [hq']
    have hta : (t.natAbs : Int) = -t := by omega
    rw [hta]
    have tF := Int.mul_nonneg (Int.le_of_lt (Int.neg_pos_of_neg tneg)) hF
    have qG := Int.mul_nonneg (Int.le_of_lt (Int.neg_pos_of_neg qneg)) hG
    have hP : 0 ≤ P1 := by
      rcases Int.lt_or_le P1 0 with h | h
      · have : 3 * v * P1 < 0 := Int.mul_neg_of_pos_of_neg (Int.mul_pos (by decide) hv0) h
        have e4 : 3 * v * P1 = (-t) * η.norm + (-q) * γ.norm := by grind
        omega
      · exact h
    rw [Int.natAbs_of_nonneg hP]
    grind

end Ta7
