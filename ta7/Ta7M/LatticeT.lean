import Ta7M.LatticeFast
/-!
# A lattice step that stays with small numbers

* `congStep a b H`: a Hermite basis `(h, 0), (t, f)` of `{g : H ∣ a g₀ + b g₁}`, all entries `≤ H`
  (the modular inverse is untrusted and checked).
* `hnfBasis`: the same for two congruences (the lattice `{γ : H ∣ Jγ}`).
* `latticeAllT`: reduce and enumerate with the form `F = K·N(γ) + H·N(η)`, `η = Jγ/H`, which is
  `Qform / H` on the lattice, so all numbers stay near the bound `L` instead of `H·L`.
-/
namespace Ta7

/-- `(h, t, f)` with every solution of `H ∣ a g₀ + b g₁` equal to `k₀ (h, 0) + k₁ (t, f)`. -/
def congStep (a b H : Int) : Option (Int × Int × Int) :=
  let d1 : Int := Int.gcd a H
  let e : Int := Int.gcd d1 b
  if d1 = 0 ∨ e = 0 then none else
  let f := d1 / e
  let h := H / d1
  let a' := a / d1
  let b' := b / e
  if h = 0 then none else
  let u := (bezoutC a' h).1
  if (a' * u - 1) % h ≠ 0 then none else
  some (h, (-(u * b')) % h, f)

theorem congStep_complete {a b H h t f g0 g1 : Int} (hH : 0 < H)
    (hs : congStep a b H = some (h, t, f)) (hg : H ∣ a * g0 + b * g1) :
    ∃ k0 k1, g0 = k0 * h + k1 * t ∧ g1 = k1 * f := by
  unfold congStep at hs
  simp only at hs
  split at hs
  · simp at hs
  rename_i hne
  push_neg at hne
  obtain ⟨hd1, he⟩ := hne
  split at hs
  · simp at hs
  rename_i hh0
  split at hs
  · simp at hs
  rename_i hinv
  simp only [Option.some.injEq, Prod.mk.injEq] at hs
  obtain ⟨rfl, rfl, rfl⟩ := hs
  set d1 : Int := (Int.gcd a H : Int) with hd1def
  set e : Int := (Int.gcd d1 b : Int) with hedef
  have hd1a : d1 ∣ a := Int.gcd_dvd_left _ _
  have hd1H : d1 ∣ H := Int.gcd_dvd_right _ _
  have hed1 : e ∣ d1 := Int.gcd_dvd_left _ _
  have heb : e ∣ b := Int.gcd_dvd_right _ _
  obtain ⟨a', ha'⟩ := hd1a
  obtain ⟨h', hh'⟩ := hd1H
  obtain ⟨f', hf'⟩ := hed1
  obtain ⟨b', hb'⟩ := heb
  have ediv1 : a / d1 = a' := by rw [ha']; exact Int.mul_ediv_cancel_left _ hd1
  have ediv2 : H / d1 = h' := by rw [hh']; exact Int.mul_ediv_cancel_left _ hd1
  have ediv3 : d1 / e = f' := by rw [hf']; exact Int.mul_ediv_cancel_left _ he
  have ediv4 : b / e = b' := by rw [hb']; exact Int.mul_ediv_cancel_left _ he
  rw [ediv1, ediv2] at hinv ⊢
  rw [ediv3, ediv4]
  rw [ediv2] at hh0
  -- gcd(f', b') = 1
  have hcop : Int.gcd f' b' = 1 := by
    have := Int.gcd_div_gcd_div_gcd (show 0 < Int.gcd d1 b by
      have : (Int.gcd d1 b : Int) ≠ 0 := he
      omega)
    rw [← hedef] at this
    rw [ediv3.symm, ediv4.symm]
    exact this
  -- f' ∣ g1
  have hf1 : f' ∣ g1 := by
    have h1 : d1 ∣ b * g1 := by
      have : d1 ∣ a * g0 + b * g1 := dvd_trans ⟨h', hh'⟩ hg
      have h2 : d1 ∣ a * g0 := ⟨a' * g0, by rw [ha']; ring⟩
      exact (Int.dvd_add_right h2).mp this
    rw [hf', hb'] at h1
    have h2 : f' ∣ b' * g1 := by
      obtain ⟨c, hc⟩ := h1
      exact ⟨c, by
        have : e * (f' * c) = e * (b' * g1) := by linear_combination -hc
        exact (Int.eq_of_mul_eq_mul_left he this).symm⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one h2 hcop
  obtain ⟨k1, hk1⟩ := hf1
  -- h' ∣ a' g0 + b' k1
  have hh2 : h' ∣ a' * g0 + b' * k1 := by
    have : d1 * h' ∣ d1 * (a' * g0 + b' * k1) := by
      rw [← hh']
      have e1 : d1 * (a' * g0 + b' * k1) = a * g0 + b * g1 := by
        rw [ha', hb', hk1, hf']; ring
      rw [e1]; exact hg
    exact Int.dvd_of_mul_dvd_mul_left hd1 this
  set u := (bezoutC a' h').1
  have hinv' : h' ∣ a' * u - 1 := Int.dvd_of_emod_eq_zero (by simpa using hinv)
  have hh3 : h' ∣ g0 - (-(u * b')) % h' * k1 := by
    have m1 : h' ∣ u * (a' * g0 + b' * k1) := dvd_mul_of_dvd_right hh2 u
    have m2 : h' ∣ (a' * u - 1) * g0 := dvd_mul_of_dvd_left hinv' g0
    have m3 : h' ∣ ((-(u * b')) % h' - (-(u * b'))) * k1 := by
      apply dvd_mul_of_dvd_left
      rw [Int.emod_def]; exact ⟨-((-(u * b')) / h'), by ring⟩
    have : g0 - (-(u * b')) % h' * k1 = u * (a' * g0 + b' * k1) - (a' * u - 1) * g0
        - ((-(u * b')) % h' - (-(u * b'))) * k1 := by ring
    rw [this]; exact Int.dvd_sub (Int.dvd_sub m1 m2) m3
  obtain ⟨k0, hk0⟩ := hh3
  exact ⟨k0, k1, by linear_combination hk0, by rw [hk1]; ring⟩


/-- Hermite basis of `{γ : H ∣ Jγ}` with entries at most `H` (two congruence steps). -/
def hnfBasis (m11 m12 m21 m22 H : Int) : Option ((Int × Int) × (Int × Int)) :=
  match congStep (m11 % H) (m12 % H) H with
  | none => none
  | some (h1, t1, f1) =>
    match congStep ((m21 * h1) % H) ((m21 * t1 + m22 * f1) % H) H with
    | none => none
    | some (h2, t2, f2) => some ((h2 * h1, 0), (t2 * h1 + f2 * t1, f2 * f1))

theorem hnfBasis_complete {m11 m12 m21 m22 H g0 g1 : Int} {b : (Int × Int) × (Int × Int)}
    (hH : 0 < H) (hb : hnfBasis m11 m12 m21 m22 H = some b)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1) :
    ∃ j0 j1, g0 = j0 * b.1.1 + j1 * b.2.1 ∧ g1 = j0 * b.1.2 + j1 * b.2.2 := by
  unfold hnfBasis at hb
  split at hb
  · simp at hb
  rename_i h1v t1 f1 hs1
  split at hb
  · simp at hb
  rename_i h2v t2 f2 hs2
  simp only [Option.some.injEq] at hb
  subst hb
  obtain ⟨k0, k1, e0, e1⟩ := congStep_complete hH hs1 (dvd_mod_comb h1)
  have h2' : H ∣ (m21 * h1v) * k0 + (m21 * t1 + m22 * f1) * k1 := by
    have : m21 * g0 + m22 * g1 = (m21 * h1v) * k0 + (m21 * t1 + m22 * f1) * k1 := by
      rw [e0, e1]; ring
    rw [← this]; exact h2
  obtain ⟨j0, j1, c0, c1⟩ := congStep_complete hH hs2 (dvd_mod_comb h2')
  refine ⟨j0, j1, ?_, ?_⟩
  · simp only; rw [e0, c0, c1]; ring
  · simp only; rw [e1, c1]; ring

/-- Untrusted floating-point Lagrange reduction for `F(γ) = K·N(γ) + N(Jγ)/H`. -/
def reduceT (m11 m12 m21 m22 K H : Int) (b : (Int × Int) × (Int × Int)) : Int × Int × Int × Int :=
  let r := goF (Ta7P.fofInt m11) (Ta7P.fofInt m12) (Ta7P.fofInt m21) (Ta7P.fofInt m22)
    (Ta7P.fofInt K) (Ta7P.fofInt H)
    (Ta7P.fofInt b.1.1) (Ta7P.fofInt b.1.2) (Ta7P.fofInt b.2.1) (Ta7P.fofInt b.2.2) 80 1 0 0 1
  let (p, q, r, s) : Int × Int × Int × Int :=
    if r.1.abs < 1.0e15 && r.2.1.abs < 1.0e15 && r.2.2.1.abs < 1.0e15 && r.2.2.2.abs < 1.0e15 then
      (r.1.toInt64.toInt, r.2.1.toInt64.toInt, r.2.2.1.toInt64.toInt, r.2.2.2.toInt64.toInt)
    else (1, 0, 0, 1)
  (p, q, r, s)
where
  goF (a b c d K H bx1 by1 bx2 by2 : Float) : Nat → Float → Float → Float → Float → Float × Float × Float × Float
    | 0, p, q, r, s => (p, q, r, s)
    | fuel + 1, p, q, r, s =>
      let x1 := p * bx1 + q * bx2
      let y1 := p * by1 + q * by2
      let x2 := r * bx1 + s * bx2
      let y2 := r * by1 + s * by2
      let a1 := a * x1 + b * y1
      let c1 := c * x1 + d * y1
      let a2 := a * x2 + b * y2
      let c2 := c * x2 + d * y2
      let A := K * (x1 * x1 + x1 * y1 + y1 * y1) + (a1 * a1 + a1 * c1 + c1 * c1) / H
      let C := K * (x2 * x2 + x2 * y2 + y2 * y2) + (a2 * a2 + a2 * c2 + c2 * c2) / H
      let B := K * (2 * x1 * x2 + x1 * y2 + x2 * y1 + 2 * y1 * y2) +
        (2 * a1 * a2 + a1 * c2 + a2 * c1 + 2 * c1 * c2) / H
      if !(A > 0) then (p, q, r, s) else
      if C < A then goF a b c d K H bx1 by1 bx2 by2 fuel r s p q else
      let j := (B / (2 * A)).round
      if j == 0 || !(j.abs < 1.0e15) then (p, q, r, s) else
      goF a b c d K H bx1 by1 bx2 by2 fuel p q (r - j * p) (s - j * q)

/-- `Qform` at `v₀ b₁ + v₁ b₂` is `H` times the small form, when `J bᵢ = H ηᵢ` and `D = H K`. -/
lemma qform_split {m11 m12 m21 m22 D H K x1 y1 x2 y2 e1 f1 e2 f2 v0 v1 : Int}
    (hD : D = H * K)
    (j1 : m11 * x1 + m12 * y1 = H * e1) (j2 : m21 * x1 + m22 * y1 = H * f1)
    (j3 : m11 * x2 + m12 * y2 = H * e2) (j4 : m21 * x2 + m22 * y2 = H * f2) :
    Qform m11 m12 m21 m22 D (v0 * x1 + v1 * x2) (v0 * y1 + v1 * y2) =
      H * Qf (K * E.norm ⟨x1, y1⟩ + H * E.norm ⟨e1, f1⟩)
             (K * E.norm ⟨x1 + x2, y1 + y2⟩ + H * E.norm ⟨e1 + e2, f1 + f2⟩
               - (K * E.norm ⟨x1, y1⟩ + H * E.norm ⟨e1, f1⟩) - (K * E.norm ⟨x2, y2⟩ + H * E.norm ⟨e2, f2⟩))
             (K * E.norm ⟨x2, y2⟩ + H * E.norm ⟨e2, f2⟩) v0 v1 := by
  have ja : m11 * (v0 * x1 + v1 * x2) + m12 * (v0 * y1 + v1 * y2) = H * (v0 * e1 + v1 * e2) := by
    linear_combination v0 * j1 + v1 * j3
  have jb : m21 * (v0 * x1 + v1 * x2) + m22 * (v0 * y1 + v1 * y2) = H * (v0 * f1 + v1 * f2) := by
    linear_combination v0 * j2 + v1 * j4
  unfold Qform
  rw [ja, jb, hD]
  unfold E.norm Qf
  ring

def latticeAllT (m11 m12 m21 m22 D H L : Int) (f : Int × Int → Bool) : Bool :=
  let K := D / H
  match hnfBasis m11 m12 m21 m22 H with
  | none => latticeAllS m11 m12 m21 m22 D H (H * L) f
  | some b0 =>
    if ¬ (0 < H ∧ H * K = D) then latticeAllS m11 m12 m21 m22 D H (H * L) f else
    let M := reduceT m11 m12 m21 m22 K H b0
    let p := M.1
    let q := M.2.1
    let r := M.2.2.1
    let s := M.2.2.2
    if ¬ (p * s - q * r = 1 ∨ p * s - q * r = -1) then latticeAllS m11 m12 m21 m22 D H (H * L) f else
    let x1 := p * b0.1.1 + q * b0.2.1
    let y1 := p * b0.1.2 + q * b0.2.2
    let x2 := r * b0.1.1 + s * b0.2.1
    let y2 := r * b0.1.2 + s * b0.2.2
    let ja := m11 * x1 + m12 * y1
    let jb := m21 * x1 + m22 * y1
    let jc := m11 * x2 + m12 * y2
    let jd := m21 * x2 + m22 * y2
    if ¬ (ja % H = 0 ∧ jb % H = 0 ∧ jc % H = 0 ∧ jd % H = 0) then
      latticeAllS m11 m12 m21 m22 D H (H * L) f else
    let e1 := ja / H
    let f1 := jb / H
    let e2 := jc / H
    let f2 := jd / H
    let A := K * E.norm ⟨x1, y1⟩ + H * E.norm ⟨e1, f1⟩
    let C := K * E.norm ⟨x2, y2⟩ + H * E.norm ⟨e2, f2⟩
    let B := K * E.norm ⟨x1 + x2, y1 + y2⟩ + H * E.norm ⟨e1 + e2, f1 + f2⟩ - A - C
    if 0 < A ∧ 0 < 4 * A * C - B * B then
      if L < A ∧ -A ≤ B ∧ B ≤ A ∧ A ≤ C then f (0, 0) else
      enumAll A B C L fun w => f (w.1 * x1 + w.2 * x2, w.1 * y1 + w.2 * y2)
    else latticeAllS m11 m12 m21 m22 D H (H * L) f

theorem latticeAllT_complete (m11 m12 m21 m22 D H L g0 g1 : Int) (f : Int × Int → Bool)
    (hall : latticeAllT m11 m12 m21 m22 D H L f = true) (hH : 0 < H)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1)
    (hq : Qform m11 m12 m21 m22 D g0 g1 ≤ H * L) : f (g0, g1) = true := by
  have fb : latticeAllS m11 m12 m21 m22 D H (H * L) f = true → f (g0, g1) = true :=
    fun h => latticeAllS_complete m11 m12 m21 m22 D H (H * L) g0 g1 f h hH h1 h2 hq
  unfold latticeAllT at hall
  simp only at hall
  split at hall
  · exact fb hall
  rename_i b0 hb0
  split at hall
  · exact fb hall
  rename_i hHK
  obtain ⟨-, hK⟩ := not_not.mp hHK
  obtain ⟨w0, w1, e0, e1⟩ := hnfBasis_complete hH hb0 h1 h2
  generalize reduceT m11 m12 m21 m22 (D / H) H b0 = M at hall
  obtain ⟨p, q, r, s⟩ := M
  simp only at hall
  split at hall
  · exact fb hall
  rename_i hdet
  have hdet := not_not.mp hdet
  split at hall
  · exact fb hall
  rename_i hdiv
  obtain ⟨da, db, dc, dd⟩ := not_not.mp hdiv
  set x1 := p * b0.1.1 + q * b0.2.1 with hx1
  set y1 := p * b0.1.2 + q * b0.2.2 with hy1
  set x2 := r * b0.1.1 + s * b0.2.1 with hx2
  set y2 := r * b0.1.2 + s * b0.2.2 with hy2
  have j1 : m11 * x1 + m12 * y1 = H * ((m11 * x1 + m12 * y1) / H) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero da)).symm
  have j2 : m21 * x1 + m22 * y1 = H * ((m21 * x1 + m22 * y1) / H) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero db)).symm
  have j3 : m11 * x2 + m12 * y2 = H * ((m11 * x2 + m12 * y2) / H) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero dc)).symm
  have j4 : m21 * x2 + m22 * y2 = H * ((m21 * x2 + m22 * y2) / H) :=
    (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero dd)).symm
  set ε := p * s - q * r with hεdef
  have hε : ε * ε = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  set v0 := ε * (w0 * s - w1 * r)
  set v1 := ε * (-(w0 * q) + w1 * p)
  have f0 : g0 = v0 * x1 + v1 * x2 := by
    rw [e0, hx1, hx2]; simp only [v0, v1]
    linear_combination (-(w0 * b0.1.1 + w1 * b0.2.1)) * hε
  have f1 : g1 = v0 * y1 + v1 * y2 := by
    rw [e1, hy1, hy2]; simp only [v0, v1]
    linear_combination (-(w0 * b0.1.2 + w1 * b0.2.2)) * hε
  have hsplit := qform_split (v0 := v0) (v1 := v1) (K := D / H) hK.symm j1 j2 j3 j4
  rw [← f0, ← f1] at hsplit
  rw [hsplit] at hq
  have hq' := le_of_mul_le_mul_left hq hH
  split at hall
  · rename_i hpd
    obtain ⟨hA, hDisc⟩ := hpd
    split at hall
    · rename_i hsc
      obtain ⟨hlt, hb1, hb2, hac⟩ := hsc
      by_cases hv : v0 ≠ 0 ∨ v1 ≠ 0
      · exfalso
        have := reduced_min hA hb1 hb2 hac hv
        omega
      · push_neg at hv
        rw [f0, f1, hv.1, hv.2]; simpa using hall
    · rw [enumAll_eq, List.all_eq_true] at hall
      have := hall _ (mem_enum hA (by rw [sq]; exact hDisc) hq')
      simpa [f0, f1] using this
  · exact fb hall

lemma comb_div {H ja jc a b : Int} (hH : H ≠ 0) (h1 : ja % H = 0) (h2 : jc % H = 0) :
    (a * ja + b * jc) / H = a * (ja / H) + b * (jc / H) := by
  have e1 : H * (ja / H) = ja := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)
  have e2 : H * (jc / H) = jc := Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)
  have : a * ja + b * jc = H * (a * (ja / H) + b * (jc / H)) := by
    linear_combination (-a) * e1 + (-b) * e2
  rw [this, Int.mul_ediv_cancel_left _ hH]

/-- `latticeAllT` whose test also receives `η = J g / H`; on the reduced basis `η` is formed from
small precomputed vectors instead of a large product and a division. -/
def latticeAllTE (m11 m12 m21 m22 D H L : Int) (f : Int × Int → Int × Int → Bool) : Bool :=
  let fJ : Int × Int → Bool := fun g => f g ((m11 * g.1 + m12 * g.2) / H, (m21 * g.1 + m22 * g.2) / H)
  let K := D / H
  match hnfBasis m11 m12 m21 m22 H with
  | none => latticeAllS m11 m12 m21 m22 D H (H * L) fJ
  | some b0 =>
    if ¬ (0 < H ∧ H * K = D) then latticeAllS m11 m12 m21 m22 D H (H * L) fJ else
    let M := reduceT m11 m12 m21 m22 K H b0
    let p := M.1
    let q := M.2.1
    let r := M.2.2.1
    let s := M.2.2.2
    if ¬ (p * s - q * r = 1 ∨ p * s - q * r = -1) then latticeAllS m11 m12 m21 m22 D H (H * L) fJ else
    let x1 := p * b0.1.1 + q * b0.2.1
    let y1 := p * b0.1.2 + q * b0.2.2
    let x2 := r * b0.1.1 + s * b0.2.1
    let y2 := r * b0.1.2 + s * b0.2.2
    let ja := m11 * x1 + m12 * y1
    let jb := m21 * x1 + m22 * y1
    let jc := m11 * x2 + m12 * y2
    let jd := m21 * x2 + m22 * y2
    if ¬ (ja % H = 0 ∧ jb % H = 0 ∧ jc % H = 0 ∧ jd % H = 0) then
      latticeAllS m11 m12 m21 m22 D H (H * L) fJ else
    let e1 := ja / H
    let f1 := jb / H
    let e2 := jc / H
    let f2 := jd / H
    let A := K * E.norm ⟨x1, y1⟩ + H * E.norm ⟨e1, f1⟩
    let C := K * E.norm ⟨x2, y2⟩ + H * E.norm ⟨e2, f2⟩
    let B := K * E.norm ⟨x1 + x2, y1 + y2⟩ + H * E.norm ⟨e1 + e2, f1 + f2⟩ - A - C
    if 0 < A ∧ 0 < 4 * A * C - B * B then
      if L < A ∧ -A ≤ B ∧ B ≤ A ∧ A ≤ C then fJ (0, 0) else
      enumAll A B C L fun w =>
        f (w.1 * x1 + w.2 * x2, w.1 * y1 + w.2 * y2) (w.1 * e1 + w.2 * e2, w.1 * f1 + w.2 * f2)
    else latticeAllS m11 m12 m21 m22 D H (H * L) fJ

/-- `(m x + m' y) mod H` from the residues of `m`, `m'` (small numbers). -/
def modC (m m' x y H : Int) : Int := ((m % H) * x + (m' % H) * y) % H

/-- `(m x + m' y) / H` split as quotient part plus residue part (small numbers). -/
def divC (m m' x y H : Int) : Int := (m / H) * x + (m' / H) * y + ((m % H) * x + (m' % H) * y) / H

lemma split_qr (m m' x y H : Int) :
    m * x + m' * y = ((m % H) * x + (m' % H) * y) + H * ((m / H) * x + (m' / H) * y) := by
  have h1 : m % H + H * (m / H) = m := Int.emod_add_mul_ediv m H
  have h2 : m' % H + H * (m' / H) = m' := Int.emod_add_mul_ediv m' H
  linear_combination (-x) * h1 + (-y) * h2

lemma modC_eq (m m' x y H : Int) : modC m m' x y H = (m * x + m' * y) % H := by
  unfold modC; rw [split_qr m m' x y H, Int.add_mul_emod_self_left]

lemma divC_eq (m m' x y H : Int) : divC m m' x y H = (m * x + m' * y) / H := by
  unfold divC
  rcases eq_or_ne H 0 with h | h
  · subst h; simp
  · rw [split_qr m m' x y H, Int.add_mul_ediv_left _ _ h]; ring

def latticeAllTF (m11 m12 m21 m22 D H L : Int) (f : Int × Int → Int × Int → Bool) : Bool :=
  let fJ : Int × Int → Bool := fun g => f g ((m11 * g.1 + m12 * g.2) / H, (m21 * g.1 + m22 * g.2) / H)
  let K := D / H
  match hnfBasis m11 m12 m21 m22 H with
  | none => latticeAllS m11 m12 m21 m22 D H (H * L) fJ
  | some b0 =>
    if ¬ (0 < H ∧ H * K = D) then latticeAllS m11 m12 m21 m22 D H (H * L) fJ else
    let M := reduceT m11 m12 m21 m22 K H b0
    let p := M.1
    let q := M.2.1
    let r := M.2.2.1
    let s := M.2.2.2
    if ¬ (p * s - q * r = 1 ∨ p * s - q * r = -1) then latticeAllS m11 m12 m21 m22 D H (H * L) fJ else
    let x1 := p * b0.1.1 + q * b0.2.1
    let y1 := p * b0.1.2 + q * b0.2.2
    let x2 := r * b0.1.1 + s * b0.2.1
    let y2 := r * b0.1.2 + s * b0.2.2
    if ¬ (modC m11 m12 x1 y1 H = 0 ∧ modC m21 m22 x1 y1 H = 0 ∧ modC m11 m12 x2 y2 H = 0 ∧
        modC m21 m22 x2 y2 H = 0) then
      latticeAllS m11 m12 m21 m22 D H (H * L) fJ else
    let e1 := divC m11 m12 x1 y1 H
    let f1 := divC m21 m22 x1 y1 H
    let e2 := divC m11 m12 x2 y2 H
    let f2 := divC m21 m22 x2 y2 H
    let A := K * E.norm ⟨x1, y1⟩ + H * E.norm ⟨e1, f1⟩
    let C := K * E.norm ⟨x2, y2⟩ + H * E.norm ⟨e2, f2⟩
    let B := K * E.norm ⟨x1 + x2, y1 + y2⟩ + H * E.norm ⟨e1 + e2, f1 + f2⟩ - A - C
    if 0 < A ∧ 0 < 4 * A * C - B * B then
      if L < A ∧ -A ≤ B ∧ B ≤ A ∧ A ≤ C then fJ (0, 0) else
      enumAll A B C L fun w =>
        f (w.1 * x1 + w.2 * x2, w.1 * y1 + w.2 * y2) (w.1 * e1 + w.2 * e2, w.1 * f1 + w.2 * f2)
    else latticeAllS m11 m12 m21 m22 D H (H * L) fJ

theorem latticeAllTE_eq_F : @latticeAllTE = @latticeAllTF := by
  funext m11 m12 m21 m22 D H L f
  unfold latticeAllTE latticeAllTF
  simp only [modC_eq, divC_eq]

theorem latticeAllTE_eq (m11 m12 m21 m22 D H L : Int) (f : Int × Int → Int × Int → Bool) :
    latticeAllTE m11 m12 m21 m22 D H L f = latticeAllT m11 m12 m21 m22 D H L
      (fun g => f g ((m11 * g.1 + m12 * g.2) / H, (m21 * g.1 + m22 * g.2) / H)) := by
  unfold latticeAllTE latticeAllT
  simp only
  split
  · rfl
  rename_i b0 _
  generalize reduceT m11 m12 m21 m22 (D / H) H b0 = M
  obtain ⟨p, q, r, s⟩ := M
  simp only
  generalize p * b0.1.1 + q * b0.2.1 = x1
  generalize p * b0.1.2 + q * b0.2.2 = y1
  generalize r * b0.1.1 + s * b0.2.1 = x2
  generalize r * b0.1.2 + s * b0.2.2 = y2
  split_ifs with c1 c2 c3 c4 c5
  all_goals try rfl
  apply congrArg
  funext w
  have hH : H ≠ 0 := c1.1.ne'
  congr 1
  apply Prod.ext
  · simp only
    rw [show m11 * (w.1 * x1 + w.2 * x2) + m12 * (w.1 * y1 + w.2 * y2)
        = w.1 * (m11 * x1 + m12 * y1) + w.2 * (m11 * x2 + m12 * y2) by ring]
    exact (comb_div hH c3.1 c3.2.2.1).symm
  · simp only
    rw [show m21 * (w.1 * x1 + w.2 * x2) + m22 * (w.1 * y1 + w.2 * y2)
        = w.1 * (m21 * x1 + m22 * y1) + w.2 * (m21 * x2 + m22 * y2) by ring]
    exact (comb_div hH c3.2.1 c3.2.2.2).symm

end Ta7
