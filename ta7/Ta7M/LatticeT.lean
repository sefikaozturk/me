import Ta7M.LatticeFast
import Ta7M.Pratt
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

/-- Untrusted inverse of `a` mod `h` (extended Euclid on machine integers). -/
def invGo : ℕ → ℕ → ℕ → Int64 → Int64 → Int64
  | 0, _, _, s0, _ => s0
  | n + 1, r0, r1, s0, s1 =>
    if r1 = 0 then s0 else
    invGo n r1 (r0 % r1) s1 (s0 - Int64.ofNat (r0 / r1) * s1)

def invU (a h : ℕ) : ℕ :=
  let s := invGo 100 a h 1 0
  let s' := if s < 0 then s + Int64.ofNat h else s
  s'.toUInt64.toNat % h

lemma dvd_sub_natMod (x h : ℕ) : (h : Int) ∣ (x : Int) - ((x % h : ℕ) : Int) := by
  refine ⟨((x / h : ℕ) : Int), ?_⟩
  have := Nat.div_add_mod x h
  have : (x : Int) = (h : Int) * ((x / h : ℕ) : Int) + ((x % h : ℕ) : Int) := by exact_mod_cast this.symm
  linarith

/-- The common case of `hnfBasis`: when the first row is invertible mod `H`, the lattice of the
first congruence is `(H, 0), (t, 1)` with `t ≡ −m₁₁⁻¹ m₁₂`. Small `Nat` arithmetic only. -/
def hnfQuick (m11 m12 H : Int) (m21 m22 : Int) : Option ((Int × Int) × (Int × Int)) :=
  if H = 1 then some ((1, 0), (0, 1)) else
  if 0 < H ∧ H < 17592186044416 then
    let h := H.toNat
    let a := (m11 % H).toNat
    let b := (m12 % H).toNat
    if Nat.gcd a h ≠ 1 then none else
    let u := invU a h
    if Ta7P.mulMod h a u = 1 then
      let t := (h - Ta7P.mulMod h u b) % h
      -- the other row must vanish too (else the lattice is smaller: leave it to `hnfBasis`)
      if (Ta7P.mulMod h (m21 % H).toNat t + (m22 % H).toNat) % h = 0 then
        some ((H, 0), ((t : ℕ), 1))
      else none
    else none
  else none

theorem hnfQuick_complete {m11 m12 H g0 g1 m21 m22 : Int} {b : (Int × Int) × (Int × Int)}
    (hb : hnfQuick m11 m12 H m21 m22 = some b) (hg : H ∣ m11 * g0 + m12 * g1) :
    ∃ j0 j1, g0 = j0 * b.1.1 + j1 * b.2.1 ∧ g1 = j0 * b.1.2 + j1 * b.2.2 := by
  unfold hnfQuick at hb
  split_ifs at hb with h1 hH
  · simp only [Option.some.injEq] at hb; subst hb
    exact ⟨g0, g1, by simp, by simp⟩
  simp only at hb
  split_ifs at hb with hgcd hinv hrow
  simp only [Ta7P.mulMod_eq, Option.some.injEq] at hb hinv
  subst hb
  simp only
  obtain ⟨hH0, -⟩ := hH
  have hhH : ((H.toNat : ℕ) : Int) = H := Int.toNat_of_nonneg hH0.le
  set h := H.toNat with hhdef
  have hh0 : 0 < h := by omega
  set a := (m11 % H).toNat with hadef
  set bb := (m12 % H).toNat with hbdef
  set u := invU a h
  have ha : (a : Int) = m11 % H := Int.toNat_of_nonneg (Int.emod_nonneg _ hH0.ne')
  have hb' : (bb : Int) = m12 % H := Int.toNat_of_nonneg (Int.emod_nonneg _ hH0.ne')
  -- H ∣ a u − 1
  have d1 : H ∣ (a : Int) * u - 1 := by
    have := dvd_sub_natMod (a * u) h
    rw [hinv, hhH] at this; push_cast at this; exact this
  -- H ∣ u b + t
  set c := u * bb % h with hc
  have hclt : c < h := Nat.mod_lt _ hh0
  have d2 : H ∣ (u : Int) * bb + (((h - c) % h : ℕ) : Int) := by
    have e1 := dvd_sub_natMod (u * bb) h
    rw [← hc, hhH] at e1; push_cast at e1
    rcases Nat.eq_zero_or_pos c with hc0 | hc0
    · rw [hc0] at e1 ⊢; simp only [Nat.sub_zero, Nat.mod_self, Nat.cast_zero, add_zero]
      simpa using e1
    · rw [Nat.mod_eq_of_lt (by omega : h - c < h)]
      have : ((h - c : ℕ) : Int) = (h : Int) - c := by push_cast [Nat.cast_sub hclt.le]; ring
      rw [this, hhH]
      have : (u : Int) * bb + (H - c) = ((u : Int) * bb - c) + H := by ring
      rw [this]; exact Int.dvd_add e1 (dvd_refl H)
  have d3 : H ∣ m11 - a := by rw [ha]; exact ⟨m11 / H, by rw [Int.emod_def]; ring⟩
  have d4 : H ∣ m12 - bb := by rw [hb']; exact ⟨m12 / H, by rw [Int.emod_def]; ring⟩
  set t : Int := (((h - c) % h : ℕ) : Int)
  have key : H ∣ g0 - t * g1 := by
    have : g0 - t * g1 = (u : Int) * (m11 * g0 + m12 * g1) - (u : Int) * g0 * (m11 - a)
        - (u : Int) * g1 * (m12 - bb) - g0 * ((a : Int) * u - 1) - g1 * ((u : Int) * bb + t) := by ring
    rw [this]
    exact Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub (dvd_mul_of_dvd_right hg _)
      (dvd_mul_of_dvd_right d3 _)) (dvd_mul_of_dvd_right d4 _)) (dvd_mul_of_dvd_right d1 _))
      (dvd_mul_of_dvd_right d2 _)
  obtain ⟨j0, hj0⟩ := key
  exact ⟨j0, g1, by linear_combination hj0, by ring⟩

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

def swapB (b : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  ((b.1.2, b.1.1), (b.2.2, b.2.1))

/-- `hnfQuick` on either row, in either coordinate order (the first that applies). -/
def hnfQuick2 (m11 m12 m21 m22 H : Int) : Option ((Int × Int) × (Int × Int)) :=
  match hnfQuick m11 m12 H m21 m22 with
  | some b => some b
  | none =>
  match hnfQuick m21 m22 H m11 m12 with
  | some b => some b
  | none =>
  match hnfQuick m12 m11 H m22 m21 with
  | some b => some (swapB b)
  | none =>
  match hnfQuick m22 m21 H m12 m11 with
  | some b => some (swapB b)
  | none => none

theorem hnfQuick2_complete {m11 m12 m21 m22 H g0 g1 : Int} {b : (Int × Int) × (Int × Int)}
    (hb : hnfQuick2 m11 m12 m21 m22 H = some b)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1) :
    ∃ j0 j1, g0 = j0 * b.1.1 + j1 * b.2.1 ∧ g1 = j0 * b.1.2 + j1 * b.2.2 := by
  have sw : ∀ {a c a' c' : Int} {b' : (Int × Int) × (Int × Int)}, hnfQuick a c H a' c' = some b' →
      H ∣ a * g1 + c * g0 →
      ∃ j0 j1, g0 = j0 * (swapB b').1.1 + j1 * (swapB b').2.1 ∧
        g1 = j0 * (swapB b').1.2 + j1 * (swapB b').2.2 := by
    intro a c a' c' b' hq hd
    obtain ⟨j0, j1, e0, e1⟩ := hnfQuick_complete hq hd
    exact ⟨j0, j1, by simp only [swapB]; exact e1, by simp only [swapB]; exact e0⟩
  unfold hnfQuick2 at hb
  split at hb
  · rename_i b' hq; simp only [Option.some.injEq] at hb; subst hb; exact hnfQuick_complete hq h1
  split at hb
  · rename_i b' hq; simp only [Option.some.injEq] at hb; subst hb; exact hnfQuick_complete hq h2
  split at hb
  · rename_i b' hq; simp only [Option.some.injEq] at hb; subst hb
    exact sw hq (by rw [add_comm]; exact h1)
  split at hb
  · rename_i b' hq; simp only [Option.some.injEq] at hb; subst hb
    exact sw hq (by rw [add_comm]; exact h2)
  · simp at hb

/-- `hnfQuick2`, after dividing out a factor common to `J` (mod `H`) and `H`. -/
def hnfQuick3 (m11 m12 m21 m22 H : Int) : Option ((Int × Int) × (Int × Int)) :=
  match hnfQuick2 m11 m12 m21 m22 H with
  | some b => some b
  | none =>
    let r11 := m11 % H
    let r12 := m12 % H
    let r21 := m21 % H
    let r22 := m22 % H
    let g : Int := Int.gcd (Int.gcd (Int.gcd (Int.gcd r11 r12) r21) r22) H
    if 1 < g then hnfQuick2 (r11 / g) (r12 / g) (r21 / g) (r22 / g) (H / g) else none

lemma div_common {H m n g0 g1 g : Int} (hg : g ≠ 0) (hgH : g ∣ H) (hgm : g ∣ m % H) (hgn : g ∣ n % H)
    (h : H ∣ m * g0 + n * g1) : H / g ∣ (m % H) / g * g0 + (n % H) / g * g1 := by
  have h' : H ∣ (m % H) * g0 + (n % H) * g1 := by
    have : (m % H) * g0 + (n % H) * g1 = (m * g0 + n * g1) - H * ((m / H) * g0 + (n / H) * g1) := by
      rw [Int.emod_def, Int.emod_def]; ring
    rw [this]; exact Int.dvd_sub h (dvd_mul_right _ _)
  obtain ⟨a, ha⟩ := hgm
  obtain ⟨b, hb⟩ := hgn
  obtain ⟨c, hc⟩ := hgH
  rw [ha, hb, hc, Int.mul_ediv_cancel_left _ hg, Int.mul_ediv_cancel_left _ hg,
    Int.mul_ediv_cancel_left _ hg]
  rw [ha, hb, hc] at h'
  obtain ⟨k, hk⟩ := h'
  exact ⟨k, by
    have : g * (a * g0 + b * g1) = g * (c * k) := by linear_combination hk
    exact Int.eq_of_mul_eq_mul_left hg this⟩

theorem hnfQuick3_complete {m11 m12 m21 m22 H g0 g1 : Int} {b : (Int × Int) × (Int × Int)}
    (hb : hnfQuick3 m11 m12 m21 m22 H = some b)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1) :
    ∃ j0 j1, g0 = j0 * b.1.1 + j1 * b.2.1 ∧ g1 = j0 * b.1.2 + j1 * b.2.2 := by
  unfold hnfQuick3 at hb
  split at hb
  · rename_i b' hq; simp only [Option.some.injEq] at hb; subst hb; exact hnfQuick2_complete hq h1 h2
  simp only at hb
  split_ifs at hb with hg1
  set g : Int := (Int.gcd (Int.gcd (Int.gcd (Int.gcd (m11 % H) (m12 % H)) (m21 % H)) (m22 % H)) H : Int)
    with hgdef
  have hg0 : g ≠ 0 := by omega
  have gH : g ∣ H := Int.gcd_dvd_right _ _
  have g4 : g ∣ (Int.gcd (Int.gcd (Int.gcd (m11 % H) (m12 % H)) (m21 % H)) (m22 % H) : Int) :=
    Int.gcd_dvd_left _ _
  have g22 : g ∣ m22 % H := g4.trans (Int.gcd_dvd_right _ _)
  have g3 := g4.trans (Int.gcd_dvd_left (Int.gcd (Int.gcd (m11 % H) (m12 % H)) (m21 % H) : Int) (m22 % H))
  have g21 : g ∣ m21 % H := g3.trans (Int.gcd_dvd_right _ _)
  have g2 := g3.trans (Int.gcd_dvd_left (Int.gcd (m11 % H) (m12 % H) : Int) (m21 % H))
  have g11 : g ∣ m11 % H := g2.trans (Int.gcd_dvd_left _ _)
  have g12 : g ∣ m12 % H := g2.trans (Int.gcd_dvd_right _ _)
  exact hnfQuick2_complete hb (div_common hg0 gH g11 g12 h1) (div_common hg0 gH g21 g22 h2)

/-- `hnfQuick2` when it applies, else `hnfBasis`. -/
def hnfPick (m11 m12 m21 m22 H : Int) : Option ((Int × Int) × (Int × Int)) :=
  match hnfQuick3 m11 m12 m21 m22 H with
  | some b => some b
  | none => hnfBasis m11 m12 m21 m22 H

theorem hnfPick_complete {m11 m12 m21 m22 H g0 g1 : Int} {b : (Int × Int) × (Int × Int)}
    (hH : 0 < H) (hb : hnfPick m11 m12 m21 m22 H = some b)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1) :
    ∃ j0 j1, g0 = j0 * b.1.1 + j1 * b.2.1 ∧ g1 = j0 * b.1.2 + j1 * b.2.2 := by
  unfold hnfPick at hb
  split at hb
  · rename_i b' hq
    simp only [Option.some.injEq] at hb; subst hb
    exact hnfQuick3_complete hq h1 h2
  · exact hnfBasis_complete hH hb h1 h2

/-- Lagrange reduction of a basis for the norm form `N`, recorded as a transform of the input
basis. Untrusted: `sparseZero` checks the result. All numbers stay near `H`. -/
def gaussGo : ℕ → Int → Int → Int → Int → Int → Int → Int → Int → Int × Int × Int × Int
  | 0, _, _, _, _, p, q, r, s => (p, q, r, s)
  | n + 1, x1, y1, x2, y2, p, q, r, s =>
    let A := x1 * x1 + x1 * y1 + y1 * y1
    let C := x2 * x2 + x2 * y2 + y2 * y2
    if C < A then gaussGo n x2 y2 x1 y1 r s p q else
    if A ≤ 0 then (p, q, r, s) else
    let B := 2 * x1 * x2 + x1 * y2 + x2 * y1 + 2 * y1 * y2
    let k := (B + A) / (2 * A)
    if k = 0 then (p, q, r, s) else
    gaussGo n x1 y1 (x2 - k * x1) (y2 - k * y1) p q (r - k * p) (s - k * q)

/-- `gaussGo` in floating point (coordinates are below `2⁵³`); untrusted like `gaussGo`. -/
def gaussGoF : ℕ → Float → Float → Float → Float → Float → Float → Float → Float →
    Float × Float × Float × Float
  | 0, _, _, _, _, p, q, r, s => (p, q, r, s)
  | n + 1, x1, y1, x2, y2, p, q, r, s =>
    let A := x1 * x1 + x1 * y1 + y1 * y1
    let C := x2 * x2 + x2 * y2 + y2 * y2
    if C < A then gaussGoF n x2 y2 x1 y1 r s p q else
    if A ≤ 0 then (p, q, r, s) else
    let B := 2 * x1 * x2 + x1 * y2 + x2 * y1 + 2 * y1 * y2
    let k := (B / (2 * A)).round
    if k == 0 then (p, q, r, s) else
    gaussGoF n x1 y1 (x2 - k * x1) (y2 - k * y1) p q (r - k * p) (s - k * q)

/-- The transform found by `gaussGoF`, as integers. -/
def gaussT (b0 : (Int × Int) × (Int × Int)) : Int × Int × Int × Int :=
  let M := gaussGoF 64 (Ta7P.fofInt b0.1.1) (Ta7P.fofInt b0.1.2) (Ta7P.fofInt b0.2.1)
    (Ta7P.fofInt b0.2.2) 1 0 0 1
  (M.1.toInt64.toInt, M.2.1.toInt64.toInt, M.2.2.1.toInt64.toInt, M.2.2.2.toInt64.toInt)

/-- `true` when the lattice spanned by `b0` has no nonzero `g` with `D N(g) ≤ H L`: the shortest
vector for `N` (from a checked reduced basis) is already too long. This is the common case. -/
def sparseZero (D H L : Int) (b0 : (Int × Int) × (Int × Int)) : Bool :=
  let M := gaussT b0
  let p := M.1
  let q := M.2.1
  let r := M.2.2.1
  let s := M.2.2.2
  let x1 := p * b0.1.1 + q * b0.2.1
  let y1 := p * b0.1.2 + q * b0.2.2
  let x2 := r * b0.1.1 + s * b0.2.1
  let y2 := r * b0.1.2 + s * b0.2.2
  let A := E.norm ⟨x1, y1⟩
  let C := E.norm ⟨x2, y2⟩
  let B := E.norm ⟨x1 + x2, y1 + y2⟩ - A - C
  decide (0 < D ∧ (p * s - q * r = 1 ∨ p * s - q * r = -1) ∧ 0 < A ∧ -A ≤ B ∧ B ≤ A ∧ A ≤ C ∧
    H * L < D * A)

theorem sparseZero_spec {D H L : Int} {b0 : (Int × Int) × (Int × Int)} (h : sparseZero D H L b0 = true)
    (w0 w1 : Int) (hq : D * E.norm ⟨w0 * b0.1.1 + w1 * b0.2.1, w0 * b0.1.2 + w1 * b0.2.2⟩ ≤ H * L) :
    w0 * b0.1.1 + w1 * b0.2.1 = 0 ∧ w0 * b0.1.2 + w1 * b0.2.2 = 0 := by
  unfold sparseZero at h
  generalize gaussT b0 = M at h
  obtain ⟨p, q, r, s⟩ := M
  simp only [decide_eq_true_eq] at h
  obtain ⟨hD, hdet, hA, hb1, hb2, hac, hlt⟩ := h
  set x1 := p * b0.1.1 + q * b0.2.1 with hx1
  set y1 := p * b0.1.2 + q * b0.2.2 with hy1
  set x2 := r * b0.1.1 + s * b0.2.1 with hx2
  set y2 := r * b0.1.2 + s * b0.2.2 with hy2
  set ε := p * s - q * r with hεdef
  have hε : ε * ε = 1 := by rcases hdet with h | h <;> rw [h] <;> norm_num
  set v0 := ε * (w0 * s - w1 * r)
  set v1 := ε * (-(w0 * q) + w1 * p)
  have f0 : w0 * b0.1.1 + w1 * b0.2.1 = v0 * x1 + v1 * x2 := by
    rw [hx1, hx2]; simp only [v0, v1]
    linear_combination (-(w0 * b0.1.1 + w1 * b0.2.1)) * hε
  have f1 : w0 * b0.1.2 + w1 * b0.2.2 = v0 * y1 + v1 * y2 := by
    rw [hy1, hy2]; simp only [v0, v1]
    linear_combination (-(w0 * b0.1.2 + w1 * b0.2.2)) * hε
  have hN : E.norm ⟨v0 * x1 + v1 * x2, v0 * y1 + v1 * y2⟩ =
      Qf (E.norm ⟨x1, y1⟩) (E.norm ⟨x1 + x2, y1 + y2⟩ - E.norm ⟨x1, y1⟩ - E.norm ⟨x2, y2⟩)
        (E.norm ⟨x2, y2⟩) v0 v1 := by
    simp only [E.norm, Qf]; ring
  rw [f0, f1] at hq ⊢
  by_cases hv : v0 ≠ 0 ∨ v1 ≠ 0
  · exfalso
    have hm := reduced_min hA hb1 hb2 hac hv
    rw [← hN] at hm
    have : D * E.norm ⟨x1, y1⟩ ≤ D * E.norm ⟨v0 * x1 + v1 * x2, v0 * y1 + v1 * y2⟩ :=
      mul_le_mul_of_nonneg_left hm hD.le
    omega
  · push_neg at hv
    rw [hv.1, hv.2]; simp

def latticeAllT (m11 m12 m21 m22 D H L : Int) (f : Int × Int → Bool) : Bool :=
  let K := D / H
  match hnfPick m11 m12 m21 m22 H with
  | none => latticeAllS m11 m12 m21 m22 D H (H * L) f
  | some b0 =>
    if ¬ (0 < H ∧ H * K = D) then latticeAllS m11 m12 m21 m22 D H (H * L) f else
    if sparseZero D H L b0 then f (0, 0) else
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
  obtain ⟨w0, w1, e0, e1⟩ := hnfPick_complete hH hb0 h1 h2
  split at hall
  · rename_i hsp
    have hq0 : D * E.norm ⟨w0 * b0.1.1 + w1 * b0.2.1, w0 * b0.1.2 + w1 * b0.2.2⟩ ≤ H * L := by
      rw [← e0, ← e1]; unfold Qform at hq
      have := E.norm_nonneg ⟨m11 * g0 + m12 * g1, m21 * g0 + m22 * g1⟩
      linarith
    obtain ⟨z0, z1⟩ := sparseZero_spec hsp w0 w1 hq0
    rw [e0, e1, z0, z1]; exact hall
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
  match hnfPick m11 m12 m21 m22 H with
  | none => latticeAllS m11 m12 m21 m22 D H (H * L) fJ
  | some b0 =>
    if ¬ (0 < H ∧ H * K = D) then latticeAllS m11 m12 m21 m22 D H (H * L) fJ else
    if sparseZero D H L b0 then fJ (0, 0) else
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
    exact (comb_div hH c4.1 c4.2.2.1).symm
  · simp only
    rw [show m21 * (w.1 * x1 + w.2 * x2) + m22 * (w.1 * y1 + w.2 * y2)
        = w.1 * (m21 * x1 + m22 * y1) + w.2 * (m21 * x2 + m22 * y2) by ring]
    exact (comb_div hH c4.2.1 c4.2.2.2).symm

end Ta7
