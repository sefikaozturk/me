import Ta7M.RectBridge
import Ta7M.Cells
import Ta7M.Core.Reduction
import Mathlib.Data.Rat.Floor
/-!
# Pages 9–10: the bound table, rebuilt and checked

The checker does not trust a stored table. `tableOK tab` checks, for every rectangle of every
sixth and every projection, that the table entry of each ratio bucket the rectangle can reach
dominates the page-4 bounds derived on that rectangle with exact rational arithmetic.

`table_sound`: if `tableOK tab = true`, then every primitive equality whose two pairs share a
sixth and whose sum is below `T` has a minimizing projection that passes `admissible tab`.
-/
set_option linter.unusedSectionVars false

namespace Ta7T
open Ta7R Ta7C Ta7Cell

/-- The root ceiling: `R³ ≥ T > (R-1)³`. -/
def Rc : ℕ := 2919534756

lemma Rc_cube : Ta7.T ≤ Rc ^ 3 := by unfold Ta7.T Rc; norm_num

/-! ## Brackets for `S` at the 769 knots -/

def DEN : ℕ := 2 ^ 36

/-- `q = m/DEN` lies on or below the curve at `t = k/768`. -/
def sOK (k m : ℕ) : Bool := m ^ 3 * 768 ^ 2 + 3 * m * k ^ 2 * DEN ^ 2 ≤ 4 * DEN ^ 3 * 768 ^ 2

/-- Bisection for the largest such `m` (correctness is not needed: `Rect.valid` is checked). -/
def bisect (k : ℕ) : ℕ := go 0 (2 * DEN) 40
where
  go (lo hi : ℕ) : ℕ → ℕ
    | 0 => lo
    | fuel + 1 => if hi ≤ lo + 1 then lo else
        let mid := (lo + hi) / 2
        if sOK k mid then go mid hi fuel else go lo mid fuel

def Slo (k : ℕ) : ℚ := (bisect k : ℚ) / DEN
def Shi (k : ℕ) : ℚ := ((bisect k : ℚ) + 1) / DEN

def rectOf (k1 k2 : ℕ) : Rect where
  t1lo := (k1 : ℚ) / 768
  t1hi := ((k1 : ℚ) + 1) / 768
  t2lo := (k2 : ℚ) / 768
  t2hi := ((k2 : ℚ) + 1) / 768
  s1lo := Slo (k1 + 1)
  s1hi := Shi k1
  s2lo := Slo (k2 + 1)
  s2hi := Shi k2

/-! ## Integer bounds -/

def isqrtUp (q : ℚ) : ℕ := Nat.sqrt ⌈q⌉₊ + 1

lemma le_isqrtUp (q : ℚ) : q ≤ ((isqrtUp q : ℕ) : ℚ) ^ 2 := by
  have h1 := Nat.le_ceil q
  have h2 := Nat.lt_succ_sqrt' ⌈q⌉₊
  have h2' : (⌈q⌉₊ : ℚ) < ((Nat.sqrt ⌈q⌉₊ + 1 : ℕ) : ℚ) ^ 2 := by exact_mod_cast h2
  unfold isqrtUp; linarith

/-- Integer cube root rounded up, by bisection (checked at run time where used). -/
def icbrtUp (N : ℕ) : ℕ := go 0 (N + 1) 128
where
  go (lo hi : ℕ) : ℕ → ℕ
    | 0 => hi
    | fuel + 1 => if hi ≤ lo + 1 then hi else
        let mid := (lo + hi) / 2
        if N ≤ mid ^ 3 then go lo mid fuel else go mid hi fuel

def root6Up (q : ℚ) : ℕ := Nat.sqrt (icbrtUp ⌈q⌉₊) + 1

/-- Bounds for one rectangle and projection. -/
structure PB where
  lv : ℕ
  l1 : ℕ
  l2 : ℕ
  la : ℕ
  blo : ℕ
  bhi : ℕ

def R2 : ℚ := (Rc : ℚ) ^ 2

def pbOf (r : Rect) (i : Fin 3) : PB where
  lv := root6Up (R2 ^ 2 * r.Qv i)
  l1 := isqrtUp (R2 * r.Qf i (i + 1))
  l2 := isqrtUp (R2 * r.Qf i (i + 2))
  la := isqrtUp (R2 ^ 2 * (r.Qf i (i + 1) * r.Qf i (i + 2)))
  blo := ⌊2048 * r.wlo i⌋₊
  bhi := min 2047 ⌊2048 * r.whi i⌋₊

/-- A table entry: bounds on `v`, `vB`, `vC`, `v²Δ` (with `B ≤ C`, `BC = Δ`). -/
structure Ent where
  vmax : ℕ
  small : ℕ
  large : ℕ
  area : ℕ
deriving Inhabited, Repr

def entOK (e : Ent) (pb : PB) : Bool :=
  decide (pb.lv ≤ e.vmax) && decide (min pb.l1 pb.l2 ≤ e.small) &&
  decide (max pb.l1 pb.l2 ≤ e.large) && decide (pb.la ≤ e.area)

def rpOK (tab : Array Ent) (r : Rect) (i : Fin 3) : Bool :=
  let pb := pbOf r i
  decide (0 ≤ r.wlo i) && decide (R2 ^ 2 * r.Qv i ≤ ((pb.lv : ℕ) : ℚ) ^ 6) &&
  (List.range' pb.blo (pb.bhi + 1 - pb.blo)).all (fun b => entOK (tab.getD b default) pb)

def blockEnd (k : ℕ) : ℕ := (k / 128 + 1) * 128

def tableOK (tab : Array Ent) : Bool :=
  (List.range 768).all fun k1 => (List.range' k1 (blockEnd k1 - k1)).all fun k2 =>
    (rectOf k1 k2).valid && (List.finRange 3).all (rpOK tab (rectOf k1 k2))

/-- The test the search applies to a row `v`, gap `Δ` and split `B ≤ C`. -/
def admissible (tab : Array Ent) (v Δ B C : ℕ) : Bool :=
  let e := tab.getD (2048 * Δ / v) default
  decide (2048 * Δ / v < 2048) && decide (v ≤ e.vmax) && decide (v * B ≤ e.small) &&
  decide (v * C ≤ e.large) && decide (v * v * Δ ≤ e.area)

end Ta7T

namespace Ta7T

/-- Build a table as the pointwise maximum over all rectangles (untrusted; `tableOK` checks it). -/
def buildTable : Array Ent := Id.run do
  let mut tab : Array Ent := Array.replicate 2048 ⟨0, 0, 0, 0⟩
  for k1 in List.range 768 do
    for k2 in List.range' k1 (blockEnd k1 - k1) do
      let r := rectOf k1 k2
      for i in List.finRange 3 do
        let pb := pbOf r i
        for b in List.range' pb.blo (pb.bhi + 1 - pb.blo) do
          let e := tab.getD b default
          tab := tab.setIfInBounds b ⟨max e.vmax pb.lv, max e.small (min pb.l1 pb.l2),
            max e.large (max pb.l1 pb.l2), max e.area pb.la⟩
  return tab

end Ta7T

namespace Ta7T
open Ta7R Ta7C Ta7Cell

/-! ## Soundness of the table check -/

lemma gen_bound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m L p : ℕ} (hp : p ≠ 0) {Y : K} {Z Q : ℚ} (hY : 0 < Y) (hYZ : Y ≤ (Z : K))
    (h : (m : K) ^ p ≤ Y * Q) (hL : Z * Q ≤ (L : ℚ) ^ p) : m ≤ L := by
  have hm0 : (0 : K) ≤ (m : K) ^ p := by positivity
  have hQ : (0 : K) ≤ (Q : K) := by
    by_contra hc
    have : Y * (Q : K) < 0 := mul_neg_of_pos_of_neg hY (not_le.mp hc)
    linarith
  have h1 : (m : K) ^ p ≤ ((Z * Q : ℚ) : K) := by
    push_cast; exact h.trans (mul_le_mul_of_nonneg_right hYZ hQ)
  have h2 : ((Z * Q : ℚ) : K) ≤ (((L : ℚ) ^ p : ℚ) : K) := by exact_mod_cast hL
  have h3 : (m : K) ^ p ≤ (L : K) ^ p := by
    have := h1.trans h2; push_cast at this; exact this
  have h4 : m ^ p ≤ L ^ p := by exact_mod_cast h3
  exact (Nat.pow_le_pow_iff_left hp).mp h4

lemma prim_of_gcd {a b c d : ℕ} (h : Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1) :
    ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → p ∣ c → p ∣ d → False := by
  intro p hp ha hb hc hd
  have : p ∣ Nat.gcd (Nat.gcd a b) (Nat.gcd c d) :=
    Nat.dvd_gcd (Nat.dvd_gcd ha hb) (Nat.dvd_gcd hc hd)
  rw [h] at this; exact hp.one_lt.ne' (Nat.dvd_one.mp this)

lemma Δ_split {a b c d : ℕ} (hb : 0 < b) (hbd : b < d) (hdc : d ≤ c) (hca : c < a)
    (heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3)
    (hprim : ∀ p : ℕ, p.Prime → p ∣ a → p ∣ b → p ∣ c → p ∣ d → False) (i : Fin 3) :
    Δ a b c d i = A a b c d (i + 1) * A a b c d (i + 2) := by
  have hprod := A_prod hb hbd hdc hca heq hprim
  have hAΔ := A_mul_Δ a b c d i
  have hA0 := (pos_facts hb hbd hdc hca heq i).2.1
  apply Nat.eq_of_mul_eq_mul_left hA0
  rw [hAΔ, ← hprod]
  fin_cases i <;> simp <;> ring

lemma tableOK_at {tab : Array Ent} (hT : tableOK tab = true) {k1 k2 : ℕ} (h1 : k1 < 768)
    (h12 : k1 ≤ k2) (h2 : k2 < blockEnd k1) :
    (rectOf k1 k2).valid = true ∧ ∀ i, rpOK tab (rectOf k1 k2) i = true := by
  unfold tableOK at hT
  rw [List.all_eq_true] at hT
  have := hT k1 (List.mem_range.mpr h1)
  rw [List.all_eq_true] at this
  have := this k2 (List.mem_range'_1.mpr ⟨h12, by omega⟩)
  simp only [Bool.and_eq_true, List.all_eq_true] at this
  exact ⟨this.1, fun i => this.2 i (List.mem_finRange i)⟩

lemma rpOK_at {tab : Array Ent} {r : Rect} {i : Fin 3} (h : rpOK tab r i = true) :
    0 ≤ r.wlo i ∧ R2 ^ 2 * r.Qv i ≤ (((pbOf r i).lv : ℕ) : ℚ) ^ 6 ∧
    ∀ b, (pbOf r i).blo ≤ b → b ≤ (pbOf r i).bhi → entOK (tab.getD b default) (pbOf r i) = true := by
  unfold rpOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨h1, h2, fun b hb1 hb2 => h3 b (List.mem_range'_1.mpr ⟨hb1, by omega⟩)⟩

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Table soundness.** -/
theorem table_sound (tab : Array Ent) (hT : tableOK tab = true) {a b c d : ℕ}
    (hP : Ta7.IsPrimEq a b c d) (hn : a ^ 3 + b ^ 3 < Ta7.T) {X : K} (hX : 0 < X)
    (hX3 : X ^ 3 = (a : K) ^ 3 + (b : K) ^ 3) :
    ∃ i : Fin 3, (∀ t, score a b c d i ≤ score a b c d t) ∧
      Δ a b c d i = A a b c d (i + 1) * A a b c d (i + 2) ∧
      admissible tab (v a b c d i) (Δ a b c d i) (min (A a b c d (i + 1)) (A a b c d (i + 2)))
        (max (A a b c d (i + 1)) (A a b c d (i + 2))) = true := by
  obtain ⟨hb, hbd, hdc, hca, heq, hgcd, hbin⟩ := hP
  have hprim := prim_of_gcd hgcd
  set n := a ^ 3 + b ^ 3 with hndef
  -- cells
  have hy1 : (c - d) ^ 3 < n := by
    have : (c - d) ^ 3 ≤ c ^ 3 := Nat.pow_le_pow_left (Nat.sub_le c d) 3
    have : 0 < d ^ 3 := Nat.pow_pos (by omega)
    omega
  have hy2 : (a - b) ^ 3 < n := by
    have : (a - b) ^ 3 < a ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    omega
  set k1 := cell n (c - d) with hk1
  set k2 := cell n (a - b) with hk2
  have hb1 : Ta7.bin n (d, c) = k1 / 128 := bin_eq n (d, c)
  have hb2 : Ta7.bin n (b, a) = k2 / 128 := bin_eq n (b, a)
  have hblock : k1 / 128 = k2 / 128 := by rw [← hb1, ← hb2]; exact hbin.symm
  have hk12 : k1 ≤ k2 := by
    apply Nat.findGreatest_mono_left
    intro k hk
    exact hk.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) 3)
  have hk1lt : k1 < 768 := Nat.lt_succ_of_le (cell_le n _)
  have hk2lt : k2 < blockEnd k1 := by unfold blockEnd; omega
  obtain ⟨hv, hrp⟩ := tableOK_at hT hk1lt hk12 hk2lt
  set r := rectOf k1 k2 with hr
  -- the normalized point lies in the rectangle
  set p := np hb hbd hdc hca heq hX hX3
  have hX3n : X ^ 3 = (n : K) := by rw [hX3, hndef]; push_cast; ring
  obtain ⟨c1, c2⟩ := cell_brackets hX hX3n hy1
  obtain ⟨c3, c4⟩ := cell_brackets hX hX3n hy2
  have ecd : ((c - d : ℕ) : K) = (c : K) - d := Nat.cast_sub hdc
  have eab : ((a - b : ℕ) : K) = (a : K) - b := Nat.cast_sub (by omega)
  rw [ecd] at c1 c2; rw [eab] at c3 c4
  have hin : p.InRect r := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [hr, rectOf, p, np] <;> push_cast
    · exact c1
    · exact c2
    · exact c3
    · exact c4
  -- the minimizing projection
  obtain ⟨i, hi⟩ := exists_min a b c d
  obtain ⟨hw, hQv, hent⟩ := rpOK_at (hrp i)
  refine ⟨i, hi, Δ_split hb hbd hdc hca heq hprim i, ?_⟩
  -- bucket
  have hpos := pos_facts hb hbd hdc hca heq i
  have hv0 : 0 < v a b c d i := hpos.2.2
  have hΔv : Δ a b c d i < v a b c d i := by
    have := p.w_lt_one i
    rw [np_w hb hbd hdc hca heq hX hX3 i, div_lt_one (by exact_mod_cast hv0)] at this
    exact_mod_cast this
  obtain ⟨wl, wh⟩ := NPoint.w_in hv hin i
  rw [np_w hb hbd hdc hca heq hX hX3 i] at wl wh
  have eq : (((Δ a b c d i : ℚ) / (v a b c d i : ℚ) : ℚ) : K) = ((Δ a b c d i : ℕ) : K) / (v a b c d i : ℕ) := by
    push_cast; rfl
  rw [← eq] at wl wh
  have wlq : r.wlo i ≤ (Δ a b c d i : ℚ) / v a b c d i := by exact_mod_cast wl
  have whq : (Δ a b c d i : ℚ) / v a b c d i ≤ r.whi i := by exact_mod_cast wh
  have hfl : ⌊(2048 : ℚ) * ((Δ a b c d i : ℚ) / v a b c d i)⌋₊ = 2048 * Δ a b c d i / v a b c d i := by
    rw [← mul_div_assoc, show (2048 : ℚ) * (Δ a b c d i : ℚ) = ((2048 * Δ a b c d i : ℕ) : ℚ) by push_cast; ring]
    exact Rat.natFloor_natCast_div_natCast _ _
  set bk := 2048 * Δ a b c d i / v a b c d i with hbk
  have hbk_lt : bk < 2048 := by
    rw [hbk, Nat.div_lt_iff_lt_mul hv0]; omega
  have hblo : (pbOf r i).blo ≤ bk := by
    simp only [pbOf]; rw [← hfl]
    exact Nat.floor_le_floor (by linarith)
  have hbhi : bk ≤ (pbOf r i).bhi := by
    simp only [pbOf]
    refine le_min (by omega) ?_
    rw [← hfl]; exact Nat.floor_le_floor (by linarith)
  have he := hent bk hblo hbhi
  simp only [entOK, Bool.and_eq_true, decide_eq_true_eq] at he
  obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := he
  -- X < R
  have hXR : X < (Rc : K) := by
    have hT' : (n : K) < (Rc : K) ^ 3 := by
      have := lt_of_lt_of_le hn Rc_cube; exact_mod_cast this
    rw [← hX3n] at hT'
    exact (pow_lt_pow_iff_left₀ hX.le (by positivity) (by norm_num)).mp hT'
  have hX2 : X ^ 2 ≤ ((R2 : ℚ) : K) := by
    simp only [R2]; push_cast; exact pow_le_pow_left₀ hX.le hXR.le 2
  have hX4 : X ^ 4 ≤ ((R2 ^ 2 : ℚ) : K) := by
    simp only [R2]; push_cast
    rw [← pow_mul]; exact pow_le_pow_left₀ hX.le hXR.le 4
  -- the three bounds
  have f1 := first_rect hb hbd hdc hca heq hX hX3 hprim hv hin i (i + 1) hi hw
  have f2 := first_rect hb hbd hdc hca heq hX hX3 hprim hv hin i (i + 2) hi hw
  have fv := v_rect hb hbd hdc hca heq hX hX3 hprim hv hin i hi hw
  have L1 : v a b c d i * A a b c d (i + 1) ≤ (pbOf r i).l1 := by
    apply gen_bound (p := 2) (by norm_num) (pow_pos hX 2) hX2 (by push_cast; exact f1)
    exact le_isqrtUp _
  have L2 : v a b c d i * A a b c d (i + 2) ≤ (pbOf r i).l2 := by
    apply gen_bound (p := 2) (by norm_num) (pow_pos hX 2) hX2 (by push_cast; exact f2)
    exact le_isqrtUp _
  have LV : v a b c d i ≤ (pbOf r i).lv := gen_bound (p := 6) (by norm_num) (pow_pos hX 4) hX4 fv hQv
  have LA : v a b c d i * v a b c d i * Δ a b c d i ≤ (pbOf r i).la := by
    rw [Δ_split hb hbd hdc hca heq hprim i]
    apply gen_bound (p := 2) (by norm_num) (pow_pos hX 4) hX4 (Q := r.Qf i (i + 1) * r.Qf i (i + 2))
    · push_cast
      have := mul_le_mul f1 f2 (sq_nonneg _) ((sq_nonneg _).trans f1)
      calc _ = (((v a b c d i : ℕ) : K) * (A a b c d (i + 1) : ℕ)) ^ 2 *
            (((v a b c d i : ℕ) : K) * (A a b c d (i + 2) : ℕ)) ^ 2 := by ring
        _ ≤ _ := this
        _ = _ := by ring
    · exact le_isqrtUp _
  unfold admissible
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨hbk_lt, LV.trans e1⟩, ?_⟩, ?_⟩, LA.trans e4⟩
  · rw [← Nat.mul_min_mul_left]; exact (min_le_min L1 L2).trans e2
  · rw [← Nat.mul_max_mul_left]; exact (max_le_max L1 L2).trans e3

end Ta7T
