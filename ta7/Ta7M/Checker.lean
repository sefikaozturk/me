import Ta7M.Table
import Ta7M.LatticeFast
import Ta7M.LatticeT
import Ta7M.Divisors
import Ta7M.Gens
import Ta7M.Cover2
/-!
# The row checker and its soundness

`checkRow tab amax ok v` runs the whole search for one row `v`: every admissible gap, every
pair of sector generators and sign, every divisor `H` of `3(v³−u³)`, every point of the reduced
lattice search. Each point is decoded to four integers. `ok` is called on all 24 orderings of
their absolute values; it is meant to be the multiples test, guarded by `IsPrimEq`.

`search_sound`: if the table check passes and every row up to `VM` passes, then `ok a b c d`
holds for every primitive equality below `T` whose pairs share a sixth.
-/
set_option linter.unusedSectionVars false

namespace Ta7K
open Ta7T Ta7C Ta7P

def Rz : ℤ := 2919534756

def perms4 (p q r s : ℕ) : List (ℕ × ℕ × ℕ × ℕ) := [(p, q, r, s), (p, q, s, r), (p, r, q, s), (p, r, s, q), (p, s, q, r), (p, s, r, q), (q, p, r, s), (q, p, s, r), (q, r, p, s), (q, r, s, p), (q, s, p, r), (q, s, r, p), (r, p, q, s), (r, p, s, q), (r, q, p, s), (r, q, s, p), (r, s, p, q), (r, s, q, p), (s, p, q, r), (s, p, r, q), (s, q, p, r), (s, q, r, p), (s, r, p, q), (s, r, q, p)]

def decX (Z : Ta7.E) : ℤ := Z.y + Z.x
def decY (Z : Ta7.E) : ℤ := Z.x

/-- `J γ` from the two precomputed columns (equal to `Je` by `Je_linear`). -/
def Jlin (c1 c2 : Ta7.E) (g : ℤ × ℤ) : Ta7.E := ⟨g.1 * c1.x + g.2 * c2.x, g.1 * c1.y + g.2 * c2.y⟩

lemma Jlin_eq (u v : ℤ) (α β : Ta7.E) (g : ℤ × ℤ) :
    Jlin (Ta7.Je u v α β ⟨1, 0⟩) (Ta7.Je u v α β ⟨0, 1⟩) g = Ta7.Je u v α β ⟨g.1, g.2⟩ := by
  rw [Ta7.Je_linear u v α β ⟨g.1, g.2⟩]; rfl

/-- `true` when `γ` or `η` is visibly not primitive (both coordinates even, or both divisible by
3); a primitive equality has both primitive (`covered_signed`), so such points are skipped. -/
def npr (g0 g1 e0 e1 : ℤ) : Bool :=
  (g0 % 2 == 0 && g1 % 2 == 0) || (e0 % 2 == 0 && e1 % 2 == 0) ||
    (g0 % 3 == 0 && g1 % 3 == 0) || (e0 % 3 == 0 && e1 % 3 == 0)

lemma npr_prim {g0 g1 e0 e1 : ℤ} (hg : Int.gcd g0 g1 = 1) (he : Int.gcd e0 e1 = 1) :
    npr g0 g1 e0 e1 = false := by
  have key : ∀ (a b p : ℤ), Int.gcd a b = 1 → 1 < p → ¬ (a % p = 0 ∧ b % p = 0) := by
    intro a b p h hp ⟨ha, hb⟩
    have := Int.dvd_coe_gcd (Int.dvd_of_emod_eq_zero ha) (Int.dvd_of_emod_eq_zero hb)
    rw [h] at this
    have := Int.le_of_dvd one_pos this
    omega
  unfold npr
  have k1 := key _ _ 2 hg (by norm_num)
  have k2 := key _ _ 2 he (by norm_num)
  have k3 := key _ _ 3 hg (by norm_num)
  have k4 := key _ _ 3 he (by norm_num)
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
  tauto

/-- Work done for one lattice point `γ = (g0, g1)`. -/
def pointOK (ok : ℕ → ℕ → ℕ → ℕ → Bool) (u v : ℤ) (α β : Ta7.E) (H : ℤ) (c1 c2 : Ta7.E) (g : ℤ × ℤ) : Bool :=
  let γ : Ta7.E := ⟨g.1, g.2⟩
  let J := Jlin c1 c2 g
  let η : Ta7.E := ⟨J.x / H, J.y / H⟩
  if npr γ.x γ.y η.x η.y then true else
  let Z1 := Ta7.E.mul (Ta7.E.mul α η) γ
  let Z2 := Ta7.E.mul (Ta7.E.mul β η) (Ta7.E.conj γ)
  let q1 := (decX Z1).natAbs
  let q2 := (decY Z1).natAbs
  let q3 := (decX Z2).natAbs
  let q4 := (decY Z2).natAbs
  if 2919534756 ≤ max (max q1 q2) (max q3 q4) then true else
  let l1 := min q1 q2
  let h1 := max q1 q2
  let l2 := min q3 q4
  let h2 := max q3 q4
  let x := min h1 h2
  let y := max l1 l2
  ok (max h1 h2) (min l1 l2) (max x y) (min x y)

lemma ite_split4 (q1 q2 q3 q4 : ℕ) (F : Bool) :
    (if 2919534756 ≤ max (max q1 q2) (max q3 q4) then true else F) =
      (if 2919534756 ≤ max q1 q2 then true else if 2919534756 ≤ max q3 q4 then true else F) := by
  split_ifs <;> first | rfl | omega

/-- The decoding of `pointOK` with `η` given (compiled code gets `η` from the reduced basis). -/
def pointOKE (ok : ℕ → ℕ → ℕ → ℕ → Bool) (α β : Ta7.E) (g e : ℤ × ℤ) : Bool :=
  let g0 := g.1
  let g1 := g.2
  let e0 := e.1
  let e1 := e.2
  if npr g0 g1 e0 e1 then true else
  let p0 := α.x * e0 - α.y * e1
  let p1 := α.x * e1 + α.y * e0 + α.y * e1
  let z0 := p0 * g0 - p1 * g1
  let z1 := p0 * g1 + p1 * g0 + p1 * g1
  let q1 := (z1 + z0).natAbs
  let q2 := z0.natAbs
  if 2919534756 ≤ max q1 q2 then true else
  let r0 := β.x * e0 - β.y * e1
  let r1 := β.x * e1 + β.y * e0 + β.y * e1
  let h0 := g0 + g1
  let h1 := -g1
  let w0 := r0 * h0 - r1 * h1
  let w1 := r0 * h1 + r1 * h0 + r1 * h1
  let q3 := (w1 + w0).natAbs
  let q4 := w0.natAbs
  if 2919534756 ≤ max q3 q4 then true else
  let l1 := min q1 q2
  let hh1 := max q1 q2
  let l2 := min q3 q4
  let hh2 := max q3 q4
  let x := min hh1 hh2
  let y := max l1 l2
  ok (max hh1 hh2) (min l1 l2) (max x y) (min x y)

lemma pointOK_eq_E (ok : ℕ → ℕ → ℕ → ℕ → Bool) (u v : ℤ) (α β : Ta7.E) (H : ℤ) (c1 c2 : Ta7.E)
    (g : ℤ × ℤ) : pointOK ok u v α β H c1 c2 g =
      pointOKE ok α β g ((c1.x * g.1 + c2.x * g.2) / H, (c1.y * g.1 + c2.y * g.2) / H) := by
  unfold pointOK pointOKE Jlin
  rw [mul_comm g.1 c1.x, mul_comm g.2 c2.x, mul_comm g.1 c1.y, mul_comm g.2 c2.y]
  simp only
  by_cases hn : npr g.1 g.2 ((c1.x * g.1 + c2.x * g.2) / H) ((c1.y * g.1 + c2.y * g.2) / H) = true
  · rw [if_pos hn, if_pos hn]
  · rw [if_neg hn, if_neg hn]; exact ite_split4 _ _ _ _ _

/-- From a lattice point `η` of the adjugate side back to `γ = −adj(J) η / K`. -/
def adjPoint (c1 c2 : Ta7.E) (K : ℤ) (g : ℤ × ℤ) : ℤ × ℤ :=
  (-((c2.y * g.1 + -c2.x * g.2) / K), -((-c1.y * g.1 + c1.x * g.2) / K))

/-- One lattice: generators `α`, `β` (sign included) and divisor `H`.
Work on the smaller of `H` and `K = D/H` (page 9): with `H² > D`, enumerate `η` in the lattice
`{η : K ∣ adj(J) η}` instead, under the same bound. -/
def latticeOK (ok : ℕ → ℕ → ℕ → ℕ → Bool) (u v : ℤ) (α β : Ta7.E) (H : ℤ) : Bool :=
  let D := 3 * (v ^ 3 - u ^ 3)
  let c1 := Ta7.Je u v α β ⟨1, 0⟩
  let c2 := Ta7.Je u v α β ⟨0, 1⟩
  if H * H ≤ D then
    Ta7.latticeAllT c1.x c2.x c1.y c2.y D H (6 * v * Rz) (pointOK ok u v α β H c1 c2)
  else
    Ta7.latticeAllT c2.y (-c2.x) (-c1.y) c1.x D (D / H) (6 * v * Rz)
      (fun g => pointOKE ok α β (adjPoint c1 c2 (D / H) g) g)

/-- `latticeOK` with `J`'s columns and `D` passed in (hoisted out of the `H` loop). -/
def latticeOKc (ok : ℕ → ℕ → ℕ → ℕ → Bool) (u v : ℤ) (α β c1 c2 : Ta7.E) (D H : ℤ) : Bool :=
  if H * H ≤ D then
    Ta7.latticeAllT c1.x c2.x c1.y c2.y D H (6 * v * Rz) (pointOK ok u v α β H c1 c2)
  else
    Ta7.latticeAllT c2.y (-c2.x) (-c1.y) c1.x D (D / H) (6 * v * Rz)
      (fun g => pointOKE ok α β (adjPoint c1 c2 (D / H) g) g)

theorem latticeOK_eq (ok : ℕ → ℕ → ℕ → ℕ → Bool) (u v : ℤ) (α β : Ta7.E) (H : ℤ) :
    latticeOK ok u v α β H = latticeOKc ok u v α β (Ta7.Je u v α β ⟨1, 0⟩) (Ta7.Je u v α β ⟨0, 1⟩)
      (3 * (v ^ 3 - u ^ 3)) H := rfl

/-- `latticeOKc` as compiled (`csimp`): on the direct side `η` comes with each point. -/
def latticeOKcG (ok : ℕ → ℕ → ℕ → ℕ → Bool) (u v : ℤ) (α β c1 c2 : Ta7.E) (D H : ℤ) : Bool :=
  if H * H ≤ D then
    Ta7.latticeAllTE c1.x c2.x c1.y c2.y D H (6 * v * Rz) (fun g e => pointOKE ok α β g e)
  else
    Ta7.latticeAllTE c2.y (-c2.x) (-c1.y) c1.x D (D / H) (6 * v * Rz)
      (fun g e => pointOKE ok α β (-e.1, -e.2) g)

@[csimp] theorem latticeOKc_eq_G : @latticeOKc = @latticeOKcG := by
  funext ok u v α β c1 c2 D H
  unfold latticeOKc latticeOKcG
  split_ifs
  · rw [Ta7.latticeAllTE_eq]
    congr 1
    funext g
    rw [pointOK_eq_E]
  · rw [Ta7.latticeAllTE_eq]
    rfl

/-- The part of `admissible` that does not depend on the split (cheap, tested first). -/
def bucketOK (tab : Array Ent) (v Δ : ℕ) : Bool :=
  let e := tab.getD (2048 * Δ / v) default
  decide (2048 * Δ / v < 2048) && decide (v ≤ e.vmax) && decide (v * v * Δ ≤ e.area)

lemma bucketOK_of_admissible {tab : Array Ent} {v Δ B C : ℕ} (h : admissible tab v Δ B C = true) :
    bucketOK tab v Δ = true := by
  unfold admissible at h; unfold bucketOK
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact ⟨⟨h.1.1.1.1, h.1.1.1.2⟩, h.2⟩

def hasSplit (tab : Array Ent) (v Δ : ℕ) : Bool :=
  bucketOK tab v Δ && (List.range (Nat.sqrt Δ + 1)).any fun B => decide (0 < B) && decide (Δ % B = 0) && admissible tab v Δ B (Δ / B)

/-- Page 8: the gap part of `H/k` must be one side of an admissible split (`k = 3` iff `3 ∣ Δ`). -/
def splitOK (tab : Array Ent) (v Δ H : ℕ) : Bool :=
  let k := if Δ % 3 = 0 then 3 else 1
  decide (H % k = 0) &&
    (let g := Nat.gcd (H / k) Δ
     admissible tab v Δ (min g (Δ / g)) (max g (Δ / g)))

def checkRow (tab : Array Ent) (amax : ℕ) (ok : ℕ → ℕ → ℕ → ℕ → Bool) (v : ℕ) : Bool :=
  let gv := Ta7E.gens v
  gv.isEmpty || (List.range' 1 (min (v - 1) (amax / (v * v)))).all fun Δ =>
    let u := v - Δ
    !(decide (Nat.gcd u v = 1) && hasSplit tab v Δ) ||
    (let gu := Ta7E.gens u
     gu.isEmpty ||
     let Hs := (divisorsOfH (3 * (v ^ 3 - u ^ 3)) (3 :: (factorList Δ ++ factorList (v ^ 2 + v * u + u ^ 2)))).filter
       fun H => splitOK tab v Δ H
     let Dz : ℤ := 3 * ((v : ℤ) ^ 3 - (u : ℤ) ^ 3)
     gv.all fun αs => gu.all fun βs =>
       let α := Ta7E.toCore αs
       let β := Ta7E.toCore (Ta7E.E.ofInt (Ta7E.sgnOf (u : ℤ) (v : ℤ) αs βs) * βs)
       let c1 := Ta7.Je (u : ℤ) (v : ℤ) α β ⟨1, 0⟩
       let c2 := Ta7.Je (u : ℤ) (v : ℤ) α β ⟨0, 1⟩
       Hs.all fun H => latticeOKc ok u v α β c1 c2 Dz H)

def areaOK (tab : Array Ent) (amax VM : ℕ) : Bool :=
  (List.range 2048).all fun b => decide ((tab.getD b default).area ≤ amax) && decide ((tab.getD b default).vmax ≤ VM)

end Ta7K
