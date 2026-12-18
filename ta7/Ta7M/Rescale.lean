import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
# Rescaling (proof.txt, page 16): representations of `n k³` and reduced triples

A reduced triple for `n` is `(λ, x, y)` with `x³ + y³ = n λ³`, `0 < x ≤ y`, `gcd(x, y, λ) = 1`.
Every representation of `n k³` comes from exactly one reduced triple with `λ ∣ k`, and conversely.
-/
namespace Ta7R

def IsTriple (n lam x y : ℕ) : Prop :=
  0 < x ∧ x ≤ y ∧ 0 < lam ∧ x ^ 3 + y ^ 3 = n * lam ^ 3 ∧ Nat.gcd (Nat.gcd x y) lam = 1

/-- From a representation `X³ + Y³ = n k³`, divide by `e = gcd(X, Y, k)`. -/
theorem triple_of_rep (n k X Y : ℕ) (hk : 0 < k) (hX : 0 < X) (hXY : X ≤ Y)
    (h : X ^ 3 + Y ^ 3 = n * k ^ 3) :
    let e := Nat.gcd (Nat.gcd X Y) k
    IsTriple n (k / e) (X / e) (Y / e) ∧ k / e ∣ k ∧ X = (k / (k / e)) * (X / e) ∧ Y = (k / (k / e)) * (Y / e) := by
  dsimp only
  have he : 0 < Nat.gcd (Nat.gcd X Y) k := Nat.gcd_pos_of_pos_right _ hk
  have heX : Nat.gcd (Nat.gcd X Y) k ∣ X := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have heY : Nat.gcd (Nat.gcd X Y) k ∣ Y := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have hek : Nat.gcd (Nat.gcd X Y) k ∣ k := Nat.gcd_dvd_right _ _
  generalize hgdef : Nat.gcd (Nat.gcd X Y) k = e at he heX heY hek ⊢
  obtain ⟨x, rfl⟩ := heX
  obtain ⟨y, rfl⟩ := heY
  obtain ⟨l, rfl⟩ := hek
  have hx := Nat.mul_div_cancel_left x he
  have hy := Nat.mul_div_cancel_left y he
  have hl := Nat.mul_div_cancel_left l he
  rw [hx, hy, hl]
  have hl0 : 0 < l := Nat.pos_of_mul_pos_left hk
  have hle : e * l / l = e := Nat.mul_div_cancel e hl0
  refine ⟨⟨Nat.pos_of_mul_pos_left hX, Nat.le_of_mul_le_mul_left hXY he, hl0, ?_, ?_⟩,
    Nat.dvd_mul_left l e, by rw [hle], by rw [hle]⟩
  · have : e ^ 3 * (x ^ 3 + y ^ 3) = e ^ 3 * (n * l ^ 3) := by
      have := h; ring_nf at this ⊢; linarith
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  · -- gcd(e x, e y, e l) = e · gcd(x, y, l), and it equals e
    have hg : Nat.gcd (Nat.gcd (e * x) (e * y)) (e * l) = e * Nat.gcd (Nat.gcd x y) l := by
      rw [Nat.gcd_mul_left, Nat.gcd_mul_left]
    have : e * Nat.gcd (Nat.gcd x y) l = e * 1 := by rw [← hg, mul_one]; exact hgdef
    exact Nat.eq_of_mul_eq_mul_left he this

/-- From a reduced triple with `λ ∣ k`, scale by `k / λ`. -/
theorem rep_of_triple (n k lam x y : ℕ) (ht : IsTriple n lam x y) (hdiv : lam ∣ k) :
    let m := k / lam
    0 < m * x ∨ k = 0 → (m * x) ^ 3 + (m * y) ^ 3 = n * k ^ 3 ∧ m * x ≤ m * y := by
  intro m _
  obtain ⟨_, hxy, hl, he, _⟩ := ht
  obtain ⟨q, rfl⟩ := hdiv
  have hm : m = q := Nat.mul_div_cancel_left q hl
  rw [hm]
  refine ⟨?_, Nat.mul_le_mul_left q hxy⟩
  have : (q * x) ^ 3 + (q * y) ^ 3 = q ^ 3 * (x ^ 3 + y ^ 3) := by ring
  rw [this, he]; ring

/-- The two constructions are mutually inverse on the representation side: a representation
is recovered from its triple. Hence distinct representations of `n k³` give distinct triples. -/
theorem triple_injective (n k X Y X' Y' : ℕ) (hk : 0 < k) (hX : 0 < X) (hXY : X ≤ Y) (h : X ^ 3 + Y ^ 3 = n * k ^ 3)
    (hX' : 0 < X') (hXY' : X' ≤ Y') (h' : X' ^ 3 + Y' ^ 3 = n * k ^ 3)
    (heq : (k / Nat.gcd (Nat.gcd X Y) k, X / Nat.gcd (Nat.gcd X Y) k) =
           (k / Nat.gcd (Nat.gcd X' Y') k, X' / Nat.gcd (Nat.gcd X' Y') k)) : X = X' := by
  obtain ⟨_, _, e1, _⟩ := triple_of_rep n k X Y hk hX hXY h
  obtain ⟨_, _, e1', _⟩ := triple_of_rep n k X' Y' hk hX' hXY' h'
  simp only [Prod.mk.injEq] at heq
  rw [e1, e1', heq.1, heq.2]

end Ta7R

namespace Ta7R
/-- All lcms of sub-lists of `ls` that stay `≤ K0` (the checker's closure computation). -/
def closure (K0 : ℕ) : List ℕ → List ℕ
  | [] => [1]
  | l :: ls => closure K0 ls ++ ((closure K0 ls).map (fun s => Nat.lcm s l)).filter (· ≤ K0)

def lcmList (I : List ℕ) : ℕ := I.foldr Nat.lcm 1

lemma lcmList_pos (I : List ℕ) (h : ∀ x ∈ I, 0 < x) : 0 < lcmList I := by
  induction I with
  | nil => simp [lcmList]
  | cons a t ih =>
    simp only [lcmList, List.foldr_cons]
    exact Nat.lcm_pos (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

/-- Every sub-list lcm `≤ K0` is produced by `closure`. -/
theorem mem_closure (K0 : ℕ) : ∀ {I ls : List ℕ}, I.Sublist ls → (∀ x ∈ ls, 0 < x) →
    lcmList I ≤ K0 → lcmList I ∈ closure K0 ls := by
  intro I ls hs
  induction hs with
  | slnil => intro _ _; simp [closure, lcmList]
  | cons l _ ih =>
    intro hpos hle
    simp only [closure, List.mem_append]
    exact Or.inl (ih (fun x hx => hpos x (by simp [hx])) hle)
  | cons_cons l hsub ih =>
    rename_i I' ls'
    intro hpos hle
    have hposI' : ∀ x ∈ I', 0 < x := fun x hx => hpos x (by simp [hsub.subset hx])
    have hF : 0 < lcmList (l :: I') := lcmList_pos _ (by
      intro x hx; simp at hx; rcases hx with rfl | hx
      · exact hpos _ (by simp)
      · exact hposI' x hx)
    have hdvd : lcmList I' ∣ lcmList (l :: I') := by
      simp only [lcmList, List.foldr_cons]; exact Nat.dvd_lcm_right _ _
    have hle' : lcmList I' ≤ K0 := le_trans (Nat.le_of_dvd hF hdvd) hle
    have := ih (fun x hx => hpos x (by simp [hx])) hle'
    simp only [closure, List.mem_append, List.mem_filter, List.mem_map]
    right
    refine ⟨⟨lcmList I', this, ?_⟩, ?_⟩
    · simp only [lcmList, List.foldr_cons]; exact Nat.lcm_comm _ _
    · have e : Nat.lcm (lcmList I') l = lcmList (l :: I') := by
        simp only [lcmList, List.foldr_cons]; exact Nat.lcm_comm _ _
      simp only [decide_eq_true_eq]; exact hle

/-- If the denominators in a sub-list `I` all divide `k ≤ K0`, their lcm is in the closure, divides `k`,
and is divisible by each of them. -/
theorem closure_witness (K0 k : ℕ) (I ls : List ℕ) (hs : I.Sublist ls) (hpos : ∀ x ∈ ls, 0 < x)
    (hk : 0 < k) (hkK : k ≤ K0) (hdiv : ∀ x ∈ I, x ∣ k) :
    ∃ m ∈ closure K0 ls, m ∣ k ∧ ∀ x ∈ I, x ∣ m := by
  have hm : lcmList I ∣ k := by
    induction I with
    | nil => simp [lcmList]
    | cons a t ih =>
      simp only [lcmList, List.foldr_cons]
      exact Nat.lcm_dvd (hdiv a (by simp)) (ih ((List.sublist_cons_self a t).trans hs)
        (fun x hx => hdiv x (by simp [hx])))
  refine ⟨lcmList I, mem_closure K0 hs hpos (le_trans (Nat.le_of_dvd hk hm) hkK), hm, ?_⟩
  intro x hx
  clear hm hdiv hs
  induction I with
  | nil => simp at hx
  | cons a t ih =>
    simp only [lcmList, List.foldr_cons]
    simp at hx; rcases hx with rfl | hx
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih hx) (Nat.dvd_lcm_right _ _)
end Ta7R
