/- Exactly seven representations of Christian Boyer's candidate for Taxicab(7).
   This checks the count at a single integer. The minimality question remains open.
   Lean 4.38.0-rc1, standard library only. Run with lean -s65536 ExactCount.lean
   Candidate reference: https://cs.uwaterloo.ca/journals/JIS/VOL11/Boyer/boyer.pdf
-/
import Std
namespace Taxicab
def N : Nat := 24885189317885898975235988544
abbrev Pair := Nat × Nat
def pairs : List Pair := [
  (58798362,2919526806), (309481473,2918375103), (459531128,2915734948),
  (860447381,2894406187), (1638024868,2736414008), (1766742096,2685635652),
  (1847282122,2648660966)]
def Rep (n : Nat) (p : Pair) : Prop :=
  0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1^3 + p.2^3 = n
def Seven (n : Nat) : Prop :=
  ∃ xs : List Pair, xs.length = 7 ∧ xs.Nodup ∧ ∀ p ∈ xs, Rep n p

theorem witnesses : ∀ p ∈ pairs, Rep N p := by
  simp [pairs, Rep, N] <;> decide

theorem upper : Seven N := ⟨pairs, by decide, by decide, witnesses⟩

theorem identity (x y : Nat) (h : x ≤ y) :
    (x+y)^3 + 3*(x+y)*(y-x)^2 = 4*(x^3+y^3) := by
  generalize hd : y-x = d
  have hy : y = x+d := by omega
  rw [hy, ← Nat.add_assoc x x d]
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  have three (z : Nat) : 3*z=z+z+z := by omega
  have four (z : Nat) : 4*z=z+z+z+z := by omega
  simp only [three, four]
  simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
  omega

theorem divisor (x y : Nat) : x+y ∣ x^3+y^3 := by
  have h : x^3+y^3 = (x+y)*(x*x+y*y) - (x+y)*(x*y) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    simp only [Nat.mul_add, Nat.mul_comm, Nat.mul_left_comm]
    omega
  rw [h]
  exact Nat.dvd_sub (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)

def F (s d : Nat) := s^3 + 3*s*d^2

theorem strictF (s : Nat) (hs : 0 < s) {a b : Nat} (h : a < b) : F s a < F s b :=
  Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left h (by decide)) (by omega)) _

theorem rangeF {s d : Nat} (h : d ≤ s) : F s d ≤ 4*s^3 := by
  have u := Nat.mul_le_mul_left (3*s) (Nat.pow_le_pow_left h 2)
  have e : 3*s*s^2 = 3*s^3 := by rw [Nat.pow_succ s 2, Nat.mul_assoc, Nat.mul_comm s]
  unfold F
  omega

theorem uniqueSum {n : Nat} {p q : Pair} (a : Rep n p) (b : Rep n q)
    (h : p.1+p.2 = q.1+q.2) : p = q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨z,w⟩ := q
  simp only [Rep] at a b h
  have e : F (x+y) (y-x) = F (x+y) (w-z) := by
    unfold F
    rw [identity x y a.2.1, a.2.2, h, identity z w b.2.1, b.2.2]
  have u : y-x = w-z := by
    rcases Nat.lt_trichotomy (y-x) (w-z) with l | l | l
    · have := strictF (x+y) (by omega) l; omega
    · exact l
    · have := strictF (x+y) (by omega) l; omega
  apply Prod.ext <;> simp <;> omega

-- The bisection result is only a guess. Two strict inequalities certify each gap.
def guess (s : Nat) : Nat → Nat → Nat → Nat
  | 0, lo, _ => lo
  | k+1, lo, hi =>
    let m := (lo+hi)/2
    if F s m ≤ 4*N then guess s k m hi else guess s k lo m

def checkSum (s : Nat) : Bool :=
  decide (s^3 < N) || decide (4*N < s^3) ||
  (let r := guess s 33 0 s
   decide (F s r < 4*N) && decide (4*N < F s (r+1))) ||
  pairs.any (fun p => decide (p.1+p.2 = s))

theorem checkSound {p : Pair} (h : Rep N p) (hc : checkSum (p.1+p.2) = true) :
    p ∈ pairs := by
  let s := p.1+p.2
  let d := p.2-p.1
  let r := guess s 33 0 s
  have hs : 0 < s := by unfold s; have := h.1; omega
  have he : F s d = 4*N := by
    unfold F s d
    rw [identity _ _ h.2.1, h.2.2]
  have lo := rangeF (s := s) (d := d) (by unfold s d; omega)
  have hi : s^3 ≤ F s d := Nat.le_add_right ..
  change checkSum s = true at hc
  simp only [checkSum, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.any_eq_true] at hc
  rcases hc with ((bad|bad)|gap)|⟨q,hq,eq⟩
  · omega
  · omega
  · change F s r < 4*N ∧ 4*N < F s (r+1) at gap
    rcases Nat.lt_trichotomy d r with l|l|l
    · have := strictF s hs l; omega
    · rw [l] at he; omega
    · by_cases e : d = r+1
      · rw [e] at he; omega
      · have := strictF s hs (show r+1 < d by omega); omega
  · exact (uniqueSum (witnesses q hq) h eq) ▸ hq

-- Every divisor of a product can be split, even for repeated factors.
structure Block where
  val : Nat
  choices : List Nat
  covers : ∀ d, d ∣ val → d ∈ choices

def small (p : Nat) (hp : 0 < p)
    (test : (List.range (p+1)).all (fun d =>
      decide (p % d = 0 → d ∈ [1,p])) = true) : Block :=
  ⟨p,[1,p], fun d hd => by
    have hx := List.all_eq_true.mp test d (List.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.le_of_dvd hp hd)))
    exact of_decide_eq_true hx (Nat.dvd_iff_mod_eq_zero.mp hd)⟩

def combine (a b : Block) (xs : List Nat)
    (test : a.choices.all (fun x => b.choices.all (fun y => decide (x*y ∈ xs))) = true) :
    Block :=
  ⟨a.val*b.val,xs,fun d hd => by
    obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
    exact of_decide_eq_true (List.all_eq_true.mp
      (List.all_eq_true.mp test x (a.covers x hx)) y (b.covers y hy))⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000
def b101 : Block := small 101 (by decide) (by decide +kernel)
def b10201 : Block := combine b101 b101 [1, 101, 10201] (by decide +kernel)
def b1030301 : Block := combine b10201 b101 [1, 101, 10201, 1030301] (by decide +kernel)
def b79 : Block := small 79 (by decide) (by decide +kernel)
def b6241 : Block := combine b79 b79 [1, 79, 6241] (by decide +kernel)
def b493039 : Block := combine b6241 b79 [1, 79, 6241, 493039] (by decide +kernel)
def b157 : Block := small 157 (by decide) (by decide +kernel)
def b97 : Block := small 97 (by decide) (by decide +kernel)
def b73 : Block := small 73 (by decide) (by decide +kernel)
def b43 : Block := small 43 (by decide) (by decide +kernel)
def b19 : Block := small 19 (by decide) (by decide +kernel)
def b13 : Block := small 13 (by decide) (by decide +kernel)
def b7 : Block := small 7 (by decide) (by decide +kernel)
def b49 : Block := combine b7 b7 [1, 7, 49] (by decide +kernel)
def b343 : Block := combine b49 b7 [1, 7, 49, 343] (by decide +kernel)
def b2401 : Block := combine b343 b7 [1, 7, 49, 343, 2401] (by decide +kernel)
def b3 : Block := small 3 (by decide) (by decide +kernel)
def b9 : Block := combine b3 b3 [1, 3, 9] (by decide +kernel)
def b27 : Block := combine b9 b3 [1, 3, 9, 27] (by decide +kernel)
def b2 : Block := small 2 (by decide) (by decide +kernel)
def b4 : Block := combine b2 b2 [1, 2, 4] (by decide +kernel)
def b8 : Block := combine b4 b2 [1, 2, 4, 8] (by decide +kernel)
def b16 : Block := combine b8 b2 [1, 2, 4, 8, 16] (by decide +kernel)
def b32 : Block := combine b16 b2 [1, 2, 4, 8, 16, 32] (by decide +kernel)
def b64 : Block := combine b32 b2 [1, 2, 4, 8, 16, 32, 64] (by decide +kernel)
def blocks : List Block := [b1030301, b493039, b157, b97, b73, b43, b19, b13, b2401, b27, b64]

def value : List Block → Nat
  | [] => 1
  | a::as => a.val * value as

def visit : List Block → Nat → Bool
  | [], s => checkSum s
  | a::as, s => decide (4*N < s^3) || a.choices.all (fun k => visit as (s*k))

theorem visitSound {bs : List Block} {s d : Nat}
    (hd : d ∣ value bs) (hp : 0 < d) (ok : visit bs s = true) :
    checkSum (s*d) = true := by
  induction bs generalizing s d with
  | nil =>
    have h := Nat.dvd_one.mp (show d ∣ 1 from hd)
    rw [h, Nat.mul_one]
    exact ok
  | cons a as ih =>
    simp only [visit, Bool.or_eq_true, decide_eq_true_eq] at ok
    rcases ok with lt|test
    · have gt := Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right s hp) 3)
      simp [checkSum, gt]
    · rw [value] at hd
      obtain ⟨x,y,hx,hy,rfl⟩ := Nat.dvd_mul.mp hd
      have py : 0 < y := by
        cases y with
        | zero => simp at hp
        | succ => omega
      rw [← Nat.mul_assoc]
      exact ih hy py (List.all_eq_true.mp test x (a.covers x hx))

theorem factorization : N = value blocks := by decide +kernel
theorem enumeration : visit blocks 1 = true := by decide +kernel

theorem exactSeven (p : Pair) : Rep N p ↔ p ∈ pairs := by
  refine ⟨fun h => checkSound h ?_, witnesses p⟩
  have hd := divisor p.1 p.2
  rw [h.2.2, factorization] at hd
  have hx := h.1
  simpa using visitSound hd (by omega) enumeration

theorem exactlySevenRepresentations :
    pairs.length = 7 ∧ pairs.Nodup ∧ ∀ p, Rep N p ↔ p ∈ pairs :=
  ⟨by decide, by decide, exactSeven⟩

#print axioms exactlySevenRepresentations
#print axioms upper
#print axioms exactSeven
end Taxicab
