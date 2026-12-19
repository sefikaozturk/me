import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
/-!
# Verified primality by Pratt certificates

The rescaling step (pages 16–18) needs the complete list of divisors of several numbers below
`2⁶³`, hence their prime factorizations. Factors are found by untrusted code (trial division and
Pollard's rho). Every claimed prime is then proved prime by a Pratt certificate built on the fly:
`p − 1` is factored the same way, each factor is certified recursively, and a witness `a` with
`a^{p-1} ≡ 1` and `a^{(p-1)/q} ≢ 1` for every prime `q ∣ p−1` is checked with modular
exponentiation. Soundness rests on Lucas' theorem (`lucas_primality` in Mathlib).
-/
namespace Ta7P

/-! ## Modular exponentiation -/

/-- `a * b % m` without numbers above 2⁶² when `m < 2⁴⁴` (base-2¹⁸ Horner); proved equal. -/
def mulMod (m a b : ℕ) : ℕ :=
  if m < 17592186044416 ∧ a < m ∧ b < m then
    let b2 := b / 68719476736
    let b1 := b / 262144 % 262144
    let b0 := b % 262144
    let r := a * b2 % m
    let r := (r * 262144 + a * b1) % m
    (r * 262144 + a * b0) % m
  else a * b % m

lemma mulMod_eq (m a b : ℕ) : mulMod m a b = a * b % m := by
  unfold mulMod
  split_ifs with h
  · simp only
    have hb : b = b / 68719476736 * 68719476736 + b / 262144 % 262144 * 262144 + b % 262144 := by
      omega
    have key : ((a * (b / 68719476736) % m * 262144 + a * (b / 262144 % 262144)) % m * 262144
        + a * (b % 262144)) ≡ a * b [MOD m] := by
      have m1 := (((Nat.mod_modEq (a * (b / 68719476736)) m).mul_right 262144).add_right
        (a * (b / 262144 % 262144)))
      have m2 := (((Nat.mod_modEq _ m).trans m1).mul_right 262144).add_right (a * (b % 262144))
      refine m2.trans ?_
      conv_rhs => rw [hb]
      ring_nf; rfl
    first
    | exact key
    | exact (((Nat.mod_modEq _ m).symm.mul_right 262144).add_right _).trans key |>.symm.symm
  · rfl

def powModGo (m : ℕ) (b e acc : ℕ) : ℕ :=
  if _h : e = 0 then acc % m else
    powModGo m (mulMod m b b) (e / 2) (if e % 2 = 1 then mulMod m acc b else acc)
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by norm_num)

def powMod (a e m : ℕ) : ℕ := powModGo m (a % m) e 1

lemma powModGo_eq (m : ℕ) (e : ℕ) : ∀ b acc, powModGo m b e acc = acc * b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro b acc
    rw [powModGo]
    simp only [mulMod_eq]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num))]
      have hb : b ^ e = b * (b * b) ^ (e / 2) := by
        have he : e = 2 * (e / 2) + 1 := by omega
        conv_lhs => rw [he]
        rw [pow_succ, pow_mul, sq]; ring
      rw [hb]
      have e : acc * b * (b * b) ^ (e / 2) = acc * (b * (b * b) ^ (e / 2)) := by ring
      rw [← e]
      exact (Nat.mod_modEq _ _).mul ((Nat.mod_modEq _ _).pow _)
    · rw [ih _ (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by norm_num))]
      have hb : b ^ e = (b * b) ^ (e / 2) := by
        have he : e = 2 * (e / 2) := by omega
        conv_lhs => rw [he]
        rw [pow_mul, sq]
      rw [hb]
      exact Nat.ModEq.mul_left _ ((Nat.mod_modEq _ _).pow _)

lemma powMod_eq (a e m : ℕ) : powMod a e m = a ^ e % m := by
  unfold powMod; rw [powModGo_eq]; simp [Nat.pow_mod]

/-! ## Untrusted factoring -/

/-- Miller–Rabin round; only used to steer the search, never trusted. -/
def mrRound (n a : ℕ) : Bool :=
  let d0 := n - 1
  let rec split (d s : ℕ) (fuel : ℕ) : ℕ × ℕ :=
    match fuel with
    | 0 => (d, s)
    | f + 1 => if d % 2 == 0 && d > 0 then split (d / 2) (s + 1) f else (d, s)
  let (d, s) := split d0 0 64
  let x := powMod a d n
  if x == 1 || x == n - 1 then true else
    let rec sq (x : ℕ) (k : ℕ) : Bool :=
      match k with
      | 0 => false
      | k + 1 => let y := mulMod n x x; if y == n - 1 then true else sq y k
    sq x (s - 1)

def probablePrime (n : ℕ) : Bool :=
  if n < 2 then false else
  if n < 4 then true else
  if n % 2 == 0 then false else
  let bases := if n < 3215031751 then [2, 3, 5, 7] else [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
  bases.all fun a => a % n == 0 || mrRound n a

/-- Pollard's rho (Brent's variant with batched gcds); returns a factor or `n`. -/
def rho (n c : ℕ) : ℕ := Id.run do
  let mut x := 2
  let mut y := 2
  let mut d := 1
  let mut steps := 0
  while d == 1 && steps < 1000000 do
    let x0 := x
    let y0 := y
    let mut q := 1
    for _ in [0:32] do
      x := (mulMod n x x + c) % n
      y := (mulMod n y y + c) % n
      y := (mulMod n y y + c) % n
      q := mulMod n q (if x > y then x - y else y - x)
    d := Nat.gcd q n
    if d == n then
      -- redo this batch one step at a time
      x := x0; y := y0; d := 1
      for _ in [0:32] do
        if d == 1 then
          x := (mulMod n x x + c) % n
          y := (mulMod n y y + c) % n
          y := (mulMod n y y + c) % n
          d := Nat.gcd (if x > y then x - y else y - x) n
    steps := steps + 32
  return d

def smallTrial : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
  179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277,
  281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397]

/-- Untrusted factorization into a list of (hopefully) primes, with multiplicity. -/
partial def factorList (n : ℕ) : List ℕ :=
  if n ≤ 1 then [] else
  let rec trial (m : ℕ) (ps : List ℕ) (acc : List ℕ) : ℕ × List ℕ :=
    match ps with
    | [] => (m, acc)
    | p :: rest =>
      if m < p * p then (m, acc) else
      if m % p == 0 then trial (m / p) ps (p :: acc) else trial m rest acc
  let (m, acc) := trial n smallTrial []
  if m == 1 then acc else
  if m < 160000 then m :: acc else
  big m ++ acc
where
  big (n : ℕ) : List ℕ :=
    if n ≤ 1 then [] else
    if probablePrime n then [n] else
      let rec tryC (c : ℕ) (fuel : ℕ) : List ℕ :=
        match fuel with
        | 0 => [n]
        | f + 1 =>
          let d := rho n c
          if d == 1 || d == n then tryC (c + 1) f else big d ++ big (n / d)
      tryC 1 50

/-! ## The checked certificate -/

/-- `checkPrime fuel p`: true only if `p` is prime (proved below). Small numbers by trial
division; others by a Pratt certificate generated on the fly. -/
def checkPrime : ℕ → ℕ → Bool
  | _, 0 => false
  | 0, p => decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all (fun d => d < 2 || p % d != 0)
  | fuel + 1, p =>
    if p < 1000000 then
      decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all (fun d => d < 2 || p % d != 0)
    else
      let qs := factorList (p - 1)
      decide (qs.prod = p - 1) && qs.all (fun q => checkPrime fuel q) &&
      (List.range 200).any fun a =>
        decide (powMod (a + 2) (p - 1) p = 1) && qs.all (fun q => decide (powMod (a + 2) ((p - 1) / q) p ≠ 1))

lemma trial_sound {p : ℕ} (h : (decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all
    (fun d => d < 2 || p % d != 0)) = true) : p.Prime := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun m hm1 hm2 hdvd => ?_⟩
  have := h m (Nat.lt_succ_of_le hm2)
  rcases this with h' | h'
  · simp at h'; omega
  · exact h' (Nat.mod_eq_zero_of_dvd hdvd)

lemma natCast_eq_one_of_mod {p r : ℕ} (hp : 1 < p) (h : ((r : ℕ) : ZMod p) = 1) : r % p = 1 := by
  have hf : Fact (1 < p) := ⟨hp⟩
  have := congrArg ZMod.val h
  rw [ZMod.val_natCast, ZMod.val_one] at this; exact this

lemma prime_dvd_prod {q : ℕ} (hq : q.Prime) {qs : List ℕ} (hall : ∀ x ∈ qs, x.Prime)
    (h : q ∣ qs.prod) : q ∈ qs := by
  induction qs with
  | nil => simp at h; exact absurd h hq.one_lt.ne'
  | cons x xs ih =>
    rw [List.prod_cons] at h
    rcases (Nat.Prime.dvd_mul hq).mp h with h1 | h1
    · have := (Nat.prime_dvd_prime_iff_eq hq (hall x (by simp))).mp h1
      simp [this]
    · exact List.mem_cons_of_mem _ (ih (fun y hy => hall y (by simp [hy])) h1)

theorem checkPrime_sound : ∀ fuel p, checkPrime fuel p = true → p.Prime
  | _, 0, h => by simp [checkPrime] at h
  | 0, p + 1, h => trial_sound (by simpa [checkPrime] using h)
  | fuel + 1, p + 1, h => by
    by_cases hsmall : p + 1 < 1000000
    · simp only [checkPrime, hsmall, ite_true] at h; exact trial_sound h
    · simp only [checkPrime, hsmall, ite_false] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        List.mem_range] at h
      obtain ⟨⟨hprod, hqs⟩, a, -, ha1, haq⟩ := h
      have hqp : ∀ q ∈ factorList (p + 1 - 1), q.Prime := fun q hq => checkPrime_sound fuel q (hqs q hq)
      have hp1 : 1 < p + 1 := by omega
      apply lucas_primality (p + 1) ((a + 2 : ℕ) : ZMod (p + 1))
      · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_eq, ha1]; simp
      · intro q hq hdvd heq1
        rw [← Nat.cast_pow] at heq1
        have := natCast_eq_one_of_mod hp1 heq1
        rw [← powMod_eq] at this
        have hmem := prime_dvd_prod hq hqp (by rw [hprod]; exact hdvd)
        exact (haq q hmem) this


/-! ## A faster check below `2³⁴`: a table of the primes below `2¹⁷` -/

def trialB (p : ℕ) : Bool := decide (2 ≤ p) && (List.range (Nat.sqrt p + 1)).all (fun d => d < 2 || p % d != 0)

lemma trialB_sound {p : ℕ} (h : trialB p = true) : p.Prime := trial_sound h

lemma trialB_of_prime {p : ℕ} (hp : p.Prime) : trialB p = true := by
  unfold trialB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, bne_iff_ne, ne_eq]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  by_cases h2 : d < 2
  · left; simpa using h2
  · right
    intro h0
    have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
    · omega
    · have : d ≤ Nat.sqrt p := Nat.lt_succ_iff.mp hd
      have h' : d * d ≤ p := Nat.le_sqrt.mp this
      have : 2 * d ≤ d * d := Nat.mul_le_mul_right d (by omega)
      omega

/-- `smallTab[i] = true` iff `i` is prime, for `i < 2¹⁷`. -/
def smallTab : Array Bool := Array.ofFn (n := 131072) fun i => trialB i.val

/-- The primes below `2¹⁷`, increasing. -/
def smallPrimes : List ℕ := (List.range 131072).filter trialB

lemma smallTab_sound {p : ℕ} (h : smallTab.getD p false = true) : p.Prime := by
  unfold smallTab at h
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn] at h
  split_ifs at h with hp
  · exact trialB_sound h
  · simp at h

lemma smallPrimes_sorted : smallPrimes.Pairwise (· < ·) :=
  (List.pairwise_lt_range).filter _

lemma mem_smallPrimes {q : ℕ} (hq : q.Prime) (hlt : q < 131072) : q ∈ smallPrimes :=
  List.mem_filter.mpr ⟨List.mem_range.mpr hlt, trialB_of_prime hq⟩

def tdList (p : ℕ) : List ℕ → Bool
  | [] => true
  | q :: qs => if p < q * q then true else if p % q = 0 then false else tdList p qs

lemma tdList_sound (p : ℕ) : ∀ L : List ℕ, L.Pairwise (· < ·) → tdList p L = true →
    ∀ q ∈ L, q * q ≤ p → p % q ≠ 0
  | [], _, _, q, hq, _ => by simp at hq
  | r :: rs, hs, h, q, hq, hqq => by
    simp only [List.pairwise_cons] at hs
    unfold tdList at h
    split_ifs at h with h1 h2
    · rcases List.mem_cons.mp hq with rfl | hq
      · omega
      · have := hs.1 q hq
        have : r * r < q * q := Nat.mul_self_lt_mul_self this
        omega
    · rcases List.mem_cons.mp hq with rfl | hq
      · exact h2
      · exact tdList_sound p rs hs.2 h q hq hqq

/-- Below `2³⁴`: table lookup or trial division by the table's primes. -/
def smallCheck (p : ℕ) : Bool :=
  if p < 131072 then smallTab.getD p false else tdList p smallPrimes

theorem smallCheck_sound {p : ℕ} (hp : p < 131072 * 131072) (h : smallCheck p = true) : p.Prime := by
  unfold smallCheck at h
  split_ifs at h with h1
  · exact smallTab_sound h
  · have h2' : 2 ≤ p := by omega
    by_contra hnp
    have hm := Nat.minFac_prime (show p ≠ 1 by omega)
    have hsq : p.minFac * p.minFac ≤ p := by
      have := Nat.minFac_sq_le_self (by omega) hnp; rwa [sq] at this
    have hlt : p.minFac < 131072 := by
      by_contra hc
      have : 131072 * 131072 ≤ p.minFac * p.minFac := Nat.mul_le_mul (by omega) (by omega)
      omega
    exact tdList_sound p smallPrimes smallPrimes_sorted h p.minFac (mem_smallPrimes hm hlt) hsq
      (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

/-- Pratt certificates whose small primes are checked by `smallCheck`. -/
def checkPrimeP : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, p =>
    if p < 131072 * 131072 then smallCheck p
    else
      let qs := factorList (p - 1)
      decide (qs.prod = p - 1) && qs.all (fun q => checkPrimeP fuel q) &&
      (List.range 200).any fun a =>
        decide (powMod (a + 2) (p - 1) p = 1) && qs.all (fun q => decide (powMod (a + 2) ((p - 1) / q) p ≠ 1))

theorem checkPrimeP_sound : ∀ fuel p, checkPrimeP fuel p = true → p.Prime
  | 0, p, h => by simp [checkPrimeP] at h
  | fuel + 1, p, h => by
    by_cases hsmall : p < 131072 * 131072
    · simp only [checkPrimeP, hsmall, ite_true] at h; exact smallCheck_sound hsmall h
    · simp only [checkPrimeP, hsmall, ite_false] at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true,
        List.mem_range] at h
      obtain ⟨⟨hprod, hqs⟩, a, -, ha1, haq⟩ := h
      have hqp : ∀ q ∈ factorList (p - 1), q.Prime := fun q hq => checkPrimeP_sound fuel q (hqs q hq)
      have hp1 : 1 < p := by omega
      apply lucas_primality p ((a + 2 : ℕ) : ZMod p)
      · rw [← Nat.cast_pow, ← ZMod.natCast_mod, ← powMod_eq, ha1]; simp
      · intro q hq hdvd heq1
        rw [← Nat.cast_pow] at heq1
        have := natCast_eq_one_of_mod hp1 heq1
        rw [← powMod_eq] at this
        have hmem := prime_dvd_prod hq hqp (by rw [hprod]; exact hdvd)
        exact (haq q hmem) this

/-- Fast verified primality: table, trial division by the table, or a Pratt certificate. -/
def checkPrimeF (p : ℕ) : Bool := checkPrimeP 64 p

theorem checkPrimeF_sound {p : ℕ} (h : checkPrimeF p = true) : p.Prime := checkPrimeP_sound 64 p h

end Ta7P
