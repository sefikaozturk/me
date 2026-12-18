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

def powModGo (m : ℕ) (b e acc : ℕ) : ℕ :=
  if _h : e = 0 then acc % m else
    powModGo m (b * b % m) (e / 2) (if e % 2 = 1 then acc * b % m else acc)
termination_by e
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero _h) (by norm_num)

def powMod (a e m : ℕ) : ℕ := powModGo m (a % m) e 1

lemma powModGo_eq (m : ℕ) (e : ℕ) : ∀ b acc, powModGo m b e acc = acc * b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    intro b acc
    rw [powModGo]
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
      | k + 1 => let y := x * x % n; if y == n - 1 then true else sq y k
    sq x (s - 1)

def probablePrime (n : ℕ) : Bool :=
  if n < 2 then false else
  if n < 4 then true else
  if n % 2 == 0 then false else
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].all fun a => a % n == 0 || mrRound n a

/-- Pollard's rho with Floyd cycle detection; returns a factor or `n`. -/
def rho (n c : ℕ) : ℕ := Id.run do
  let mut x := 2
  let mut y := 2
  let mut d := 1
  let mut steps := 0
  while d == 1 && steps < 1000000 do
    x := (x * x + c) % n
    y := (y * y + c) % n
    y := (y * y + c) % n
    d := Nat.gcd (if x > y then x - y else y - x) n
    steps := steps + 1
  return d

/-- Untrusted factorization into a list of (hopefully) primes, with multiplicity. -/
partial def factorList (n : ℕ) : List ℕ :=
  if n ≤ 1 then [] else
  match [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37].find? (fun p => n % p == 0) with
  | some p => p :: factorList (n / p)
  | none =>
    if probablePrime n then [n] else
      let rec tryC (c : ℕ) (fuel : ℕ) : List ℕ :=
        match fuel with
        | 0 => [n]
        | f + 1 =>
          let d := rho n c
          if d == 1 || d == n then tryC (c + 1) f else factorList d ++ factorList (n / d)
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

end Ta7P
