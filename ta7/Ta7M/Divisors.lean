import Ta7M.Pratt
/-!
# Complete divisor lists from verified factorizations

`divisorsOf n` factors `n` with untrusted code, certifies every prime with `checkPrime`, checks
that the prime powers are distinct and multiply to `n`, and then lists all products of prime
powers. If any check fails it falls back to trial division. `mem_divisorsOf` proves every
divisor of `n > 0` is listed.
-/
namespace Ta7P

/-- Group a sorted list of primes into `(p, e)` pairs. -/
def group : List ℕ → List (ℕ × ℕ)
  | [] => []
  | p :: ps =>
    match group ps with
    | (q, e) :: rest => if p = q then (q, e + 1) :: rest else (p, 1) :: (q, e) :: rest
    | [] => [(p, 1)]

def ppProd : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * ppProd rest

/-- Divisors generated from a prime-power list. -/
def gen : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest => (gen rest).flatMap fun d => (List.range (e + 1)).map fun f => p ^ f * d

/-- `[d, p d, p² d, …]` (`n` entries) by repeated multiplication (no `Nat.pow`). -/
def mulPows (p : ℕ) : ℕ → ℕ → List ℕ
  | _, 0 => []
  | d, n + 1 => d :: mulPows p (p * d) n

lemma mulPows_eq (p : ℕ) : ∀ n d, mulPows p d n = (List.range n).map fun f => p ^ f * d
  | 0, d => rfl
  | n + 1, d => by
    rw [mulPows, mulPows_eq p n (p * d), List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, pow_zero, one_mul, List.cons.injEq, true_and]
    apply List.map_congr_left; intro f _; simp only [Function.comp, pow_succ]; ring

def genM : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, e) :: rest => (genM rest).flatMap fun d => mulPows p d (e + 1)

@[csimp] theorem gen_eq_genM : @gen = @genM := by
  funext L
  induction L with
  | nil => rfl
  | cons pe rest ih =>
    obtain ⟨p, e⟩ := pe
    simp only [gen, genM, ih, mulPows_eq]

def powM (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => p * powM p e

lemma powM_eq (p : ℕ) : ∀ e, powM p e = p ^ e
  | 0 => rfl
  | e + 1 => by rw [powM, powM_eq p e, pow_succ, mul_comm]

def ppProdF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => powM p e * ppProdF rest

@[csimp] theorem ppProd_eq_ppProdF : @ppProd = @ppProdF := by
  funext L
  induction L with
  | nil => rfl
  | cons pe rest ih =>
    obtain ⟨p, e⟩ := pe
    simp only [ppProd, ppProdF, ih, powM_eq]

/-- The certificate check: primes certified, distinct (strictly increasing), product `n`. -/
def ppOK (n : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (ppProd L = n) && L.all (fun pe => checkPrimeF pe.1) &&
  decide ((L.map Prod.fst).Pairwise (· < ·))

def divisorsOf (n : ℕ) : List ℕ :=
  let L := group ((factorList n).mergeSort (· ≤ ·))
  if ppOK n L then gen L else (List.range (n + 1)).filter fun d => d ≠ 0 ∧ n % d = 0

lemma coprime_rest {p : ℕ} (hp : p.Prime) :
    ∀ (L : List (ℕ × ℕ)), (∀ q ∈ L.map Prod.fst, q.Prime ∧ p < q) → Nat.Coprime p (ppProd L)
  | [], _ => by simp [ppProd]
  | (q, e) :: rest, h => by
    simp only [ppProd]
    have hq := h q (by simp)
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp hq.1).mpr (Nat.ne_of_lt hq.2)
    · exact coprime_rest hp rest (fun r hr => h r (by simp at hr ⊢; tauto))

theorem mem_gen : ∀ (L : List (ℕ × ℕ)), (∀ pe ∈ L, pe.1.Prime) →
    (L.map Prod.fst).Pairwise (· < ·) → ∀ d, d ∣ ppProd L → d ∈ gen L
  | [], _, _, d, hd => by simp [ppProd] at hd; simp [gen, hd]
  | (p, e) :: rest, hpr, hsort, d, hd => by
    simp only [ppProd] at hd
    have hp : p.Prime := hpr (p, e) (by simp)
    simp only [List.map_cons, List.pairwise_cons] at hsort
    have hcop : Nat.Coprime (p ^ e) (ppProd rest) := by
      apply Nat.Coprime.pow_left
      apply coprime_rest hp rest
      intro q hq
      obtain ⟨⟨q', e'⟩, hmem, rfl⟩ := List.mem_map.mp hq
      exact ⟨hpr (q', e') (by simp [hmem]), hsort.1 q' (List.mem_map.mpr ⟨(q', e'), hmem, rfl⟩)⟩
    -- split d = gcd(d, pᵉ) · rest
    set g := Nat.gcd d (p ^ e)
    have hg : g ∣ p ^ e := Nat.gcd_dvd_right _ _
    obtain ⟨f, hf, hgf⟩ := (Nat.dvd_prime_pow hp).mp hg
    have hdg : g ∣ d := Nat.gcd_dvd_left _ _
    obtain ⟨d', hd'⟩ := hdg
    have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ (pow_pos hp.pos e)
    have hd'r : d' ∣ ppProd rest := by
      have hcop' : Nat.Coprime d' (p ^ e / g) := by
        have := Nat.coprime_div_gcd_div_gcd (m := d) (n := p ^ e) hg0
        have e1 : d / g = d' := by rw [hd']; exact Nat.mul_div_cancel_left d' hg0
        rwa [e1] at this
      have hpe : p ^ e = g * (p ^ e / g) := (Nat.mul_div_cancel' hg).symm
      have h1 : g * d' ∣ g * ((p ^ e / g) * ppProd rest) := by
        rw [← hd', ← mul_assoc, ← hpe]; exact hd
      exact hcop'.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left hg0 h1)
    have ih := mem_gen rest (fun pe h => hpr pe (by simp [h])) hsort.2 d' hd'r
    simp only [gen, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨d', ih, f, by omega, by rw [hd', hgf]⟩

theorem mem_divisorsOf {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) : d ∈ divisorsOf n := by
  unfold divisorsOf
  simp only
  split_ifs with h
  · simp only [ppOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hprod, hprime⟩, hsort⟩ := h
    apply mem_gen _ (fun pe hpe => checkPrimeF_sound (hprime pe hpe)) hsort
    rw [hprod]; exact hd
  · simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd hn hd), Nat.pos_iff_ne_zero.mp (Nat.pos_of_dvd_of_pos hd hn),
      Nat.mod_eq_zero_of_dvd hd⟩

end Ta7P

namespace Ta7P

/-- Divisors from an untrusted factor hint (falls back to `divisorsOf`). -/
def divisorsOfH (n : ℕ) (hint : List ℕ) : List ℕ :=
  let L := group (hint.mergeSort (· ≤ ·))
  if ppOK n L then gen L else divisorsOf n

theorem mem_divisorsOfH {n d : ℕ} (hint : List ℕ) (hn : 0 < n) (hd : d ∣ n) : d ∈ divisorsOfH n hint := by
  unfold divisorsOfH
  simp only
  split_ifs with h
  · simp only [ppOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hprod, hprime⟩, hsort⟩ := h
    apply mem_gen _ (fun pe hpe => checkPrimeF_sound (hprime pe hpe)) hsort
    rw [hprod]; exact hd
  · exact mem_divisorsOf hn hd

end Ta7P
