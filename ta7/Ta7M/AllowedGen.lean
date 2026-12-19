import Ta7M.LocalRule3
import Ta7M.Divisors
/-!
# Page 17: enumerating only the permitted divisors `t`

`genAllowed L` lists the divisors of `∏ pᵉ` whose exponent at each prime `p ≠ 3` passes the
local rule; at 3 every exponent is kept. `mem_tsAllowed`: every divisor of `3n` obeying the rule
is listed.
-/
namespace Ta7N
open Ta7P

def AllowedP (p e h : ℕ) : Prop :=
  (∃ j, 3 * j < e ∧ h + 2 * j = e) ∨ 3 * h = e ∨ (p % 3 = 1 ∧ 3 * h ≤ e)

def allowedB (p e h : ℕ) : Bool :=
  (List.range (e + 1)).any (fun j => decide (3 * j < e) && decide (h + 2 * j = e)) ||
    decide (3 * h = e) || (decide (p % 3 = 1) && decide (3 * h ≤ e))

lemma allowedB_of {p e h : ℕ} (h' : AllowedP p e h) : allowedB p e h = true := by
  unfold allowedB
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  rcases h' with ⟨j, h1, h2⟩ | h2 | h2
  · left; left; exact ⟨j, by omega, h1, h2⟩
  · left; right; exact h2
  · right; exact h2


def allowed3B (N h : ℕ) : Bool :=
  decide (3 * h = N) ||
    (List.range (N + 1)).any (fun G => decide (3 * G + 2 ≤ N) && decide (h + 2 * G + 1 = N)) ||
    decide (h = N)

lemma allowed3B_of {N h : ℕ}
    (h' : 3 * h = N ∨ (∃ G, 3 * G + 2 ≤ N ∧ h + 2 * G + 1 = N) ∨ h = N) : allowed3B N h = true := by
  unfold allowed3B
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  rcases h' with h2 | ⟨G, h1, h2⟩ | h2
  · left; left; exact h2
  · left; right; exact ⟨G, by omega, h1, h2⟩
  · right; exact h2

/-- The rule at every prime; `e` is the exponent in `3n`, so `e − 1` is that of `n` at 3. -/
def ruleB (p e h : ℕ) : Bool := if p = 3 then allowed3B (e - 1) h else allowedB p e h

lemma ppProd_factorization : ∀ (L : List (ℕ × ℕ)), (∀ pe ∈ L, pe.1.Prime) →
    (L.map Prod.fst).Pairwise (· < ·) → ∀ pe ∈ L, (ppProd L).factorization pe.1 = pe.2
  | [], _, _, pe, h => by simp at h
  | (q, e) :: rest, hpr, hsort, pe, hpe => by
    have hq : q.Prime := hpr (q, e) (by simp)
    simp only [List.map_cons, List.pairwise_cons] at hsort
    have hcopr : Nat.Coprime q (ppProd rest) := by
      apply coprime_rest hq rest
      intro r hr
      obtain ⟨⟨r', e'⟩, hmem, rfl⟩ := List.mem_map.mp hr
      exact ⟨hpr (r', e') (by simp [hmem]), hsort.1 r' (List.mem_map.mpr ⟨(r', e'), hmem, rfl⟩)⟩
    have hrest0 : ppProd rest ≠ 0 := fun h => by
      have := hcopr; rw [h] at this; simp at this; exact hq.one_lt.ne' this
    simp only [ppProd]
    rw [Nat.factorization_mul (pow_pos hq.pos e).ne' hrest0, Finsupp.add_apply, hq.factorization_pow]
    rcases List.mem_cons.mp hpe with rfl | hpe
    · simp only [Finsupp.single_eq_same]
      have : ¬ q ∣ ppProd rest := fun h => by
        have h2 : q ∣ Nat.gcd q (ppProd rest) := Nat.dvd_gcd (dvd_refl q) h
        rw [hcopr] at h2; exact hq.one_lt.ne' (Nat.dvd_one.mp h2)
      rw [Nat.factorization_eq_zero_of_not_dvd this, add_zero]
    · have hne : q ≠ pe.1 := by
        have := hsort.1 pe.1 (List.mem_map.mpr ⟨pe, hpe, rfl⟩); omega
      rw [Finsupp.single_eq_of_ne hne.symm, zero_add]
      exact ppProd_factorization rest (fun r h => hpr r (by simp [h])) hsort.2 pe hpe

lemma coprime_rest_ne {p : ℕ} (hp : p.Prime) :
    ∀ (L : List (ℕ × ℕ)), (∀ q ∈ L.map Prod.fst, q.Prime ∧ q ≠ p) → Nat.Coprime p (ppProd L)
  | [], _ => by simp [ppProd]
  | (q, e) :: rest, h => by
    simp only [ppProd]
    have hq := h q (by simp)
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.pow_right
      exact (Nat.coprime_primes hp hq.1).mpr (Ne.symm hq.2)
    · exact coprime_rest_ne hp rest (fun r hr => h r (by simp at hr ⊢; tauto))

lemma ppProd_reverse (L : List (ℕ × ℕ)) : ppProd L.reverse = ppProd L := by
  have h : ∀ M : List (ℕ × ℕ), ppProd M = (M.map fun pe => pe.1 ^ pe.2).prod := by
    intro M; induction M with
    | nil => rfl
    | cons pe rest ih => obtain ⟨p, e⟩ := pe; simp [ppProd, ih]
  rw [h, h, List.map_reverse, List.prod_reverse]

def mpow (b : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => mpow b k * b

lemma mpow_eq (b k : ℕ) : mpow b k = b ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [mpow, ih, pow_succ]

def ppProdM : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => mpow p e * ppProdM rest

lemma ppProdM_eq : ∀ L, ppProdM L = ppProd L
  | [] => rfl
  | (p, e) :: rest => by simp [ppProdM, ppProd, mpow_eq, ppProdM_eq rest]

/-- Pruned generator: divisors `acc * d` within `[lo, hi]`, exponents obeying the rule. -/
def genR (lo hi : ℕ) : List (ℕ × ℕ) → ℕ → List ℕ
  | [], acc => if lo ≤ acc ∧ acc ≤ hi then [acc] else []
  | (p, e) :: rest, acc =>
    let P := ppProdM rest
    ((List.range (e + 1)).filter fun f => ruleB p e f &&
        decide (acc * mpow p f ≤ hi) && decide (lo ≤ acc * mpow p f * P)).flatMap
      fun f => genR lo hi rest (acc * mpow p f)

theorem mem_genR (lo hi : ℕ) : ∀ (L : List (ℕ × ℕ)) (acc d : ℕ), (∀ pe ∈ L, pe.1.Prime) →
    (L.map Prod.fst).Nodup → d ∣ ppProd L →
    (∀ pe ∈ L, ruleB pe.1 pe.2 (d.factorization pe.1) = true) →
    lo ≤ acc * d → acc * d ≤ hi → acc * d ∈ genR lo hi L acc
  | [], acc, d, _, _, hd, _, hlo, hhi => by
    simp [ppProd] at hd; subst hd; simp only [mul_one] at hlo hhi ⊢; simp [genR, hlo, hhi]
  | (p, e) :: rest, acc, d, hpr, hnd, hd, hall, hlo, hhi => by
    simp only [ppProd] at hd
    have hp : p.Prime := hpr (p, e) (by simp)
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hcopr : Nat.Coprime p (ppProd rest) := by
      apply coprime_rest_ne hp rest
      intro q hq
      obtain ⟨⟨q', e'⟩, hmem, rfl⟩ := List.mem_map.mp hq
      refine ⟨hpr (q', e') (by simp [hmem]), fun h => hnd.1 ?_⟩
      rw [← h]; exact List.mem_map.mpr ⟨(q', e'), hmem, rfl⟩
    set g := Nat.gcd d (p ^ e)
    have hg : g ∣ p ^ e := Nat.gcd_dvd_right _ _
    obtain ⟨f, hf, hgf⟩ := (Nat.dvd_prime_pow hp).mp hg
    obtain ⟨d', hd'⟩ : g ∣ d := Nat.gcd_dvd_left _ _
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
    have hrest0 : 0 < ppProd rest := Nat.pos_of_ne_zero (fun h => by
      have := hcopr; rw [h] at this; simp at this; exact hp.one_lt.ne' this)
    have hd'0 : 0 < d' := Nat.pos_of_dvd_of_pos hd'r hrest0
    have hpd' : ¬ p ∣ d' := fun h => by
      have hc := Nat.Coprime.coprime_dvd_right hd'r hcopr
      have h2 : p ∣ Nat.gcd p d' := Nat.dvd_gcd (dvd_refl p) h
      rw [hc] at h2; exact hp.one_lt.ne' (Nat.dvd_one.mp h2)
    have hfd : d.factorization p = f := by
      rw [hd', hgf, Nat.factorization_mul (pow_pos hp.pos f).ne' hd'0.ne', Finsupp.add_apply,
        hp.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpd', add_zero]
    have hall' : ∀ pe ∈ rest, ruleB pe.1 pe.2 (d'.factorization pe.1) = true := by
      intro pe hpe
      have := hall pe (by simp [hpe])
      have hqp : pe.1 ≠ p := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨pe, hpe, rfl⟩)
      have : d.factorization pe.1 = d'.factorization pe.1 := by
        rw [hd', hgf, Nat.factorization_mul (pow_pos hp.pos f).ne' hd'0.ne', Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_of_ne hqp, zero_add]
      rw [← this]; assumption
    have hdd : acc * d = acc * p ^ f * d' := by rw [hd', hgf, mul_assoc]
    rw [hdd] at hlo hhi ⊢
    have ih := mem_genR lo hi rest (acc * p ^ f) d' (fun pe h => hpr pe (by simp [h])) hnd.2 hd'r hall' hlo hhi
    simp only [genR, List.mem_flatMap, List.mem_filter, List.mem_range, mpow_eq, ppProdM_eq]
    refine ⟨f, ⟨by omega, ?_⟩, ih⟩
    have c1 : acc * p ^ f ≤ hi := le_trans (Nat.le_mul_of_pos_right _ hd'0) hhi
    have c2 : lo ≤ acc * p ^ f * ppProd rest :=
      le_trans hlo (Nat.mul_le_mul_left _ (Nat.le_of_dvd hrest0 hd'r))
    have c3 : ruleB p e f = true := by
      have := hall (p, e) (by simp)
      simp only at this
      rwa [hfd] at this
    simp [c1, c2, c3]

def tsRange (m lo hi : ℕ) (hint : List ℕ) : List ℕ :=
  let L := group (hint.mergeSort (· ≤ ·))
  if ppOK m L then genR lo hi L.reverse 1 else divisorsOfH m hint

theorem mem_tsRange {m d lo hi : ℕ} (hint : List ℕ) (hm : 0 < m) (hd : d ∣ m)
    (hall : ∀ p, p.Prime → ruleB p (m.factorization p) (d.factorization p) = true)
    (hlo : lo ≤ d) (hhi : d ≤ hi) : d ∈ tsRange m lo hi hint := by
  unfold tsRange
  simp only
  split_ifs with h
  · simp only [ppOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    obtain ⟨⟨hprod, hprime⟩, hsort⟩ := h
    have hpr : ∀ pe ∈ group (hint.mergeSort (· ≤ ·)), pe.1.Prime :=
      fun pe hpe => checkPrimeF_sound (hprime pe hpe)
    have hnd : ((group (hint.mergeSort (· ≤ ·))).map Prod.fst).Nodup :=
      hsort.imp (fun h => Nat.ne_of_lt h)
    have := mem_genR lo hi _ 1 d (fun pe h => hpr pe (List.mem_reverse.mp h))
      (by rw [List.map_reverse]; exact List.nodup_reverse.mpr hnd)
      (by rw [ppProd_reverse, hprod]; exact hd)
      (by
        intro pe hpe
        have hpe' := List.mem_reverse.mp hpe
        have := hall pe.1 (hpr pe hpe')
        rwa [← hprod, ppProd_factorization _ hpr hsort pe hpe'] at this)
      (by omega) (by omega)
    simpa using this
  · exact mem_divisorsOfH hint hm hd

end Ta7N
