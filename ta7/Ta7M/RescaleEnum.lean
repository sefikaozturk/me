import Ta7M.FastSqrt
import Ta7M.FastFloat
import Ta7M.RescaleNT
import Ta7M.RescaleCount
import Ta7M.Divisors
import Ta7M.AllowedGen
import Ta7M.Prefilter
import Ta7M.Scan
/-!
# Pages 16–18: enumerating reduced triples, and the complete multiples test

`triples` lists candidates `s = tα³/δ` for every divisor `t` of `3n`, `δ ∈ {1,3}`, and `α`, `β` in
their ranges, and keeps those that `tripleTest` confirms. `mem_triples`: every reduced triple
with `λ ≤ K₀` is listed. `rescaleOK` combines this with `countOK`; `rescale_sound` gives the
conclusion `SearchClaim` needs for one primitive equality.
-/
namespace Ta7N
open Ta7R Ta7P

def tripleTest (n lam s : ℕ) : Option (ℕ × ℕ) :=
  let N := n * (lam * lam * lam)
  if s = 0 ∨ lam = 0 ∨ N % s ≠ 0 then none else
  let Q := N / s
  if 4 * Q < s * s then none else
  let D := 4 * Q - s * s
  if D % 3 ≠ 0 then none else
  let d := Nat.sqrt (D / 3)
  if d * d ≠ D / 3 ∨ s < d ∨ (s - d) % 2 ≠ 0 then none else
  let x := (s - d) / 2
  let y := (s + d) / 2
  if 0 < x ∧ x ≤ y ∧ x * x * x + y * y * y = N ∧ Nat.gcd (Nat.gcd x y) lam = 1 then some (lam, x) else none

/-- Untrusted integer cube root (floor): a floating-point guess, corrected by a few steps. -/
def icbrt (M : ℕ) : ℕ :=
  let c0 := (Ta7P.fofNat M).cbrt.floor.toUInt64.toNat
  down (up c0 64) 64
where
  up (c : ℕ) : ℕ → ℕ
    | 0 => c
    | f + 1 => if (c + 1) * (c + 1) * (c + 1) ≤ M then up (c + 1) f else c
  down (c : ℕ) : ℕ → ℕ
    | 0 => c
    | f + 1 => if M < c * c * c ∧ 0 < c then down (c - 1) f else c

def alphaMax (t δ Y0 K0 : ℕ) : ℕ :=
  let M := δ * Y0 * K0 / t
  let c := icbrt M
  if M < (c + 1) * (c + 1) * (c + 1) then min K0 c else K0

/-- One value of `α` (with its `δ`): scan `β ≡ 1 (mod 6)` in range, two square prefilters, then
the exact test. `n41 = 4n mod R₁`, `n42 = 4n mod R₂`. -/
def alphaBody (n K0 X0 Y0 t δ n41 n42 α : ℕ) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let ta := t * (α * α * α)
  if ta % δ ≠ 0 then acc else
  let s := ta / δ
  let lo := s / (Y0 * α)
  let hi := min (K0 / α) (s / (X0 * α))
  let lo' := lo + (7 - lo % 6) % 6
  let nd1 := n41 * δ % R1
  let nd2 := n42 * δ % R2
  let t31 := 3 * t % R1
  let t32 := 3 * t % R2
  let c1 := cOf R1 t s
  let c2 := cOf R2 t s
  scan (fun β acc => consOpt (if preCore R1 sqTabR nd1 t31 c1 β && preCore R2 sqTabR2 nd2 t32 c2 β
      then tripleTest n (α * β) s else none) acc) 6 lo' (if lo' ≤ hi then (hi - lo') / 6 + 1 else 0) acc

/-- One `t`: `δ = 1` with `3 ∤ α`, and `δ = 3` with `3 ∣ α`. -/
def tBody (n K0 X0 Y0 n41 n42 t : ℕ) (acc : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  let alo1 := max 1 (Nat.sqrt (1 * X0 / t))
  let am1 := alphaMax t 1 Y0 K0
  let acc := scan (fun α acc => if α % 3 = 0 then acc else alphaBody n K0 X0 Y0 t 1 n41 n42 α acc)
    1 alo1 (am1 + 1 - alo1) acc
  let alo3 := max 1 (Nat.sqrt (3 * X0 / t))
  let a0 := alo3 + (3 - alo3 % 3) % 3
  let am3 := alphaMax t 3 Y0 K0
  scan (fun α acc => alphaBody n K0 X0 Y0 t 3 n41 n42 α acc) 3 a0
    (if a0 ≤ am3 then (am3 - a0) / 3 + 1 else 0) acc

def triples (n K0 X0 Y0 : ℕ) (ts : List ℕ) : List (ℕ × ℕ) :=
  let n41 := 4 * n % R1
  let n42 := 4 * n % R2
  ts.foldl (fun acc t => tBody n K0 X0 Y0 n41 n42 t acc) []

lemma alphaBody_mono (n K0 X0 Y0 t δ n41 n42 α : ℕ) (acc : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (h : x ∈ acc) : x ∈ alphaBody n K0 X0 Y0 t δ n41 n42 α acc := by
  unfold alphaBody; simp only
  by_cases hc : t * (α * α * α) % δ ≠ 0
  · rw [if_pos hc]; exact h
  · rw [if_neg hc]; exact scan_mono _ 6 (fun a acc x h => consOpt_mono _ _ _ h) _ _ _ _ h

lemma tBody_mono (n K0 X0 Y0 n41 n42 t : ℕ) (acc : List (ℕ × ℕ)) (x : ℕ × ℕ)
    (h : x ∈ acc) : x ∈ tBody n K0 X0 Y0 n41 n42 t acc := by
  unfold tBody; simp only
  apply scan_mono _ 3 (fun a acc x h => alphaBody_mono _ _ _ _ _ _ _ _ _ _ _ h)
  apply scan_mono _ 1 (fun a acc x h => by split_ifs; exact h; exact alphaBody_mono _ _ _ _ _ _ _ _ _ _ _ h)
  exact h

lemma sum_cube_le (x y : ℕ) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  nlinarith [sq_nonneg ((x : ℤ) - y), mul_self_nonneg ((x : ℤ) + y), sq_nonneg ((x:ℤ)+y),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0:ℤ) ≤ x) (Nat.cast_nonneg y)) (sq_nonneg ((x:ℤ) - y))]

theorem tripleTest_complete {n lam x y : ℕ} (ht : IsTriple n lam x y) :
    tripleTest n lam (x + y) = some (lam, x) := by
  obtain ⟨hx, hxy, hl, heq, hred⟩ := ht
  have hsQ := sQ x y
  set Q0 := x ^ 2 + y ^ 2 - x * y
  have hs0 : x + y ≠ 0 := by omega
  have hN : n * (lam * lam * lam) = (x + y) * Q0 := by rw [hsQ, heq]; ring
  have hQ : n * (lam * lam * lam) / (x + y) = Q0 := by rw [hN]; exact Nat.mul_div_cancel_left _ (by omega)
  have hmod : n * (lam * lam * lam) % (x + y) = 0 := by rw [hN]; exact Nat.mul_mod_right _ _
  have hle : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hQc : (Q0 : ℤ) = (x : ℤ) ^ 2 + (y : ℤ) ^ 2 - x * y := by
    simp only [Q0]; push_cast [Nat.cast_sub hle]; ring
  have h4' : (x + y) * (x + y) ≤ 4 * Q0 := by
    zify; rw [hQc]; nlinarith [sq_nonneg ((x : ℤ) - y)]
  have h4 : ¬ 4 * Q0 < (x + y) * (x + y) := by omega
  have hD : 4 * Q0 - (x + y) * (x + y) = 3 * ((y - x) * (y - x)) := by
    zify [h4', hxy]; rw [hQc]; ring
  unfold tripleTest
  simp only [hQ]
  rw [if_neg (by omega), if_neg h4, hD]
  have h3 : 3 * ((y - x) * (y - x)) / 3 = (y - x) * (y - x) := Nat.mul_div_cancel_left _ (by norm_num)
  simp only [Nat.mul_mod_right, h3, Nat.sqrt_eq, ne_eq, not_true_eq_false, false_or, if_false]
  have e1 : x + y - (y - x) = 2 * x := by omega
  have e2 : x + y + (y - x) = 2 * y := by omega
  rw [e1, e2, if_neg (by omega)]
  simp only [Nat.mul_mod_right, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  rw [if_pos ⟨hx, hxy, by linear_combination heq, hred⟩]


lemma tripleTest_pos {n lam s : ℕ} {p : ℕ × ℕ} (h : tripleTest n lam s = some p) : 0 < p.1 := by
  unfold tripleTest at h
  simp only at h
  split_ifs at h with h1 h2 h3 h4 h5
  simp only [Option.some.injEq] at h
  rw [← h]; simp only; omega

lemma alphaBody_mem {n K0 X0 Y0 t δ α β s w : ℕ} {p : ℕ × ℕ} (hmod : t * (α * α * α) % δ = 0)
    (hs' : t * (α * α * α) / δ = s) (hb6 : β % 6 = 1) (hβlo : s / (Y0 * α) ≤ β)
    (hβhi : β ≤ min (K0 / α) (s / (X0 * α))) (hpre : 4 * n * δ * β ^ 3 = t * s ^ 2 + 3 * t * w ^ 2)
    (htt : tripleTest n (α * β) s = some p) :
    ∀ acc, p ∈ alphaBody n K0 X0 Y0 t δ (4 * n % R1) (4 * n % R2) α acc := by
  intro acc
  delta alphaBody
  simp only
  rw [if_neg (show ¬ (t * (α * α * α) % δ ≠ 0) from fun h => h hmod), hs']
  set lo := s / (Y0 * α)
  set hi := min (K0 / α) (s / (X0 * α))
  have hlo' : lo + (7 - lo % 6) % 6 ≤ β := by omega
  apply scan_mem _ 6 (fun a acc x h => consOpt_mono _ _ _ h) _ _ acc _
    ((β - (lo + (7 - lo % 6) % 6)) / 6) (by rw [if_pos (by omega)]; omega)
  intro acc'
  apply consOpt_mem _ acc'
  rw [show lo + (7 - lo % 6) % 6 + 6 * ((β - (lo + (7 - lo % 6) % 6)) / 6) = β by omega]
  have e1 : preCore R1 sqTabR (4 * n % R1 * δ % R1) (3 * t % R1) (cOf R1 t s) β = true := by
    rw [nd_eq, cOf_eq]; exact preCore_of (by norm_num [R1]) sqTabR_sq hpre
  have e2 : preCore R2 sqTabR2 (4 * n % R2 * δ % R2) (3 * t % R2) (cOf R2 t s) β = true := by
    rw [nd_eq, cOf_eq]; exact preCore_of (by norm_num [R2]) sqTabR2_sq hpre
  rw [e1, e2]
  exact htt

theorem mem_triples {n K0 X0 Y0 : ℕ} {ts : List ℕ} (hn : 0 < n) (hX0 : 0 < X0) (hY0 : 0 < Y0)
    (hX : X0 ^ 3 ≤ n) (hY : 4 * n ≤ Y0 ^ 3)
    (hts : ∀ d, d ∣ 3 * n → (∀ p, p.Prime →
      ruleB p ((3 * n).factorization p) (d.factorization p) = true) →
      X0 / K0 ^ 2 ≤ d → d ≤ 3 * Y0 * K0 → d ∈ ts)
    {lam x y : ℕ} (ht : IsTriple n lam x y) (hK : lam ≤ K0) : (lam, x) ∈ triples n K0 X0 Y0 ts := by
  have ht' := ht
  obtain ⟨hx, hxy, hl, heq, hred⟩ := ht'
  set s := x + y with hsdef
  obtain ⟨α, β, hab, hcop, hαs⟩ := split_exists s lam hl
  have hα0 : 0 < α := Nat.pos_of_mul_pos_right (hab ▸ hl)
  have hβ0 : 0 < β := Nat.pos_of_mul_pos_left (hab ▸ hl)
  obtain ⟨hdiv, htd⟩ := sum_form hl heq hred hα0 hab hcop hαs
  set δ := if 3 ∣ α then 3 else 1 with hδ
  set t := δ * s / α ^ 3 with htdef
  have hα3 : 0 < α ^ 3 := pow_pos hα0 3
  have htα : t * α ^ 3 = δ * s := Nat.div_mul_cancel hdiv
  have ht0 : 0 < t := Nat.pos_of_dvd_of_pos htd (by omega)
  have hδ0 : 0 < δ := by rw [hδ]; split_ifs <;> norm_num
  -- bounds on s
  have hsY : s ≤ Y0 * lam := by
    have h1 : s ^ 3 ≤ (Y0 * lam) ^ 3 := by
      calc s ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := sum_cube_le x y
        _ = 4 * n * lam ^ 3 := by rw [heq]; ring
        _ ≤ Y0 ^ 3 * lam ^ 3 := Nat.mul_le_mul_right _ hY
        _ = (Y0 * lam) ^ 3 := by ring
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
  have hsX : X0 * lam ≤ s := by
    have h1 : (X0 * lam) ^ 3 ≤ s ^ 3 := by
      calc (X0 * lam) ^ 3 = X0 ^ 3 * lam ^ 3 := by ring
        _ ≤ n * lam ^ 3 := Nat.mul_le_mul_right _ hX
        _ = x ^ 3 + y ^ 3 := heq.symm
        _ ≤ s ^ 3 := by rw [hsdef]; nlinarith [Nat.zero_le (x * y), Nat.zero_le (x * y * (x + y))]
    exact (Nat.pow_le_pow_iff_left (by norm_num)).mp h1
  have hrule : ∀ p, p.Prime →
      ruleB p ((3 * n).factorization p) (t.factorization p) = true := by
    intro p hp
    unfold ruleB
    by_cases hp3 : p = 3
    · rw [if_pos hp3, hp3]
      have f3 : (3 * n).factorization 3 - 1 = n.factorization 3 := by
        rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
          Nat.Prime.factorization_self Nat.prime_three]; omega
      rw [f3]
      exact allowed3B_of (local_rule3 ht hab hcop hαs htα)
    rw [if_neg hp3]
    have f3 : (3 * n).factorization p = n.factorization p := by
      rw [Nat.factorization_mul (by norm_num) hn.ne', Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd (fun h => hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h)),
        zero_add]
    rw [f3]
    exact allowedB_of (local_rule hp hp3 ht hab hcop hαs htα)
  have hαK : α ≤ K0 := le_trans (Nat.le_of_dvd hl ⟨β, hab.symm⟩) hK
  have hδ3 : δ ≤ 3 := by rw [hδ]; split_ifs <;> norm_num
  have htlo : X0 / K0 ^ 2 ≤ t := by
    apply Nat.div_le_of_le_mul
    have h1 : X0 * α ≤ s := le_trans (Nat.mul_le_mul_left _ (Nat.le_of_dvd hl ⟨β, hab.symm⟩)) hsX
    have h2 : X0 * α ≤ t * α ^ 2 * α := by
      calc X0 * α ≤ s := h1
        _ ≤ δ * s := Nat.le_mul_of_pos_left _ hδ0
        _ = t * α ^ 3 := htα.symm
        _ = t * α ^ 2 * α := by ring
    have h3 : X0 ≤ t * α ^ 2 := Nat.le_of_mul_le_mul_right h2 hα0
    calc X0 ≤ t * α ^ 2 := h3
      _ ≤ t * K0 ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hαK 2)
      _ = K0 ^ 2 * t := by ring
  have hthi : t ≤ 3 * Y0 * K0 := by
    calc t ≤ t * α ^ 3 := Nat.le_mul_of_pos_right _ hα3
      _ = δ * s := htα
      _ ≤ 3 * (Y0 * lam) := Nat.mul_le_mul hδ3 hsY
      _ ≤ 3 * Y0 * K0 := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
  have htmem := hts t htd hrule htlo hthi
  -- α is in range
  have hαM : α ^ 3 ≤ δ * Y0 * K0 / t := by
    rw [Nat.le_div_iff_mul_le ht0, mul_comm, htα]
    calc δ * s ≤ δ * (Y0 * lam) := Nat.mul_le_mul_left _ hsY
      _ ≤ δ * Y0 * K0 := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
  have hαmax : α ≤ alphaMax t δ Y0 K0 := by
    unfold alphaMax; simp only
    split_ifs with hc
    · refine le_min hαK ?_
      have : α ^ 3 < (icbrt (δ * Y0 * K0 / t) + 1) ^ 3 := lt_of_le_of_lt hαM (by rw [pow_three']; exact hc)
      exact Nat.lt_succ_iff.mp ((Nat.pow_lt_pow_iff_left (by norm_num)).mp this)
    · exact hαK
  have hαlo : Nat.sqrt (δ * X0 / t) ≤ α := by
    have h1 : δ * X0 ≤ t * α ^ 2 := by
      have : δ * (X0 * α) ≤ δ * s := Nat.mul_le_mul_left _ (le_trans
        (Nat.mul_le_mul_left _ (Nat.le_of_dvd hl ⟨β, hab.symm⟩)) hsX)
      have h2 : δ * X0 * α ≤ t * α ^ 2 * α := by
        calc δ * X0 * α = δ * (X0 * α) := by ring
          _ ≤ δ * s := this
          _ = t * α ^ 3 := htα.symm
          _ = t * α ^ 2 * α := by ring
      exact Nat.le_of_mul_le_mul_right h2 hα0
    have h3 : δ * X0 / t ≤ α * α := by
      apply Nat.div_le_of_le_mul; rw [show t * (α * α) = t * α ^ 2 by ring]; exact h1
    calc Nat.sqrt (δ * X0 / t) ≤ Nat.sqrt (α * α) := Nat.sqrt_le_sqrt h3
      _ = α := Nat.sqrt_eq α
  have hα3' : α * α * α = α ^ 3 := by ring
  have hmod : t * (α * α * α) % δ = 0 := by rw [hα3', htα]; exact Nat.mul_mod_right _ _
  have hs' : t * (α * α * α) / δ = s := by rw [hα3', htα]; exact Nat.mul_div_cancel_left _ hδ0
  have hb6 : β % 6 = 1 := beta_mod6 ht hab hcop
  have hβlo : s / (Y0 * α) ≤ β := by
    apply Nat.div_le_of_le_mul; rw [← hab] at hsY; calc s ≤ Y0 * (α * β) := hsY
      _ = Y0 * α * β := by ring
  have hβhi : β ≤ min (K0 / α) (s / (X0 * α)) := by
    have h1 : β ≤ K0 / α := by
      rw [Nat.le_div_iff_mul_le hα0]; rw [← hab] at hK; linarith [mul_comm α β]
    have h2 : β ≤ s / (X0 * α) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hX0 hα0)]; rw [← hab] at hsX
      calc β * (X0 * α) = X0 * (α * β) := by ring
        _ ≤ s := hsX
    exact le_min h1 h2
  -- the prefilter passes
  have hle : x * y ≤ x ^ 2 + y ^ 2 := by nlinarith
  have hN : n * lam ^ 3 = s * (x ^ 2 + y ^ 2 - x * y) := by rw [← heq]; exact (sQ x y).symm
  have hnQ : n * δ * β ^ 3 = t * (x ^ 2 + y ^ 2 - x * y) := by
    have h1 : α ^ 3 * (n * δ * β ^ 3) = α ^ 3 * (t * (x ^ 2 + y ^ 2 - x * y)) := by
      calc α ^ 3 * (n * δ * β ^ 3) = δ * (n * (α * β) ^ 3) := by ring
        _ = δ * (s * (x ^ 2 + y ^ 2 - x * y)) := by rw [hab, hN]
        _ = (δ * s) * (x ^ 2 + y ^ 2 - x * y) := by ring
        _ = (t * α ^ 3) * (x ^ 2 + y ^ 2 - x * y) := by rw [htα]
        _ = α ^ 3 * (t * (x ^ 2 + y ^ 2 - x * y)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hα3 h1
  have h4Q : 4 * (x ^ 2 + y ^ 2 - x * y) = s ^ 2 + 3 * (y - x) ^ 2 := by
    rw [hsdef]; zify [hle, hxy]; ring
  have hpre : 4 * n * δ * β ^ 3 = t * s ^ 2 + 3 * t * (y - x) ^ 2 := by
    calc 4 * n * δ * β ^ 3 = 4 * (n * δ * β ^ 3) := by ring
      _ = t * (4 * (x ^ 2 + y ^ 2 - x * y)) := by rw [hnQ]; ring
      _ = t * s ^ 2 + 3 * t * (y - x) ^ 2 := by rw [h4Q]; ring
  have hbody : ∀ acc, (lam, x) ∈ alphaBody n K0 X0 Y0 t δ (4 * n % R1) (4 * n % R2) α acc :=
    alphaBody_mem hmod hs' hb6 hβlo hβhi hpre (by rw [hab]; exact tripleTest_complete ht)
  have htb : ∀ acc, (lam, x) ∈ tBody n K0 X0 Y0 (4 * n % R1) (4 * n % R2) t acc := by
    intro acc
    unfold tBody
    simp only
    by_cases h3 : 3 ∣ α
    · have hδ' : δ = 3 := by rw [hδ, if_pos h3]
      rw [hδ'] at hαlo hαmax hbody
      have hm : α % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
      set alo3 := max 1 (Nat.sqrt (3 * X0 / t))
      have hge : alo3 ≤ α := max_le hα0 hαlo
      apply scan_mem _ 3 (fun a acc x h => alphaBody_mono _ _ _ _ _ _ _ _ _ _ _ h) _ _ _ _
        ((α - (alo3 + (3 - alo3 % 3) % 3)) / 3) (by rw [if_pos (by omega)]; omega)
      intro acc'
      rw [show alo3 + (3 - alo3 % 3) % 3 + 3 * ((α - (alo3 + (3 - alo3 % 3) % 3)) / 3) = α by omega]
      exact hbody acc'
    · have hδ' : δ = 1 := by rw [hδ, if_neg h3]
      rw [hδ'] at hαlo hαmax hbody
      have hm : α % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
      apply scan_mono _ 3 (fun a acc x h => alphaBody_mono _ _ _ _ _ _ _ _ _ _ _ h)
      set alo1 := max 1 (Nat.sqrt (1 * X0 / t))
      have hge : alo1 ≤ α := max_le hα0 hαlo
      apply scan_mem _ 1 (fun a acc x h => by split_ifs; exact h; exact alphaBody_mono _ _ _ _ _ _ _ _ _ _ _ h)
        _ _ _ _ (α - alo1) (by omega)
      intro acc'
      rw [show alo1 + 1 * (α - alo1) = α by omega, if_neg hm]
      exact hbody acc'
  unfold triples
  exact foldl_mem _ (fun a acc x h => tBody_mono _ _ _ _ _ _ _ _ _ h) ts [] _ t htmem htb

theorem triples_pos {n K0 X0 Y0 : ℕ} {ts : List ℕ} : ∀ p ∈ triples n K0 X0 Y0 ts, 0 < p.1 := by
  have hA : ∀ t δ n41 n42 α acc x, x ∈ alphaBody n K0 X0 Y0 t δ n41 n42 α acc → x ∈ acc ∨ 0 < x.1 := by
    intro t δ n41 n42 α acc x h
    unfold alphaBody at h; simp only at h
    by_cases hc : t * (α * α * α) % δ ≠ 0
    · rw [if_pos hc] at h; exact Or.inl h
    · rw [if_neg hc] at h
      apply scan_sound _ 6 (fun x : ℕ × ℕ => 0 < x.1) _ _ _ _ _ h
      intro a acc x hx
      rcases consOpt_sound _ _ _ hx with h1 | h1
      · exact Or.inl h1
      · right
        split at h1
        · exact tripleTest_pos h1
        · simp at h1
  have hT : ∀ t acc x, x ∈ tBody n K0 X0 Y0 (4 * n % R1) (4 * n % R2) t acc → x ∈ acc ∨ 0 < x.1 := by
    intro t acc x h
    unfold tBody at h; simp only at h
    rcases scan_sound _ 3 (fun x : ℕ × ℕ => 0 < x.1) (fun a acc x hx => hA _ _ _ _ _ _ _ hx) _ _ _ _ h with h1 | h1
    · apply scan_sound _ 1 (fun x : ℕ × ℕ => 0 < x.1) _ _ _ _ _ h1
      intro a acc x hx
      split_ifs at hx
      · exact Or.inl hx
      · exact hA _ _ _ _ _ _ _ hx
    · exact Or.inr h1
  intro p hp
  unfold triples at hp
  rcases foldl_sound _ (fun x : ℕ × ℕ => 0 < x.1) hT ts [] p hp with h | h
  · simp at h
  · exact h

end Ta7N
