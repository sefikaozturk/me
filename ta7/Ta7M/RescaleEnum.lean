import Ta7M.RescaleNT
import Ta7M.RescaleCount
import Ta7M.Divisors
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
  let N := n * lam ^ 3
  if s = 0 ∨ lam = 0 ∨ N % s ≠ 0 then none else
  let Q := N / s
  if 4 * Q < s * s then none else
  let D := 4 * Q - s * s
  if D % 3 ≠ 0 then none else
  let d := Nat.sqrt (D / 3)
  if d * d ≠ D / 3 ∨ s < d ∨ (s - d) % 2 ≠ 0 then none else
  let x := (s - d) / 2
  let y := (s + d) / 2
  if 0 < x ∧ x ≤ y ∧ x ^ 3 + y ^ 3 = N ∧ Nat.gcd (Nat.gcd x y) lam = 1 then some (lam, x) else none

/-- Untrusted integer cube root (floor), by bisection. -/
def icbrt (M : ℕ) : ℕ := go 0 (M + 1) 128
where
  go (lo hi : ℕ) : ℕ → ℕ
    | 0 => lo
    | f + 1 => if hi ≤ lo + 1 then lo else
        let mid := (lo + hi) / 2
        if mid ^ 3 ≤ M then go mid hi f else go lo mid f

def alphaMax (t δ Y0 K0 : ℕ) : ℕ :=
  let M := δ * Y0 * K0 / t
  let c := icbrt M
  if M < (c + 1) ^ 3 then min K0 c else K0

def triples (n K0 X0 Y0 : ℕ) (ts : List ℕ) : List (ℕ × ℕ) :=
  ts.flatMap fun t => [1, 3].flatMap fun δ =>
    let alo := max 1 (Nat.sqrt (δ * X0 / t))
    (List.range' alo (alphaMax t δ Y0 K0 + 1 - alo)).flatMap fun α =>
      if t * α ^ 3 % δ ≠ 0 then [] else
      let s := t * α ^ 3 / δ
      let lo := s / (Y0 * α)
      let hi := min (K0 / α) (s / (X0 * α))
      (List.range' lo (hi + 1 - lo)).filterMap fun β => tripleTest n (α * β) s

lemma sum_cube_le (x y : ℕ) : (x + y) ^ 3 ≤ 4 * (x ^ 3 + y ^ 3) := by
  nlinarith [sq_nonneg ((x : ℤ) - y), mul_self_nonneg ((x : ℤ) + y), sq_nonneg ((x:ℤ)+y),
    mul_nonneg (mul_nonneg (Nat.cast_nonneg x : (0:ℤ) ≤ x) (Nat.cast_nonneg y)) (sq_nonneg ((x:ℤ) - y))]

theorem tripleTest_complete {n lam x y : ℕ} (ht : IsTriple n lam x y) :
    tripleTest n lam (x + y) = some (lam, x) := by
  obtain ⟨hx, hxy, hl, heq, hred⟩ := ht
  have hsQ := sQ x y
  set Q0 := x ^ 2 + y ^ 2 - x * y
  have hs0 : x + y ≠ 0 := by omega
  have hN : n * lam ^ 3 = (x + y) * Q0 := by rw [hsQ, heq]
  have hQ : n * lam ^ 3 / (x + y) = Q0 := by rw [hN]; exact Nat.mul_div_cancel_left _ (by omega)
  have hmod : n * lam ^ 3 % (x + y) = 0 := by rw [hN]; exact Nat.mul_mod_right _ _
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
  rw [if_pos ⟨hx, hxy, heq, hred⟩]


theorem mem_triples {n K0 X0 Y0 : ℕ} {ts : List ℕ} (hn : 0 < n) (hX0 : 0 < X0) (hY0 : 0 < Y0)
    (hX : X0 ^ 3 ≤ n) (hY : 4 * n ≤ Y0 ^ 3) (hts : ∀ d, d ∣ 3 * n → d ∈ ts)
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
  unfold triples
  rw [List.mem_flatMap]
  refine ⟨t, hts t htd, ?_⟩
  rw [List.mem_flatMap]
  refine ⟨δ, by rw [hδ]; split_ifs <;> simp, ?_⟩
  rw [List.mem_flatMap]
  -- α is in range
  have hαK : α ≤ K0 := le_trans (Nat.le_of_dvd hl ⟨β, hab.symm⟩) hK
  have hαM : α ^ 3 ≤ δ * Y0 * K0 / t := by
    rw [Nat.le_div_iff_mul_le ht0, mul_comm, htα]
    calc δ * s ≤ δ * (Y0 * lam) := Nat.mul_le_mul_left _ hsY
      _ ≤ δ * Y0 * K0 := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hK)
  have hαmax : α ≤ alphaMax t δ Y0 K0 := by
    unfold alphaMax; simp only
    split_ifs with hc
    · refine le_min hαK ?_
      have : α ^ 3 < (icbrt (δ * Y0 * K0 / t) + 1) ^ 3 := lt_of_le_of_lt hαM hc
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
  refine ⟨α, List.mem_range'_1.mpr ⟨max_le hα0 hαlo, by omega⟩, ?_⟩
  have hmod : t * α ^ 3 % δ = 0 := by rw [htα]; exact Nat.mul_mod_right _ _
  have hs' : t * α ^ 3 / δ = s := by rw [htα]; exact Nat.mul_div_cancel_left _ hδ0
  simp only [hmod, ne_eq, not_true_eq_false, ite_false, hs']
  rw [List.mem_filterMap]
  refine ⟨β, List.mem_range'_1.mpr ⟨?_, ?_⟩, ?_⟩
  · apply Nat.div_le_of_le_mul; rw [← hab] at hsY; calc s ≤ Y0 * (α * β) := hsY
      _ = Y0 * α * β := by ring
  · have h1 : β ≤ K0 / α := by
      rw [Nat.le_div_iff_mul_le hα0]; rw [← hab] at hK; linarith [mul_comm α β]
    have h2 : β ≤ s / (X0 * α) := by
      rw [Nat.le_div_iff_mul_le (Nat.mul_pos hX0 hα0)]; rw [← hab] at hsX
      calc β * (X0 * α) = X0 * (α * β) := by ring
        _ ≤ s := hsX
    have := le_min h1 h2
    omega
  · rw [hab]; exact tripleTest_complete ht

end Ta7N
