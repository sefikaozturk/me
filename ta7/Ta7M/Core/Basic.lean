/-!
# The seventh taxicab number

Core Lean 4 only (no Mathlib). Everything in this file is fully proved.

`Ta 7 = T` means: `T` is a sum of two positive cubes in seven distinct ways,
and no smaller positive integer is.
-/

namespace Ta7

/-- Boyer's upper bound, `101^3 * Ta(6)`. -/
def T : Nat := 24885189317885898975235988544

/-- `p = (x, y)` is a representation of `n` as a sum of two positive cubes, with `x ≤ y`. -/
def IsRep (n : Nat) (p : Nat × Nat) : Prop := 0 < p.1 ∧ p.1 ≤ p.2 ∧ p.1 ^ 3 + p.2 ^ 3 = n

instance (n : Nat) (p : Nat × Nat) : Decidable (IsRep n p) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- `n` has at least `k` distinct representations. -/
def HasReps (n k : Nat) : Prop := ∃ L : List (Nat × Nat), L.Nodup ∧ L.length = k ∧ ∀ p ∈ L, IsRep n p

/-- The seven representations of `T`. -/
def sevenPairs : List (Nat × Nat) :=
  [(58798362, 2919526806), (309481473, 2918375103), (459531128, 2915734948),
   (860447381, 2894406187), (1638024868, 2736414008), (1766742096, 2685635652),
   (1847282122, 2648660966)]

theorem T_has_seven : HasReps T 7 := by
  refine ⟨sevenPairs, by decide, by decide, ?_⟩
  intro p hp
  simp only [sevenPairs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with h | h | h | h | h | h | h <;> subst h <;> decide

/-! ## Sixths of the interval

For a representation `(x, y)` of `n` with `X = n^(1/3)`, the normalized difference
`t = (y - x) / X` lies in `[0, 1)`. Its sixth is the number of `j ∈ {1,…,5}` with
`j/6 ≤ t`, i.e. `j^3 * n ≤ (6 (y - x))^3`. This is the integer comparison used by the search. -/

def bin (n : Nat) (p : Nat × Nat) : Nat :=
  ((List.range 5).filter fun j => (j + 1) ^ 3 * n ≤ (6 * (p.2 - p.1)) ^ 3).length

theorem bin_lt (n : Nat) (p : Nat × Nat) : bin n p < 6 := by
  unfold bin
  have := List.length_filter_le (fun j => decide ((j + 1) ^ 3 * n ≤ (6 * (p.2 - p.1)) ^ 3)) (List.range 5)
  simp at this ⊢; omega

/-- Scaling a representation by `g` does not change its sixth. -/
theorem bin_scale (n g : Nat) (p : Nat × Nat) (hg : 0 < g) :
    bin (g ^ 3 * n) (g * p.1, g * p.2) = bin n p := by
  unfold bin
  congr 1
  apply List.filter_congr
  intro j _
  have h1 : 6 * (g * p.2 - g * p.1) = g * (6 * (p.2 - p.1)) := by
    rw [← Nat.mul_sub, Nat.mul_left_comm]
  have hg3 : 0 < g ^ 3 := Nat.pow_pos hg
  simp only [h1]
  rw [Nat.mul_pow g (6 * (p.2 - p.1)) 3, Nat.mul_left_comm]
  exact decide_eq_decide.mpr (Nat.mul_le_mul_left_iff hg3)

/-! ## Pigeonhole: seven representations put two in one sixth -/

theorem nodup_bounded_length (L : List Nat) (hnd : L.Nodup) (hb : ∀ x ∈ L, x < 6) :
    L.length ≤ 6 := by
  have hsub : L ⊆ List.range 6 := fun x hx => List.mem_range.mpr (hb x hx)
  simpa using List.Nodup.length_le_of_subset hnd hsub

/-- Among seven distinct representations of `n`, two distinct ones share a sixth. -/
theorem pigeonhole (n : Nat) (L : List (Nat × Nat)) (hnd : L.Nodup) (hlen : L.length = 7) :
    ∃ p ∈ L, ∃ q ∈ L, p ≠ q ∧ bin n p = bin n q := by
  apply Classical.byContradiction
  intro h
  have hmap : (L.map (bin n)).Nodup := by
    unfold List.Nodup; rw [List.pairwise_map]
    exact List.Pairwise.imp_of_mem (fun hx hy hxy he => h ⟨_, hx, _, hy, hxy, he⟩) hnd
  have := nodup_bounded_length _ hmap (by
    intro x hx; simp only [List.mem_map] at hx; obtain ⟨p, _, rfl⟩ := hx; exact bin_lt n p)
  simp [hlen] at this

end Ta7
