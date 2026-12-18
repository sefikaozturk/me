import Ta7M.Core.Basic
/-!
# From seven representations to one primitive equality

Fully proved. The minimality of `T` is reduced to a single claim about primitive equalities
`a^3 + b^3 = c^3 + d^3` with `a > c ≥ d > b > 0`, coprime overall, whose two pairs share a sixth.
-/
namespace Ta7

/-- A primitive equality in standard form whose two pairs share a sixth. -/
def IsPrimEq (a b c d : Nat) : Prop :=
  0 < b ∧ b < d ∧ d ≤ c ∧ c < a ∧ a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 ∧
  Nat.gcd (Nat.gcd a b) (Nat.gcd c d) = 1 ∧
  bin (a ^ 3 + b ^ 3) (b, a) = bin (a ^ 3 + b ^ 3) (d, c)

/-- The claim that the search (rows + rescaling) establishes: no cube multiple of a primitive
equality's sum below `T` has seven representations. -/
def SearchClaim : Prop :=
  ∀ a b c d g : Nat, IsPrimEq a b c d → 0 < g → g ^ 3 * (a ^ 3 + b ^ 3) < T →
    ¬ HasReps (g ^ 3 * (a ^ 3 + b ^ 3)) 7

theorem cube_lt {x y : Nat} (h : x < y) : x ^ 3 < y ^ 3 := Nat.pow_lt_pow_left h (by decide)
theorem cube_le {x y : Nat} (h : x ≤ y) : x ^ 3 ≤ y ^ 3 := Nat.pow_le_pow_left h 3
theorem cube_inj {x y : Nat} (h : x ^ 3 = y ^ 3) : x = y := by
  rcases Nat.lt_trichotomy x y with hl | he | hg
  · have := cube_lt hl; omega
  · exact he
  · have := cube_lt hg; omega

/-- gcd of four numbers divided by it is 1. -/
theorem gcd4_div_self (a b c d : Nat) (h : 0 < Nat.gcd (Nat.gcd a b) (Nat.gcd c d)) :
    let g := Nat.gcd (Nat.gcd a b) (Nat.gcd c d)
    Nat.gcd (Nat.gcd (a / g) (b / g)) (Nat.gcd (c / g) (d / g)) = 1 := by
  intro g
  have hab : g ∣ Nat.gcd a b := Nat.gcd_dvd_left _ _
  have hcd : g ∣ Nat.gcd c d := Nat.gcd_dvd_right _ _
  have ha : g ∣ a := Nat.dvd_trans hab (Nat.gcd_dvd_left _ _)
  have hb : g ∣ b := Nat.dvd_trans hab (Nat.gcd_dvd_right _ _)
  have hc : g ∣ c := Nat.dvd_trans hcd (Nat.gcd_dvd_left _ _)
  have hd : g ∣ d := Nat.dvd_trans hcd (Nat.gcd_dvd_right _ _)
  rw [Nat.gcd_div ha hb, Nat.gcd_div hc hd, Nat.gcd_div hab hcd, Nat.div_self h]


/-- Two distinct representations of `n` in one sixth, larger roots ordered. -/
theorem prim_of_pair (n : Nat) (x1 y1 x2 y2 : Nat) (h1 : IsRep n (x1, y1)) (h2 : IsRep n (x2, y2))
    (hy : y2 < y1) (hbin : bin n (x1, y1) = bin n (x2, y2)) :
    ∃ a b c d g, IsPrimEq a b c d ∧ 0 < g ∧ n = g ^ 3 * (a ^ 3 + b ^ 3) := by
  obtain ⟨hx1, hxy1, he1⟩ := h1
  obtain ⟨hx2, hxy2, he2⟩ := h2
  simp only at hx1 hxy1 he1 hx2 hxy2 he2
  -- a = y1, b = x1, c = y2, d = x2
  have hc3 := cube_lt hy
  have hbd : x1 < x2 := by
    rcases Nat.lt_or_ge x1 x2 with h | h
    · exact h
    · have := cube_le h; omega
  obtain ⟨g, hgdef⟩ : ∃ g, g = Nat.gcd (Nat.gcd y1 x1) (Nat.gcd y2 x2) := ⟨_, rfl⟩
  have hgpos : 0 < g := hgdef ▸ Nat.gcd_pos_of_pos_left _ (Nat.gcd_pos_of_pos_right _ hx1)
  have hab : g ∣ Nat.gcd y1 x1 := hgdef ▸ Nat.gcd_dvd_left _ _
  have hcd : g ∣ Nat.gcd y2 x2 := hgdef ▸ Nat.gcd_dvd_right _ _
  have ha : g ∣ y1 := Nat.dvd_trans hab (Nat.gcd_dvd_left _ _)
  have hb : g ∣ x1 := Nat.dvd_trans hab (Nat.gcd_dvd_right _ _)
  have hc : g ∣ y2 := Nat.dvd_trans hcd (Nat.gcd_dvd_left _ _)
  have hd : g ∣ x2 := Nat.dvd_trans hcd (Nat.gcd_dvd_right _ _)
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  obtain ⟨c, rfl⟩ := hc
  obtain ⟨d, rfl⟩ := hd
  have hg3 : 0 < g ^ 3 := Nat.pow_pos hgpos
  simp only [Nat.mul_pow] at he1 he2 hc3
  have hn : n = g ^ 3 * (a ^ 3 + b ^ 3) := by rw [Nat.mul_add]; omega
  have heq : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3 := by
    apply Nat.eq_of_mul_eq_mul_left hg3; rw [Nat.mul_add, Nat.mul_add]; omega
  refine ⟨a, b, c, d, g, ⟨?_, ?_, ?_, ?_, heq, ?_, ?_⟩, hgpos, hn⟩
  · exact Nat.pos_of_mul_pos_left hx1
  · exact Nat.lt_of_mul_lt_mul_left hbd
  · exact Nat.le_of_mul_le_mul_left hxy2 hgpos
  · exact Nat.lt_of_mul_lt_mul_left hy
  · rw [Nat.gcd_mul_left, Nat.gcd_mul_left, Nat.gcd_mul_left] at hgdef
    have : g * 1 = g * Nat.gcd (Nat.gcd a b) (Nat.gcd c d) := by rw [Nat.mul_one]; exact hgdef
    exact (Nat.eq_of_mul_eq_mul_left hgpos this).symm
  · have s1 := bin_scale (a ^ 3 + b ^ 3) g (b, a) hgpos
    have s2 := bin_scale (a ^ 3 + b ^ 3) g (d, c) hgpos
    simp only at s1 s2
    rw [← hn] at s1 s2
    rw [← s1, ← s2]; exact hbin

/-- **Main reduction.** If the search claim holds, no positive integer below `T`
has seven representations. -/
theorem minimal_of_search (hS : SearchClaim) : ∀ n, n < T → ¬ HasReps n 7 := by
  intro n hn ⟨L, hnd, hlen, hrep⟩
  obtain ⟨p, hp, q, hq, hpq, hb⟩ := pigeonhole n L hnd hlen
  have hpr := hrep p hp
  have hqr := hrep q hq
  have hne : p.2 ≠ q.2 := by
    intro h
    apply hpq
    obtain ⟨_, _, e1⟩ := hpr
    obtain ⟨_, _, e2⟩ := hqr
    have : p.1 ^ 3 = q.1 ^ 3 := by rw [h] at e1; omega
    exact Prod.ext (cube_inj this) h
  have finish : ∀ a b c d g, IsPrimEq a b c d → 0 < g → n = g ^ 3 * (a ^ 3 + b ^ 3) → False := by
    intro a b c d g hP hg hng
    exact hS a b c d g hP hg (hng ▸ hn) (hng ▸ ⟨L, hnd, hlen, hrep⟩)
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · obtain ⟨a, b, c, d, g, hP, hg, hng⟩ := prim_of_pair n q.1 q.2 p.1 p.2 hqr hpr h hb.symm
    exact finish a b c d g hP hg hng
  · obtain ⟨a, b, c, d, g, hP, hg, hng⟩ := prim_of_pair n p.1 p.2 q.1 q.2 hpr hqr h hb
    exact finish a b c d g hP hg hng

/-- `Ta(7) = T`, assuming only the search claim. -/
theorem ta7_of_search (hS : SearchClaim) :
    HasReps T 7 ∧ ∀ n, n < T → ¬ HasReps n 7 :=
  ⟨T_has_seven, minimal_of_search hS⟩

end Ta7
