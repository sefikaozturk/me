import Ta7M.Core.Reduction
/-!
# Elementary facts about a primitive equality (proof.txt, pages 2–3)

For `a^3 + b^3 = c^3 + d^3` with `a > c ≥ d > b > 0`:
* the pair with the larger spread has the smaller sum: `a + b < c + d`;
* `h = (c + d) - (a + b)` is divisible by 3;
* the identity `3 (c+d)(d-b)(c-b) = h (3a^2 + 3ah + h^2)`.
-/
namespace Ta7

theorem four_sum_cubes (x δ : Nat) :
    4 * ((x + δ) ^ 3 + x ^ 3) = (2 * x + δ) ^ 3 + 3 * (2 * x + δ) * δ ^ 2 := by
  grind

theorem cube_mod3 (x : Nat) : x ^ 3 % 3 = x % 3 := by
  rw [Nat.pow_mod]
  have : x % 3 < 3 := Nat.mod_lt _ (by decide)
  generalize x % 3 = r at this ⊢
  match r, this with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | r + 3, h => omega

/-- The pair with the larger spread has the smaller sum. -/
theorem sum_lt_of_eq {a b c d : Nat} (hbd : b < d) (hdc : d ≤ c) (hca : c < a)
    (he : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) : a + b < c + d := by
  obtain ⟨δ1, rfl⟩ : ∃ δ1, a = b + δ1 := ⟨a - b, by omega⟩
  obtain ⟨δ2, rfl⟩ : ∃ δ2, c = d + δ2 := ⟨c - d, by omega⟩
  have k1 := four_sum_cubes b δ1
  have k2 := four_sum_cubes d δ2
  have hδ : δ2 < δ1 := by omega
  apply Classical.byContradiction
  intro hn
  have hst : 2 * d + δ2 ≤ 2 * b + δ1 := by omega
  have c1 : (2 * d + δ2) ^ 3 ≤ (2 * b + δ1) ^ 3 := cube_le hst
  have sq : δ2 ^ 2 < δ1 ^ 2 := Nat.pow_lt_pow_left hδ (by decide)
  have tpos : 0 < 2 * d + δ2 := by omega
  have c2 : (2 * d + δ2) * δ2 ^ 2 < (2 * b + δ1) * δ1 ^ 2 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left sq tpos) (Nat.mul_le_mul_right _ hst)
  have : 4 * ((b + δ1) ^ 3 + b ^ 3) = 4 * ((d + δ2) ^ 3 + d ^ 3) := by rw [he]
  rw [k1, k2] at this
  have e3 : 3 * (2 * b + δ1) * δ1 ^ 2 = 3 * ((2 * b + δ1) * δ1 ^ 2) := Nat.mul_assoc _ _ _
  have e4 : 3 * (2 * d + δ2) * δ2 ^ 2 = 3 * ((2 * d + δ2) * δ2 ^ 2) := Nat.mul_assoc _ _ _
  omega

/-- `h = (c+d) - (a+b)` is a multiple of 3. -/
theorem three_dvd_h {a b c d : Nat} (he : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) (hlt : a + b < c + d) :
    3 ∣ (c + d) - (a + b) := by
  have m1 : (a ^ 3 + b ^ 3) % 3 = (a + b) % 3 := by
    rw [Nat.add_mod, cube_mod3, cube_mod3, ← Nat.add_mod]
  have m2 : (c ^ 3 + d ^ 3) % 3 = (c + d) % 3 := by
    rw [Nat.add_mod, cube_mod3, cube_mod3, ← Nat.add_mod]
  rw [he] at m1
  omega

/-- The product identity of page 3, over the integers. -/
theorem product_identity (a b c d : Int) (he : a ^ 3 + b ^ 3 = c ^ 3 + d ^ 3) :
    3 * ((c + d) * (d - b) * (c - b)) =
      (c + d - a - b) * (3 * a ^ 2 + 3 * a * (c + d - a - b) + (c + d - a - b) ^ 2) := by
  grind

end Ta7
