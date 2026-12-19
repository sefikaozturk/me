import Ta7M.BetaMod6
/-!
# Page 18: a cheap square test before the exact one

At a reduced triple, `3t(4nδβ³ − ts²) = (3t(y − x))²`, so its residue modulo
`R = 5·11·17·23·29` must be a square residue. `preOK` checks this with small numbers only.
-/
namespace Ta7N

def RR : ℕ := 623645

def sqSmall (m j : ℕ) : Bool := (List.range m).any fun i => i * i % m == j

def sqTabR : Array Bool := Array.ofFn (n := 623645) fun j =>
  sqSmall 5 (j.val % 5) && sqSmall 11 (j.val % 11) && sqSmall 17 (j.val % 17) &&
    sqSmall 23 (j.val % 23) && sqSmall 29 (j.val % 29)

/-- `n4 = 4n mod R`. -/
@[inline] def preOK (n4 t δ β s : ℕ) : Bool :=
  let t3 := 3 * t % 623645
  let b := β % 623645
  let a := n4 * δ % 623645 * (b * b % 623645) % 623645 * b % 623645
  let ss := s % 623645
  let c := t % 623645 * (ss * ss % 623645) % 623645
  sqTabR.getD (t3 * ((a + 623645 - c) % 623645) % 623645) false

lemma sqSmall_sq (m k : ℕ) (hm : 0 < m) : sqSmall m (k * k % m) = true := by
  unfold sqSmall
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨k % m, Nat.mod_lt _ hm, by rw [← Nat.mul_mod]⟩

lemma sqTabR_sq (k : ℕ) : sqTabR.getD (k * k % 623645) false = true := by
  have hlt : k * k % 623645 < 623645 := Nat.mod_lt _ (by norm_num)
  unfold sqTabR
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hlt, dite_true, Option.getD_some]
  have h : ∀ m, m ∣ 623645 → 0 < m → sqSmall m (k * k % 623645 % m) = true := by
    intro m hm hm0
    rw [Nat.mod_mod_of_dvd _ hm]; exact sqSmall_sq m k hm0
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨h 5 (by norm_num) (by norm_num), h 11 (by norm_num) (by norm_num)⟩,
    h 17 (by norm_num) (by norm_num)⟩, h 23 (by norm_num) (by norm_num)⟩, h 29 (by norm_num) (by norm_num)⟩

lemma sub_mod_eq (A B m : ℕ) (h : B ≤ A) (hm : 0 < m) :
    (A - B) % m = (A % m + m - B % m) % m := by
  have h1 : B % m < m := Nat.mod_lt _ hm
  zify [h, show B % m ≤ A % m + m by omega]
  rw [Int.emod_def (A : ℤ) m, Int.emod_def (B : ℤ) m]
  rw [show (A : ℤ) - m * (A / m) + m - ((B : ℤ) - m * (B / m)) =
    ((A : ℤ) - B) + m * (1 - A / m + B / m) by ring, Int.add_mul_emod_self_left]

theorem preOK_of {n t δ β s w : ℕ} (h : 4 * n * δ * β ^ 3 = t * s ^ 2 + 3 * t * w ^ 2) :
    preOK (4 * n % 623645) t δ β s = true := by
  unfold preOK
  simp only
  have key : 3 * t * ((4 * n * δ * β ^ 3) - t * s ^ 2) = (3 * t * w) * (3 * t * w) := by
    rw [h, Nat.add_sub_cancel_left]; ring
  have ea : 4 * n % 623645 * δ % 623645 * (β % 623645 * (β % 623645) % 623645) % 623645 *
      (β % 623645) % 623645 = 4 * n * δ * β ^ 3 % 623645 := by
    rw [show 4 * n * δ * β ^ 3 = 4 * n * δ * (β * β) * β by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  have ec : t % 623645 * (s % 623645 * (s % 623645) % 623645) % 623645 = t * s ^ 2 % 623645 := by
    rw [show t * s ^ 2 = t * (s * s) by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  rw [ea, ec, ← sub_mod_eq _ _ _ (by rw [h]; omega) (by norm_num), ← Nat.mul_mod, key]
  exact sqTabR_sq _

end Ta7N
