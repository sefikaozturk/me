import Ta7M.BetaMod6
/-!
# Page 18: cheap square tests before the exact one

At a reduced triple, `3t(4nδβ³ − ts²) = (3t(y − x))²`, so its residue modulo
`R₁ = 5·11·17·23·29` and modulo `R₂ = 41·47·53·59` must be a square residue. `preCore` checks
this with small numbers only; the per-`α` constants are computed once.
-/
namespace Ta7N

def sqSmall (m j : ℕ) : Bool := (List.range m).any fun i => i * i % m == j

/-- `tabOf m` marks the squares modulo `m`. -/
def tabOf (m : ℕ) : Array Bool := Array.ofFn (n := m) fun j => sqSmall m j.val

def tab5 : Array Bool := tabOf 5
def tab11 : Array Bool := tabOf 11
def tab17 : Array Bool := tabOf 17
def tab23 : Array Bool := tabOf 23
def tab29 : Array Bool := tabOf 29
def tab41 : Array Bool := tabOf 41
def tab47 : Array Bool := tabOf 47
def tab53 : Array Bool := tabOf 53
def tab59 : Array Bool := tabOf 59

def R1 : ℕ := 623645
def R2 : ℕ := 6025729

def sqTabR : Array Bool := Array.ofFn (n := 623645) fun j =>
  tab5.getD (j.val % 5) false && tab11.getD (j.val % 11) false && tab17.getD (j.val % 17) false &&
    tab23.getD (j.val % 23) false && tab29.getD (j.val % 29) false

def sqTabR2 : Array Bool := Array.ofFn (n := 6025729) fun j =>
  tab41.getD (j.val % 41) false && tab47.getD (j.val % 47) false &&
    tab53.getD (j.val % 53) false && tab59.getD (j.val % 59) false

lemma sqSmall_sq (m k : ℕ) (hm : 0 < m) : sqSmall m (k * k % m) = true := by
  unfold sqSmall
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  exact ⟨k % m, Nat.mod_lt _ hm, by rw [← Nat.mul_mod]⟩

lemma tabOf_sq (m k : ℕ) (hm : 0 < m) : (tabOf m).getD (k * k % m) false = true := by
  have hlt : k * k % m < m := Nat.mod_lt _ hm
  unfold tabOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hlt, dite_true, Option.getD_some]
  exact sqSmall_sq m k hm

lemma tab_dvd (m M k : ℕ) (hm : 0 < m) (hd : m ∣ M) :
    (tabOf m).getD (k * k % M % m) false = true := by
  rw [Nat.mod_mod_of_dvd _ hd]; exact tabOf_sq m k hm

lemma sqTabR_sq (k : ℕ) : sqTabR.getD (k * k % R1) false = true := by
  have hlt : k * k % R1 < 623645 := Nat.mod_lt _ (by norm_num [R1])
  unfold sqTabR
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hlt, dite_true, Option.getD_some, Bool.and_eq_true]
  exact ⟨⟨⟨⟨tab_dvd 5 R1 k (by norm_num) (by norm_num [R1]), tab_dvd 11 R1 k (by norm_num) (by norm_num [R1])⟩,
    tab_dvd 17 R1 k (by norm_num) (by norm_num [R1])⟩, tab_dvd 23 R1 k (by norm_num) (by norm_num [R1])⟩,
    tab_dvd 29 R1 k (by norm_num) (by norm_num [R1])⟩

lemma sqTabR2_sq (k : ℕ) : sqTabR2.getD (k * k % R2) false = true := by
  have hlt : k * k % R2 < 6025729 := Nat.mod_lt _ (by norm_num [R2])
  unfold sqTabR2
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hlt, dite_true, Option.getD_some, Bool.and_eq_true]
  exact ⟨⟨⟨tab_dvd 41 R2 k (by norm_num) (by norm_num [R2]), tab_dvd 47 R2 k (by norm_num) (by norm_num [R2])⟩,
    tab_dvd 53 R2 k (by norm_num) (by norm_num [R2])⟩, tab_dvd 59 R2 k (by norm_num) (by norm_num [R2])⟩

lemma sub_mod_eq (A B m : ℕ) (h : B ≤ A) (hm : 0 < m) :
    (A - B) % m = (A % m + m - B % m) % m := by
  have h1 : B % m < m := Nat.mod_lt _ hm
  zify [h, show B % m ≤ A % m + m by omega]
  rw [Int.emod_def (A : ℤ) m, Int.emod_def (B : ℤ) m]
  rw [show (A : ℤ) - m * (A / m) + m - ((B : ℤ) - m * (B / m)) =
    ((A : ℤ) - B) + m * (1 - A / m + B / m) by ring, Int.add_mul_emod_self_left]

/-- The square test modulo `m`: `nd = 4nδ mod m`, `t3 = 3t mod m`, `c = ts² mod m`. -/
@[inline] def preCore (m : ℕ) (tab : Array Bool) (nd t3 c β : ℕ) : Bool :=
  let b := β % m
  let a := nd * (b * b % m) % m * b % m
  tab.getD (t3 * ((a + m - c) % m) % m) false

/-- `t·s² mod m` without large intermediate numbers. -/
@[inline] def cOf (m t s : ℕ) : ℕ := t % m * (s % m * (s % m) % m) % m

lemma cOf_eq (m t s : ℕ) : cOf m t s = t * s ^ 2 % m := by
  unfold cOf
  rw [show t * s ^ 2 = t * (s * s) by ring]
  simp only [Nat.mul_mod, Nat.mod_mod]

lemma nd_eq (m n δ : ℕ) : 4 * n % m * δ % m = 4 * n * δ % m := by
  simp only [Nat.mul_mod, Nat.mod_mod]

theorem preCore_of {m : ℕ} {tab : Array Bool} (hm : 0 < m)
    (htab : ∀ k, tab.getD (k * k % m) false = true) {n t δ β s w : ℕ}
    (h : 4 * n * δ * β ^ 3 = t * s ^ 2 + 3 * t * w ^ 2) :
    preCore m tab (4 * n * δ % m) (3 * t % m) (t * s ^ 2 % m) β = true := by
  unfold preCore
  simp only
  have key : 3 * t * ((4 * n * δ * β ^ 3) - t * s ^ 2) = (3 * t * w) * (3 * t * w) := by
    rw [h, Nat.add_sub_cancel_left]; ring
  have ea : 4 * n * δ % m * (β % m * (β % m) % m) % m * (β % m) % m = 4 * n * δ * β ^ 3 % m := by
    rw [show 4 * n * δ * β ^ 3 = 4 * n * δ * (β * β) * β by ring]
    simp only [Nat.mul_mod, Nat.mod_mod]
  rw [ea, ← sub_mod_eq _ _ _ (by rw [h]; omega) hm, ← Nat.mul_mod, key]
  exact htab _

end Ta7N
