import Ta7M.Rescale
import Ta7M.Core.Reduction
import Mathlib.Data.List.Nodup
/-!
# Page 18: from a complete list of reduced triples to "no multiple has seven representations"

`countOK K₀ L` checks, for every least common multiple `m ≤ K₀` of denominators in `L`, that at
most six listed triples have denominator dividing `m`. `count_sound`: if `L` contains every
reduced triple `x³+y³ = nλ³` with `λ ≤ K₀`, then no `g³n` with `g ≤ K₀` has seven
representations.
-/
namespace Ta7R

def countOK (K0 : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  decide (L.length ≤ 6) ||
  (closure K0 (L.map Prod.fst)).all fun m => decide ((L.filter fun p => decide (p.1 ∣ m)).length ≤ 6)

theorem count_sound (n K0 : ℕ) (L : List (ℕ × ℕ))
    (hcomp : ∀ lam x y, IsTriple n lam x y → lam ≤ K0 → (lam, x) ∈ L)
    (hpos : ∀ p ∈ L, 0 < p.1) (hc : countOK K0 L = true) :
    ∀ g, 0 < g → g ≤ K0 → ¬ Ta7.HasReps (g ^ 3 * n) 7 := by
  intro g hg hgK ⟨R, hnd, hlen, hrep⟩
  let f : ℕ × ℕ → ℕ × ℕ := fun p =>
    (g / Nat.gcd (Nat.gcd p.1 p.2) g, p.1 / Nat.gcd (Nat.gcd p.1 p.2) g)
  have hfacts : ∀ p ∈ R, f p ∈ L ∧ (f p).1 ∣ g := by
    intro p hp
    obtain ⟨h0, h1, h2⟩ := hrep p hp
    have h2' : p.1 ^ 3 + p.2 ^ 3 = n * g ^ 3 := by rw [h2]; ring
    obtain ⟨ht, hdvd, -, -⟩ := triple_of_rep n g p.1 p.2 hg h0 h1 h2'
    exact ⟨hcomp _ _ _ ht (le_trans (Nat.le_of_dvd hg hdvd) hgK), hdvd⟩
  have hinj : ∀ p ∈ R, ∀ q ∈ R, f p = f q → p = q := by
    intro p hp q hq hpq
    obtain ⟨p0, p1, p2⟩ := hrep p hp
    obtain ⟨q0, q1, q2⟩ := hrep q hq
    have hp2 : p.1 ^ 3 + p.2 ^ 3 = n * g ^ 3 := by rw [p2]; ring
    have hq2 : q.1 ^ 3 + q.2 ^ 3 = n * g ^ 3 := by rw [q2]; ring
    have hx := triple_injective n g p.1 p.2 q.1 q.2 hg p0 p1 hp2 q0 q1 hq2 hpq
    have hy : p.2 ^ 3 = q.2 ^ 3 := by rw [hx] at hp2; omega
    exact Prod.ext hx (Ta7.cube_inj hy)
  have hnd' : (R.map f).Nodup := List.Nodup.map_on hinj hnd
  -- the closure witness
  set Lg := L.filter fun p => decide (p.1 ∣ g)
  have hsub : (Lg.map Prod.fst).Sublist (L.map Prod.fst) := (List.filter_sublist (l := L)).map _
  have hposL : ∀ x ∈ L.map Prod.fst, 0 < x := by
    intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx; exact hpos p hp
  obtain ⟨m, hm, -, hdivm⟩ := closure_witness K0 g _ _ hsub hposL hg hgK (by
    intro x hx; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    simpa using (List.mem_filter.mp hp).2)
  have hcm : (L.filter fun p => decide (p.1 ∣ m)).length ≤ 6 := by
    unfold countOK at hc
    rcases Bool.or_eq_true_iff.mp hc with h | h
    · exact le_trans (List.length_filter_le _ _) (of_decide_eq_true h)
    · rw [List.all_eq_true] at h
      exact of_decide_eq_true (h m hm)
  have hsubset : R.map f ⊆ L.filter fun p => decide (p.1 ∣ m) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    obtain ⟨h1, h2⟩ := hfacts p hp
    have : f p ∈ Lg := List.mem_filter.mpr ⟨h1, by simpa using h2⟩
    exact List.mem_filter.mpr ⟨h1, by simpa using hdivm _ (List.mem_map.mpr ⟨_, this, rfl⟩)⟩
  have := hnd'.length_le_of_subset hsubset
  rw [List.length_map, hlen] at this
  omega

end Ta7R
