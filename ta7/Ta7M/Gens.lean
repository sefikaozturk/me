import Ta7M.Normalize
/-!
# Page 12: all sector generators of a norm

`gens v` lists every `r + sρ` with `r ≥ s ≥ 0` and norm `v`. `mem_gens` proves the list
complete, so looping over it misses no normalized `α` (norm v) or `β` (norm u).
-/
namespace Ta7E
open Ta7

def gens (v : ℕ) : List E :=
  (List.range (Nat.sqrt v + 1)).flatMap fun (r : ℕ) =>
    ((List.range (r + 1)).filter fun (s : ℕ) => r ^ 2 + r * s + s ^ 2 = v).map
      fun (s : ℕ) => (⟨(r : ℤ), (s : ℤ)⟩ : E)

theorem mem_gens {a : E} {v : ℕ} (hs : InSector a) (hn : E.norm a = v) : a ∈ gens v := by
  obtain ⟨h1, h2⟩ := hs
  unfold E.norm at hn
  have hx0 : 0 ≤ a.x := h2.trans h1
  obtain ⟨r, hr⟩ : ∃ r : ℕ, a.x = r := ⟨a.x.toNat, (Int.toNat_of_nonneg hx0).symm⟩
  obtain ⟨s, hs'⟩ : ∃ s : ℕ, a.y = s := ⟨a.y.toNat, (Int.toNat_of_nonneg h2).symm⟩
  rw [hr, hs'] at hn h1
  have hnat : r ^ 2 + r * s + s ^ 2 = v := by exact_mod_cast hn
  have hsr : s ≤ r := by exact_mod_cast h1
  have hrv : r ≤ Nat.sqrt v := by
    rw [Nat.le_sqrt']; nlinarith [Nat.zero_le (r * s), Nat.zero_le (s ^ 2)]
  unfold gens
  rw [List.mem_flatMap]
  refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
  rw [List.mem_map]
  refine ⟨s, ?_, ?_⟩
  · rw [List.mem_filter]; exact ⟨List.mem_range.mpr (by omega), by simpa using hnat⟩
  · ext <;> simp [hr, hs']

end Ta7E
