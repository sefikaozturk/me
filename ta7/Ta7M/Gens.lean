import Ta7M.FastSqrt
import Ta7M.Normalize
/-!
# Page 12: all sector generators of a norm

`gens v` lists every `r + sρ` with `r ≥ s ≥ 0` and norm `v`. `mem_gens` proves the list
complete, so looping over it misses no normalized `α` (norm v) or `β` (norm u).
-/
namespace Ta7E
open Ta7

def gens (v : ℕ) : List E :=
  (List.range (Nat.sqrt v + 1)).filterMap fun (r : ℕ) =>
    let D := 4 * v - 3 * (r * r)
    let w := Nat.sqrt D
    let s := (w - r) / 2
    if 3 * (r * r) ≤ 4 * v ∧ w * w = D ∧ r ≤ w ∧ s ≤ r ∧ r * r + r * s + s * s = v then
      some (⟨(r : ℤ), (s : ℤ)⟩ : E) else none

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
  have hD : 4 * v - 3 * (r * r) = (2 * s + r) * (2 * s + r) := by
    rw [← hnat]; ring_nf; omega
  have hw : Nat.sqrt (4 * v - 3 * (r * r)) = 2 * s + r := by rw [hD]; exact Nat.sqrt_eq _
  have hs2 : (2 * s + r - r) / 2 = s := by omega
  unfold gens
  rw [List.mem_filterMap]
  refine ⟨r, List.mem_range.mpr (by omega), ?_⟩
  simp only [hw, hs2]
  rw [if_pos ⟨by rw [← hnat]; ring_nf; omega, hD.symm, by omega, hsr, by rw [← hnat]; ring⟩]
  congr 1
  ext <;> simp [hr, hs']

end Ta7E
