import Ta7M.EisArith
import Mathlib.Data.Nat.Prime.Int
/-!
# Page 7: arithmetic modulo π = 2ρ − 1

`π ∣ a ⟺ 3 ∣ a.x − a.y`; a pair element `x + yρ̄`-type `pairE' x y` is divisible by π exactly when
`3 ∣ x + y`; and the norm is a square modulo 3, so `π ∤ a ⟺ 3 ∤ N(a)`.
-/
namespace Ta7E
open E

def piE' : E := ⟨-1, 2⟩

lemma pi_dvd_iff (a : E) : piE' ∣' a ↔ (3 : ℤ) ∣ a.x - a.y := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨-c.x - c.y, by simp [piE']; ring⟩
  · rintro ⟨k, hk⟩
    refine ⟨⟨k + a.y, -a.y - 2 * k⟩, ?_⟩
    ext <;> simp [piE'] <;> linarith

lemma norm_mod3 (a : E) : (3 : ℤ) ∣ norm a - (a.x - a.y) ^ 2 :=
  ⟨a.x * a.y, by simp [norm]; ring⟩

lemma pi_dvd_iff_norm (a : E) : piE' ∣' a ↔ (3 : ℤ) ∣ norm a := by
  rw [pi_dvd_iff]
  have h := norm_mod3 a
  constructor
  · intro h3
    have : norm a = (norm a - (a.x - a.y) ^ 2) + (a.x - a.y) ^ 2 := by ring
    rw [this]; exact dvd_add h (dvd_pow h3 (by norm_num))
  · intro h3
    have : (3 : ℤ) ∣ (a.x - a.y) ^ 2 := by
      have e : (a.x - a.y) ^ 2 = norm a - (norm a - (a.x - a.y) ^ 2) := by ring
      rw [e]; exact dvd_sub h3 h
    exact Int.prime_three.dvd_of_dvd_pow this

end Ta7E
