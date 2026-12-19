import Ta7M.Core.Eisenstein
import Mathlib.Tactic.Ring
/-!
# Page 7: one sign is enough (first step)

With `π = 2ρ − 1` we have `π² = −3` and `π̄ = −π`. Moving a factor `π` between `η` and `γ`
keeps `Z₁ = αηγ` and flips the sign in front of `β` in `Z₂ = ±βηγ̄`. This is the algebra behind
dropping the sign loop of the search.
-/
namespace Ta7
open E

def piE : E := ⟨-1, 2⟩

lemma piE_sq : mul piE piE = ⟨-3, 0⟩ := by ext <;> simp [mul, piE]

lemma conj_piE : conj piE = neg piE := by ext <;> simp [conj, neg, piE]

/-- Moving `π` from `γ` to `η`. -/
theorem flip_from_gamma (α β η γ₁ : E) :
    mul (mul α η) (mul piE γ₁) = mul (mul α (mul piE η)) γ₁ ∧
    mul (mul β η) (conj (mul piE γ₁)) = neg (mul (mul β (mul piE η)) (conj γ₁)) := by
  constructor <;> ext <;> simp only [mul, conj, neg, piE] <;> ring

/-- Moving `π` from `η` to `γ`. -/
theorem flip_from_eta (α β η₁ γ : E) :
    mul (mul α (mul piE η₁)) γ = mul (mul α η₁) (mul piE γ) ∧
    mul (mul β (mul piE η₁)) (conj γ) = neg (mul (mul β η₁) (conj (mul piE γ))) := by
  constructor <;> ext <;> simp only [mul, conj, neg, piE] <;> ring

end Ta7
