import Ta7M.ProjFacts
/-!
# Normalizing the decomposition: α in the 30° sector, β in the sector up to sign
-/
namespace Ta7E
open E

def InSector (a : E) : Prop := a.y ≤ a.x ∧ 0 ≤ a.y

lemma sector_exists (a : E) : ∃ c : Bool, ∃ ε : E, norm ε = 1 ∧
    InSector ((if c then conj a else a) * ε) := by
  obtain ⟨x, y⟩ := a
  have hcov : (0 * x + 1 * y ≤ 1 * x + 0 * y ∧ 0 ≤ 0 * x + 1 * y) ∨
      (1 * x + 1 * y ≤ 0 * x + -1 * y ∧ 0 ≤ 1 * x + 1 * y) ∨
      (1 * x + 0 * y ≤ -1 * x + -1 * y ∧ 0 ≤ 1 * x + 0 * y) ∨
      (0 * x + -1 * y ≤ -1 * x + 0 * y ∧ 0 ≤ 0 * x + -1 * y) ∨
      (-1 * x + -1 * y ≤ 0 * x + 1 * y ∧ 0 ≤ -1 * x + -1 * y) ∨
      (-1 * x + 0 * y ≤ 1 * x + 1 * y ∧ 0 ≤ -1 * x + 0 * y) ∨
      (0 * x + -1 * y ≤ 1 * x + 1 * y ∧ 0 ≤ 0 * x + -1 * y) ∨
      (1 * x + 0 * y ≤ 0 * x + 1 * y ∧ 0 ≤ 1 * x + 0 * y) ∨
      (1 * x + 1 * y ≤ -1 * x + 0 * y ∧ 0 ≤ 1 * x + 1 * y) ∨
      (0 * x + 1 * y ≤ -1 * x + -1 * y ∧ 0 ≤ 0 * x + 1 * y) ∨
      (-1 * x + 0 * y ≤ 0 * x + -1 * y ∧ 0 ≤ -1 * x + 0 * y) ∨
      (-1 * x + -1 * y ≤ 1 * x + 0 * y ∧ 0 ≤ -1 * x + -1 * y) := by omega
  rcases hcov with h | h | h | h | h | h | h | h | h | h | h | h
  · exact ⟨false, ⟨1, 0⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨false, ⟨0, 1⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨false, ⟨-1, 1⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨false, ⟨-1, 0⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨false, ⟨0, -1⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨false, ⟨1, -1⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨true, ⟨1, 0⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨true, ⟨0, 1⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨true, ⟨-1, 1⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨true, ⟨-1, 0⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨true, ⟨0, -1⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩
  · exact ⟨true, ⟨1, -1⟩, by simp [norm], by simp [InSector, conj]; constructor <;> nlinarith⟩

lemma units_list (ε : E) (h : norm ε = 1) :
    ε = ⟨1, 0⟩ ∨ ε = ⟨0, 1⟩ ∨ ε = ⟨-1, 1⟩ ∨ ε = ⟨-1, 0⟩ ∨ ε = ⟨0, -1⟩ ∨ ε = ⟨1, -1⟩ := by
  obtain ⟨x, y⟩ := ε
  simp only [norm] at h
  have h4 : (2 * x + y) ^ 2 + 3 * y ^ 2 = 4 := by nlinarith [h]
  have h5 : (2 * y + x) ^ 2 + 3 * x ^ 2 = 4 := by nlinarith [h]
  have hy1 : -1 ≤ y ∧ y ≤ 1 := by
    constructor <;> by_contra hc <;> push_neg at hc <;> nlinarith [sq_nonneg (2 * x + y)]
  have hx1 : -1 ≤ x ∧ x ≤ 1 := by
    constructor <;> by_contra hc <;> push_neg at hc <;> nlinarith [sq_nonneg (2 * y + x)]
  obtain ⟨a1, a2⟩ := hx1; obtain ⟨b1, b2⟩ := hy1
  have : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  have : y = -1 ∨ y = 0 ∨ y = 1 := by omega
  rcases ‹x = -1 ∨ x = 0 ∨ x = 1› with rfl | rfl | rfl <;>
    rcases ‹y = -1 ∨ y = 0 ∨ y = 1› with rfl | rfl | rfl <;> simp_all

/-- Every unit is `±ζ²` for a unit `ζ`. -/
lemma unit_sign_square (ε : E) (h : norm ε = 1) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ ζ : E, norm ζ = 1 ∧ ε = ofInt s * (ζ * ζ) := by
  rcases units_list ε h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, Or.inl rfl, ⟨1, 0⟩, by simp [norm], by ext <;> simp⟩
  · exact ⟨-1, Or.inr rfl, ⟨-1, 1⟩, by simp [norm], by ext <;> simp⟩
  · exact ⟨1, Or.inl rfl, ⟨0, 1⟩, by simp [norm], by ext <;> simp⟩
  · exact ⟨-1, Or.inr rfl, ⟨1, 0⟩, by simp [norm], by ext <;> simp⟩
  · exact ⟨1, Or.inl rfl, ⟨-1, 1⟩, by simp [norm], by ext <;> simp⟩
  · exact ⟨-1, Or.inr rfl, ⟨0, 1⟩, by simp [norm], by ext <;> simp⟩

lemma mul_conj_unit {ε : E} (h : norm ε = 1) : ε * conj ε = 1 := by
  rw [mul_conj, h]; rfl

/-- Primitivity is preserved by multiplying with a unit. -/
lemma prim_mul_unit {a ε : E} (ha : Int.gcd a.x a.y = 1) (hε : norm ε = 1) :
    Int.gcd (a * ε).x (a * ε).y = 1 := by
  apply gcd_eq_one_of_no_prime
  intro q hq ⟨k, hk⟩
  have : a = ofInt q * (k * conj ε) := by
    have e : a = a * ε * conj ε := by rw [mul_assoc', mul_conj_unit hε, mul_one']
    rw [e, hk, mul_assoc']
  have hd : ofInt q ∣' a := ⟨_, this⟩
  rw [ofInt_dvd_iff] at hd
  have := Int.dvd_gcd hd.1 hd.2
  rw [ha] at this
  have := Nat.le_of_dvd one_pos this
  have := hq.one_lt; omega

lemma prim_conj {a : E} (ha : Int.gcd a.x a.y = 1) : Int.gcd (conj a).x (conj a).y = 1 := by
  apply gcd_eq_one_of_no_prime
  intro q hq hd
  have hd' := conj_dvd hd
  rw [conj_conj, conj_ofInt] at hd'
  rw [ofInt_dvd_iff] at hd'
  have := Int.dvd_gcd hd'.1 hd'.2
  rw [ha] at this
  have := Nat.le_of_dvd one_pos this
  have := hq.one_lt; omega

/-- Step A: normalize α into the sector (possibly conjugating `Z₁`). -/
lemma normalize_alpha (Z1 Z2 α β η γ : E) (h1 : Z1 = α * η * γ) (h2 : Z2 = β * η * conj γ)
    (hη : Int.gcd η.x η.y = 1) (hγ : Int.gcd γ.x γ.y = 1) :
    ∃ c1 : Bool, ∃ α' β' η' γ' : E, InSector α' ∧ norm α' = norm α ∧ norm β' = norm β ∧
      (if c1 then conj Z1 else Z1) = α' * η' * γ' ∧ Z2 = β' * η' * conj γ' ∧
      Int.gcd η'.x η'.y = 1 ∧ Int.gcd γ'.x γ'.y = 1 := by
  -- first possibly swap to (conj Z1, Z2) with α0 = conj α, η0 = conj γ, γ0 = conj η
  have hgen : ∀ (c : Bool) (α0 β0 η0 γ0 : E), norm α0 = norm α → norm β0 = norm β →
      (if c then conj Z1 else Z1) = α0 * η0 * γ0 → Z2 = β0 * η0 * conj γ0 →
      Int.gcd η0.x η0.y = 1 → Int.gcd γ0.x γ0.y = 1 → ∀ ε : E, norm ε = 1 → InSector (α0 * ε) →
      ∃ c1 : Bool, ∃ α' β' η' γ' : E, InSector α' ∧ norm α' = norm α ∧ norm β' = norm β ∧
        (if c1 then conj Z1 else Z1) = α' * η' * γ' ∧ Z2 = β' * η' * conj γ' ∧
        Int.gcd η'.x η'.y = 1 ∧ Int.gcd γ'.x γ'.y = 1 := by
    intro c α0 β0 η0 γ0 hn1 hn2 e1 e2 p1 p2 ε hε hs
    refine ⟨c, α0 * ε, β0 * ε, η0 * conj ε, γ0, hs, ?_, ?_, ?_, ?_, ?_, p2⟩
    · rw [norm_mul, hε, mul_one, hn1]
    · rw [norm_mul, hε, mul_one, hn2]
    · rw [e1]
      have : α0 * ε * (η0 * conj ε) * γ0 = α0 * η0 * γ0 * (ε * conj ε) := by ext <;> simp <;> ring
      rw [this, mul_conj_unit hε, mul_one']
    · rw [e2]
      have : β0 * ε * (η0 * conj ε) * conj γ0 = β0 * η0 * conj γ0 * (ε * conj ε) := by ext <;> simp <;> ring
      rw [this, mul_conj_unit hε, mul_one']
    · have hc : norm (conj ε) = 1 := by rw [norm_conj, hε]
      exact prim_mul_unit p1 hc
  obtain ⟨c, ε, hε, hs⟩ := sector_exists α
  cases c with
  | false =>
    exact hgen false α β η γ rfl rfl (by simpa using h1) h2 hη hγ ε hε (by simpa using hs)
  | true =>
    apply hgen true (conj α) β (conj γ) (conj η) (norm_conj α) rfl
    · simp only [ite_true]; rw [h1, conj_mul, conj_mul]; ext <;> simp <;> ring
    · rw [h2, conj_conj]; ext <;> simp <;> ring
    · exact prim_conj hγ
    · exact prim_conj hη
    · exact hε
    · simpa using hs

/-- Step B: normalize β into the sector up to sign (possibly conjugating `Z₂`), keeping α. -/
lemma normalize_beta (W1 Z2 α β η γ : E) (h1 : W1 = α * η * γ) (h2 : Z2 = β * η * conj γ)
    (hη : Int.gcd η.x η.y = 1) (hγ : Int.gcd γ.x γ.y = 1) :
    ∃ c2 : Bool, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ β' η' γ' : E, InSector β' ∧ norm β' = norm β ∧
      W1 = α * η' * γ' ∧ (if c2 then conj Z2 else Z2) = (ofInt s * β') * η' * conj γ' ∧
      Int.gcd η'.x η'.y = 1 ∧ Int.gcd γ'.x γ'.y = 1 := by
  have hgen : ∀ (c : Bool) (β0 η0 γ0 : E), norm β0 = norm β → W1 = α * η0 * γ0 →
      (if c then conj Z2 else Z2) = β0 * η0 * conj γ0 →
      Int.gcd η0.x η0.y = 1 → Int.gcd γ0.x γ0.y = 1 → ∀ ε : E, norm ε = 1 → InSector (β0 * ε) →
      ∃ c2 : Bool, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ β' η' γ' : E, InSector β' ∧ norm β' = norm β ∧
        W1 = α * η' * γ' ∧ (if c2 then conj Z2 else Z2) = (ofInt s * β') * η' * conj γ' ∧
        Int.gcd η'.x η'.y = 1 ∧ Int.gcd γ'.x γ'.y = 1 := by
    intro c β0 η0 γ0 hn e1 e2 p1 p2 ε hε hs
    obtain ⟨s, hs1, ζ, hζ, hεζ⟩ := unit_sign_square ε hε
    have hζc : norm (conj ζ) = 1 := by rw [norm_conj, hζ]
    refine ⟨c, s, hs1, β0 * ε, η0 * conj ζ, γ0 * ζ, hs, ?_, ?_, ?_, prim_mul_unit p1 hζc, prim_mul_unit p2 hζ⟩
    · rw [norm_mul, hε, mul_one, hn]
    · rw [e1]
      have : α * (η0 * conj ζ) * (γ0 * ζ) = α * η0 * γ0 * (ζ * conj ζ) := by ext <;> simp <;> ring
      rw [this, mul_conj_unit hζ, mul_one']
    · rw [e2, hεζ]
      have hss : s * s = 1 := by rcases hs1 with rfl | rfl <;> norm_num
      have : ofInt s * (β0 * (ofInt s * (ζ * ζ))) * (η0 * conj ζ) * conj (γ0 * ζ)
          = β0 * η0 * conj γ0 * ofInt (s * s) * ((ζ * conj ζ) * (ζ * conj ζ)) := by
        ext <;> simp <;> ring
      rw [this, mul_conj_unit hζ, hss]; ext <;> simp
  obtain ⟨c, ε, hε, hs⟩ := sector_exists β
  cases c with
  | false =>
    exact hgen false β η γ rfl h1 (by simpa using h2) hη hγ ε hε (by simpa using hs)
  | true =>
    apply hgen true (conj β) γ η (norm_conj β)
    · rw [h1]; ext <;> simp <;> ring
    · simp only [ite_true]; rw [h2, conj_mul, conj_mul]; ext <;> simp <;> ring
    · exact hγ
    · exact hη
    · exact hε
    · simpa using hs

end Ta7E
