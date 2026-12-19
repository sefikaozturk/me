import Ta7M.Normalize
import Ta7M.SignChoice
/-!
# Coverage with normalized generators: what the checker actually enumerates
-/
namespace Ta7E
open E

/-- The lattice half of `projection_covered`, starting from a decomposition. -/
theorem lattice_part (x y z w A u v R : ℤ) (hA : 0 < A) (hu : 0 < u) (huv : u < v)
    (hs1 : x + y = A * u) (hs2 : z + w = A * v) (hR : |x - y| ≤ 2 * R)
    (α β η γ : E) (hαn : norm α = v) (hβn : norm β = u)
    (hZ1 : pairE' x y = α * η * γ) (hZ2 : pairE' z w = β * η * conj γ)
    (hηp : Int.gcd η.x η.y = 1) (hγp : Int.gcd γ.x γ.y = 1) :
    ∃ t : ℤ, t ≠ 0 ∧
      Ta7.E.mul (Ta7.E.mul (toCore α) (toCore η)) (toCore γ) = Ta7.pairE x y ∧
      Ta7.E.mul (Ta7.E.mul (toCore β) (toCore η)) (Ta7.E.conj (toCore γ)) = Ta7.pairE z w ∧
      (t.natAbs : ℤ) ∣ 3 * (v ^ 3 - u ^ 3) ∧
      (t.natAbs : ℤ) ∣ (Ta7.Je u v (toCore α) (toCore β) (toCore γ)).x ∧
      (t.natAbs : ℤ) ∣ (Ta7.Je u v (toCore α) (toCore β) (toCore γ)).y ∧
      (3 * (v ^ 3 - u ^ 3)) / t.natAbs * (toCore γ).norm + t.natAbs * (toCore η).norm ≤ 6 * v * R ∧
      Ta7.Je u v (toCore α) (toCore β) (toCore γ) = ⟨t * (toCore η).x, t * (toCore η).y⟩ ∧
      Int.gcd (toCore η).x (toCore η).y = 1 ∧ Int.gcd (toCore γ).x (toCore γ).y = 1 := by
  have hv0 : 0 < v := by omega
  -- move to the core representation
  set α' := toCore α
  set β' := toCore β
  set γ' := toCore γ
  set η' := toCore η
  have hα' : α'.norm = v := hαn
  have hβ' : β'.norm = u := hβn
  have hZ1' : Ta7.E.mul (Ta7.E.mul α' η') γ' = Ta7.pairE x y := by
    show toCore (α * η * γ) = toCore (pairE' x y); rw [hZ1]
  have hZ2' : Ta7.E.mul (Ta7.E.mul β' η') (Ta7.E.conj γ') = Ta7.pairE z w := by
    show toCore (β * η * conj γ) = toCore (pairE' z w); rw [hZ2]
  -- trace condition: Tr(η L) = 0
  have htr : (Ta7.E.mul η' (Ta7.Lmap u v α' β' γ')).tr = 0 := by
    rw [Ta7.trace_eta_L, hZ1', hZ2', Ta7.pairE_tr, Ta7.pairE_tr, hs1, hs2]; ring
  have hcol := Ta7.collinear_of_trace u v α' β' γ' η' htr
  obtain ⟨t, ht1, ht2⟩ := Ta7.multiple_of_parallel (a := η'.x) (b := η'.y)
    (p := (Ta7.Jraw u v α' β' γ').1) (q := (Ta7.Jraw u v α' β' γ').2) hηp hcol
  -- J γ = t η
  have hJ : Ta7.Je β'.norm α'.norm α' β' γ' = ⟨t * η'.x, t * η'.y⟩ := by
    rw [hα', hβ']; simp only [Ta7.Je]; rw [← ht1, ← ht2]
  -- t ≠ 0: otherwise J γ = 0, contradicting det J ≠ 0 and γ ≠ 0
  have ht0 : t ≠ 0 := by
    intro h0
    have hlin := Ta7.Je_linear β'.norm α'.norm α' β' γ'
    have hdet := Ta7.Je_det α' β'
    rw [hJ, h0] at hlin
    simp only [zero_mul, Ta7.E.mk.injEq] at hlin
    obtain ⟨l1, l2⟩ := hlin
    have hγne : γ' ≠ ⟨0, 0⟩ := by
      intro hg
      have hx : γ.x = 0 := congrArg Ta7.E.x hg
      have hy : γ.y = 0 := congrArg Ta7.E.y hg
      rw [hx, hy] at hγp; simp at hγp
    have hDne : 3 * (α'.norm ^ 3 - β'.norm ^ 3) ≠ 0 := by
      rw [hα', hβ']
      have : 0 < v ^ 3 - u ^ 3 := by nlinarith [sq_nonneg (v - u), sq_nonneg v, sq_nonneg u]
      omega
    apply hγne
    generalize (Ta7.Je β'.norm α'.norm α' β' ⟨1, 0⟩).x = m11 at l1 l2 hdet
    generalize (Ta7.Je β'.norm α'.norm α' β' ⟨0, 1⟩).x = m12 at l1 l2 hdet
    generalize (Ta7.Je β'.norm α'.norm α' β' ⟨1, 0⟩).y = m21 at l1 l2 hdet
    generalize (Ta7.Je β'.norm α'.norm α' β' ⟨0, 1⟩).y = m22 at l1 l2 hdet
    have e1 : (m11 * m22 - m12 * m21) * γ'.x = m22 * (γ'.x * m11 + γ'.y * m12) - m12 * (γ'.x * m21 + γ'.y * m22) := by ring
    have e2 : (m11 * m22 - m12 * m21) * γ'.y = m11 * (γ'.x * m21 + γ'.y * m22) - m21 * (γ'.x * m11 + γ'.y * m12) := by ring
    rw [← l1, ← l2] at e1 e2
    simp at e1 e2
    have hd : m11 * m22 - m12 * m21 ≠ 0 := by rw [hdet]; exact neg_ne_zero.mpr hDne
    ext
    · exact e1.resolve_left hd
    · exact e2.resolve_left hd
  have hγ'p : Int.gcd γ'.x γ'.y = 1 := hγp
  have huv' : β'.norm < α'.norm := by rw [hα', hβ']; exact huv
  obtain ⟨d1, d2, d3, d4⟩ := Ta7.lattice_coverage α' β' γ' η' t ht0 huv' hJ hγ'p
  rw [hα', hβ'] at d1 d2 d3 d4
  have hJ' : Ta7.Je u v α' β' γ' = ⟨t * η'.x, t * η'.y⟩ := by rw [← hα', ← hβ']; exact hJ
  refine ⟨t, ht0, hZ1', hZ2', d1, d2, d3, ?_, hJ', hηp, hγp⟩
  rw [d4]
  -- 3 v |P1| ≤ 6 v R, with P1 = x - y
  have hP : (Ta7.E.mul (Ta7.E.mul α' η') γ').y = x - y := by rw [hZ1']; simp [Ta7.pairE]
  rw [hP]
  have : ((x - y).natAbs : ℤ) = |x - y| := Int.natCast_natAbs _
  rw [this]; nlinarith [abs_nonneg (x - y)]


lemma conj_pairE' (x y : ℤ) : conj (pairE' x y) = pairE' y x := by ext <;> simp [pairE'] <;> ring

theorem covered_normalized (x y z w A u v R : ℤ)
    (heq : x ^ 3 + y ^ 3 = z ^ 3 + w ^ 3) (hA : 0 < A) (hu : 0 < u) (huv : u < v)
    (hs1 : x + y = A * u) (hs2 : z + w = A * v) (hcop : Int.gcd u v = 1)
    (hprim : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z ∧ (p : ℤ) ∣ w) → False)
    (hR : |x - y| ≤ 2 * R) :
    ∃ c1 c2 : Bool, ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ αs βs η γ : E,
      InSector αs ∧ InSector βs ∧ norm αs = v ∧ norm βs = u ∧
      ∃ t : ℤ, t ≠ 0 ∧
      Ta7.E.mul (Ta7.E.mul (toCore αs) (toCore η)) (toCore γ) =
        Ta7.pairE (if c1 then y else x) (if c1 then x else y) ∧
      Ta7.E.mul (Ta7.E.mul (toCore (ofInt s * βs)) (toCore η)) (Ta7.E.conj (toCore γ)) =
        Ta7.pairE (if c2 then w else z) (if c2 then z else w) ∧
      (t.natAbs : ℤ) ∣ 3 * (v ^ 3 - u ^ 3) ∧
      (t.natAbs : ℤ) ∣ (Ta7.Je u v (toCore αs) (toCore (ofInt s * βs)) (toCore γ)).x ∧
      (t.natAbs : ℤ) ∣ (Ta7.Je u v (toCore αs) (toCore (ofInt s * βs)) (toCore γ)).y ∧
      (3 * (v ^ 3 - u ^ 3)) / t.natAbs * (toCore γ).norm + t.natAbs * (toCore η).norm ≤ 6 * v * R ∧
      Ta7.Je u v (toCore αs) (toCore (ofInt s * βs)) (toCore γ) = ⟨t * (toCore η).x, t * (toCore η).y⟩ ∧
      Int.gcd (toCore η).x (toCore η).y = 1 ∧ Int.gcd (toCore γ).x (toCore γ).y = 1 := by
  set Z1 := pairE' x y
  set Z2 := pairE' z w
  have hN1 : norm Z1 = x ^ 2 - x * y + y ^ 2 := pairE'_norm x y
  have hN2 : norm Z2 = z ^ 2 - z * w + w ^ 2 := pairE'_norm z w
  -- u N1 = v N2
  have hkey : u * norm Z1 = v * norm Z2 := by
    have c1 : x ^ 3 + y ^ 3 = (x + y) * norm Z1 := by rw [hN1]; ring
    have c2 : z ^ 3 + w ^ 3 = (z + w) * norm Z2 := by rw [hN2]; ring
    rw [c1, c2, hs1, hs2] at heq
    have : A * (u * norm Z1) = A * (v * norm Z2) := by linarith
    exact mul_left_cancel₀ hA.ne' this
  -- v ∣ N1
  have hv0 : 0 < v := by omega
  have hvN1 : v ∣ norm Z1 := by
    have : v ∣ u * norm Z1 := ⟨norm Z2, by rw [hkey]⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rw [Int.gcd_comm]; exact hcop)
  obtain ⟨Wz, hW⟩ := hvN1
  have hN2' : norm Z2 = u * Wz := by
    have : v * norm Z2 = v * (u * Wz) := by rw [← hkey, hW]; ring
    exact mul_left_cancel₀ hv0.ne' this
  -- W > 0
  have hZ1ne : Z1 ≠ 0 := by
    intro h0
    have hx : y = 0 ∧ x - y = 0 := by
      have := congrArg E.x h0; have h2 := congrArg E.y h0; simp [Z1, pairE'] at this h2; exact ⟨this, h2⟩
    have : x + y = 0 := by omega
    rw [hs1] at this
    have := mul_pos hA hu; omega
  have hWpos : 0 < Wz := by
    have := norm_pos hZ1ne; rw [hW] at this; exact pos_of_mul_pos_right this hv0.le
  -- apply the decomposition
  have hcopN : Nat.Coprime u.toNat v.toNat := by
    have hu' : u.natAbs = u.toNat := by omega
    have hv' : v.natAbs = v.toNat := by omega
    show Nat.gcd u.toNat v.toNat = 1
    rw [← hu', ← hv']; exact hcop
  obtain ⟨α, β, η, γ, hαn, hβn, hZ1, hZ2, hηp, hγp⟩ :=
    decompose v.toNat u.toNat Wz.toNat Z1 Z2 hcopN (by omega) (by omega) (by omega)
      (by rw [hW]; push_cast; rw [Int.toNat_of_nonneg hv0.le, Int.toNat_of_nonneg hWpos.le])
      (by rw [hN2']; push_cast; rw [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hWpos.le])
      (by
        intro p hp h1 h2
        obtain ⟨a1, a2⟩ := dvd_of_ofInt_dvd_pair h1
        obtain ⟨b1, b2⟩ := dvd_of_ofInt_dvd_pair h2
        exact hprim p hp ⟨a1, a2, b1, b2⟩)
  rw [Int.toNat_of_nonneg hv0.le] at hαn
  rw [Int.toNat_of_nonneg hu.le] at hβn
  obtain ⟨c1, α1, β1, η1, γ1, hα1s, hα1n, hβ1n, e1, e2, p1, p2⟩ :=
    normalize_alpha Z1 Z2 α β η γ hZ1 hZ2 hηp hγp
  obtain ⟨c2, s, hs, β2, η2, γ2, hβ2s, hβ2n, f1, f2, q1, q2⟩ :=
    normalize_beta _ Z2 α1 β1 η1 γ1 e1 e2 p1 p2
  refine ⟨c1, c2, s, hs, α1, β2, η2, γ2, hα1s, hβ2s, by rw [hα1n, hαn], by rw [hβ2n, hβ1n, hβn], ?_⟩
  have hsn : norm (ofInt s * β2) = u := by
    rw [norm_mul, norm_ofInt, hβ2n, hβ1n, hβn]; rcases hs with rfl | rfl <;> norm_num
  apply lattice_part (if c1 then y else x) (if c1 then x else y) (if c2 then w else z) (if c2 then z else w)
    A u v R hA hu huv
  · cases c1 <;> simp <;> linarith
  · cases c2 <;> simp <;> linarith
  · cases c1 <;> simp [abs_sub_comm] <;> exact hR
  · rw [hα1n, hαn]
  · exact hsn
  · rw [← f1]; cases c1 <;> simp [Z1, conj_pairE']
  · rw [← f2]; cases c2 <;> simp [Z2, conj_pairE']
  · exact q1
  · exact q2

theorem covered_signed (x y z w A u v R : ℤ)
    (heq : x ^ 3 + y ^ 3 = z ^ 3 + w ^ 3) (hA : 0 < A) (hu : 0 < u) (huv : u < v)
    (hs1 : x + y = A * u) (hs2 : z + w = A * v) (hcop : Int.gcd u v = 1)
    (hprim : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z ∧ (p : ℤ) ∣ w) → False)
    (hR : |x - y| ≤ 2 * R) :
    ∃ c1 c2 : Bool, ∃ αs βs η γ : E,
      InSector αs ∧ InSector βs ∧ norm αs = v ∧ norm βs = u ∧
      ∃ t : ℤ, t ≠ 0 ∧
      Ta7.E.mul (Ta7.E.mul (toCore αs) (toCore η)) (toCore γ) =
        Ta7.pairE (if c1 then y else x) (if c1 then x else y) ∧
      Ta7.E.mul (Ta7.E.mul (toCore (ofInt (sgnOf u v αs βs) * βs)) (toCore η)) (Ta7.E.conj (toCore γ)) =
        Ta7.pairE (if c2 then w else z) (if c2 then z else w) ∧
      (t.natAbs : ℤ) ∣ 3 * (v ^ 3 - u ^ 3) ∧
      (t.natAbs : ℤ) ∣ (Ta7.Je u v (toCore αs) (toCore (ofInt (sgnOf u v αs βs) * βs)) (toCore γ)).x ∧
      (t.natAbs : ℤ) ∣ (Ta7.Je u v (toCore αs) (toCore (ofInt (sgnOf u v αs βs) * βs)) (toCore γ)).y ∧
      (3 * (v ^ 3 - u ^ 3)) / t.natAbs * (toCore γ).norm + t.natAbs * (toCore η).norm ≤ 6 * v * R ∧
      Ta7.Je u v (toCore αs) (toCore (ofInt (sgnOf u v αs βs) * βs)) (toCore γ) = ⟨t * (toCore η).x, t * (toCore η).y⟩ ∧
      Int.gcd (toCore η).x (toCore η).y = 1 ∧ Int.gcd (toCore γ).x (toCore γ).y = 1 := by
  set Z1 := pairE' x y
  set Z2 := pairE' z w
  have hN1 : norm Z1 = x ^ 2 - x * y + y ^ 2 := pairE'_norm x y
  have hN2 : norm Z2 = z ^ 2 - z * w + w ^ 2 := pairE'_norm z w
  -- u N1 = v N2
  have hkey : u * norm Z1 = v * norm Z2 := by
    have c1 : x ^ 3 + y ^ 3 = (x + y) * norm Z1 := by rw [hN1]; ring
    have c2 : z ^ 3 + w ^ 3 = (z + w) * norm Z2 := by rw [hN2]; ring
    rw [c1, c2, hs1, hs2] at heq
    have : A * (u * norm Z1) = A * (v * norm Z2) := by linarith
    exact mul_left_cancel₀ hA.ne' this
  -- v ∣ N1
  have hv0 : 0 < v := by omega
  have hvN1 : v ∣ norm Z1 := by
    have : v ∣ u * norm Z1 := ⟨norm Z2, by rw [hkey]⟩
    exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rw [Int.gcd_comm]; exact hcop)
  obtain ⟨Wz, hW⟩ := hvN1
  have hN2' : norm Z2 = u * Wz := by
    have : v * norm Z2 = v * (u * Wz) := by rw [← hkey, hW]; ring
    exact mul_left_cancel₀ hv0.ne' this
  -- W > 0
  have hZ1ne : Z1 ≠ 0 := by
    intro h0
    have hx : y = 0 ∧ x - y = 0 := by
      have := congrArg E.x h0; have h2 := congrArg E.y h0; simp [Z1, pairE'] at this h2; exact ⟨this, h2⟩
    have : x + y = 0 := by omega
    rw [hs1] at this
    have := mul_pos hA hu; omega
  have hWpos : 0 < Wz := by
    have := norm_pos hZ1ne; rw [hW] at this; exact pos_of_mul_pos_right this hv0.le
  -- apply the decomposition
  have hcopN : Nat.Coprime u.toNat v.toNat := by
    have hu' : u.natAbs = u.toNat := by omega
    have hv' : v.natAbs = v.toNat := by omega
    show Nat.gcd u.toNat v.toNat = 1
    rw [← hu', ← hv']; exact hcop
  obtain ⟨α, β, η, γ, hαn, hβn, hZ1, hZ2, hηp, hγp⟩ :=
    decompose v.toNat u.toNat Wz.toNat Z1 Z2 hcopN (by omega) (by omega) (by omega)
      (by rw [hW]; push_cast; rw [Int.toNat_of_nonneg hv0.le, Int.toNat_of_nonneg hWpos.le])
      (by rw [hN2']; push_cast; rw [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hWpos.le])
      (by
        intro p hp h1 h2
        obtain ⟨a1, a2⟩ := dvd_of_ofInt_dvd_pair h1
        obtain ⟨b1, b2⟩ := dvd_of_ofInt_dvd_pair h2
        exact hprim p hp ⟨a1, a2, b1, b2⟩)
  rw [Int.toNat_of_nonneg hv0.le] at hαn
  rw [Int.toNat_of_nonneg hu.le] at hβn
  obtain ⟨c1, α1, β1, η1, γ1, hα1s, hα1n, hβ1n, e1, e2, p1, p2⟩ :=
    normalize_alpha Z1 Z2 α β η γ hZ1 hZ2 hηp hγp
  obtain ⟨c2, s, hs, β2, η2, γ2, hβ2s, hβ2n, f1, f2, q1, q2⟩ :=
    normalize_beta _ Z2 α1 β1 η1 γ1 e1 e2 p1 p2
  -- the sums, swapped or not
  set X := if c1 then y else x
  set Y := if c1 then x else y
  set Zc := if c2 then w else z
  set Wc := if c2 then z else w
  have g1 : pairE' X Y = α1 * η2 * γ2 := by rw [← f1]; cases c1 <;> simp [X, Y, Z1, conj_pairE']
  have g2 : pairE' Zc Wc = (ofInt s * β2) * η2 * conj γ2 := by rw [← f2]; cases c2 <;> simp [Zc, Wc, Z2, conj_pairE']
  have hXY : X + Y = A * u := by simp only [X, Y]; cases c1 <;> simp <;> linarith
  have hZW : Zc + Wc = A * v := by simp only [Zc, Wc]; cases c2 <;> simp <;> linarith
  have h3 : (3 : ℤ) ∣ (Zc + Wc) - (X + Y) := by
    rw [hXY, hZW, ← hs1, ← hs2]
    have c3 : ∀ n : ℤ, (3 : ℤ) ∣ n ^ 3 - n := by
      intro n
      have h := Int.emod_emod_of_dvd n (by norm_num : (3 : ℤ) ∣ 3)
      have : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      have e : n ^ 3 - n = (n - 1) * n * (n + 1) := by ring
      rw [e]
      rcases this with h0 | h0 | h0
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero h0) _) _
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Int.dvd_of_emod_eq_zero (by omega)) _) _
      · exact Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero (by omega)) _
    have e : (z + w) - (x + y) = (x ^ 3 - x) + (y ^ 3 - y) - (z ^ 3 - z) - (w ^ 3 - w)
        + ((z ^ 3 + w ^ 3) - (x ^ 3 + y ^ 3)) := by ring
    rw [e, heq, sub_self, add_zero]
    exact dvd_sub (dvd_sub (dvd_add (c3 x) (c3 y)) (c3 z)) (c3 w)
  have hα1v : norm α1 = v := by rw [hα1n, hαn]
  have hβ2u : norm β2 = u := by rw [hβ2n, hβ1n, hβn]
  have hpre := prescribed_ok hs hXY hZW h3 hcop hα1v hβ2u g1 g2
  have hnot : ¬ (piE' ∣' η2 ∧ piE' ∣' γ2) := by
    rintro ⟨⟨η3, rfl⟩, ⟨γ3, rfl⟩⟩
    set W1 := α1 * η3 * γ3
    set W2 := (ofInt s * β2) * η3 * conj γ3
    have e1 : pairE' X Y = ofInt (-3) * W1 := by rw [g1]; ext <;> simp [W1, piE', ofInt] <;> ring
    have e2 : pairE' Zc Wc = ofInt 3 * W2 := by
      rw [g2]; ext <;> simp [W2, piE', ofInt, conj] <;> ring
    have ox : ∀ (c : ℤ) (e : E), (ofInt c * e).x = c * e.x := fun c e => by simp [ofInt]
    have oy : ∀ (c : ℤ) (e : E), (ofInt c * e).y = c * e.y := fun c e => by simp [ofInt]
    have d1 : Y = -3 * W1.x := by have := congrArg E.x e1; rw [ox] at this; simpa [pairE'] using this
    have d2 : X - Y = -3 * W1.y := by have := congrArg E.y e1; rw [oy] at this; simpa [pairE'] using this
    have d3 : Wc = 3 * W2.x := by have := congrArg E.x e2; rw [ox] at this; simpa [pairE'] using this
    have d4 : Zc - Wc = 3 * W2.y := by have := congrArg E.y e2; rw [oy] at this; simpa [pairE'] using this
    have hY3 : (3 : ℤ) ∣ Y := ⟨-W1.x, by rw [d1]; ring⟩
    have hX3 : (3 : ℤ) ∣ X := by
      have : (3 : ℤ) ∣ X - Y := ⟨-W1.y, by rw [d2]; ring⟩
      have e : X = (X - Y) + Y := by ring
      rw [e]; exact dvd_add this hY3
    have hW3 : (3 : ℤ) ∣ Wc := ⟨W2.x, by rw [d3]⟩
    have hZ3 : (3 : ℤ) ∣ Zc := by
      have : (3 : ℤ) ∣ Zc - Wc := ⟨W2.y, by rw [d4]⟩
      have e : Zc = (Zc - Wc) + Wc := by ring
      rw [e]; exact dvd_add this hW3
    apply hprim 3 Nat.prime_three
    simp only [X, Y, Zc, Wc] at hX3 hY3 hZ3 hW3
    cases c1 <;> cases c2 <;> simp at hX3 hY3 hZ3 hW3 <;> exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  have hsg : sgnOf u v α1 β2 = 1 ∨ sgnOf u v α1 β2 = -1 := by unfold sgnOf; split_ifs <;> simp
  obtain ⟨η4, γ4, k1, k2, k3, k4⟩ := sign_fix hs g1 g2 q1 q2 hnot hsg hpre
  refine ⟨c1, c2, α1, β2, η4, γ4, hα1s, hβ2s, hα1v, hβ2u, ?_⟩
  have hsn : norm (ofInt (sgnOf u v α1 β2) * β2) = u := by
    rw [norm_mul, norm_ofInt, hβ2u]; rcases hsg with h | h <;> rw [h] <;> norm_num
  apply lattice_part X Y Zc Wc A u v R hA hu huv hXY hZW
  · simp only [X, Y]; cases c1 <;> simp [abs_sub_comm] <;> exact hR
  · exact hα1v
  · exact hsn
  · exact k1
  · exact k2
  · exact k3
  · exact k4

end Ta7E

namespace Ta7E
/-- **The covered point is listed by the verified single-lattice search.** -/
theorem found_in_latticePoints (u v R D : ℤ) (α β γ η : Ta7.E) (t : ℤ) (ht : t ≠ 0)
    (hJ : Ta7.Je u v α β γ = ⟨t * η.x, t * η.y⟩) (hD : (t.natAbs : ℤ) ∣ D)
    (hb : D / t.natAbs * γ.norm + t.natAbs * η.norm ≤ 6 * v * R)
    (L : List (ℤ × ℤ))
    (hL : Ta7.latticePoints (Ta7.Je u v α β ⟨1, 0⟩).x (Ta7.Je u v α β ⟨0, 1⟩).x
            (Ta7.Je u v α β ⟨1, 0⟩).y (Ta7.Je u v α β ⟨0, 1⟩).y D t.natAbs (t.natAbs * (6 * v * R)) = some L) :
    (γ.x, γ.y) ∈ L := by
  have hlin := Ta7.Je_linear u v α β γ
  rw [hJ] at hlin
  simp only [Ta7.E.mk.injEq] at hlin
  obtain ⟨l1, l2⟩ := hlin
  have hH : (0 : ℤ) < t.natAbs := by have := Int.natAbs_pos.mpr ht; exact_mod_cast this
  have hHt : (t.natAbs : ℤ) ∣ t := Int.natAbs_dvd.mpr (dvd_refl t)
  apply Ta7.latticePoints_complete _ _ _ _ D t.natAbs _ γ.x γ.y hH L hL
  · rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).x, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).x, ← l1]
    exact dvd_mul_of_dvd_left hHt _
  · rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).y, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).y, ← l2]
    exact dvd_mul_of_dvd_left hHt _
  · unfold Ta7.Qform
    rw [mul_comm (Ta7.Je u v α β ⟨1, 0⟩).x, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).x, ← l1,
        mul_comm (Ta7.Je u v α β ⟨1, 0⟩).y, mul_comm (Ta7.Je u v α β ⟨0, 1⟩).y, ← l2]
    obtain ⟨q, hq⟩ := hD
    have hqd : D / (t.natAbs : ℤ) = q := by rw [hq]; exact Int.mul_ediv_cancel_left q hH.ne'
    rw [hqd] at hb
    have ht2 : (t.natAbs : ℤ) * t.natAbs = t * t := by
      rw [← Int.natCast_mul, Int.natAbs_mul_self]
    have key : D * Ta7.E.norm ⟨γ.x, γ.y⟩ + Ta7.E.norm ⟨t * η.x, t * η.y⟩
        = t.natAbs * (q * γ.norm + t.natAbs * η.norm) := by
      have n1 : Ta7.E.norm ⟨t * η.x, t * η.y⟩ = (t * t) * η.norm := by simp only [Ta7.E.norm]; ring
      have n2 : Ta7.E.norm ⟨γ.x, γ.y⟩ = γ.norm := rfl
      rw [n1, n2, hq, ← ht2]; ring
    rw [key]
    exact mul_le_mul_of_nonneg_left hb hH.le
end Ta7E
