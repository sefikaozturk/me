import Ta7M.LocalRule3
import Ta7M.Cover2
/-!
# Page 8: the required split

With `B, C` the two other gcds (`BC = Δ`) and `H, K` the divisors of the lattice step (after
removing `k`), `B = gcd(H, Δ)` and `C = gcd(K, Δ)`. Here the p-adic argument, stated for natural
numbers; the arithmetic input is gathered in `CheckerSound`.
-/
namespace Ta7S8

theorem split_val {Δ M Hp Kp B C X1 X2 F G k : ℕ}
    (hΔ : 0 < Δ) (hHp : 0 < Hp) (hKp : 0 < Kp) (hF : 0 < F) (hG : 0 < G) (hM : 0 < M)
    (hHK : Hp * Kp = Δ * M) (hcop : Nat.Coprime Δ M) (hBC : B * C = Δ)
    (hB : B ∣ X1) (hC : C ∣ X2)
    (h1 : 3 * X1 = k * Hp * F) (h2 : 3 * X2 = k * Kp * G)
    (hk : k = 1 ∨ k = 3) (hk3 : 3 ∣ Δ ↔ k = 3)
    (hnot : ∀ p, p.Prime → p ∣ Δ → p ∣ F * G → ¬ (p ∣ X1 ∧ p ∣ X2)) :
    Nat.gcd Hp Δ = B ∧ Nat.gcd Kp Δ = C := by
  have hB0 : 0 < B := Nat.pos_of_ne_zero (fun h => by rw [h] at hBC; omega)
  have hC0 : 0 < C := Nat.pos_of_ne_zero (fun h => by rw [h] at hBC; omega)
  have hk0 : 0 < k := by omega
  have hX1 : 0 < X1 := by
    have : 0 < k * Hp * F := Nat.mul_pos (Nat.mul_pos hk0 hHp) hF
    omega
  have hX2 : 0 < X2 := by
    have : 0 < k * Kp * G := Nat.mul_pos (Nat.mul_pos hk0 hKp) hG
    omega
  -- valuations
  have key : ∀ p : ℕ, p.Prime →
      min (Hp.factorization p) (Δ.factorization p) = B.factorization p ∧
      min (Kp.factorization p) (Δ.factorization p) = C.factorization p := by
    intro p hp
    have fac : ∀ (a b : ℕ), a ≠ 0 → b ≠ 0 →
        (a * b).factorization p = a.factorization p + b.factorization p := fun a b ha hb => by
      rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
    have E1 : (3 * X1).factorization p = (k * Hp * F).factorization p := by rw [h1]
    have E2 : (3 * X2).factorization p = (k * Kp * G).factorization p := by rw [h2]
    have E3 : (Hp * Kp).factorization p = (Δ * M).factorization p := by rw [hHK]
    have E4 : (B * C).factorization p = Δ.factorization p := by rw [hBC]
    rw [fac 3 X1 (by norm_num) hX1.ne', fac (k * Hp) F (by positivity) hF.ne',
      fac k Hp hk0.ne' hHp.ne'] at E1
    rw [fac 3 X2 (by norm_num) hX2.ne', fac (k * Kp) G (by positivity) hG.ne',
      fac k Kp hk0.ne' hKp.ne'] at E2
    rw [fac Hp Kp hHp.ne' hKp.ne', fac Δ M hΔ.ne' hM.ne'] at E3
    rw [fac B C hB0.ne' hC0.ne'] at E4
    have dB := (Nat.factorization_le_iff_dvd hB0.ne' hX1.ne').mpr hB p
    have dC := (Nat.factorization_le_iff_dvd hC0.ne' hX2.ne').mpr hC p
    have pos_iff : ∀ m : ℕ, 0 < m → (0 < m.factorization p ↔ p ∣ m) := by
      intro m hm
      rw [hp.dvd_iff_one_le_factorization hm.ne']; omega
    -- coprimality: not both
    have hcp : Δ.factorization p = 0 ∨ M.factorization p = 0 := by
      by_contra hc
      push_neg at hc
      have a1 := (pos_iff Δ hΔ).mp (Nat.pos_of_ne_zero hc.1)
      have a2 := (pos_iff M hM).mp (Nat.pos_of_ne_zero hc.2)
      have h1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd a1 a2
      exact hp.one_lt.ne' (Nat.dvd_one.mp h1)
    by_cases hpΔ : Δ.factorization p = 0
    · have hBz : B.factorization p = 0 := by omega
      have hCz : C.factorization p = 0 := by omega
      rw [hpΔ, hBz, hCz]; simp
    have hpΔ' : p ∣ Δ := (pos_iff Δ hΔ).mp (Nat.pos_of_ne_zero hpΔ)
    have hMz : M.factorization p = 0 := hcp.resolve_left hpΔ
    -- k carries exactly the 3 of the 3
    have hk3' : k.factorization p = (3 : ℕ).factorization p := by
      rcases hk with rfl | rfl
      · by_cases h3 : p = 3
        · subst h3; exfalso
          have := hk3.mp hpΔ'; omega
        · rw [Nat.factorization_one]
          rw [Nat.Prime.factorization Nat.prime_three, Finsupp.single_eq_of_ne h3]; rfl
      · rfl
    by_cases hFG : F.factorization p + G.factorization p = 0
    · constructor <;> omega
    · have hdvd : p ∣ F * G := by
        rw [← pos_iff (F * G) (Nat.mul_pos hF hG), fac F G hF.ne' hG.ne']; omega
      have hn := hnot p hp hpΔ' hdvd
      have : X1.factorization p = 0 ∨ X2.factorization p = 0 := by
        by_contra hc
        push_neg at hc
        exact hn ⟨(pos_iff X1 hX1).mp (Nat.pos_of_ne_zero hc.1),
          (pos_iff X2 hX2).mp (Nat.pos_of_ne_zero hc.2)⟩
      constructor <;> omega
  have hg1 : Nat.gcd Hp Δ ≠ 0 := (Nat.gcd_pos_of_pos_left _ hHp).ne'
  have hg2 : Nat.gcd Kp Δ ≠ 0 := (Nat.gcd_pos_of_pos_left _ hKp).ne'
  constructor
  · apply Nat.eq_of_factorization_eq hg1 hB0.ne'
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_gcd hHp.ne' hΔ.ne', Finsupp.inf_apply]
      exact (key p hp).1
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  · apply Nat.eq_of_factorization_eq hg2 hC0.ne'
    intro p
    by_cases hp : p.Prime
    · rw [Nat.factorization_gcd hKp.ne' hΔ.ne', Finsupp.inf_apply]
      exact (key p hp).2
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end Ta7S8

namespace Ta7S8
open Ta7

/-- With `3 ∣ v − u` and `α ≡ β (mod π)`, both coordinates of `J γ` are divisible by 3 (page 6). -/
theorem je_three (u v : Int) (α β γ : E) (hv : (3 : Int) ∣ v - u)
    (hr : (3 : Int) ∣ (α.x - α.y) - (β.x - β.y)) :
    (3 : Int) ∣ (Je u v α β γ).x ∧ (3 : Int) ∣ (Je u v α β γ).y := by
  obtain ⟨a, ha⟩ := hv
  obtain ⟨b, hb⟩ := hr
  have hvv : v = u + 3 * a := by omega
  have hbx : β.x = β.y + α.x - α.y - 3 * b := by omega
  constructor
  · refine ⟨a*α.x*γ.x - a*α.x*γ.y - a*α.y*γ.x - 2*a*α.y*γ.y - α.x*γ.y*u + b*γ.x*u + 2*b*γ.y*u
      - β.y*γ.y*u, ?_⟩
    simp only [Je, Jraw, Lmap, E.mul, E.sub, E.smul, E.conj, E.tr, E.rho]
    rw [hvv, hbx]; ring
  · refine ⟨-2*a*α.x*γ.x - a*α.x*γ.y - a*α.y*γ.x + a*α.y*γ.y - α.y*γ.x*u - 2*b*γ.x*u - b*γ.y*u
      + β.y*γ.x*u + β.y*γ.y*u, ?_⟩
    simp only [Je, Jraw, Lmap, E.mul, E.sub, E.smul, E.conj, E.tr, E.rho]
    rw [hvv, hbx]; ring

end Ta7S8

namespace Ta7S8
open Ta7

lemma mul_tsmul (α η γ : E) (t : Int) :
    E.mul (E.mul α ⟨t * η.x, t * η.y⟩) γ = ⟨t * (E.mul (E.mul α η) γ).x, t * (E.mul (E.mul α η) γ).y⟩ := by
  ext <;> simp only [E.mul] <;> ring

lemma norm_tsmul (η : E) (t : Int) : E.norm ⟨t * η.x, t * η.y⟩ = t ^ 2 * E.norm η := by
  simp only [E.norm]; ring

/-- A primitive element has odd norm (2 is inert). -/
lemma norm_odd {a : E} (h : Int.gcd a.x a.y = 1) : ¬ (2 : Int) ∣ E.norm a := by
  intro h2
  unfold E.norm at h2
  have hx : (2 : Int) ∣ a.x := by
    rcases Int.emod_two_eq_zero_or_one a.x with hx | hx <;>
    rcases Int.emod_two_eq_zero_or_one a.y with hy | hy
    · exact Int.dvd_of_emod_eq_zero hx
    · exfalso
      obtain ⟨p, hp⟩ : ∃ p, a.x = 2 * p := ⟨a.x / 2, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, a.y = 2 * q + 1 := ⟨a.y / 2, by omega⟩
      obtain ⟨c, hc⟩ := h2
      rw [hp, hq] at hc; ring_nf at hc; omega
    · exfalso
      obtain ⟨p, hp⟩ : ∃ p, a.x = 2 * p + 1 := ⟨a.x / 2, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, a.y = 2 * q := ⟨a.y / 2, by omega⟩
      obtain ⟨c, hc⟩ := h2
      rw [hp, hq] at hc; ring_nf at hc; omega
    · exfalso
      obtain ⟨p, hp⟩ : ∃ p, a.x = 2 * p + 1 := ⟨a.x / 2, by omega⟩
      obtain ⟨q, hq⟩ : ∃ q, a.y = 2 * q + 1 := ⟨a.y / 2, by omega⟩
      obtain ⟨c, hc⟩ := h2
      rw [hp, hq] at hc; ring_nf at hc; omega
  have hy : (2 : Int) ∣ a.y := by
    rcases Int.emod_two_eq_zero_or_one a.y with hy | hy
    · exact Int.dvd_of_emod_eq_zero hy
    · exfalso
      obtain ⟨p, hp⟩ := hx
      obtain ⟨q, hq⟩ : ∃ q, a.y = 2 * q + 1 := ⟨a.y / 2, by omega⟩
      obtain ⟨c, hc⟩ := h2
      rw [hp, hq] at hc; ring_nf at hc; omega
  have := Int.dvd_gcd hx hy
  rw [h] at this; norm_num at this

lemma norm_pos_of_prim {a : E} (h : Int.gcd a.x a.y = 1) : 0 < E.norm a := by
  have h0 := E.norm_nonneg a
  rcases lt_or_eq_of_le h0 with h1 | h1
  · exact h1
  · exfalso; exact norm_odd h ⟨0, by rw [← h1]; ring⟩

end Ta7S8

namespace Ta7S8
open Ta7

lemma prime_dvd_of_dvd_two_mul {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) {a : Int}
    (h : (p : Int) ∣ 2 * a) : (p : Int) ∣ a := by
  have hpi : Prime (p : Int) := Nat.prime_iff_prime_int.mp hp
  rcases hpi.dvd_or_dvd h with h' | h'
  · exfalso
    have : p ∣ 2 := by exact_mod_cast h'
    exact h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
  · exact h'

/-- The page-8 split, in the setting of `covered_signed`. -/
theorem split_core {x y z w A u v t : ℤ} {α β η γ : E} {B C : ℕ}
    (hA : 0 < A) (hu : 0 < u) (huv : u < v) (hcop : Int.gcd u v = 1)
    (hs1 : x + y = A * u) (hs2 : z + w = A * v)
    (hprim : ∀ p : ℕ, p.Prime → ((p : ℤ) ∣ x ∧ (p : ℤ) ∣ y ∧ (p : ℤ) ∣ z ∧ (p : ℤ) ∣ w) → False)
    (hαn : α.norm = v) (hβn : β.norm = u)
    (hZ1 : E.mul (E.mul α η) γ = pairE x y) (hZ2 : E.mul (E.mul β η) (E.conj γ) = pairE z w)
    (ht : t ≠ 0) (hJ : Je u v α β γ = ⟨t * η.x, t * η.y⟩)
    (hηp : Int.gcd η.x η.y = 1) (hγp : Int.gcd γ.x γ.y = 1)
    (h3 : (3 : ℤ) ∣ v - u → (3 : ℤ) ∣ (α.x - α.y) - (β.x - β.y))
    (hB : (B : ℤ) ∣ x - z) (hC : (C : ℤ) ∣ x - w) (hBC : (B : ℤ) * C = v - u) :
    t.natAbs % (if (v - u).toNat % 3 = 0 then 3 else 1) = 0 ∧
    Nat.gcd (t.natAbs / (if (v - u).toNat % 3 = 0 then 3 else 1)) (v - u).toNat = B := by
  set Δ := (v - u).toNat with hΔdef
  have hΔi : (Δ : ℤ) = v - u := by rw [hΔdef]; omega
  have hΔ0 : 0 < Δ := by omega
  set k : ℕ := if Δ % 3 = 0 then 3 else 1 with hkdef
  set F := E.norm η
  set G := E.norm γ
  have hF : 0 < F := norm_pos_of_prim hηp
  have hG : 0 < G := norm_pos_of_prim hγp
  set D : ℤ := 3 * (v ^ 3 - u ^ 3) with hDdef
  have hD0 : 0 < D := by
    have : 0 < v ^ 3 - u ^ 3 := by nlinarith [sq_nonneg (v - u), sq_nonneg v, sq_nonneg u]
    omega
  -- t ∣ D
  have hcovd := lattice_coverage α β γ η t ht (by rw [hαn, hβn]; exact huv)
    (by rw [hαn, hβn]; exact hJ) hγp
  have htD : t ∣ D := by
    have := hcovd.1; rw [hαn, hβn] at this
    exact Int.dvd_trans (Int.dvd_natAbs.mpr (Int.dvd_refl t)) this
  obtain ⟨K', hK'⟩ := htD
  have hK0 : K' ≠ 0 := by intro h; rw [h] at hK'; omega
  -- the two identities
  have hP : (E.mul (E.mul α η) γ).y = x - y := by rw [hZ1]; simp [pairE]
  have hQ : (E.mul (E.mul β η) (E.conj γ)).y = z - w := by rw [hZ2]; simp [pairE]
  have im := ident_minus α β γ
  have ip := ident_plus α β γ
  rw [hαn, hβn, hJ, mul_tsmul, mul_tsmul, norm_tsmul] at im
  rw [hαn, hβn, hJ, mul_tsmul, mul_tsmul] at ip
  simp only at im ip
  rw [hP, hQ] at im ip
  have e1 : 3 * (v * (x - y) - u * (z - w)) = -2 * t * F := by
    have : t * (3 * (v * (x - y) - u * (z - w))) = t * (-2 * t * F) := by linear_combination im
    exact mul_left_cancel₀ ht this
  have e2 : 3 * (v * (x - y) + u * (z - w)) = -2 * K' * G := by
    have : t * (3 * (v * (x - y) + u * (z - w))) = t * (-2 * K' * G) := by
      linear_combination ip - 2 * G * hK'
    exact mul_left_cancel₀ ht this
  set X1i := v * (x - z) + (v - u) * z
  set X2i := v * (x - w) + (v - u) * w
  have f1 : 3 * X1i = -(t * F) := by
    have : 2 * (3 * X1i) = 2 * (-(t * F)) := by
      simp only [X1i]; linear_combination e1 + 3 * v * hs1 - 3 * u * hs2
    omega
  have f2 : 3 * X2i = -(K' * G) := by
    have : 2 * (3 * X2i) = 2 * (-(K' * G)) := by
      simp only [X2i]; linear_combination e2 + 3 * v * hs1 - 3 * u * hs2
    omega
  -- divisibility by 3 when 3 ∣ Δ
  have hthree : 3 ∣ Δ → (3 : ℤ) ∣ t ∧ (3 : ℤ) ∣ K' := by
    intro h
    have hv3 : (3 : ℤ) ∣ v - u := by rw [← hΔi]; exact_mod_cast h
    have hr := h3 hv3
    have j := je_three u v α β γ hv3 hr
    rw [hJ] at j
    simp only at j
    have h3p : Prime (3 : ℤ) := Int.prime_three
    have ht3 : (3 : ℤ) ∣ t := by
      by_contra hn
      have a1 := (h3p.dvd_or_dvd j.1).resolve_left hn
      have a2 := (h3p.dvd_or_dvd j.2).resolve_left hn
      have := Int.dvd_gcd a1 a2
      rw [hηp] at this; norm_num at this
    refine ⟨ht3, ?_⟩
    have c1 := je_three u v α β ⟨1, 0⟩ hv3 hr
    have c2 := je_three u v α β ⟨0, 1⟩ hv3 hr
    obtain ⟨a11, ha11⟩ := c1.1
    obtain ⟨a21, ha21⟩ := c1.2
    obtain ⟨a12, ha12⟩ := c2.1
    obtain ⟨a22, ha22⟩ := c2.2
    have lin := Je_linear u v α β γ
    rw [hJ] at lin
    simp only [E.mk.injEq] at lin
    obtain ⟨l1, l2⟩ := lin
    have det := Je_det α β
    rw [hαn, hβn] at det
    rw [ha11, ha12] at l1
    rw [ha21, ha22] at l2
    rw [ha11, ha21, ha12, ha22] at det
    set D3 : ℤ := v ^ 3 - u ^ 3
    have k1 : t * (a22 * η.x - a12 * η.y) = -(D3 * γ.x) := by
      have : 3 * (t * (a22 * η.x - a12 * η.y)) = 3 * (-(D3 * γ.x)) := by
        linear_combination (3 * a22) * l1 - (3 * a12) * l2 + γ.x * det
      exact mul_left_cancel₀ (by norm_num) this
    have k2 : t * (-(a21 * η.x) + a11 * η.y) = -(D3 * γ.y) := by
      have : 3 * (t * (-(a21 * η.x) + a11 * η.y)) = 3 * (-(D3 * γ.y)) := by
        linear_combination (-(3 * a21)) * l1 + (3 * a11) * l2 + γ.y * det
      exact mul_left_cancel₀ (by norm_num) this
    have d1 : t ∣ D3 * γ.x := ⟨-(a22 * η.x - a12 * η.y), by linear_combination k1⟩
    have d2 : t ∣ D3 * γ.y := ⟨-(-(a21 * η.x) + a11 * η.y), by linear_combination k2⟩
    obtain ⟨m, hm⟩ := dvd_of_dvd_mul_coprime hγp d1 d2
    refine ⟨m, ?_⟩
    have : t * K' = t * (3 * m) := by rw [← hK']; simp only [hDdef, D3] at hm ⊢; rw [hm]; ring
    exact mul_left_cancel₀ ht this
  -- natural numbers
  have hk : k = 1 ∨ k = 3 := by rw [hkdef]; split_ifs <;> simp
  have hk3 : 3 ∣ Δ ↔ k = 3 := by
    rw [hkdef]; constructor
    · intro h; rw [if_pos (Nat.mod_eq_zero_of_dvd h)]
    · intro h; split_ifs at h with h'
      · exact Nat.dvd_of_mod_eq_zero h'
      · omega
  have hkt : (k : ℤ) ∣ t ∧ (k : ℤ) ∣ K' := by
    rcases hk with h | h
    · rw [h]; exact ⟨one_dvd _, one_dvd _⟩
    · rw [h]; exact_mod_cast hthree (hk3.mpr h)
  set Hn := t.natAbs
  set Kn := K'.natAbs
  have hkH : k ∣ Hn := Int.natCast_dvd.mp hkt.1
  have hkK : k ∣ Kn := Int.natCast_dvd.mp hkt.2
  set Hp := Hn / k
  set Kp := Kn / k
  have hk0 : 0 < k := by rcases hk with h | h <;> omega
  have eHp : k * Hp = Hn := Nat.mul_div_cancel' hkH
  have eKp : k * Kp = Kn := Nat.mul_div_cancel' hkK
  have hHn : 0 < Hn := Int.natAbs_pos.mpr ht
  have hKn : 0 < Kn := Int.natAbs_pos.mpr hK0
  have hHp : 0 < Hp := Nat.pos_of_ne_zero (fun h => by rw [h] at eHp; omega)
  have hKp : 0 < Kp := Nat.pos_of_ne_zero (fun h => by rw [h] at eKp; omega)
  set M0 : ℤ := v ^ 2 + v * u + u ^ 2
  have hM0 : 0 < M0 := by nlinarith
  have hDM : D = 3 * (v - u) * M0 := by simp only [hDdef, M0]; ring
  set M0n := M0.toNat
  have hM0n : (M0n : ℤ) = M0 := Int.toNat_of_nonneg hM0.le
  have hM0n0 : 0 < M0n := by omega
  -- 3 ∣ M0 when 3 ∣ Δ
  have hM3 : k = 3 → 3 ∣ M0n := by
    intro h
    have h3Δ := hk3.mpr h
    obtain ⟨c, hc⟩ := h3Δ
    have : (M0n : ℤ) = 3 * (3 * c ^ 2 + u * v) := by
      rw [hM0n]; simp only [M0]
      have : v = u + 3 * c := by have := hΔi; push_cast [hc] at this; linarith
      rw [this]; ring
    have h3 : ((3 : ℕ) : ℤ) ∣ (M0n : ℤ) := ⟨3 * c ^ 2 + u * v, by rw [this]; norm_num⟩
    exact Int.natCast_dvd_natCast.mp h3
  have hkkM : k * k ∣ 3 * M0n := by
    rcases hk with h | h
    · rw [h]; simp
    · rw [h]; obtain ⟨c, hc⟩ := hM3 h; exact ⟨c, by rw [hc]; ring⟩
  set M := 3 * M0n / (k * k)
  have eM : k * k * M = 3 * M0n := Nat.mul_div_cancel' hkkM
  have hM : 0 < M := Nat.pos_of_ne_zero (fun h => by rw [h] at eM; omega)
  have hHnKn : Hn * Kn = 3 * Δ * M0n := by
    have : ((Hn * Kn : ℕ) : ℤ) = ((3 * Δ * M0n : ℕ) : ℤ) := by
      push_cast
      rw [Int.natCast_natAbs, Int.natCast_natAbs, ← abs_mul, ← hK', hΔi, hM0n, hDM]
      rw [abs_of_pos (by rw [← hDM]; exact hD0)]
    exact_mod_cast this
  have hHK : Hp * Kp = Δ * M := by
    have : k * k * (Hp * Kp) = k * k * (Δ * M) := by
      calc k * k * (Hp * Kp) = (k * Hp) * (k * Kp) := by ring
        _ = Hn * Kn := by rw [eHp, eKp]
        _ = Δ * (3 * M0n) := by rw [hHnKn]; ring
        _ = Δ * (k * k * M) := by rw [eM]
        _ = k * k * (Δ * M) := by ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hk0 hk0) this
  -- p ∤ u, p ∤ v for p ∣ Δ
  have hpuv : ∀ p : ℕ, p.Prime → p ∣ Δ → ¬ (p : ℤ) ∣ u ∧ ¬ (p : ℤ) ∣ v := by
    intro p hp hpΔ
    have hpΔ' : (p : ℤ) ∣ v - u := by rw [← hΔi]; exact_mod_cast hpΔ
    have gcd1 : ¬ ((p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) := by
      rintro ⟨a1, a2⟩
      have := Int.dvd_gcd a1 a2
      rw [hcop] at this
      have : p ∣ 1 := by exact_mod_cast this
      exact hp.one_lt.ne' (Nat.dvd_one.mp this)
    constructor
    · intro hu'; exact gcd1 ⟨hu', by have := dvd_add hpΔ' hu'; simpa using this⟩
    · intro hv'; exact gcd1 ⟨by have := dvd_sub hv' hpΔ'; simpa using this, hv'⟩
  have hcopM : Nat.Coprime Δ M := by
    apply Nat.coprime_of_dvd
    intro p hp hpΔ hpM
    obtain ⟨hpu, hpv⟩ := hpuv p hp hpΔ
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hp3M : (p : ℤ) ∣ 3 * M0 := by
      rw [← hM0n]; have : p ∣ k * k * M := dvd_mul_of_dvd_right hpM _
      rw [eM] at this; exact_mod_cast this
    have hpΔ' : (p : ℤ) ∣ v - u := by rw [← hΔi]; exact_mod_cast hpΔ
    have e : 3 * M0 = 3 * (v - u) ^ 2 + 9 * (u * v) := by simp only [M0]; ring
    have h9 : (p : ℤ) ∣ 9 * (u * v) := by
      have : (p : ℤ) ∣ 3 * (v - u) ^ 2 := dvd_mul_of_dvd_right (dvd_pow hpΔ' (by norm_num)) _
      have := dvd_sub hp3M this
      rw [e] at this; simpa using this
    have hp3 : p = 3 := by
      rcases hpi.dvd_or_dvd h9 with h | h
      · have : p ∣ 9 := by exact_mod_cast h
        have : p ∣ 3 ^ 2 := by norm_num; exact this
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow this)
      · rcases hpi.dvd_or_dvd h with h' | h'
        · exact absurd h' hpu
        · exact absurd h' hpv
    subst hp3
    have hk3' : k = 3 := hk3.mp hpΔ
    -- then 3 ∣ M = M0/3, so 9 ∣ M0
    have : (9 : ℤ) ∣ M0 := by
      have h1 : 9 * M = 3 * M0n := by rw [← eM, hk3']
      obtain ⟨c, hc⟩ := hpM
      have : (M0n : ℤ) = 9 * c := by have := h1; rw [hc] at this; push_cast at this ⊢; linarith
      rw [← hM0n, this]; exact dvd_mul_right _ _
    obtain ⟨c, hc⟩ : (3 : ℤ) ∣ v - u := hpΔ'
    have h9uv : (9 : ℤ) ∣ 3 * (u * v) := by
      have e2 : 3 * (u * v) = M0 - 9 * c ^ 2 := by
        have : v = u + 3 * c := by linarith
        simp only [M0]; rw [this]; ring
      rw [e2]; exact dvd_sub this (dvd_mul_right _ _)
    have : (3 : ℤ) ∣ u * v := by
      obtain ⟨d, hd⟩ := h9uv; exact ⟨d, by linarith⟩
    rcases Int.prime_three.dvd_or_dvd this with h | h
    · exact hpu (by exact_mod_cast h)
    · exact hpv (by exact_mod_cast h)
  -- the "not both" condition
  set Fn := F.toNat
  set Gn := G.toNat
  have hFn : (Fn : ℤ) = F := Int.toNat_of_nonneg hF.le
  have hGn : (Gn : ℤ) = G := Int.toNat_of_nonneg hG.le
  have hN1 : x ^ 2 - x * y + y ^ 2 = v * F * G := by
    have := congrArg E.norm hZ1
    rw [E.norm_mul, E.norm_mul, pairE_norm, hαn] at this
    linarith
  have hnot : ∀ p, p.Prime → p ∣ Δ → p ∣ Fn * Gn →
      ¬ (p ∣ X1i.natAbs ∧ p ∣ X2i.natAbs) := by
    intro p hp hpΔ hpFG ⟨hx1, hx2⟩
    obtain ⟨hpu, hpv⟩ := hpuv p hp hpΔ
    have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hx1' : (p : ℤ) ∣ X1i := Int.natCast_dvd.mpr hx1
    have hx2' : (p : ℤ) ∣ X2i := Int.natCast_dvd.mpr hx2
    have hFG : (p : ℤ) ∣ F * G := by rw [← hFn, ← hGn]; exact_mod_cast hpFG
    have hp2 : p ≠ 2 := by
      rintro rfl
      rcases hpi.dvd_or_dvd hFG with h | h
      · exact norm_odd hηp h
      · exact norm_odd hγp h
    have hQ' : (p : ℤ) ∣ z - w := by
      have : X2i - X1i = u * (z - w) := by simp only [X1i, X2i]; ring
      have h := dvd_sub hx2' hx1'
      rw [this] at h
      exact (hpi.dvd_or_dvd h).resolve_left hpu
    have hP' : (p : ℤ) ∣ x - y := by
      have : X1i + X2i = v * (x - y) := by simp only [X1i, X2i]; linear_combination v * hs1 - u * hs2 + 0 * hs2 - u * hs2 + u * hs2
      have h := dvd_add hx1' hx2'
      rw [this] at h
      exact (hpi.dvd_or_dvd h).resolve_left hpv
    have hN : (p : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := by
      rw [hN1, mul_assoc]; exact dvd_mul_of_dvd_right hFG _
    have hs : (p : ℤ) ∣ (x + y) ^ 2 := by
      have e : (x + y) ^ 2 = 4 * (x ^ 2 - x * y + y ^ 2) - 3 * (x - y) ^ 2 := by ring
      rw [e]
      exact dvd_sub (dvd_mul_of_dvd_right hN _) (dvd_mul_of_dvd_right (dvd_pow hP' (by norm_num)) _)
    have hxy : (p : ℤ) ∣ x + y := hpi.dvd_of_dvd_pow hs
    have hA' : (p : ℤ) ∣ A := by
      rw [hs1] at hxy; exact (hpi.dvd_or_dvd hxy).resolve_right hpu
    have hzw : (p : ℤ) ∣ z + w := by rw [hs2]; exact dvd_mul_of_dvd_left hA' _
    have hx : (p : ℤ) ∣ x := prime_dvd_of_dvd_two_mul hp hp2 (by
      have : 2 * x = (x + y) + (x - y) := by ring
      rw [this]; exact dvd_add hxy hP')
    have hy : (p : ℤ) ∣ y := by have := dvd_sub hxy hx; simpa using this
    have hz : (p : ℤ) ∣ z := prime_dvd_of_dvd_two_mul hp hp2 (by
      have : 2 * z = (z + w) + (z - w) := by ring
      rw [this]; exact dvd_add hzw hQ')
    have hw : (p : ℤ) ∣ w := by have := dvd_sub hzw hz; simpa using this
    exact hprim p hp ⟨hx, hy, hz, hw⟩
  -- assemble
  have hBn : B ∣ X1i.natAbs := by
    have : (B : ℤ) ∣ X1i := by
      have hBΔ : (B : ℤ) ∣ v - u := ⟨C, hBC.symm⟩
      exact dvd_add (dvd_mul_of_dvd_right hB _) (dvd_mul_of_dvd_left hBΔ _)
    exact Int.natCast_dvd.mp this
  have hCn : C ∣ X2i.natAbs := by
    have : (C : ℤ) ∣ X2i := by
      have hCΔ : (C : ℤ) ∣ v - u := ⟨B, by rw [← hBC]; ring⟩
      exact dvd_add (dvd_mul_of_dvd_right hC _) (dvd_mul_of_dvd_left hCΔ _)
    exact Int.natCast_dvd.mp this
  have hBCn : B * C = Δ := by have := hBC; rw [← hΔi] at this; exact_mod_cast this
  have h1n : 3 * X1i.natAbs = k * Hp * Fn := by
    have : ((3 * X1i.natAbs : ℕ) : ℤ) = ((k * Hp * Fn : ℕ) : ℤ) := by
      have e : ((k * Hp : ℕ) : ℤ) = |t| := by rw [eHp, Int.natCast_natAbs]
      have : |3 * X1i| = |t * F| := by rw [f1, abs_neg]
      rw [abs_mul, abs_mul, abs_of_pos hF] at this
      push_cast at e ⊢
      rw [e, hFn]
      simpa using this
    exact_mod_cast this
  have h2n : 3 * X2i.natAbs = k * Kp * Gn := by
    have : ((3 * X2i.natAbs : ℕ) : ℤ) = ((k * Kp * Gn : ℕ) : ℤ) := by
      have e : ((k * Kp : ℕ) : ℤ) = |K'| := by rw [eKp, Int.natCast_natAbs]
      have : |3 * X2i| = |K' * G| := by rw [f2, abs_neg]
      rw [abs_mul, abs_mul, abs_of_pos hG] at this
      push_cast at e ⊢
      rw [e, hGn]
      simpa using this
    exact_mod_cast this
  have hFn0 : 0 < Fn := by omega
  have hGn0 : 0 < Gn := by omega
  have := split_val hΔ0 hHp hKp hFn0 hGn0 hM hHK hcopM hBCn hBn hCn h1n h2n hk hk3 hnot
  refine ⟨Nat.mod_eq_zero_of_dvd hkH, this.1⟩

end Ta7S8

namespace Ta7E
open E

/-- With the prescribed sign, `α ≡ ±β (mod π)` becomes `α ≡ β`. -/
lemma sgn_rr {u v : ℤ} {α β : E} (hαn : norm α = v) (hβn : norm β = u) (h3 : (3 : ℤ) ∣ v - u) :
    (3 : ℤ) ∣ rr α - rr (ofInt (sgnOf u v α β) * β) := by
  rw [rr_ofInt_mul]
  unfold sgnOf
  rw [if_pos h3]
  split_ifs with h
  · simpa using h
  · have n1 := norm_mod3 α
    have n2 := norm_mod3 β
    rw [hαn] at n1; rw [hβn] at n2
    have hprod : (3 : ℤ) ∣ (rr α - rr β) * (rr α + rr β) := by
      have e : (rr α - rr β) * (rr α + rr β) =
          -(v - (α.x - α.y) ^ 2) + (u - (β.x - β.y) ^ 2) + (v - u) := by simp only [rr]; ring
      rw [e]; exact dvd_add (dvd_add (dvd_neg.mpr n1) n2) h3
    rcases Int.prime_three.dvd_or_dvd hprod with h' | h'
    · exact absurd h' h
    · have : rr α - -1 * rr β = rr α + rr β := by ring
      rw [this]; exact h'

end Ta7E
