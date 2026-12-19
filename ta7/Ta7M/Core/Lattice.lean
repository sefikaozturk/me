import Ta7M.Core.Eisenstein
import Ta7M.Core.Ellipse
/-!
# Bases of congruence lattices (proof.txt, page 12, simplified)

`congBasis c₀ c₁ H` returns two vectors spanning `{g ∈ ℤ² : H ∣ c₀ g₀ + c₁ g₁}`.
`congBasis_complete` proves every solution is an integer combination of them. Applying it
twice, to the two rows of `J`, gives a basis of the kernel lattice of `J` modulo `H`.
Fully proved, core Lean only.
-/
namespace Ta7

/-- Coprime cancellation over ℤ. -/
theorem dvd_of_dvd_mul_of_gcd_one {s d z : Int} (h : Int.gcd s d = 1) (hd : s ∣ d * z) : s ∣ z := by
  obtain ⟨a, b, hab⟩ := int_bezout s d
  rw [h] at hab
  have : z = s * (a * z) + (d * z) * b := by
    have := congrArg (· * z) hab; simp at this; grind
  rw [this]
  exact Int.dvd_add (Int.dvd_mul_right _ _) (Int.dvd_trans hd (Int.dvd_mul_right _ _))

/-- If `H ∣ d z` then `H / gcd(H, d) ∣ z`. -/
theorem dvd_of_dvd_mul_div_gcd {H d z : Int} (hH : 0 < H) (h : H ∣ d * z) :
    H / (Int.gcd H d : Int) ∣ z := by
  have hg : 0 < Int.gcd H d := Int.gcd_pos_of_ne_zero_left _ (by omega)
  have cop := Int.gcd_ediv_gcd_ediv_gcd (i := H) (j := d) (by omega)
  have hGH : (Int.gcd H d : Int) ∣ H := Int.gcd_dvd_left H d
  have hGd : (Int.gcd H d : Int) ∣ d := Int.gcd_dvd_right H d
  have hG0 : (Int.gcd H d : Int) ≠ 0 := by omega
  generalize (Int.gcd H d : Int) = G at cop hGH hGd hG0 ⊢
  apply dvd_of_dvd_mul_of_gcd_one cop
  obtain ⟨k, hk⟩ := h
  obtain ⟨H', rfl⟩ := hGH
  obtain ⟨d', rfl⟩ := hGd
  rw [Int.mul_ediv_cancel_left _ hG0, Int.mul_ediv_cancel_left _ hG0]
  refine ⟨k, ?_⟩
  have : G * (d' * z) = G * (H' * k) := by grind
  exact Int.eq_of_mul_eq_mul_left hG0 this

/-- Untrusted extended Euclid on integers: `(x, y)` meant to satisfy `a x + b y = gcd a b`. -/
def xgcdI (a b : Int) : Int × Int := go 200 a b 1 0 0 1
where
  go : Nat → Int → Int → Int → Int → Int → Int → Int × Int
    | 0, _, _, s0, _, t0, _ => (s0, t0)
    | fuel + 1, r0, r1, s0, s1, t0, t1 =>
      if r1 = 0 then (if r0 < 0 then (-s0, -t0) else (s0, t0)) else
      let q := r0 / r1
      go fuel r1 (r0 - q * r1) s1 (s0 - q * s1) t1 (t0 - q * t1)

/-- Bézout coefficients: the fast untrusted ones when they check, else the library's. -/
def bezoutC (c0 c1 : Int) : Int × Int :=
  let xy := xgcdI c0 c1
  if c0 * xy.1 + c1 * xy.2 = (Int.gcd c0 c1 : Int) then xy else
    ((Nat.extendedGcd c0.natAbs c1.natAbs).coeffA * c0.sign,
     (Nat.extendedGcd c0.natAbs c1.natAbs).coeffB * c1.sign)

/-- Basis of `{g : H ∣ c₀ g₀ + c₁ g₁}` as two column vectors. -/
def congBasis (c0 c1 H : Int) : (Int × Int) × (Int × Int) :=
  let d : Int := Int.gcd c0 c1
  if d = 0 then ((1, 0), (0, 1)) else
  let xy := bezoutC c0 c1
  let x := xy.1
  let y := xy.2
  let s := H / (Int.gcd H d : Int)
  ((s * x, s * y), (-(c1 / d), c0 / d))

theorem sign_bezout (a b : Int) :
    a * ((Nat.extendedGcd a.natAbs b.natAbs).coeffA * a.sign)
      + b * ((Nat.extendedGcd a.natAbs b.natAbs).coeffB * b.sign) = (Int.gcd a b : Int) := by
  have h := Nat.extendedGcd_bezout a.natAbs b.natAbs
  have hg : (Int.gcd a b : Int) = (Nat.gcd a.natAbs b.natAbs : Int) := rfl
  rw [hg, h]
  have ha : a * a.sign = (a.natAbs : Int) := Int.mul_sign_self a
  have hb : b * b.sign = (b.natAbs : Int) := Int.mul_sign_self b
  grind

theorem bezoutC_spec (a b : Int) : a * (bezoutC a b).1 + b * (bezoutC a b).2 = (Int.gcd a b : Int) := by
  unfold bezoutC
  simp only
  split
  · assumption
  · exact sign_bezout a b

/-- **Completeness**: every solution of the congruence is a combination of the basis. -/
theorem congBasis_complete (c0 c1 H g0 g1 : Int) (hH : 0 < H) (hg : H ∣ c0 * g0 + c1 * g1) :
    ∃ z0 z1 : Int,
      g0 = z0 * (congBasis c0 c1 H).1.1 + z1 * (congBasis c0 c1 H).2.1 ∧
      g1 = z0 * (congBasis c0 c1 H).1.2 + z1 * (congBasis c0 c1 H).2.2 := by
  unfold congBasis
  simp only
  split
  · exact ⟨g0, g1, by simp, by simp⟩
  · rename_i hd
    generalize hD : (Int.gcd c0 c1 : Int) = d at hd ⊢
    have bz := bezoutC_spec c0 c1
    rw [hD] at bz
    generalize (bezoutC c0 c1).1 = x at bz ⊢
    generalize (bezoutC c0 c1).2 = y at bz ⊢
    have hd0 : d ∣ c0 := by rw [← hD]; exact Int.gcd_dvd_left c0 c1
    have hd1 : d ∣ c1 := by rw [← hD]; exact Int.gcd_dvd_right c0 c1
    obtain ⟨e0, he0⟩ := hd0
    obtain ⟨e1, he1⟩ := hd1
    have q0 : c0 / d = e0 := by rw [he0]; exact Int.mul_ediv_cancel_left _ hd
    have q1 : c1 / d = e1 := by rw [he1]; exact Int.mul_ediv_cancel_left _ hd
    rw [q0, q1]
    have unit : x * e0 + y * e1 = 1 := by
      rw [he0, he1] at bz
      have : d * (x * e0 + y * e1) = d * 1 := by grind
      exact Int.eq_of_mul_eq_mul_left hd this
    -- coordinates in the unimodular basis
    have hz : H ∣ d * (e0 * g0 + e1 * g1) := by rw [he0, he1] at hg; grind
    obtain ⟨w, hw⟩ := dvd_of_dvd_mul_div_gcd hH hz
    refine ⟨w, -y * g0 + x * g1, ?_, ?_⟩
    · have : g0 = (e0 * g0 + e1 * g1) * x + (-y * g0 + x * g1) * (-e1) := by grind
      rw [this, hw]; grind
    · have : g1 = (e0 * g0 + e1 * g1) * y + (-y * g0 + x * g1) * e0 := by grind
      rw [this, hw]; grind

/-- Basis of `{g : H ∣ m₁₁ g₀ + m₁₂ g₁ ∧ H ∣ m₂₁ g₀ + m₂₂ g₁}`. -/
def kernelBasis (m11 m12 m21 m22 H : Int) : (Int × Int) × (Int × Int) :=
  let b := congBasis m11 m12 H
  let r0 := m21 * b.1.1 + m22 * b.1.2
  let r1 := m21 * b.2.1 + m22 * b.2.2
  let c := congBasis r0 r1 H
  ((c.1.1 * b.1.1 + c.1.2 * b.2.1, c.1.1 * b.1.2 + c.1.2 * b.2.2),
   (c.2.1 * b.1.1 + c.2.2 * b.2.1, c.2.1 * b.1.2 + c.2.2 * b.2.2))

theorem dvd_mod_comb {H a b g0 g1 : Int} (h : H ∣ a * g0 + b * g1) : H ∣ (a % H) * g0 + (b % H) * g1 := by
  have e : (a % H) * g0 + (b % H) * g1 = (a * g0 + b * g1) - H * ((a / H) * g0 + (b / H) * g1) := by
    rw [Int.emod_def a H, Int.emod_def b H]; grind
  rw [e]; exact Int.dvd_sub h (Int.dvd_mul_right _ _)

theorem kernelBasis_complete (m11 m12 m21 m22 H g0 g1 : Int) (hH : 0 < H)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1) :
    ∃ w0 w1 : Int,
      g0 = w0 * (kernelBasis m11 m12 m21 m22 H).1.1 + w1 * (kernelBasis m11 m12 m21 m22 H).2.1 ∧
      g1 = w0 * (kernelBasis m11 m12 m21 m22 H).1.2 + w1 * (kernelBasis m11 m12 m21 m22 H).2.2 := by
  obtain ⟨z0, z1, e0, e1⟩ := congBasis_complete m11 m12 H g0 g1 hH h1
  unfold kernelBasis
  simp only
  generalize congBasis m11 m12 H = b at e0 e1 ⊢
  have h2' : H ∣ (m21 * b.1.1 + m22 * b.1.2) * z0 + (m21 * b.2.1 + m22 * b.2.2) * z1 := by
    have : m21 * g0 + m22 * g1 = (m21 * b.1.1 + m22 * b.1.2) * z0 + (m21 * b.2.1 + m22 * b.2.2) * z1 := by
      rw [e0, e1]; grind
    rw [← this]; exact h2
  obtain ⟨w0, w1, f0, f1⟩ := congBasis_complete _ _ H z0 z1 hH h2'
  generalize congBasis (m21 * b.1.1 + m22 * b.1.2) (m21 * b.2.1 + m22 * b.2.2) H = c at f0 f1 ⊢
  refine ⟨w0, w1, ?_, ?_⟩
  · rw [e0, f0, f1]; grind
  · rw [e1, f0, f1]; grind

/-- The integral quadratic form `D N(g) + N(J g)` on `ℤ²`. -/
def Qform (m11 m12 m21 m22 D g0 g1 : Int) : Int :=
  D * (E.norm ⟨g0, g1⟩) + E.norm ⟨m11 * g0 + m12 * g1, m21 * g0 + m22 * g1⟩

/-- `Qform` restricted to a lattice with basis `b` is a binary quadratic form in the coordinates. -/
theorem Qform_coords (m11 m12 m21 m22 D : Int) (b : (Int × Int) × (Int × Int)) (w0 w1 : Int) :
    let A := Qform m11 m12 m21 m22 D b.1.1 b.1.2
    let C := Qform m11 m12 m21 m22 D b.2.1 b.2.2
    let B := Qform m11 m12 m21 m22 D (b.1.1 + b.2.1) (b.1.2 + b.2.2) - A - C
    Qform m11 m12 m21 m22 D (w0 * b.1.1 + w1 * b.2.1) (w0 * b.1.2 + w1 * b.2.2)
      = Qf A B C w0 w1 := by
  simp only [Qform, Qf, E.norm]; grind

/-- All lattice points with `D N(g) + N(J g) ≤ bound`, or `none` if the reduced
form is not positive definite (a run-time check, so it needs no proof). -/
def latticePoints (m11 m12 m21 m22 D H bound : Int) : Option (List (Int × Int)) :=
  let b := kernelBasis m11 m12 m21 m22 H
  let A := Qform m11 m12 m21 m22 D b.1.1 b.1.2
  let C := Qform m11 m12 m21 m22 D b.2.1 b.2.2
  let B := Qform m11 m12 m21 m22 D (b.1.1 + b.2.1) (b.1.2 + b.2.2) - A - C
  if 0 < A ∧ 0 < 4 * A * C - B ^ 2 then
    some ((enum A B C bound).map fun w => (w.1 * b.1.1 + w.2 * b.2.1, w.1 * b.1.2 + w.2 * b.2.2))
  else none

/-- **Completeness of a single lattice search.** If the run-time check passes, every lattice
point inside the ellipse is listed. -/
theorem latticePoints_complete (m11 m12 m21 m22 D H bound g0 g1 : Int) (hH : 0 < H)
    (L : List (Int × Int)) (hL : latticePoints m11 m12 m21 m22 D H bound = some L)
    (h1 : H ∣ m11 * g0 + m12 * g1) (h2 : H ∣ m21 * g0 + m22 * g1)
    (hq : Qform m11 m12 m21 m22 D g0 g1 ≤ bound) : (g0, g1) ∈ L := by
  unfold latticePoints at hL
  simp only at hL
  split at hL
  · rename_i hpd
    obtain ⟨hA, hD⟩ := hpd
    simp only [Option.some.injEq] at hL
    subst hL
    obtain ⟨w0, w1, e0, e1⟩ := kernelBasis_complete m11 m12 m21 m22 H g0 g1 hH h1 h2
    have hc := Qform_coords m11 m12 m21 m22 D (kernelBasis m11 m12 m21 m22 H) w0 w1
    simp only at hc
    rw [← e0, ← e1] at hc
    rw [hc] at hq
    rw [List.mem_map]
    exact ⟨(w0, w1), mem_enum hA hD hq, by simp [e0, e1]⟩
  · simp at hL

end Ta7
