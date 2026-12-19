/-!
# Complete enumeration of an integral ellipse (proof.txt, page 14, simplified)

For a positive definite form `Q(y₁,y₂) = A y₁² + B y₁ y₂ + C y₂²` (integers, `A > 0`,
`4AC - B² > 0`) and a bound `L`, `enum A B C L` lists every integer point with `Q ≤ L`.
`mem_enum` proves completeness. Fully proved, core Lean only.
-/
namespace Ta7

def Qf (A B C y1 y2 : Int) : Int := A * y1 ^ 2 + B * y1 * y2 + C * y2 ^ 2

theorem four_A_Q (A B C y1 y2 : Int) :
    4 * A * Qf A B C y1 y2 = (2 * A * y1 + B * y2) ^ 2 + (4 * A * C - B ^ 2) * y2 ^ 2 := by
  unfold Qf; grind

/-- `n.natAbs ≤ Nat.sqrt m` whenever `n² ≤ m`. -/
theorem natAbs_le_sqrt {n : Int} {m : Nat} (h : n ^ 2 ≤ (m : Int)) : n.natAbs ≤ Nat.sqrt m := by
  apply Classical.byContradiction
  intro hc
  have h1 : Nat.sqrt m + 1 ≤ n.natAbs := by omega
  have h2 := Nat.lt_succ_sqrt m
  have h3 : (Nat.sqrt m + 1) * (Nat.sqrt m + 1) ≤ n.natAbs * n.natAbs := Nat.mul_le_mul h1 h1
  have h4 : ((n.natAbs * n.natAbs : Nat) : Int) = n ^ 2 := by
    rw [← Int.natAbs_pow_two, Int.natCast_mul]; grind
  have : (m : Int) < n ^ 2 := by rw [← h4]; exact_mod_cast Nat.lt_of_lt_of_le h2 h3
  omega

/-- Integers in `[lo, hi]`. -/
def intRange (lo hi : Int) : List Int := (List.range (hi - lo + 1).toNat).map fun (i : Nat) => lo + (i : Int)

theorem mem_intRange {lo hi x : Int} (h1 : lo ≤ x) (h2 : x ≤ hi) : x ∈ intRange lo hi := by
  unfold intRange
  rw [List.mem_map]
  refine ⟨(x - lo).toNat, List.mem_range.mpr (by omega), by omega⟩

def yBound (A B C L : Int) : Nat := Nat.sqrt ((4 * A * L) / (4 * A * C - B ^ 2)).toNat

def xRow (A B C L y2 : Int) : List Int :=
  let s : Int := Nat.sqrt (4 * A * L - (4 * A * C - B ^ 2) * y2 ^ 2).toNat
  intRange (-((s + B * y2) / (2 * A))) ((s - B * y2) / (2 * A))

def yBoundF (A B C L : Int) : Nat := Nat.sqrt ((4 * A * L) / (4 * A * C - B * B)).toNat

@[csimp] theorem yBound_eq_F : @yBound = @yBoundF := by
  funext A B C L; simp only [yBound, yBoundF, Int.pow_succ, Int.pow_zero, Int.one_mul]

def xRowF (A B C L y2 : Int) : List Int :=
  let s : Int := Nat.sqrt (4 * A * L - (4 * A * C - B * B) * (y2 * y2)).toNat
  intRange (-((s + B * y2) / (2 * A))) ((s - B * y2) / (2 * A))

@[csimp] theorem xRow_eq_F : @xRow = @xRowF := by
  funext A B C L y2; simp only [xRow, xRowF, Int.pow_succ, Int.pow_zero, Int.one_mul]

/-- All integer points with `Q ≤ L` (possibly with a few extra; callers re-check `Q`). -/
def enum (A B C L : Int) : List (Int × Int) :=
  let Y : Int := yBound A B C L
  (intRange (-Y) Y).flatMap fun y2 => (xRow A B C L y2).map fun y1 => (y1, y2)

theorem mem_enum {A B C L y1 y2 : Int} (hA : 0 < A) (hD : 0 < 4 * A * C - B ^ 2)
    (hQ : Qf A B C y1 y2 ≤ L) : (y1, y2) ∈ enum A B C L := by
  have key := four_A_Q A B C y1 y2
  have hsq1 : 0 ≤ (2 * A * y1 + B * y2) ^ 2 := Int.sq_nonneg _
  have hmul : 4 * A * Qf A B C y1 y2 ≤ 4 * A * L := Int.mul_le_mul_of_nonneg_left hQ (by omega)
  -- bound on y2
  have hy2 : (4 * A * C - B ^ 2) * y2 ^ 2 ≤ 4 * A * L := by omega
  have hy2' : y2 ^ 2 ≤ (4 * A * L) / (4 * A * C - B ^ 2) := by
    rw [Int.le_ediv_iff_mul_le hD, Int.mul_comm]; exact hy2
  have hnn : 0 ≤ (4 * A * L) / (4 * A * C - B ^ 2) := by
    have : 0 ≤ y2 ^ 2 := Int.sq_nonneg _
    omega
  have hY : y2.natAbs ≤ yBound A B C L := by
    unfold yBound; apply natAbs_le_sqrt; rw [Int.toNat_of_nonneg hnn]; exact hy2'
  -- bound on y1
  have hR : (2 * A * y1 + B * y2) ^ 2 ≤ 4 * A * L - (4 * A * C - B ^ 2) * y2 ^ 2 := by omega
  have hRnn : 0 ≤ 4 * A * L - (4 * A * C - B ^ 2) * y2 ^ 2 := by omega
  have hs : (2 * A * y1 + B * y2).natAbs ≤
      Nat.sqrt (4 * A * L - (4 * A * C - B ^ 2) * y2 ^ 2).toNat := by
    apply natAbs_le_sqrt; rw [Int.toNat_of_nonneg hRnn]; exact hR
  unfold enum
  simp only [List.mem_flatMap, List.mem_map]
  refine ⟨y2, mem_intRange (by omega) (by omega), y1, ?_, rfl⟩
  unfold xRow
  simp only
  generalize hsdef : ((Nat.sqrt (4 * A * L - (4 * A * C - B ^ 2) * y2 ^ 2).toNat : Nat) : Int) = s
  have hs' : (2 * A * y1 + B * y2).natAbs ≤ s.toNat := by rw [← hsdef]; simpa using hs
  have hspos : 0 ≤ s := by rw [← hsdef]; exact Int.natCast_nonneg _
  have h2A : 0 < 2 * A := by omega
  have habs1 : 2 * A * y1 + B * y2 ≤ s := by omega
  have habs2 : -s ≤ 2 * A * y1 + B * y2 := by omega
  apply mem_intRange
  · -- -((s + B y2)/(2A)) ≤ y1  ⟸  2A * (-y1) ≤ s + B y2
    have : -y1 ≤ (s + B * y2) / (2 * A) := by
      rw [Int.le_ediv_iff_mul_le h2A]; grind
    omega
  · rw [Int.le_ediv_iff_mul_le h2A]; grind

end Ta7
