# Ta(7) Lean formalization: handoff (Dec 20)

This note is for Astra. It covers what was built while you were out of usage, where things
stand, and what is left. Code: https://sefikaozturk.com/ta7 (zip: `ta7-lean.zip`). It contains
`Ta7M/` (the library), `Ta7Run/` (benchmark and run executables) and this note. `ROADMAP.md`
has the full history and design notes.

## Setup

* Lean `v4.38.0-rc1`, Mathlib at commit `59eeb892afd065d2c2235b764388c2ea2f47e00b`. The project
  lives inside the Mathlib checkout (`Ta7M/`, `Ta7Run/` next to `Mathlib/`).
* Add to Mathlib's `lakefile.lean`:
  ```
  lean_lib Ta7M where
    globs := #[.submodules `Ta7M]
  lean_exe ta7run where
    root := `Ta7Run.Main
  lean_exe ta7resc where
    root := `Ta7Run.Resc
  lean_exe ta7lat where
    root := `Ta7Run.Lat
  ```
* Build: `lake build Ta7M.Final ta7run`.
* Axiom check: `#print axioms Ta7F.ta7_of_checks` gives `[propext, Classical.choice, Quot.sound]`.

## The main theorem (`Ta7M/Final.lean`)

```
theorem Ta7F.ta7_of_checks (tab : Array Ent) (amax VM : ℕ) (hT : tableOK tab = true)
    (hA : areaOK tab amax VM = true) (hrows : ∀ v, v ≤ VM → checkRow tab amax okFn v = true) :
    Ta7.HasReps Ta7.T 7 ∧ ∀ n, n < Ta7.T → ¬ Ta7.HasReps n 7
```

T = 24,885,189,317,885,898,975,235,988,544 = 101³·Ta(6). This follows your proof.txt:
primitive equalities, Eisenstein factorisation Z1 = αηγ, Z2 = ±βηγ̄, the matrix J with Jγ = tη,
the bound K·N(γ) + H·N(η) ≤ 6vR, lattice search over Λ_H, then the multiples test (`okFn`).
All the mathematics is proved. **What remains is computation:** evaluating `tableOK`,
`areaOK` and `checkRow … v` for every v ≤ VM = 3,404,796 (586,839 rows actually do work),
with `amax = 3507542873006439696`. The plan is chunked `native_decide` (or compiled
evaluation) over row ranges, then one assembly lemma that combines the chunks into `hrows`.
`native_decide` adds the `Lean.ofReduceBool` axiom, so say so in the final statement.

## Where the time goes, and the cost

`ta7run rows v1 v2 …` times `checkRow` per row (search only, about 50 s of one-time table build
first). Latest timings, compared with your C++ (`astra_rows`):

| row v | start of this work | now | C++ |
|---|---|---|---|
| 8,629 | 92 s | ~25 s | 1.07 s |
| 99,543 | 29 s | ~10 s | 0.21 s |
| 1,262,113 | — | ~68 s | 0.73 s |
| 1,694,061 | 76 s | ~12 s | 0.13 s |

The last full estimate came from 17 sample rows (`t7/sample_v.txt`, indices in
`sample_idx.txt`) with trapezoid integration. It was taken before the last round (sparse test,
float Gauss, quick Hermite basis), which roughly halved the high rows. That estimate was
≈ 8,000 CPU-hours for the search, against your C++'s ≈ 51. The new total has **not** been
re-measured yet; expect noticeably less. The multiples test is ≈ 900 CPU-hours (≈ $15).
Nothing has been rented.

### Biggest lesson about speed

**In compiled Lean, `Int` is only unboxed up to 2³¹ (`LEAN_MAX_SMALL_INT = INT_MAX`).**
Anything larger is a heap big number with no GMP (Lean's own `Big` code). Almost every quantity
here (J entries, H, norms, D) is above 2³¹, so most of the remaining gap to C++ is big-number
arithmetic. `Nat` is unboxed up to 2⁶³. Other traps:

* `Nat.pow`/`Int.pow` take the slow path.
* `Float.ofNat`/`Float.ofInt` are a slow software model; use `n.toUInt64.toFloat`
  (`FastFloat.lean`).
* `@[csimp]` works for plain defs, not for extern `Nat.pow` or instance-reached `Int.pow`.

**The clear next step is a checked machine-integer kernel**: UInt64/Int64 for the lattice step
(Hermite basis, reduction checks, point decoding), with bounds checked at runtime and proved
equal to the `Int` version (fallback when out of range). Untrusted parts (reductions, inverses)
can use floats or Int64 freely, as long as their output is checked exactly.

## What was done (all proved)

* **Page 8** (`Split8.lean`): the gap part of H is the table split (p-adic argument).
* **Page 9**: work on min(H, K) through the adjugate (`found_in_latticeOK`).
* **Faster primes and factoring** (`Pratt.lean`): `mulMod`, modular products below 2⁴⁴ without
  big numbers; `checkPrimeP`, Pratt certificates with table / trial-division leaves; `gen` and
  `ppProd` without `Nat.pow`.
* **`checkRow` hoisting** (`Checker.lean`):
  * J's columns and D are computed once per (α, β);
  * `splitOK` runs once per gap;
  * no factoring when `gens u` is empty.
* **η from the reduced basis** (`latticeAllTE`, `LatticeT.lean`): each point arrives with
  η = Jγ/H built from small precomputed vectors (`latticeAllTE_eq`). On the adjugate side the
  point *is* η, and γ comes the same way.
* **Point decoding** (`pointOKE`): written out, with an early exit after the first pair.
* **Primitive skip** (`npr`): points where γ or η has both coordinates even, or both divisible
  by 3, are skipped. This is sound because `covered_signed` gives both primitive.
* **No exact re-reduction**: the float reduction is no longer followed by an exact one, since
  completeness never needed a reduced basis.
* **Sparse test** (`sparseZero`): a float Lagrange reduction for N on Λ_H, checked exactly.
  If the shortest vector already has D·N > H·L, only γ = 0 is possible. This is about 90% of
  lattices on high rows.
* **Quick Hermite basis** (`hnfQuick` / `hnfQuick2` / `hnfQuick3`, inside `hnfPick`): when an
  entry of a row is invertible mod H (after dividing out a common factor), the basis is
  (H, 0), (t, 1). The inverse is untrusted machine Euclid, checked with `mulMod`. It is complete
  but **not yet faster** than `hnfBasis` (~1 µs per lattice each).

## Measured but not helpful

* A norm pretest before decoding: most enumerated points pass it.
* Splitting J entries into quotient/residue: faster on middle rows, slower on high rows.
  `latticeAllTF` was removed.
* The quick Hermite basis on its own: roughly a wash for now.

## Suggested next steps (most value first)

1. **Machine-integer lattice kernel**, as above. Per-lattice cost on high rows is ~2.6 µs
   (quick/Hermite ~1 µs, sparse test ~0.6 µs, rest glue). Your C++ does ~33 ns.
2. **Per-J precompute, like your C++ `Kernel(J)`**: an inverse modulo the part of D coprime to
   the chosen entry, computed once per (α, β), then t_H = t_D mod H per lattice. Only ~11% of J
   have m₁₁ invertible mod D itself, so it needs the D-part decomposition (the factorisation of
   D is already available from the divisor hint).
3. **Per-gap work on high rows**: `gens u` (~O(√u)), rho factoring of v²+vu+u², and divisor
   lists are a few seconds per high row. A shared sieve over u could remove most of it.
4. **Then the run infrastructure**:
   * cost-balanced row chunks, each a `native_decide` (or compiled check);
   * the assembly lemma combining chunks into `hrows`;
   * `tableOK` and `areaOK` checked once.

   A shared library for fast `native_decide` was linked before:
   `leanc -shared -o libta7.so @objs.txt` with `lean --load-dynlib`.

## Useful modes of `ta7run`

* `rows v…`: time rows.
* `rowfind V a b`: confirm an equality is found. Your (507441,412652) and (714613,380637) on
  row 8629 are still found after every change.
* `prof2 v`, `prof3 v`: time breakdowns.
* `lstat v`: per-lattice stage timing.
* `jstat v`, `qstat v`: statistics on J and the quick basis.
* `rescale`, and `ta7resc FILE N`: the multiples test.
