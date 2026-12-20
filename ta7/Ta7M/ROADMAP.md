# Lean proof of Ta(7) = 24,885,189,317,885,898,975,235,988,544: status

Lean 4.38.0-rc1 with Mathlib (master, Dec 18 2026). Put the `Ta7M` folder inside a Mathlib checkout, add
`lean_lib Ta7M where globs := #[.submodules `Ta7M]` to Mathlib's lakefile, and run `lake build Ta7M`.
Every theorem listed uses only the standard axioms [propext, Classical.choice, Quot.sound].
No `sorry`, no `native_decide`.

## Proved

### Top level (Core/Basic.lean, Core/Reduction.lean)
- `T_has_seven`: T has 7 distinct representations (kernel-checked).
- `pigeonhole`, `prim_of_pair`, **`ta7_of_search`**: if `SearchClaim` holds, then Ta(7) = T.

### Algebra of the method (proof.txt pages 3–8)
- `sum_lt_of_eq`, `three_dvd_h`, `product_identity` (page 3).
- Arithmetic of ℤ[ρ]: Euclidean division, Bézout, Euclid's lemma (EisArith.lean).
- Rational primes in ℤ[ρ]: the gcd with a split prime has norm p; 3 ramifies (EisPrimes.lean); primes ≡ 2 mod 3 are inert (EisInert.lean).
- **`extract`** (page 5): Z₁ has a divisor of norm exactly v.
- **`decompose`** (page 6): Z₁ = αηγ, Z₂ = βηγ̄ with N α = v, N β = u, η and γ primitive.
- **`normalize_alpha`, `normalize_beta`**: α can be taken in the 30° sector and β in the sector up to sign, after reorienting the pairs. This justifies the search's choice of generators.
- `ident_minus`, `ident_plus`, `Je_det` (page 7): the norm identities and det J = −3(v³−u³).
- **`lattice_coverage`** (pages 6–7): γ lies in the kernel lattice of J mod H = |t| with H | 3(v³−u³), and K N(γ) + H N(η) = 3v|P₁|.
- **`projection_covered`**: any primitive signed equality with sums (Au, Av), coprime u < v and |x−y| ≤ 2R is found by the lattice search, with ellipse value ≤ 6vR.
- **`proj_facts`**: all three projections of a primitive equality a³+b³=c³+d³ satisfy those hypotheses.

### Enumeration (pages 12–14, simplified)
- `congBasis_complete`, `kernelBasis_complete`: the computed basis spans the kernel lattice.
- `mem_enum`: the ellipse enumeration lists every point with Q ≤ L.
- **`latticePoints_complete`**: if the run-time positivity check passes, the single-lattice search misses nothing.

- **`covered_normalized`** (Cover2.lean): every primitive signed equality is found from a sector α, a sector β up to sign, the right orientation of each pair and a lattice point γ.
- **`found_in_latticePoints`**: that γ is in the output of the verified function `latticePoints`.
  → The whole coverage chain for one projection is formal.
- **`gcd_product`** (GcdProduct.lean, page 3): A₀A₁A₂ = h, proved prime by prime. A strengthened version of the paper's argument: a prime dividing h, Φ and two of the factors would divide all four roots.
- **`v_product`** (page 3): v₀v₁v₂ = a² + ah + h²/3.
- **`triple_of_rep`, `rep_of_triple`, `triple_injective`** (Rescale.lean, page 16): representations of n·k³ ↔ reduced triples with λ ∣ k.
- **`mem_closure`, `closure_witness`** (page 18): the checker's lcm closure contains, for any multiplier k ≤ K₀ with seven representations, a divisor of k that already has all seven.

- **`page4`** (Choose.lean, page 4): every primitive equality has a projection whose score
  `v(13v+250Δ)` is minimal, and for it `score³·h² ≤ Π Yⱼ(13Yⱼ+250h)` and
  `score·Aⱼ² ≤ Yⱼ(13Yⱼ+250h)` for each j. Integer form of both inequalities on page 4, via the
  exact identity `score₀score₁score₂·h² = Π Yⱼ(13Yⱼ+250h)`.
- **`sum_bounds`** (Bracket.lean, page 10): a rational bound on a pair's normalized difference
  plus a rational point on the right side of `S³+3St² = 4` bounds its normalized sum. Pure
  integer inequalities, no cube roots. This is the primitive the verified table builder uses.

- **`table_sound`** (Table.lean, pages 9–10): the bound table is no longer trusted. `tableOK tab`
  rebuilds the page-4 bounds on all 49,536 rectangles with exact rational arithmetic
  (RectReal.lean: brackets for S from the curve alone, intervals for z, Xⱼ, wⱼ, and an exact
  algebraic secant identity `z(x₁²+x₁x₂+x₂²+3y₁²) = 3x₂(y₁+y₂)(y₂−y₁)` for the diagonal), and
  checks that the table dominates them. Soundness: every primitive equality below T with both
  pairs in one sixth has a minimizing projection that passes `admissible`. `tableOK buildTable`
  evaluates to `true` (about 6 minutes in the Lean interpreter). Resulting limits:
  v ≤ 3,404,796 and Δ ≤ 1,242,417 (Astra's table: 3,402,778 and 1,252,474).
- Cells.lean: the sixth of a pair is its 1/768 cell divided by 128; cells bracket t exactly.

- **`checkPrime_sound`** (Pratt.lean): verified primality for the factorizations needed later.
  Factors come from untrusted Pollard rho; each claimed prime is proved prime by a Pratt
  certificate generated on the fly and checked against Mathlib's `lucas_primality`.

- **`sieve_complete`** (SieveMath.lean, page 13): for coprime u, v, every prime p ≠ 3 dividing
  v²+vu+u² is ≡ 1 mod 3, and u lies in one of the two residue classes ωv, (−1−ω)v the sieve
  marks. This is the mathematical core of the per-row factorization of M.

- **`mem_gens`** (Gens.lean, page 12): the generator list of a norm is complete.

- **`square_points`** (Square.lean, page 14): from a Lagrange-reduced basis (computed by
  untrusted code, three integer conditions checked), a small square with `2ℓ² < H` holds only
  multiples of the first basis vector. If that vector is outside the square, the square is
  empty. This gives a constant-time emptiness test after reduction, replacing enumeration.

- **`latticePointsR_complete`** (LatticeR.lean, pages 13–14): the lattice search now enumerates in
  a Lagrange-reduced basis. Untrusted code reduces; only a determinant ±1 is checked. Measured
  in the Lean interpreter on row v = 516, u = 511 (all 2·d(D) lattices, 3,751,108 points):
  47.4 s with the raw basis vs 2.6 s reduced, **18× faster**, same output.

- **`search_sound`** (Checker.lean, CheckerSound.lean): **the whole search is verified.**
  `checkRow` runs one row: gaps up to the table's area bound, the admissibility split,
  all sector generators and signs, every divisor H of 3(v³−u³) (Divisors.lean: untrusted
  factoring, Pratt-certified primes, `mem_divisorsOf` completeness), the reduced lattice search,
  and decoding each point to four absolute values. Theorem: if `tableOK`, `areaOK` and every row
  up to VM pass, then `ok a b c d = true` for every primitive equality below T whose pairs
  share a sixth. Tested on row v = 8629: the pipeline finds Astra's equalities
  (507441, 412652, 500382, 422921) and (714613, 380637, 702175, 419595).

- **Rescaling (pages 16–18), complete.** RescaleNT.lean (`sum_form`: s = tα³/δ with t ∣ 3n, by a
  prime-by-prime argument), RescaleEnum.lean (`mem_triples`: every reduced triple x³+y³ = nλ³
  with λ ≤ K₀ is enumerated; `tripleTest_complete`), RescaleCount.lean (`count_sound`: with a
  complete triple list, the lcm-closure count rules out seven representations of every g³n).
  Tested on Boyer's paths: for the primitive sums scaled by 7³, 14³ and 2121³, `rescaleOKL T n`
  is `true` (nothing below T) and `rescaleOKL (T+1) n` is `false` (it finds T's seven pairs).
- **`ta7_of_checks`** (Final.lean): **the whole proof is reduced to three Boolean checks.**
  `tableOK tab = true`, `areaOK tab amax VM = true` and `∀ v ≤ VM, checkRow tab amax okFn v = true`
  imply `HasReps T 7 ∧ ∀ n < T, ¬HasReps n 7`, i.e. Ta(7) = T. Axioms: propext, Classical.choice,
  Quot.sound. No sorry anywhere.

**Speed status (Dec 19, compiled `ta7run`, row v = 8629):** verified search 521 s vs Astra's C++
1.1 s. Profile: 825,100 lattices (Astra 268,130), 213 M points (Astra 30.9 M); lattice setup
65 s; per-point decode ~1.9 µs (Astra ~36 ns). Points whose roots exceed R are now rejected
before the 24 orderings (397 s). A norm pre-filter (v·N(η)·N(γ) ≤ 3R²) was tried and removed:
nearly all of the 213 M points pass it, so they are not large-root junk. The gap is structural.
Astra's `work()` (conics.hpp) differs in four ways, all to be formalized:
(a) k = 3 when 3 ∣ Δ (J/3, D/9, bound 2vR instead of 6vR);
(b) page 8: H = m·b, K = t·c with (b,c) a table-admissible split of Δ and m·t = M, instead of
every divisor of D;
(c) page 9 caps per bucket: K ≤ L_G, H ≤ L_F, G ≤ L_G/K, F ≤ L_F/H, P ≤ L_P;
(d) orientation: enumerate γ (lattice mod H) or η (adjugate lattice mod K), whichever side is
smaller.
Astra on row 8629: 268,130 lattices, 30.9 M points, 1.1 s.
Done so far (Dec 19): one sorted call per point instead of 24 orderings (`sort_mem`), and J from
precomputed columns (`Jlin_eq`). Row 8629: points 461 s → 148 s, total 521 s → 216 s. A list-free enumeration
(LatticeFast.lean, proved equal) gave no further gain: the remaining ~1 µs per point is the
enumeration and decoding itself. Next gains must come from fewer points: k = 3, page 8, page 9.

**One sign is enough — DONE (Dec 19).** SignChoice.lean (`sign_fix`, `prescribed_ok`) and
`covered_signed` (Cover2.lean): every primitive equality is covered with the single sign
`sgnOf u v α β`. The checker no longer loops over signs. Row 8629: 412,550 lattices (was
825,100), 129 s (was 214 s). The test equalities of row 8629 are still found.

**Analysis of k = 3 (page 7), Dec 19.** Dividing J by 3 does not by itself remove any point:
D'N(γ)+N(J'γ) ≤ H'·2vR is the same ellipse as DN(γ)+N(Jγ) ≤ H·6vR with H = 3H'. The real
saving is the sign. Since π̄ = −π for π = 2ρ−1, moving a factor π between η and γ keeps
Z₁ = αηγ and flips the sign s on β. For k = 1 the trace argument forces π ∣ ηγ, so s = +1 always
works. For k = 3 the sign is the one with Tr α ≡ Tr β (mod 3), and only H divisible by 3 occur.
This halves the lattices everywhere, and more for 3 ∣ Δ. Plan: a lemma `flip_pi` (decomposition
with π ∣ γ or π ∣ η ↦ one with −s, still primitive), then `covered_signed` (s = +1 for k = 1,
s = prescribed for k = 3), then drop the sign loop in `checkRow`.

Proof plan (written Dec 19, to execute next):
* Facts in ℤ[ρ] with π = 2ρ−1: Z ≡ a−b (mod π) for Z = a+bρ; π ∣ Z ⟺ 3 ∣ Tr Z = 2a+b
  ⟺ 3 ∣ N(Z); Tr(pairE x y) = x+y; γ̄ ≡ γ (mod π); quotient by π: Z/π = −Zπ/3.
* Where to insert: in `covered_normalized` (Cover2.lean) after `normalize_beta` gives
  (s, β₂, η₂, γ₂) with Z₁ = α₁η₂γ₂, Z₂ = (sβ₂)η₂γ̄₂ and η₂, γ₂ primitive; `lattice_part`
  accepts any such decomposition.
* Not both π ∣ η₂ and π ∣ γ₂ (else 3 ∣ Z₁, Z₂, contradicting `hprim`).
* Flip (FlipPi.lean): if π ∣ γ₂, use (πη₂, γ₂/π) with −s; if π ∣ η₂, use (η₂/π, πγ₂). The new
  pair stays primitive: a prime p ∣ πη₂ gives p ∣ 3η₂, and p = 3 would force π ∣ η₂.
* k = 1 (3 ∤ Δ): x³+y³ = z³+w³ gives 3 ∣ h = AΔ, so 3 ∣ A and 3 divides both traces Au, Av, so
  π ∣ Z₁, Z₂. u ≢ v (mod 3) and norms are 0 or 1 mod 3, so one of α, β is prime to π, which
  forces π ∣ η₂γ₂. Flip if s = −1, giving s = +1.
* k = 3 (3 ∣ Δ): u ≡ v ≢ 0 (mod 3), so π ∤ α, β. If π ∤ η₂γ₂: Z₁ ≡ −Au, Z₂ ≡ −Av (mod π),
  3 ∤ A, and α ≡ sβ (mod π), i.e. Tr α ≡ s·Tr β (mod 3). If π ∣ η₂γ₂: flip to that sign.
* Checker: s := 1 if 3 ∤ Δ, else the s with Tr α ≡ s Tr β (mod 3). Multiples test: 6–126 ms per equality vs 7 µs; next is
the page-17 local rule.

**What remains is computation.** Evaluate the row checks (compiled), split into chunks.
Before that, speed up the untrusted parts: factor 3n from its known pieces (a+b, a²−ab+b²),
factor D = 3Δ·M with a per-row sieve, and prune the t, α loops of the rescaling (page 17 rule).

About 5,000 lines of Lean, all checked.

## Page 8 split: done (Dec 19, late night)

`Split8.lean` (proved): `split_val` (the p-adic argument), `je_three` (3 ∣ Jγ when 3 ∣ Δ with the
prescribed sign), `split_core` (B = gcd(H/k, Δ) in the setting of `covered_signed`), `sgn_rr`.
`CheckerSound.cross_split`: the two cross sums are divisible by the table's two gcds.
The checker now skips every H whose gap part is not an admissible split (`splitOK`), and when
3 ∣ Δ every H not divisible by 3. Axioms unchanged.

Lattice counts now match the C++: v = 1,694,061: 9.4M → 3.37M (C++ 3.18M); v = 538,707:
34.3M → 13.2M (C++ 13.5M). Row times: v = 1,694,061: 154 s → 76 s; v = 99,543: 29 s;
v = 8,629: 92 s. Astra's two equalities in row 8,629 are still found.

## Small-number lattice step (Dec 19, night)

`LatticeT.lean` (proved): a Hermite basis of {γ : H ∣ Jγ} with entries ≤ H (`congStep`,
`hnfBasis`, modular inverse checked at run time), reduction and enumeration with the form
F = K·N(γ) + H·N(η) = Qform/H (`qform_split`), so numbers stay near L = 6vR instead of H·L.
`latticeAllT_complete` has the same statement as before; the checker uses it. Result: ~1.5×.
Row v = 1,694,061: 237 s → 154 s. Same answers on all test lattices.

Lattice counts, ours vs C++: v = 1,694,061: 9.4M vs 3.2M; v = 538,707: 34.3M vs 13.5M;
v = 8,629: 0.41M vs 0.27M. Per lattice ~16 µs vs ~45 ns.

What remains for an affordable run (both needed):
1. Page 8 split: B = gcd(H/k, Δ), C = gcd(K/k, Δ) with (B, C) the table's split. Our proved
   identities `ident_minus`/`ident_plus` give 3(vP − uQ) = −2tF and 3(vP + uQ) = −2KG; what is
   missing is B·C = Δ for the cross-sum gcds and the p-adic argument of page 8. Then only H whose
   gap part is admissible are tried, and only multiples of 3 when 3 ∣ Δ (≈3× fewer lattices).
2. A 64-bit lattice kernel (Int64 with checked bounds, falling back to the Int version), for
   another ~10×.

## Search cost cuts (Dec 20)

All proved; axioms still propext, Classical.choice, Quot.sound. Search-only row times
(v = 1,694,061 / 99,543 / 8,629): 76 / 29 / 92 s after page 8 → **25.4 / 12.5 / 27.8 s** now.
* Page 9 orientation: work on min(H, K) through the adjugate (`found_in_latticeOK`).
* `mulMod`: modular products below 2⁴⁴ without big numbers (Miller–Rabin, rho, Pratt).
* `checkPrimeP`: Pratt certificates whose small primes use the table / trial division.
* `gen`, `ppProd` without `Nat.pow` (`csimp`).
* `J`'s columns and `D` computed once per (α, β) instead of once per H; the split test once
  per gap instead of once per (α, β, H); no factoring when u is not a norm (`gens u` empty).
* `latticeAllTE`: each lattice point comes with η = Jγ/H formed from the reduced basis (small
  numbers, no big product or division), proved equal to `latticeAllT` (`latticeAllTE_eq`).
  On the adjugate side the point *is* η and γ = −adj(J)η/K comes the same way.
* `pointOKE`: the decoding written out, stopping after the first pair when it is too large.
* `npr`: points with γ or η visibly not primitive (both coordinates even, or both divisible
  by 3) are skipped; a primitive equality has both primitive (`covered_signed`).
* The floating-point reduction is no longer followed by an exact one: completeness never
  needed a reduced basis (only the shortcut checks reducedness itself).

**Cost estimate (17 sample rows spread over all 586,839, trapezoid rule):** Astra's C++ ≈ 51
CPU-hours; this verified checker ≈ **8,000 CPU-hours** (ratio ≈ 155; 12× on low rows, up to
250× on the highest). At spot prices of about $0.012–0.016 per vCPU-hour that is about
$100–130 for the search, plus about $15 for the multiples test. Before today's changes the
same sample gives about 2.3× more. High rows are now dominated by per-gap work (gens, factoring
v²+vu+u², divisor lists) and per-lattice overhead (Hermite basis, exact form).

## Search speed, measured honestly (Dec 19, evening)

Changes today, all proved: `gens` in O(√v) steps; `gens v` and the divisor list hoisted out of the
inner loops; `bucketOK` tested before the split loop; `latticeAllS` with a proved shortcut when the
reduced form's minimum already exceeds the bound (`reduced_min`); untrusted floating-point lattice
reduction finished by an exact integer one; fast Bézout coefficients checked at run time
(`bezoutC`); `csimp` replacements for `E.norm`, `enumAll`, `Nat.sqrt` (proved equal).

Measured per-lattice cost: 15–75 µs (the C++ does ~45 ns). The Lean runtime in this toolchain does
big-integer arithmetic in Lean code (no GMP), so every number above 2⁶³ is slow, and the lattice
step meets such numbers constantly (Qform values ~10³⁰). Row v = 1,694,061: 237 s here vs 0.13 s in
C++. With ~5·10¹² lattices over all rows, this is far too slow to run.

The way forward is a lattice kernel that stays in 64-bit integers: work with (γ, η) pairs and the
form K·N(γ) + H·N(η) ≤ L (all terms ≤ 10¹⁶ on the relevant vectors), Euclid on the Hermite form
(h, t) for the sparse case (Astra's `find_short`, whose correctness is the two-vector lemma
"basis P, Q with 0 ≤ Q.x ≤ r < P.x, |Q.y| > r, P.y·Q.y ≤ 0, |P.y| + |Q.y| > r ⇒ no nonzero point in
the box"), and the box/ellipse enumeration otherwise. Multiples test: ~0.2–0.9 ms per equality,
fine as it is.

## Multiples test speed-up (Dec 19)

All proved, axioms still propext, Classical.choice, Quot.sound:
* `local_rule` (p ≠ 3) and `local_rule3` (p = 3): the exponent of each prime in t is restricted.
* `genR` / `mem_genR`: only permitted t in [X₀/K₀², 3Y₀K₀] are generated, with pruning.
* `beta_mod6`: β ≡ 1 (mod 6), so the β loop steps by 6.
* `preOK_of`: a square test modulo 623,645 = 5·11·17·23·29 runs before the exact test.
* `icbrt` now starts from a floating-point guess (untrusted; every use is checked).

Later the same day: β loop and α loops without intermediate lists (`Scan.lean`), a second square
test modulo 41·47·53·59, separate α loops for δ = 1 and δ = 3, a prime table below 2¹⁷ with trial
division below 2³⁴ (`checkPrimeF`), and an untrusted factor hint from a + b, (c + d)/A and the rest.

Compiled timings per equality: row 10: 0.93 ms; row 100: 0.26 ms; row 2000 (v = 8629): 50 ms → 0.30 ms;
row 10000: 0.17 ms; row 100000: 6 ms → 0.23 ms. About 1e10 equalities in total, so the multiples
test is now roughly 900 CPU-hours.
The Boyer paths still give "no multiple below T" and find the seven pairs at T.
Next: cheaper factoring and prime certificates (now most of the cost on high rows), and the
search caps of pages 8–9.

## Remaining (plan, Dec 18)

**A. Search checker** — DONE (`search_sound`); remaining work there is speed (row sieve for M, compiled run) (`checkRow tab v : Bool`, one row of 586,839, executed compiled):
1. Generators: all `r ≥ s ≥ 0` with `r²+rs+s² = v` (bounded loop; completeness is a simple lemma).
2. For each `u` with `1 ≤ v−u ≤ Δmax(v)`, `gcd(u,v) = 1`, `u` a norm: skip unless some split
   `B·C = v−u` passes `admissible` (sound by `table_sound`; Δ factored by a verified
   smallest-prime-factor table up to 1.25·10⁶).
3. Divisors H of `D = 3(v³−u³)`: factor `M = v²+vu+u²` with a per-row sieve over u. Only
   primes `p ≡ 1 (mod 3)` up to `√(3v²)` can divide it, and its roots in u are `ωv` and `ω²v`
   mod p. A cofactor left after sieving is below `p_max²`, so it is 1 or prime. To prove:
   the sieve misses no prime (at most two roots mod p, from Mathlib's `ZMod` polynomial facts).
4. For each sector `α`, `β` (both signs) and `H`, run the verified `latticePoints` with bound
   `6vR`, decode γ to (x,y,z,w) as on page 15, and keep the primitive equalities that lie in a
   shared sixth and whose minimizing projection is this row. Soundness: `covered_normalized`
   + `found_in_latticePoints` + `table_sound` give that every such equality is emitted.
5. Each emitted equality goes through the rescaling test (B).

**B. Rescaling test — design (next).** Need `rescaleOK a b c d : Bool` with
`IsPrimEq a b c d → n < T → rescaleOK = true → ∀ g, g³n < T → ¬HasReps (g³n) 7`, then
`ok := !(IsPrimEq ∧ n<T) || rescaleOK` and `SearchClaim` follows from `search_sound`.
Plan: enumerate reduced triples x³+y³ = nλ³ (λ ≤ K₀) via s = x+y = t·α³/δ, then use the proved
closure lemmas (Rescale.lean). Completeness argument (valuations, only what is needed):
for a reduced triple put α = ∏_{p∣λ, p∣s} p^{v_p(λ)}, β = λ/α (coprime to s). At p ∣ α the
pair is p-coprime so v_p(Q) ≤ [p=3], hence v_p(s) ≥ 3v_p(λ) − [p=3]; with δ = 3 if 3 ∣ α
(else 1), t = δs/α³ is an integer dividing 3n·(…); bounds X₀λ ≤ s ≤ Y₀λ give the α, β ranges;
the discriminant 4(nλ³/s) − s² = 3(x−y)² recovers the pair. Factor n as (a+b)(a²−ab+b²)
(both < 2⁶⁴) with `factorList` + `checkPrime`. Efficiency target: Astra's exact local rule
(page 17) cuts the t list; start with the relaxed rule (t ∣ 3n) and measure.

**Old note on B** (pages 16–18): factor `s₀ = a+b`, `s₁/m`, `W` (all < 2⁶³) with
`factorList` and certify every prime with `checkPrime`. Enumerate the reduced triples
`x³+y³ = nλ³`, `λ ≤ K₀`, by the divisor rule, then run the lcm closure (`mem_closure` is
already proved). To prove: completeness of the divisor rule (the local rule at each prime).

**C. Assembly**: `SearchClaim` from (A)+(B) for all rows; `ta7_of_search` then gives Ta(7) = T.
Run in chunks with `native_decide` (one theorem per chunk, compiled with
`precompileModules`) on a rented many-core machine.

**Benchmark (Dec 18, Astra's C++ on this machine, one core).** Row index → equalities found,
search time, multiples-test time: 50 → 5.9M, 8.4 s, 40.3 s; 500 → 588k, 1.2 s, 4.6 s;
2,000 → 538k, 1.4 s, 3.7 s; 10,000 → 183k, 1.4 s, 1.2 s; 30,000 → 28k, 0.55 s, 0.15 s;
100,000 → 2.3k, 0.57 s, 0.01 s; 300,000 → 32, 0.14 s, 0 s. About half the equalities have
K₀ = 1 (no rescaling beyond n itself). The multiples test costs about 7 µs per equality.
Integrated over all 586,839 rows: about 1·10¹⁰ equalities, about 55 CPU-hours of search and
20 of multiples tests, so **about 75 CPU-hours in C++**. A verified checker at 3–15× C++
speed then needs about 250–1,100 CPU-hours: a few hours to about 6 hours on a 192-core machine.

**Where the points come from.** For small rows nearly all lattice points come from H = 1,
where the bound N(γ) ≤ 6vR/D still allows millions of γ, and most of them decode to genuine
equalities with small roots: Astra's row 50 visits 5.9 million equalities. So the work is close
to proportional to the number of equalities, about 10¹⁰ in all. A verified per-point cost of
about 1 µs compiled gives roughly 30 CPU-hours of enumeration, and the multiples test then
dominates. Page 8–9 caps would trim the useless points of the larger rows.

**Older cost model** (from Astra's logs, Mac part of the run alone: ~1.3·10¹² lattice tests,
~5·10⁹ emitted equalities, ~1.3·10¹¹ denominator tests). The verified code is about 15×
slower than C++. The estimate is 2,000–6,000 CPU-hours, i.e. one or two days on a 192-core
spot instance (roughly $100–300). Speed-ups that would need more proofs: the per-H split
B = gcd(H,Δ) (page 8) and the separate KG, HF limits (page 9).

## Earlier list (superseded)
1. Glue: wire `normalize_*` into `projection_covered`, and connect to `latticePoints_complete`. This is mechanical.
2. ~~Page 4 and page 3~~ done.
3. ~~Pages 9–10 main table~~ done (`table_sound`). Optional, for speed only: the separate
   ellipse limits on KG and HF (page 9) and the split B = gcd(H,Δ) (page 8). Without it the checker is complete but far too slow.
4. Pages 16–18: rescaling (all multiples g³n below T).
5. The checker as one Lean function, its soundness theorem, then the compiled run in chunks on a rented server.

Speed of the verified lattice code, compiled: about 4 µs per lattice point, about 15× Astra's C++.
