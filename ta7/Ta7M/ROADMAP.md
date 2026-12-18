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

About 2,400 lines of Lean, all checked.

## Remaining
1. Glue: wire `normalize_*` into `projection_covered`, and connect to `latticePoints_complete`. This is mechanical.
2. ~~Page 4 and page 3~~ done.
3. Page 9–10: soundness of the pruning table. Plan: do not trust Astra's table. The checker
   rebuilds every rectangle's bounds with verified rational interval arithmetic (built on
   `sum_bounds` and `page4`), which costs seconds next to the search. Still to prove: interval
   bounds for z, Xᵢ, wᵢ (with the secant argument near the diagonal), the integer identity
   2KG = 3((v+u)Y_C + ΔY_B − vh) and its partner for HF, and the page 8 split B = gcd(H,Δ). Without it the checker is complete but far too slow.
4. Pages 16–18: rescaling (all multiples g³n below T).
5. The checker as one Lean function, its soundness theorem, then the compiled run in chunks on a rented server.

Speed of the verified lattice code, compiled: about 4 µs per lattice point, about 15× Astra's C++.
