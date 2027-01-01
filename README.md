# Open conjectures resolved, and partial results, in Lean 4

This repository contains standalone Lean 4 files: six complete resolutions of conjectures
from 2012–2013 papers (two universal proofs, four counterexamples), plus one formalized
partial theorem toward a 2026 open problem on additive subtraction games.

Every file is **pure Lean 4.14.0**: no Mathlib, no external dependencies, no `sorry`,
no custom axioms. Each file compiles on its own with `lean <file>`.

- Files 1–5 use no `native_decide`; `#print axioms` reports only Lean's standard axioms
  (`propext`, `Classical.choice`, `Quot.sound`).
- File 6 (`DisproofHanusaNath.lean`) uses `native_decide` for its finite counts, so its
  theorems depend on `Lean.ofReduceBool` (compiler-trusted evaluation). The same counts are
  independently verified by brute force in `hanusa_nath_counterexample.py`.

| # | Paper | Conjecture | Result | File | Main theorem(s) |
|---|-------|-----------|--------|------|-----------------|
| 1 | Ehrenborg–Readdy, *Bruhat and balanced graphs*, [arXiv:1304.1169](https://arxiv.org/abs/1304.1169) (*Ann. Comb.* 24, 2020) | The **cd**-index of a bounded labeled acyclic digraph with a balanced linear edge labeling is non-negative | **Disproved** (8 vertices, 12 edges; cd-index `2c² − d`) | [`Disproof1304_1169.lean`](Disproof1304_1169.lean) | `disproof_ehrenborg_readdy_2013_conjecture` |
| 2 | Chen–Fan–Guo–Zhong, *A Class of Kazhdan–Lusztig R-Polynomials and q-Fibonacci Numbers*, [arXiv:1312.2170](https://arxiv.org/abs/1312.2170) | For all `n ≥ 2` and all `σ ≤ τ ≤ 3 4 ⋯ n 1 2` in `Sₙ`, the Kazhdan–Lusztig `R̃`-polynomial `R̃_{σ,τ}(q)` is a power of `q` times a product of `q`-Fibonacci polynomials | **Proved** for all `n ≥ 2` | [`Proof1312_2170.lean`](Proof1312_2170.lean) | `chen_fan_guo_zhong_2013_conjecture` |
| 3 | Mazzuoccolo, *On the excessive [m]-index of a tree*, [arXiv:1301.1521](https://arxiv.org/abs/1301.1521) (*Discrete Appl. Math.* 162, 2014) | Conjecture 2: an exact formula for the excessive `[4]`-index `χ'_{[4]}(G)` in terms of `χ'(G)`, `|E(G)|/4`, and `t`-splitting-set bounds | **Disproved** (9 vertices, 20 edges; `χ'_{[4]}(G) = 8`, every RHS term `≤ 7`) | [`Disproof1301_1521.lean`](Disproof1301_1521.lean) | `disproof_mazzuoccolo_2013_conjecture2`, `not_mazzuoccolo_conjecture2` |
| 4 | Wagner, *Cops and Robbers on diameter two graphs*, [arXiv:1312.7555](https://arxiv.org/abs/1312.7555) (*Discrete Math.* 338, 2015) | For every diameter-2 graph, the standard cop number equals the teleporting cop number: `c(G) = c_T(G)` | **Disproved** (`Ci(20; {3,5,7,8})`: diameter 2, `c_T = 2`, `c ≥ 3`) | [`Disproof1312_7555.lean`](Disproof1312_7555.lean) | `disproof_wagner_2013_conjecture`, `not_wagner_telepisnormal` |
| 5 | Ballantine–Orellana, *On the Schur-positivity of differences of products of Schur functions*, [arXiv:1310.2930](https://arxiv.org/abs/1310.2930) (*Electron. J. Combin.* 21(3), 2014, #P3.46) | Lex-minimality of `η₀ = rowSort(β, β ∩ β')` in `s_{β'} s_{β^c}` (multiplicity `0` for `η <_{lex} η₀`, multiplicity `1` at `(η₀^c + η₀', ∅)`) and non-covering of type-1 partitions by `(β, 1)` | **Proved** for all partitions `β` (8,249 lines) | [`Proof1310_2930.lean`](Proof1310_2930.lean) | `ballantine_orellana_lex_minimality`, `type1_not_covered_by_add_col1` |
| 6 | Hanusa–Nath, *The number of self-conjugate core partitions*, [arXiv:1201.6629](https://arxiv.org/abs/1201.6629) (*J. Number Theory* 133, 2013) | Even Conjecture 1.1: `sc_{2t+2}(n) > sc_{2t}(n)` for `n ≥ 20`, `6 ≤ 2t ≤ 2⌊n/4⌋−4`. Odd Conjecture 1.2: `sc_{2t+3}(n) > sc_{2t+1}(n)` for `n ≥ 56`, `9 ≤ 2t+1 ≤ n−17` | **Both disproved** by boundary equalities: `sc_10(40) = sc_12(40) = 16`; `sc_39(57) = sc_41(57) = 163` (indeed `sc_{n−18}(n) = sc_{n−16}(n)` for every odd `n ≥ 57`) | [`DisproofHanusaNath.lean`](DisproofHanusaNath.lean) | `hanusa_nath_even_false`, `hanusa_nath_odd_false`, `hanusa_nath_conjectures_false` |
| 7 | Bhagat–Larsson–Manabe–Yamashita, *Additive sink subtraction*, [arXiv:2601.18715](https://arxiv.org/abs/2601.18715); Larsson–Manabe, [arXiv:2603.10414](https://arxiv.org/abs/2603.10414); OpenProblems `MATH-CO-COMB-0189` | For `S(m,δ) = {m, m+δ, 2m+δ}`, is the wall nimber purely periodic from `0` with period `p(6m,δ)` and dual to the sink nimber? | **Partial:** proved for `δ = d ≤ m`: period `3m+d`, period word `0^m 1^m 2^m 3^d`; verified computationally for all `m ≤ 250`, `δ ≤ 500` (0 failures) | [`SubgameLinear.lean`](SubgameLinear.lean) | `wall_linear_formula`, `wall_linear_period`, `wall_linear_blocks` |

Each Lean file opens with the conjecture as stated in the source paper and describes how the
formal definitions in that file match the paper's definitions.

## Summary of the results

### 1. Ehrenborg–Readdy cd-index conjecture — disproved

`Disproof1304_1169.lean` exhibits `G_B3`: the Hasse diagram of the Boolean lattice `B₃`, with
vertices `0, 1, 2, 3, 4, 5, 6, 7` and a labeling by `12` pairwise distinct integers. It proves
that `G_B3` is acyclic, simple, bounded, has distinct labels, is balanced, and has cd-index
`2c² − d`. It then proves the negation: every cd-polynomial with the same ab-expansion has
coefficient `-1` on `d`, so in particular no non-negative cd-polynomial represents the index.

### 2. Chen–Fan–Guo–Zhong `q`-Fibonacci conjecture — proved

`Proof1312_2170.lean` develops polynomials over `ℤ`, the `q`-Fibonacci polynomials `P_m(q)`,
permutations with Bruhat order, Coxeter length, and Kazhdan–Lusztig `R̃`-polynomials defined by
the standard recurrence (with a proof that the definition is independent of the chosen
descent). The induction is carried out on the larger Bruhat-closed class
`Wₙ = { τ ∈ Sₙ : ∀ i, τ(i) ≤ i + 2 }`, which contains `[e, 3 4 ⋯ n 1 2]`. The final theorem
`chen_fan_guo_zhong_2013_conjecture` covers all `n ≥ 2`.

### 3. Mazzuoccolo excessive-[4]-index Conjecture 2 — disproved

`Disproof1301_1521.lean` exhibits the simple connected 9-vertex, 20-edge graph `G_Maz` and proves:

- `χ'(G_Maz) ≤ 7` (explicit proper 7-edge-coloring) and `⌈20/4⌉ = 5`;
- `s¹(G_Maz) ≤ 7` and `⌈s²(G_Maz)/2⌉ ≤ 7`;
- no `3`-splitting set exists (so `s³(G_Maz) = 0`);
- `χ'_{[4]}(G_Maz) = 8`: an explicit cover by 8 `[4]`-matchings, and an integer dual-weight
  certificate (total weight `15`, every `[4]`-matching of weight `≤ 2`) shows that 7
  `[4]`-matchings cannot cover the edge set.

Hence every term on the right-hand side of Conjecture 2 is at most `7`, while
`χ'_{[4]}(G_Maz) = 8`.

### 4. Wagner teleporting-cops conjecture — disproved

`Disproof1312_7555.lean` exhibits the 20-vertex circulant `circ20 = Ci(20; {3, 5, 7, 8})` and proves:

- `circ20` is simple and has exact diameter 2;
- `c_T(circ20) = 2`: two teleporting cops win in one round, while one teleporting cop cannot;
- `¬ CopWins 2 circ20`, via an explicit translation-invariant robber survival invariant preserved
  against every legal move of two standard cops.

Hence `c_T(circ20) = 2 < 3 ≤ c(circ20)`, contradicting `c(G) = c_T(G)`.

### 5. Ballantine–Orellana Schur-positivity lex-minimality & type-1 non-covering — proved

`Proof1310_2930.lean` (8,249 lines, zero Mathlib) builds symmetric polynomial multiplication,
the `H(t)E(-t) = 1` identity, Pieri and Dual Pieri rules, Schur polynomials via unitriangular
inversion (no polynomial division), Littlewood–Richardson coefficients with symmetry,
conjugation, and 180°-rotation invariance, Gale–Ryser dominance, the branching rule, and a
3-block disjoint-union factorization (`skewSchur_disj3`, `lrCoeff_disj3`) completely from
scratch over `ℤ` (without requiring LR positivity or RSK).

- `ballantine_orellana_lex_minimality` proves for **all** partitions `β` (and `m ≥ β₁ + ℓ(β)`,
  `N ≥ m² + |β|`) that `η₀ = rowSort(β, β ∩ β')` is the exact lex-minimum in `s_{β'} s_{β^c}`:
  `c^{(η^c + γ, σ)}_{β', β^c} = 0` for all `η <_{lex} η₀`, and `c^{(η₀^c + η₀', ∅)}_{β', β^c} = 1`.
- `type1_not_covered_by_add_col1` proves for every nonempty type-1 partition `β` (`β₁ ≤ ℓ(β)`)
  that `μ = (β, 1)` satisfies `c^{Λ₀}_{μ', μ^c} = 0 < 1 = c^{Λ₀}_{β', β^c}`, so
  `s_{μ'} s_{μ^c} - s_{β'} s_{β^c}` is never Schur-positive.

### 6. Hanusa–Nath Even and Odd Monotonicity Conjectures — both disproved

Let `sc_t(n)` be the number of self-conjugate `t`-core partitions of `n` (no hook length
divisible by `t`). `DisproofHanusaNath.lean` defines `sc` by enumerating all partitions of `n`
and proves the negations of both conjectures:

- **Even (Conjecture 1.1):** at `n = 40`, `t = 5` (`2t = 10`, and `6 ≤ 10 ≤ 2⌊40/4⌋ − 4 = 16`),
  `sc_10(40) = sc_12(40) = 16`, contradicting the required strict inequality.
- **Odd (Conjecture 1.2):** at `n = 57`, `t = 19` (`2t+1 = 39`, and `9 ≤ 39 ≤ 57 − 17 = 40`),
  `sc_39(57) = sc_41(57) = 163`. More generally, for every odd `n ≥ 57`, putting `s = n − 18`
  gives `n − s = 18`, `n − s − 2 = 16`; since `sc(16) = sc(18) = 5` and
  `sc_s(n) = sc(n) − sc(n − s)` for `s > n/2` (Hanusa–Nath Corollary 3.10), we get
  `sc_{s+2}(n) = sc_s(n) = sc(n) − 5`.

A Python brute-force check over all self-conjugate partitions (`46` of `n = 40`, `168` of
`n = 57`) and the Olsson / Garvan–Kim–Stanton generating functions reproduce all counts;
see `hanusa_nath_counterexample.py` and `hanusa_nath_counterexample_results.txt`.
The Lean proofs of the four numerical evaluations use `native_decide` (axiom
`Lean.ofReduceBool`); the final negations are `hanusa_nath_even_false`,
`hanusa_nath_odd_false`, and `hanusa_nath_conjectures_false`.

### 7. Additive three-move subtraction games — linear regime proved

For `S(m,d) = {m, m+d, 2m+d}` with `1 ≤ d ≤ m`, `SubgameLinear.lean` proves that the wall
nimber `v_wall(0)=0`, `v_wall(x) = mex{v_wall(x-s) : s ∈ S, s ≤ x}` is purely periodic from `0`
with period `3m+d`, and that one period is the block word `0^m 1^m 2^m 3^d`
(`wall_linear_formula`, `wall_linear_period`, `wall_linear_blocks`). Axioms:
`[propext, Quot.sound]`.

Computationally, `subgame_verify.cpp` checks pure periodicity and the sink–wall duality for
all `1 ≤ m ≤ 250`, `1 ≤ δ ≤ 500` (125,000 parameter pairs) with zero failures, extending the
published verification range `m ≤ 9`, `δ ≤ 19`. `subgame_results.md` also records a closed-form
period word for the more general regime `δ = 2km + d`, `0 ≤ d ≤ m` (checked computationally,
not yet formalized in Lean).

## Verification

Toolchain: `leanprover/lean4:v4.14.0` (see `lean-toolchain`).

```bash
# install elan if needed, then:
elan toolchain install leanprover/lean4:v4.14.0
export PATH="$HOME/.elan/bin:$PATH"

lean Disproof1304_1169.lean
lean Proof1312_2170.lean
lean Disproof1301_1521.lean
lean Disproof1312_7555.lean
lean Proof1310_2930.lean
lean DisproofHanusaNath.lean
lean SubgameLinear.lean
```

Files 1–5 were compiled from source with Lean 4.14.0 on Linux (aarch64) on 2026-12-26. Each
exited with status 0, no errors and no warnings. Approximate runtimes on the machine used:
about 1.8 min (`Disproof1304_1169`), 10.3 min (`Proof1312_2170`), 1.8 min
(`Disproof1301_1521`), 5 min (`Disproof1312_7555`), and 2.9 min (`Proof1310_2930`).
`DisproofHanusaNath.lean` was compiled on 2026-12-28 (exit 0, no warnings, about 1.7 min).
`SubgameLinear.lean` was compiled on 2027-01-01 (exit 0, no warnings, a few seconds).
The `#print axioms` output is emitted at the end of each compile.

For files 1–5 the main theorems depend only on `[propext, Classical.choice, Quot.sound]`
(some helper theorems depend only on `[propext, Quot.sound]`, and `no_3_splitting_set` on no
axioms at all). For file 6 the three final theorems depend on `[Lean.ofReduceBool]` because
of `native_decide`. Compiling the files does not require any `sorry`; the string `sorry`
does not occur in code in any of the six files, and `native_decide` occurs in code only in
file 6.

## Status and caveats

These are independent formalizations written directly from the published conjectures. They have
not been peer reviewed. If you spot a mismatch between a formal statement and a published
conjecture, or know of a prior resolution, please open an issue.

The results were checked against arXiv and journal records and against public 2026 Lean/AI
archives before formalization.
