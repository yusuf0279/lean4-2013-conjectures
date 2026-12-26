# Four 2013 open conjectures, resolved and formalized in Lean 4

This repository contains four standalone Lean 4 files formalizing the resolution of four
conjectures from 2013 papers (one universal proof, three counterexamples).

Every file is **pure Lean 4.14.0**: no Mathlib, no external dependencies, no `sorry`,
no `native_decide`, no custom axioms. Each file compiles on its own with `lean <file>`.
`#print axioms` at the end of each file reports only Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

| # | Paper | Conjecture | Result | File | Main theorem(s) |
|---|-------|-----------|--------|------|-----------------|
| 1 | Ehrenborg–Readdy, *Bruhat and balanced graphs*, [arXiv:1304.1169](https://arxiv.org/abs/1304.1169) (*Ann. Comb.* 24, 2020) | The **cd**-index of a bounded labeled acyclic digraph with a balanced linear edge labeling is non-negative | **Disproved** (8 vertices, 12 edges; cd-index `2c² − d`) | [`Disproof1304_1169.lean`](Disproof1304_1169.lean) | `disproof_ehrenborg_readdy_2013_conjecture` |
| 2 | Chen–Fan–Guo–Zhong, *A Class of Kazhdan–Lusztig R-Polynomials and q-Fibonacci Numbers*, [arXiv:1312.2170](https://arxiv.org/abs/1312.2170) | For all `n ≥ 2` and all `σ ≤ τ ≤ 3 4 ⋯ n 1 2` in `Sₙ`, the Kazhdan–Lusztig `R̃`-polynomial `R̃_{σ,τ}(q)` is a power of `q` times a product of `q`-Fibonacci polynomials | **Proved** for all `n ≥ 2` | [`Proof1312_2170.lean`](Proof1312_2170.lean) | `chen_fan_guo_zhong_2013_conjecture` |
| 3 | Mazzuoccolo, *On the excessive [m]-index of a tree*, [arXiv:1301.1521](https://arxiv.org/abs/1301.1521) (*Discrete Appl. Math.* 162, 2014) | Conjecture 2: an exact formula for the excessive `[4]`-index `χ'_{[4]}(G)` in terms of `χ'(G)`, `|E(G)|/4`, and `t`-splitting-set bounds | **Disproved** (9 vertices, 20 edges; `χ'_{[4]}(G) = 8`, every RHS term `≤ 7`) | [`Disproof1301_1521.lean`](Disproof1301_1521.lean) | `disproof_mazzuoccolo_2013_conjecture2`, `not_mazzuoccolo_conjecture2` |
| 4 | Wagner, *Cops and Robbers on diameter two graphs*, [arXiv:1312.7555](https://arxiv.org/abs/1312.7555) (*Discrete Math.* 338, 2015) | For every diameter-2 graph, the standard cop number equals the teleporting cop number: `c(G) = c_T(G)` | **Disproved** (`Ci(20; {3,5,7,8})`: diameter 2, `c_T = 2`, `c ≥ 3`) | [`Disproof1312_7555.lean`](Disproof1312_7555.lean) | `disproof_wagner_2013_conjecture`, `not_wagner_telepisnormal` |

Each Lean file opens with the conjecture as stated in the source paper and describes how the
formal definitions in that file match the paper's definitions.

## Summary of the four results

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
```

On 2026-12-26 all four files were compiled from source with Lean 4.14.0 on Linux (aarch64).
Each exited with status 0, no errors and no warnings. Approximate runtimes on the machine used:
about 1.8 min (`Disproof1304_1169`), 10.3 min (`Proof1312_2170`), 1.8 min
(`Disproof1301_1521`), and 5 min (`Disproof1312_7555`). The `#print axioms` output is emitted
at the end of each compile.

The main theorems depend only on `[propext, Classical.choice, Quot.sound]` (some helper
theorems depend only on `[propext, Quot.sound]`, and `no_3_splitting_set` on no axioms at all).
Compiling the files does not require any `sorry`; the strings `sorry` and `native_decide` do
not occur in code in any of the four files.

## Status and caveats

These are independent formalizations written directly from the published conjectures. They have
not been peer reviewed. If you spot a mismatch between a formal statement and a published
conjecture, or know of a prior resolution, please open an issue.

The results were checked against arXiv and journal records and against public 2026 Lean/AI
archives before formalization.
