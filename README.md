# Common Zero Compressions of Trace-Zero Symmetries in II₁ Factors

[![Lean 4.19.0](https://img.shields.io/badge/Lean-4.19.0-blue.svg)](https://lean-lang.org/)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-green.svg)](LICENSE)
<!-- Uncomment after Zenodo release and arXiv posting:
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.XXXXXXX.svg)](https://doi.org/10.5281/zenodo.XXXXXXX)
[![arXiv](https://img.shields.io/badge/arXiv-2612.XXXXX-b31b1b.svg)](https://arxiv.org/abs/2612.XXXXX)
-->

This repository contains the **Lean 4** formalization accompanying the paper:

> **Common Zero Compressions of Trace-Zero Symmetries in $\mathrm{II}_1$ Factors**  
> Haobo Fan (East China Normal University)  
> Supervisor: Hang Wang (East China Normal University)

Built with **Lean 4.19.0** and **mathlib4** pinned at commit [`c44e0c8e`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).

---

## Overview

Let $M$ be a type $\mathrm{II}_1$ factor with faithful normal tracial state $\tau$, and let $A_1, A_2, A_3 \in M$ be trace-zero symmetries ($A_i = A_i^*$, $A_i^2 = 1$, $\tau(A_i) = 0$), equivalently half-trace projections $P_i = (1 + A_i)/2$ via $e A_i e = 0 \iff e P_i e = \frac{1}{2} e$.

The following results hold for any type $\mathrm{II}_1$ factor `F : II1 M`, without a separability hypothesis.

1. **Quarter-trace and prescribed-trace bounds (Section 2).** Every triple of trace-zero symmetries admits two orthogonal common null projections of trace $1/4$. A commuting triple witnesses sharpness. The proofs also cover inertia in a corner and the one- and two-symmetry cases. When the third symmetry $C$ has trace $\alpha\in[-1,1]$, the optimal guarantee $g(\alpha)$ uses the condition $eCe=\alpha e$.
2. **Five blocks and algebraic corollaries (Section 5 and Appendices A–D).** Every triple of trace-zero symmetries admits a common zero-compression partition with any prescribed traces $t_1,\dots,t_5 \in (0,1/4)$ summing to $1$. Together with the four-atom example this yields $4\le C_3(M)\le C_3^{\mathrm{eq}}(M)\le5$. Other results give the closure of universally attainable trace vectors, simultaneous order-five cyclic averaging and a commutator formula on the complex span. The nilpotent real-part formula holds on its self-adjoint part. The six-block precursor has an independent equal-trace proof.

The Lean sources contain no `sorry`, `admit`, or user-written `unsafe` declarations. The registered inputs in `Facts/` cover operator algebra and finite-dimensional topology.

---

## Main Results (Paper-to-Lean Correspondence)

The 16 headline declarations in `Compression.Work` are checked in [`Audit.lean`](Audit.lean). Counts below exclude Lean’s three standard logical axioms.

| Paper Reference | Lean Declaration | Module | Axioms Used |
| :--- | :--- | :--- | :--- |
| Lemma 2.3 (Upper bound) | `Quarter.inertia_upper` | [`Nodes/Quarter.lean`](Nodes/Quarter.lean) | `P03, S01` (2) |
| Lemma 2.3 (Attainment) | `Quarter.inertia_attained` | [`Nodes/Quarter.lean`](Nodes/Quarter.lean) | `P01–P03, S01` (4) |
| Theorem 2.1 (Quarter-trace existence) | `Quarter.quarter_existence_sym`, `Quarter.quarter_existence_half` | [`Nodes/Quarter.lean`](Nodes/Quarter.lean) | `P01–P03, S01–S02, T01–T02` (7) |
| Theorem 2.1 (Commuting $1/4$ sharpness) | `Quarter.quarter_sharpness_sym`, `Quarter.quarter_sharpness_half` | [`Nodes/Quarter.lean`](Nodes/Quarter.lean) | `P01, P02` (2) |
| Corollary 2.7 (One or two symmetries) | `Quarter.corollary_two` | [`Nodes/Quarter.lean`](Nodes/Quarter.lean) | `P02, S01` (2) |
| Theorem 2.8 (Existence for $-1\le\alpha\le1$) | `Quarter.variable_trace_existence` | [`Nodes/Quarter.lean`](Nodes/Quarter.lean) | `P01–P03, S01–S02, T01–T02` (7) |
| Theorem 2.8 (Two obstructions for $0<\lvert\alpha\rvert<1$) | `Quarter.variable_trace_sharpness` | [`Nodes/Quarter.lean`](Nodes/Quarter.lean) | `P01, P02` (2) |
| Selected Section 2 conclusions | `Quarter.result` | [`Nodes/Quarter.lean`](Nodes/Quarter.lean) | `P01–P03, S01–S02, T01–T02` (7) |
| $4 \le C_3(M) \le C_3^{\mathrm{eq}}(M) \le 5$, order-five averaging | `L45.bounds_four_to_five_witnesses` | [`Nodes/L45.lean`](Nodes/L45.lean) | 12 registered axioms (all except `P04`) |
| Theorem 5.1 (Five blocks with prescribed traces) | `L46.prescribed_traces_perm` | [`Nodes/L46.lean`](Nodes/L46.lean) | Same 12 |
| Corollary 5.4 (Closure of attainable trace vectors) | `L46.closure_commonTraces` | [`Nodes/L46.lean`](Nodes/L46.lean) | Same 12 |
| Corollary 5.5 (Single order-five unitary commutator & nilpotent real part) | `L47.of_five_blocks`, `L47.result` | [`Nodes/L47.lean`](Nodes/L47.lean) | `0` (conditional) / Same 12 |
| Independent six-block bound ($4 \le C_3(M) \le C_3^{\mathrm{eq}}(M) \le 6$) | `U50.bounds_four_to_six_witnesses` | [`Nodes/U50.lean`](Nodes/U50.lean) | Same 12 |

`Quarter.inertia_identity` gives the two equal expressions in Lemma 2.3 using `S01`. It is a supporting theorem outside the 16 direct audit commands. `Quarter.result` packages the symmetry, one/two-symmetry and variable-trace statements. The inertia and half-projection theorems are separate.

For Theorem 2.8, the two interior examples may differ. Choose the example for the smaller bound. At $\alpha=0$ use `Quarter.quarter_sharpness_sym`. At $\alpha=\pm1$ use $C=\pm1$ and the single-symmetry upper bound in `Quarter.corollary_two`. These witnesses and universal existence imply the infimum–supremum formula. This release does not state an explicit `sInf`/`sSup` equality for $g$. The scale input `S02` comes from the paper’s Lemma 2.2, with a trivial zero-corner extension.

Finite-matrix/amplification results (Section 3) and commuting classifications (Section 4) are proved directly in the paper and are outside the Lean formalization.

---

## Repository Structure

The repository contains **116 Lean files** (about 61,800 lines).

- [`base/lean/`](base/lean/) (`ProofBase`, 7 files): elementary algebraic and topological lemmas (`Compression.lean`, `BookInterface.lean`, `ChartExit.lean`, `LocalAlgebra.lean`, `TwoMaps.lean`, `Balance.lean`, `SmallPair.lean`).
- [`Facts/`](Facts/) (8 files) & [`Approved.lean`](Approved.lean) (`ApprovedFacts`): `II1 M` factor interface (58 proved theorems, 22 definitions, 9 structures, 13 registered external inputs) and the metaprogram `#node_audit` that checks transitive axiom sets directly in the Lean environment.
- [`Nodes/`](Nodes/) (98 mathematical modules + `Example.lean`):
  - `Quarter.lean` contains the principal Section 2 conclusions and proofs relative to the registered inputs.
  - `U01.lean`–`U50.lean`: shared analytic infrastructure and independent equal-trace six-block proof.
  - `L01.lean`–`L47.lean`: universal five-block proof with prescribed traces and algebraic corollaries.
- [`Audit.lean`](Audit.lean): top-level verification file importing all 99 node modules (including `Nodes.L05` and `Nodes.Example`) and running `#node_audit` on all 16 headline declarations.
- [`SHA256SUMS.txt`](SHA256SUMS.txt) records the SHA-256 hashes of all other tracked files in the tagged release. Verify from the repository root with `sha256sum -c SHA256SUMS.txt`.

---

## Building and Verifying

### Prerequisites
Install [elan](https://leanprover-community.github.io/get_started.html), which automatically selects `leanprover/lean4:v4.19.0` from [`lean-toolchain`](lean-toolchain).

### Build and Audit
```bash
git clone https://github.com/yymhyymh/common-zero-compressions-lean.git
cd common-zero-compressions-lean

# Download precompiled mathlib4 cache for commit c44e0c8e (strongly recommended)
lake exe cache get

# Compile all dependencies and run #node_audit on all 16 headline declarations
lake build
```

You can also verify individual targets:
```bash
lake build Nodes.Quarter                            # Section 2 (quarter-trace and variable-trace theorems)
lake build Nodes.L46                                # Section 5 (five-block prescribed-trace theorem & closure)
lake build Nodes.L47                                # Section 5 (commutator and nilpotent corollaries)
lake build ProofBase ApprovedFacts Nodes Audit      # Full build of all 116 Lean modules and top-level audit
```

Each successful check logs `REVIEW-OK <declaration> references=<n>`. The command rejects axiom or unsafe targets, `sorryAx`, and unapproved transitive axioms. It checks registered origins and scans imported `Facts.*`, `Nodes.*` and `Approved` modules for unregistered safe axioms. It reports whether the target is a proposition or data. Review theorem statements and the external inputs separately.

---

## Axiom Boundary

The 13 external inputs are declared in `Facts/` and registered in `Approved.lean`. They are standard inputs and consequences based on Anantharaman–Popa (*An introduction to $\mathrm{II}_1$ factors*, **AP**) and Taylor (*Borsuk's Theorem*). **No theorem uses `P04` (`supExists`).** The unconditional five-block and six-block headline results use the other 12 inputs. The Section 2 theorems use at most 7 (`P01–P03, S01–S02, T01–T02`). These counts exclude Lean's three standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Code | Declaration | Statement | Source |
| :--- | :--- | :--- | :--- |
| `P01` | `II1.dimensionRange` | Range $[0,1]$ of the trace on projections | AP §4.1, Prop. 4.1.6 |
| `P02` | `II1.compareProj` | Comparison of projections by trace via partial isometries | AP §2.4, Cor. 2.4.11 |
| `P03` | `II1.polarExists` | Polar decomposition; left and right supports | AP §2.2, Prop. 2.2.4 |
| `P04` | `II1.supExists` | Suprema of arbitrary families of projections *(registered for completeness; unused)* | AP Prop. 2.4.2 |
| `T01` | `II1.traceCS` | Cauchy–Schwarz inequality for $\tau$ | AP §§2.5, 2.6 |
| `T02` | `II1.traceDual` | $L^1$-duality for bounded elements | AP §2.2, Thm. 7.4.5, (7.10) |
| `T03` | `II1.orthogonalSum` | Strong orthogonal sums and trace additivity | AP §§2.4, 2.5 & Ch. 7 |
| `T04` | `II1.diagonalSum` | Uniformly bounded orthogonal diagonal sums | AP §§2.1, 2.4 |
| `T05` | `II1.strongMul` | Strong continuity of products on bounded sets | AP §2.1 (elementary bounded-product estimate) |
| `T06` | `II1.strongTrace` | Strong continuity of $\tau$ on bounded sets | AP §2.5 & Ch. 7 |
| `S01` | `II1.borelExists` | Bounded Borel functional calculus & tracial spectral measure | AP §2.2, Prop. 2.2.1 |
| `S02` | `II1.scaleExists` | Continuous projection scale commuting with a normal element | AP §§2.4, 2.5, 4.1 (Lemma 2.2 + zero-corner extension) |
| `A01` | `borsukUlam` | Finite-dimensional Borsuk–Ulam theorem | Taylor, Cor. 1.3 |

Matching the axiom statements field-by-field against the literature requires human inspection of the 8 files in [`Facts/`](Facts/).

---

## Declaration of Generative AI Use

During the preparation of this work, GPT-6.3-Astra (OpenAI, including via Codex) and Gemini Neon (Google) were used to assist with proof construction, mathematical verification, the Lean 4 formalization, literature checking, and manuscript preparation. All formal proofs in this repository are machine-checked by the Lean 4.19.0 kernel relative to the axiom boundary above.

---

## Citation & License

Copyright 2026 Haobo Fan. This project is released under the **Apache License 2.0** ([`LICENSE`](LICENSE)).  
Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) (ORCID: [`0009-0008-9801-8124`](https://orcid.org/0009-0008-9801-8124)).
