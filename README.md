# Common Zero Compressions of Trace-Zero Symmetries in II₁ Factors

[![Lean 4.19.0](https://img.shields.io/badge/Lean-4.19.0-blue.svg)](https://lean-lang.org/)
[![Release v2.1.0](https://img.shields.io/badge/Release-v2.1.0-brightgreen.svg)](CHANGELOG.md)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25412104.svg)](https://doi.org/10.5281/zenodo.25412104)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache%202.0-green.svg)](LICENSE)
<!-- Uncomment after arXiv posting:
[![arXiv](https://img.shields.io/badge/arXiv-2612.XXXXX-b31b1b.svg)](https://arxiv.org/abs/2612.XXXXX)
-->

This repository formalizes sharp **uniform** bounds on the number of blocks needed for simultaneous zero compressions of trace-zero symmetries in complex type $\mathrm{II}_1$ factors. Version **v2.1.0** adds the obstruction for four or more symmetries to the results of v1.0.0 and v2.0.0. The formalization accompanies the following manuscript.

> **Common Zero Compressions of Trace-Zero Symmetries in $\mathrm{II}_1$ Factors**  
> Haobo Fan (East China Normal University)  
> Supervisor: Hang Wang (East China Normal University)

Built with **Lean 4.19.0** and **mathlib4** pinned at commit [`c44e0c8e`](https://github.com/leanprover-community/mathlib4/tree/c44e0c8ee63ca166450922a373c7409c5d26b00b).

---

## Overview

Let $M$ be a complex type $\mathrm{II}_1$ factor with faithful normal tracial state $\tau$. The inputs are $m\ge 1$ trace-zero symmetries $A_i=A_i^*$ with $A_i^2=1$ and $\tau(A_i)=0$. Equivalently, one can use the half-trace projections $P_i=(1+A_i)/2$, since $e A_i e=0$ if and only if $e P_i e=e/2$ for any projection $e$.

For a fixed $M$, let $C_m(M)$ be the smallest positive integer $n$ such that every such tuple admits pairwise orthogonal projections $e_1,\ldots,e_n$ with $\sum_j e_j=1$ and $e_j A_i e_j=0$ for all $i,j$. Zero blocks are allowed. Define $C_m^{\mathrm{eq}}(M)$ by also requiring $\tau(e_j)=1/n$ for every $j$. Either constant is $\infty$ if no such $n$ exists.

**Uniform bounds over all factors.** For both versions of the problem, the least number of blocks that works in every factor is 2 for $m=1,2$ and 5 for $m=3$. For each $m\ge4$, there is no finite bound even within a single fixed factor. For $m=3$, determining the optimum for a general fixed factor remains open.

| Symmetries $m$ | Bounds for a fixed factor $M$ | Scope | Lean proof references |
| :--- | :--- | :--- | :--- |
| $m = 1$ | $C_1(M) = C_1^{\mathrm{eq}}(M) = 2$ | Every type $\mathrm{II}_1$ factor | `Quarter.corollary_two` with the input repeated |
| $m = 2$ | $C_2(M) = C_2^{\mathrm{eq}}(M) = 2$ | Every type $\mathrm{II}_1$ factor | `Quarter.corollary_two` |
| $m = 3$ | $4 \le C_3(M) \le C_3^{\mathrm{eq}}(M) \le 5$ | Both constants equal 5 on $P$ and $L(\mathbb{F}_n)$ as specified below | `Nodes/L45.lean`, `LowerFive/Main.lean` |
| $m \ge 4$ | $C_m(M) = C_m^{\mathrm{eq}}(M) = \infty$ | Every type $\mathrm{II}_1$ factor | `LowerFive/FourOrMore.lean` |

The Lean declarations below establish these bounds through explicit witnesses and lower bounds on arbitrary partitions.

1. **Universal upper bounds and Section 2 sharpness (v1.0.0, arbitrary $\mathrm{II}_1$ factor $M$, no separability assumed):**
   - **Quarter-trace and prescribed-trace bounds (Section 2).** Every triple of trace-zero symmetries admits two orthogonal common null projections of trace $1/4$ (sharp via a commuting triple), together with corner inertia, one/two-symmetry bounds ($C_1(M) = C_2(M) = 2$), and the variable-trace generalization $g(\alpha)$ for $\tau(C) = \alpha \in [-1,1]$.
   - **Universal five-block upper bound and algebraic corollaries (Section 5 & Appendices A–D).** Every triple of trace-zero symmetries admits a common zero-compression partition with any prescribed traces $t_1,\dots,t_5 \in (0,1/4)$ summing to $1$, yielding
     $$4 \le C_3(M) \le C_3^{\mathrm{eq}}(M) \le 5$$
     for every type $\mathrm{II}_1$ factor $M$, along with closure of universally attainable trace vectors, simultaneous order-five cyclic averaging, commutator and nilpotent real-part formulas, and an independent six-block precursor.

2. **Sharp five-block lower bounds — optimality achieved at $m = 3$ (v2.0.0):**
   - For the reflection factor $P = L(\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2)$ and each free group factor $L(\mathbb{F}_n)$ of rank $n = 2, 3, \ldots$ or $n = \infty$ (countably infinite rank, $\mathbb{F}_\infty = \mathrm{FreeGroup}\;\mathbb{N}$), we construct a triple of trace-zero symmetries admitting no simultaneous zero-compression partition into four or fewer blocks, even with arbitrary traces and zero blocks allowed. The universal upper bound (`Nodes/L45.lean`) supplies five equal-trace blocks for the same triple, yielding
     $$\boxed{C_3(P) = C_3^{\mathrm{eq}}(P) = 5}, \qquad \boxed{C_3\bigl(L(\mathbb{F}_n)\bigr) = C_3^{\mathrm{eq}}\bigl(L(\mathbb{F}_n)\bigr) = 5 \quad (2 \le n \le \infty).}$$
   - In $P$, the witness is a perturbation of the canonical free reflections $X_0$: for every $0 < e \le 10^{-12}$, its first component is unchanged ($X_e(0) = X_0(0)$), its second changes by less than $4\pi e$ in operator norm ($\lVert X_e(1) - X_0(1)\rVert < 4\pi e$), and its third changes by $2\sqrt{e}$ in $L^2$-norm with normalized rank $2e$ ($\lVert X_e(2) - X_0(2)\rVert_2 = 2\sqrt{e}$, $\mathrm{rk}(X_e(2) - X_0(2)) = 2e$; note that these identities force $\lVert X_e(2) - X_0(2)\rVert \ge \sqrt{2}$, so the third perturbation is small in $L^2$/rank rather than in operator norm, and the theorem does not decide the minimal block number of the unperturbed canonical triple $X_0$ itself). In $L(\mathbb{F}_n)$, the construction starts from a free reflection triple built inside the factor using two distinct free generators.
   - In particular, the universal upper bound $5$ is **exact** across the class of complex type $\mathrm{II}_1$ factors — even without equal-trace constraints.

3. **Unbounded block counts and exact triple minima (v2.1.0, Theorem 3.1 through Proposition 3.4).**
   - Fix $m\ge4$, $k\ge2$ and a factor $M$. Then a unital copy of $M_{2k}(\mathbb C)$ in $M$ supplies an $m$-tuple $\mathbf A$ admitting $k$ equal blocks. Every common null projection in the full factor has trace at most $1/k$. Hence both the ordinary and equal-trace minimum for this tuple are $k$. Writing $\gamma_m(M)$ for the infimum over tuples of the supremal common null trace, we obtain
     $$\boxed{C_m(M) = C_m^{\mathrm{eq}}(M) = \infty, \qquad \gamma_m(M) = 0 \qquad (\forall m \ge 4)}$$
   - For **these witnesses**, if $e$ is a projection and $\max_i\lVert eA_i e\rVert\le\varepsilon<1/(2k)$, then $\tau(e)\le 1/k$ (Remark 3.3). For triples, each minimum $k\in\{2,3,4\}$ occurs in every factor and is attained by an equal-trace partition (Proposition 3.4). The new results use only `P01`, `P02`, `P03` among the registered external axioms.

The project contains **348 Lean files** and uses an explicit register of **16 external axioms** (13 from v1.0.0 and 3 existence axioms added in v2.0.0). Version 2.1.0 adds no new external axioms. See [Building and Verifying](#building-and-verifying) for the source, build, and axiom checks.

---

## Main Results

### Part A — Sharp Five-Block Optimality (v2.0.0)

The v2.0.0 checks in [`Audit.lean`](Audit.lean) cover 11 public theorems in `Compression.LowerFive.Main`, 2 Chapter 6 microstates bounds, 3 `IsICC` exclusions, 5 Haar asymptotic freeness theorems, and 3 associated `AuditReadback` theorems. Counts of external axioms exclude Lean’s standard logical axioms (`propext`, `Classical.choice`, `Quot.sound`).

| Result | Lean Declaration | Module | Axioms Used |
| :--- | :--- | :--- | :--- |
| **Combined master theorem** (v1 universal upper bound $5$ + group-indexed sharpness on $P$, $L(\mathbb{F}_n)$ for all $n\ge 2$, and $L(\mathbb{F}_\infty)$) | `LowerFive.Main.zenodo_v2_main` | [`LowerFive/Main.lean`](LowerFive/Main.lean) | All 13 v1 + `V01–V03` (16) |
| **Unrolled plain-algebraic readback** (directly in terms of `*`, `star`, `F.tau`, `∑`) | `AuditReadback.sharp_unrolled`, `AuditReadback.expanded_upper`, `AuditReadback.arbitrary_z2Triple_realization` | [`Audit.lean`](Audit.lean) | All 16 / 12 v1 / 15 (**no `V03`**) |
| Quantitative witness on any given $D : \mathrm{GroupVNAData}(\mathbb{Z}_2*\mathbb{Z}_2*\mathbb{Z}_2)$ for any $0 < e \le 10^{-12}$ ($X_e(0)=X_0(0)$, $\lVert X_e(1)-X_0(1)\rVert<4\pi e$, $\lVert X_e(2)-X_0(2)\rVert_2=2\sqrt{e}$, $\mathrm{rk}(X_e(2)-X_0(2))=2e$, no ordinary 4-row, `ExactFiveFactor`; `_half` is the projection corollary) | `LowerFive.Main.exact_five_freeZ2Triple`, `exact_five_freeZ2Triple_joint`, `exact_five_freeZ2Triple_half` | [`LowerFive/Main.lean`](LowerFive/Main.lean) | All 13 v1 + `V01–V02` (15; **no `V03`**) |
| Sharp five-block optimality on any given $D : \mathrm{GroupVNAData}(\mathrm{FreeGroup}\;\iota)$ (a countable basis with at least two elements, `Fin n` for $n\ge 2$, or `ℕ`) | `LowerFive.Main.exact_five_freeGroup`, `exact_five_freeGroup_fin`, `exact_five_freeGroup_nat` | [`LowerFive/Main.lean`](LowerFive/Main.lean) | All 13 v1 + `V01–V02` (15; **no `V03`**) |
| Group-indexed factor realizations for $P = L(\mathbb{Z}_2*\mathbb{Z}_2*\mathbb{Z}_2)$, $L(\mathbb{F}_n)$ ($n\ge 2$), $L(\mathbb{F}_\infty)$, plus anonymous-factor corollary | `LowerFive.Main.exists_freeZ2Triple_exact_five`, `exists_freeGroup_fin_exact_five`, `exists_freeGroup_nat_exact_five`, `exists_factor_exact_five` | [`LowerFive/Main.lean`](LowerFive/Main.lean) | All 13 v1 + `V01–V03` (16) |
| Voiculescu microstates kernel dimension lower bounds ($3/2$ for free reflection triple; $2$ for two free group generators) | `LowerFive.Ch06.freeTriple_microstatesKerLowerBound`, `freeGroup_microstatesKerLowerBound` | [`LowerFive/Ch06_MatrixCovering.lean`](LowerFive/Ch06_MatrixCovering.lean) | `P03, S01, T01, T02, T05, T06` (6; **no `V01–V03`**) |
| Soundness exclusions for `IsICC` (trivial, finite, and abelian groups) | `LowerFive.FactsV2.not_isICC_punit`, `not_isICC_finite`, `not_isICC_abelian` | [`FactsV2/GroupVNA.lean`](FactsV2/GroupVNA.lean) | **0** |
| Standalone Haar unitary & reflection asymptotic freeness theorems | `LowerFive.S7.haarUnitary_pow_trace_tendsto`, `haarUnitaries_word_trace_tendsto`, `haarReflections_word_trace_tendsto`, `haarReflections_finite_words_high_probability`, `haarUnitaries_finite_words_high_probability` | [`LowerFive/S7_HaarFreeness.lean`](LowerFive/S7_HaarFreeness.lean) | **0** |

### Part B — Universal Upper Bounds & Section 2 Sharpness (v1.0.0)

All 16 v1.0.0 headline declarations in `Compression.Work` remain checked by `#node_audit` in [`Audit.lean`](Audit.lean) strictly within the original 13 v1 axioms (**zero dependence on `V01–V03`**).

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
| $4 \le C_3(M) \le C_3^{\mathrm{eq}}(M) \le 5$, order-five averaging | `L45.bounds_four_to_five_witnesses` | [`Nodes/L45.lean`](Nodes/L45.lean) | 12 v1 axioms (all except `P04`) |
| Theorem 5.1 (Five blocks with prescribed traces) | `L46.prescribed_traces_perm` | [`Nodes/L46.lean`](Nodes/L46.lean) | Same 12 |
| Corollary 5.4 (Closure of attainable trace vectors) | `L46.closure_commonTraces` | [`Nodes/L46.lean`](Nodes/L46.lean) | Same 12 |
| Corollary 5.5 (Single order-five unitary commutator & nilpotent real part) | `L47.of_five_blocks`, `L47.result` | [`Nodes/L47.lean`](Nodes/L47.lean) | `0` (conditional) / Same 12 |
| Independent six-block bound ($4 \le C_3(M) \le C_3^{\mathrm{eq}}(M) \le 6$) | `U50.bounds_four_to_six_witnesses` | [`Nodes/U50.lean`](Nodes/U50.lean) | Same 12 |

### Part C — Theorem 3.1 through Proposition 3.4 (v2.1.0)

The 9 public theorems in `Compression.LowerFive.FourOrMore` ([`LowerFive/FourOrMore.lean`](LowerFive/FourOrMore.lean)) and the 3 corresponding readback theorems in [`Audit.lean`](Audit.lean) use only `P01`, `P02`, `P03` among the project’s registered external axioms.

| Paper Reference | Lean Declaration | Module | Axioms Used |
| :--- | :--- | :--- | :--- |
| Unital trace-preserving $M_n(\mathbb{C}) \hookrightarrow M$ | `LowerFive.FourOrMore.matrixEmbedding` | [`LowerFive/FourOrMore.lean`](LowerFive/FourOrMore.lean) | `P01, P02` (2) |
| Theorem 3.1 ($m = 4$ exact $c(\mathbf{A}) = 1/k$, $b = b^{\mathrm{eq}} = k$ for all $k \ge 2$) | `LowerFive.FourOrMore.theorem3_1_four_symmetries` | [`LowerFive/FourOrMore.lean`](LowerFive/FourOrMore.lean) | `P01, P02, P03` (3) |
| Corollary 3.2 (all $m \ge 4$ exact $c(\mathbf{A}) = 1/k$, $b = b^{\mathrm{eq}} = k$) | `LowerFive.FourOrMore.corollary3_2_m_ge_four` | [`LowerFive/FourOrMore.lean`](LowerFive/FourOrMore.lean) | `P01, P02, P03` (3) |
| $C_m(M) = C_m^{\mathrm{eq}}(M) = \infty$ (symmetries & half-trace projections) | `LowerFive.FourOrMore.no_universal_bound_m_ge_four`, `no_universal_half_bound_m_ge_four` | [`LowerFive/FourOrMore.lean`](LowerFive/FourOrMore.lean) | `P01, P02, P03` (3) |
| Infimum over tuples of the supremal common null trace, $\gamma_m(M)=0$ for $m\ge4$ | `LowerFive.FourOrMore.gamma_m_zero` | [`LowerFive/FourOrMore.lean`](LowerFive/FourOrMore.lean) | `P01, P02, P03` (3) |
| Remark 3.3 (operator-norm approximate stability & partition lower bound) | `LowerFive.FourOrMore.remark3_3_approx_stability`, `remark3_3_partition_bound` | [`LowerFive/FourOrMore.lean`](LowerFive/FourOrMore.lean) | `P01, P02, P03` (3) |
| Proposition 3.4 (exact triple minimal block numbers $k \in \{2, 3, 4\}$) | `LowerFive.FourOrMore.proposition3_4_triple_exact_2_3_4` | [`LowerFive/FourOrMore.lean`](LowerFive/FourOrMore.lean) | `P01, P02` (2) |
| Unrolled plain-algebraic Section 3 readback (ring/`star`/`F.tau` terms) | `AuditReadback.m_ge_four_unbounded_sym`, `m_ge_four_unbounded_half`, `triple_exact_2_3_4` | [`Audit.lean`](Audit.lean) | `P01–P03` (3) / `P01, P02` (2) |

---

## Proof Architecture (v2.0.0 Five-Block Lower Bound)

```text
  Ch02–04 (Witness Xₑ)             Ch06 (Matrix Covering & Haar Moments)
  Free-compression Cauchy/Stieltjes  Microstates kernel lower bounds:
  polar normal form & proximity Xₑ   3/2 on L(ℤ₂*ℤ₂*ℤ₂), 2 on L(𝔽ₙ)
             │                                      │
             ▼                                      ▼
  Ch16 (Unitary Realization)       Ch05 & Ch17 (Differential Lower Bounds)
  Trace-preserving reflection        Corner unitary orbit jump (+e²) &
  subfactor of L(𝔽ₙ) +               certified differential tables
  coarse-bimodule transfer                    (V01, V02)
             │                                      │
             └──────────────────┬───────────────────┘
                                ▼
               Ch07–11 & Ch49 (ForcePaired + Rank Obstruction)
               Any ordinary 4-flag on Xₑ must be 4-equitracial & paired
                                │
                                ▼
               Ch12–14 (KillPaired via 1D Poisson / Cauchy–Schwarz)
               No paired 4-flag exists  ──►  ¬ OrdinaryZero Xₑ 4
                                │
                                ▼
               Bridge345 + PreMain + Nodes.L45  ──►  LowerFive.Main.zenodo_v2_main
               C₃(P) = C₃^eq(P) = 5  and  C₃(L(𝔽ₙ)) = C₃^eq(L(𝔽ₙ)) = 5  (2 ≤ n ≤ ∞)
```

Note on the free-group case: because $\mathbb{F}_n$ is torsion-free, $\mathbb{Z}_2*\mathbb{Z}_2*\mathbb{Z}_2$ does not embed as an abstract subgroup of $\mathbb{F}_n$. Instead, `LowerFive/Ch16_FreeGroupEmbed.lean` and `LowerFive/ReflectionGroup.lean` construct a trace-preserving realization of the three reflections inside the unitary group of $L(\mathbb{F}_n)$ using two generator algebras, build the witness inside the generated reflection subfactor (`PreMain.Relative`, requiring no ambient density), and transfer the pair-commutant and anti-diagonal properties to the ambient factor via coarse bimodule orthogonality.

---

## Repository Structure

The repository contains **348 Lean files** (**107,106 lines**; **102,611 non-vendored lines** across 341 files plus 7 vendored Mathlib files totaling 4,495 lines) and **14,516 compiled kernel theorem records** (**14,452 distinct theorem names**, including compiler-generated declarations; **5,663 v2/v2.1 records / 5,619 distinct names**):

- [`base/lean/`](base/lean/) (`ProofBase`, 7 files, 1,211 lines): v1 elementary algebraic and topological lemmas.
- [`Facts/`](Facts/) (8 files) & [`Approved.lean`](Approved.lean) (`ApprovedFacts`, 915 lines): v1 `II1 M` interface (13 axioms, 58 theorems) and `#node_audit`.
- [`Nodes/`](Nodes/) (`Nodes`, 99 files, 59,674 lines): v1 proofs — `Quarter.lean` (Section 2), `U01`–`U50` (shared analysis & 6-block bound), `L01`–`L47` (universal 5-block bound & corollaries), `Example.lean`.
- [`FactsV2/`](FactsV2/) (3 files) & [`ApprovedV2.lean`](ApprovedV2.lean) (`ApprovedFactsV2`, 732 lines): v2 textbook existence axioms (`V01–V03`), `IsICC` soundness exclusions, and `#v2_audit`.
- [`LowerFive/`](LowerFive/) (`LowerFive`, 228 files, 44,254 lines):
  - `FourOrMore.lean` (v2.1.0, 989 lines) covers Theorem 3.1, Corollary 3.2, Remark 3.3 and Proposition 3.4. Its registered external dependencies are confined to `P01–P03`.
  - `Spec.lean`, `Main.lean`, `PreMain.lean`, `Bridge345*.lean`: shared interfaces and final assembly with no remaining research hypotheses.
  - `Ch02_03_04_Witness.lean` & `S2_*.lean`: witness construction $X_e$ and quantitative proximity.
  - `Ch05_06_17_DerivLower.lean` & `S5_*.lean`: differential lower bounds and certified tables.
  - `Ch06_MatrixCovering.lean`, `S6_Interface.lean` & `S6_*.lean`: matrix covering and Voiculescu microstates kernel bounds ($3/2$ and $2$).
  - `Ch07_08_09_10_11_ForcePaired.lean` & `S3_*.lean`: Ch 7–11 & Ch 49 rank obstruction forcing any ordinary 4-flag to be 4-equitracial and paired.
  - `Ch12_13_14_KillPaired.lean` & `S4_*.lean`: Ch 12–14 elimination of all paired 4-flags via 1D Poisson / Cauchy–Schwarz.
  - `Ch16_FreeGroupEmbed.lean`, `ReflectionGroup.lean`, `GNS.lean`, `CoarseAction.lean`, `DoubleCoset.lean`, `TensorMatrix.lean`, `Semicircle.lean`: operator-algebraic foundations and $L(\mathbb{F}_n)$ transfer.
  - `S7_HaarFreeness.lean` & `S7_*.lean`: standalone Haar asymptotic freeness (zero external axioms).
  - [`LowerFive/Mathlib/`](LowerFive/Mathlib/) (7 files, 4,495 lines + [`LICENSE`](LowerFive/Mathlib/LICENSE) + [`PROVENANCE.md`](LowerFive/Mathlib/PROVENANCE.md)): adapted from the pinned Mathlib `c44e0c8e` sources (4 `GroupTheory` + 3 `Analysis` modules) with only 4 import redirects and 10 comment wordings, zero mathematical changes.
- [`Audit.lean`](Audit.lean) (`Audit`, 320 lines) imports all 347 library modules, runs 16 v1 `#node_audit` checks, 21 v2 `#v2_audit` checks and 9 v2.1 `#node_audit` checks, and includes 6 `AuditReadback` theorems and 11 pinned signature guards.
- [`scripts/verify.py`](scripts/verify.py) & [`docs/axioms.json`](docs/axioms.json): zero-dependency Python 3.11+ end-to-end integrity, source-scan, build, and 36-target axiom cross-checker.
- [`SHA256SUMS.txt`](SHA256SUMS.txt) lists hashes of all tracked files except the manifest itself (`sha256sum -c SHA256SUMS.txt`).

---

## Building and Verifying

### Prerequisites
Install [elan](https://leanprover-community.github.io/get_started.html), which automatically selects `leanprover/lean4:v4.19.0` from [`lean-toolchain`](lean-toolchain).

### Quick Build & Full Audit
From an unpacked release archive, start with `lake exe cache get`. To work from a fresh checkout, run the full sequence below.
```bash
git clone --branch v2.1.0 https://github.com/yymhyymh/common-zero-compressions-lean.git
cd common-zero-compressions-lean

# Download precompiled mathlib4 cache for commit c44e0c8e (strongly recommended)
lake exe cache get

# Build all 348 modules and run all v1/v2/v2.1 #node_audit & #v2_audit checks,
# 6 AuditReadback checks, and 11 pinned Main signature guards
lake build
```

You can also build individual targets or run the full automated verifier:
```bash
lake build Nodes.Quarter          # v1 Section 2 (m = 1, 2 & quarter/variable-trace)
lake build Nodes.L46              # v1 Section 5 (five-block prescribed traces & closure)
lake build LowerFive.Main         # v2 sharp five-block optimality (C₃ = C₃^eq = 5)
lake build LowerFive.FourOrMore   # v2.1 Section 3 (m ≥ 4 unboundedness & Prop. 3.4)
lake build Audit                  # Complete v1 + v2 + v2.1 audit & plain-algebraic readback

# Full automated verification (checksums + 348-file token/axiom scan + build + 36-target cross-check)
python3 scripts/verify.py
sha256sum -c SHA256SUMS.txt
```

**Verification scope.** `#node_audit` and `#v2_audit` check the scanned imported project modules for unregistered safe axioms and check the transitive non-logical axioms of audited theorems against the appropriate registries. The default run of `scripts/verify.py` adds a source scan, a build that rejects warnings, and comparisons of `#v2_audit` with `#print axioms` on 36 selected declarations. Checking that the 16 registered axiom statements match the mathematical literature requires human review of [`Facts/`](Facts/), [`FactsV2/`](FactsV2/), and [`LowerFive/Spec.lean`](LowerFive/Spec.lean).

---

## Axiom Boundary

Section and theorem references below to **AP** follow Anantharaman–Popa, *An introduction to $\mathrm{II}_1$ factors* ([V15 edition](https://www.math.ucla.edu/~popa/Books/IIunV15.pdf)), and **Taylor** refers to M. Taylor, *Borsuk's Theorem*.

### v1.0.0 External Inputs (`Facts/`, registered in `Approved.lean`)

| Code | Declaration | Statement | Source |
| :--- | :--- | :--- | :--- |
| `P01` | `II1.dimensionRange` | Range $[0,1]$ of the trace on projections | AP §4.1, Prop. 4.1.6 |
| `P02` | `II1.compareProj` | Comparison of projections by trace via partial isometries | AP §2.4, Cor. 2.4.11 |
| `P03` | `II1.polarExists` | Polar decomposition; left and right supports | AP §2.2, Prop. 2.2.4 |
| `P04` | `II1.supExists` | Suprema of arbitrary families of projections *(unused in v1; used in v2)* | AP Prop. 2.4.2 |
| `T01` | `II1.traceCS` | Cauchy–Schwarz inequality for $\tau$ | AP §§2.5, 2.6 |
| `T02` | `II1.traceDual` | $L^1$-duality for bounded elements | AP §2.2, Thm. 7.4.6(i), (7.10) |
| `T03` | `II1.orthogonalSum` | Strong orthogonal sums and trace additivity | AP §§2.4, 2.5 & Ch. 7 |
| `T04` | `II1.diagonalSum` | Uniformly bounded orthogonal diagonal sums | AP §§2.1, 2.4 |
| `T05` | `II1.strongMul` | Strong continuity of products on bounded sets | AP §2.1 |
| `T06` | `II1.strongTrace` | Strong continuity of $\tau$ on bounded sets | AP §2.5 & Ch. 7 |
| `S01` | `II1.borelExists` | Bounded Borel functional calculus & tracial spectral measure | AP §2.2, Prop. 2.2.1 |
| `S02` | `II1.scaleExists` | Continuous projection scale commuting with a normal element | AP §§2.4, 2.5, 4.1 (Lemma 2.2 of the accompanying paper + zero-corner extension) |
| `A01` | `borsukUlam` | Finite-dimensional Borsuk–Ulam theorem | Taylor, Cor. 1.3 |

### v2.0.0 External Inputs (`FactsV2/`, registered in `ApprovedV2.lean`)

| Code | Declaration | Statement | Source |
| :--- | :--- | :--- | :--- |
| `V01` | `FactsV2.tensorOpExists` | Spatial tensor product $M \,\overline{\otimes}\, M^{\mathrm{op}}$ with commuting isometric embeddings $L,R$ and product trace $\tau_A(L(x)R(y^{\mathrm{op}}))=\tau(x)\tau(y)$ | AP §5.1, Props. 5.1.2–5.1.3, and §13.1 |
| `V02` | `FactsV2.matrixFactorExists` | Finite matrix amplification $M_N(M)$ ($N\ge 1$) with matrix units $e_{ij}$, commuting embedding $\iota$, finite expansion, and $\tau_N(e_{ij}\iota(x))=\delta_{ij}\tau(x)/N$ | AP §4.2 and §5.1, Example 5.1.1(b), Prop. 5.1.3 |
| `V03` | `FactsV2.groupVNAExists` | Group von Neumann algebra $L(\Gamma)$ for a **nontrivial** countable i.c.c. group $\Gamma$ (`IsICC Γ := Nontrivial Γ ∧ ∀ g ≠ 1, Infinite (conjClass g)`), with left regular unitaries $\lambda_g$, canonical trace $\tau(\lambda_g)=\mathbf{1}_{g=1}$, and $L^2$-density of $\mathbb{C}[\Gamma]$ | Murray–von Neumann (1943); AP §1.3, Remark 1.3.7, (1.2), Prop. 1.3.9 & Def. 1.3.14 |

All six given-factor theorems in `LowerFive.Main` (`exact_five_freeZ2Triple*`, `exact_five_freeGroup*`) and `AuditReadback.arbitrary_z2Triple_realization` have **zero dependence on `V03`**. Machine-readable metadata is provided in [`docs/axioms.json`](docs/axioms.json).

---

## Declaration of Generative AI Use

During the preparation of this work, GPT-6.3-Astra (OpenAI, including via Codex) and Gemini Neon (Google) were used to assist with proof construction, mathematical verification, the Lean 4 formalization, adversarial refereeing, literature checking, and manuscript preparation. All formal proofs in this repository are machine-checked by the Lean 4.19.0 kernel relative to the 16-axiom boundary above.

---

## Citation & License

Copyright 2026–2027 Haobo Fan. This project is released under the **Apache License 2.0** ([`LICENSE`](LICENSE)).  
Machine-readable citation metadata is provided in [`CITATION.cff`](CITATION.cff) (ORCID: [`0009-0008-9801-8124`](https://orcid.org/0009-0008-9801-8124)).<br>
Zenodo archive: Concept DOI [`10.5281/zenodo.25412104`](https://doi.org/10.5281/zenodo.25412104) · Version 2.0.0 DOI [`10.5281/zenodo.25870809`](https://doi.org/10.5281/zenodo.25870809) · Version 1.0.0 DOI [`10.5281/zenodo.25412105`](https://doi.org/10.5281/zenodo.25412105).
