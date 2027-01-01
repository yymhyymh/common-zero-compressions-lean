# Changelog

All notable changes to this formalization are documented in this file.

## [2.1.0] - 2027-01-02

### Added
- **Block counts for four or more symmetries.** The new module `LowerFive/FourOrMore.lean` covers Theorem 3.1 through Proposition 3.4 (989 lines and 66 source theorem declarations). Together with the earlier results, it establishes the optimal uniform block bounds over all complex type $\mathrm{II}_1$ factors. The bounds are 2 for one or two inputs, 5 for three inputs, and unbounded for four or more. The exact value for triples in a general fixed factor remains open. The new results use only `P01`, `P02` and `P03` among the registered external axioms.
  - `matrixEmbedding` constructs a unital trace-preserving embedding of $M_n(\mathbb C)$ for $n\ge1$ using `P01` and `P02`.
  - `theorem3_1_four_symmetries` and `corollary3_2_m_ge_four` give, for every $m\ge4$ and $k\ge2$, an $m$-tuple admitting $k$ equal blocks and no partition into fewer blocks, with maximum common null trace $1/k$.
  - `no_universal_bound_m_ge_four`, `no_universal_half_bound_m_ge_four` and `gamma_m_zero` express the lack of a finite uniform bound and the vanishing infimum of the supremal common null trace.
  - `remark3_3_approx_stability` and `remark3_3_partition_bound` give the lower bound for the constructed tuples even with small operator-norm errors. For any projection $e$, the condition $\max_i\lVert eA_i e\rVert \le \varepsilon < 1/(2k)$ implies $\tau(e) \le 1/k$.
  - `proposition3_4_triple_exact_2_3_4` realizes each of the minimum block counts 2, 3 and 4 for triples in every factor.
- **Audit & verification updates (`Audit.lean`, `scripts/verify.py`)**: added 9 `#node_audit` checks for `LowerFive.FourOrMore` plus 3 unrolled plain-algebraic Section 3 readback theorems (`m_ge_four_unbounded_sym`, `m_ge_four_unbounded_half`, `triple_exact_2_3_4`) and automated `≤ {P01, P02, P03}` axiom-boundary pinning.
- **Documentation.** Added the Zenodo concept DOI badge (`10.5281/zenodo.25412104`) and a summary table distinguishing uniform bounds from values for individual factors.

### Unchanged from v2.0.0
- The 115 v1 library files and the 231 library files added in v2.0.0 are unchanged. The separate top-level `Audit.lean` has been updated for v2.1.0.

## [2.0.0] - 2027-01-01

### Added
- **Sharp five-block optimality (`LowerFive/`)**: complete Lean 4.19.0 formalization (231 new Lean modules, 43,997 lines including 7 vendored Mathlib `c44e0c8e` files) proving with no remaining research hypotheses:
  - $C_3(P) = C_3^{\mathrm{eq}}(P) = 5$ for the free-product reflection factor $P = L(\mathbb{Z}_2 * \mathbb{Z}_2 * \mathbb{Z}_2)$;
  - $C_3(L(\mathbb{F}_n)) = C_3^{\mathrm{eq}}(L(\mathbb{F}_n)) = 5$ for every free group factor $L(\mathbb{F}_n)$ ($2 \le n \le \infty$).
  - In each of these factors, there exists a triple of trace-zero symmetries for which every simultaneous zero-compression partition has at least five blocks, even when the traces are arbitrary and zero blocks are permitted; the same triple admits a partition into five blocks of trace $1/5$ each via v1.0.0 (`Nodes/L45.lean`).
- **Top-level v2 theorems (`LowerFive/Main.lean`)**: 11 public headline theorems including group-indexed realizations (`exists_freeZ2Triple_exact_five`, `exists_freeGroup_fin_exact_five`, `exists_freeGroup_nat_exact_five`), quantitative witnesses (`exact_five_freeZ2Triple`, `exact_five_freeZ2Triple_joint`), and the combined master theorem `zenodo_v2_main`.
- **v2 axiom boundary & auditor (`ApprovedV2.lean`, `FactsV2/`, `docs/axioms.json`)**:
  - Three textbook existence axioms `V01` (spatial tensor product $M \,\overline{\otimes}\, M^{\mathrm{op}}$), `V02` (finite matrix amplification $M_N(M)$), and `V03` (group von Neumann algebra $L(\Gamma)$ for nontrivial countable i.c.c. groups).
  - Zero-external-axiom soundness boundary theorems excluding trivial, finite, and abelian groups from `IsICC` (`not_isICC_punit`, `not_isICC_finite`, `not_isICC_abelian`).
  - Standalone zero-external-axiom Haar asymptotic freeness module (`LowerFive/S7_HaarFreeness.lean`).
- **Upgraded top-level verification (`Audit.lean`, `scripts/verify.py`)**:
  - Unified `Audit.lean` importing all 346 library modules and running 16 v1 `#node_audit` checks, 21 v2 headline `#v2_audit` checks, 3 additional `AuditReadback` `#v2_audit` checks (unrolling all projection, orthogonality, trace, and compression conditions directly in ring/trace terms), and 11 pinned signature guards.
  - Portable zero-dependency verification script `scripts/verify.py` integrated into GitHub Actions CI.
- **Vendored Mathlib provenance (`LowerFive/Mathlib/PROVENANCE.md`, `LowerFive/Mathlib/LICENSE`)**: Apache-2.0 license and exact diff provenance for the 7 vendored Mathlib `c44e0c8e` files.

### Unchanged from v1.0.0
- All 115 v1.0.0 Lean source files (`base/lean/`, `Approved.lean`, `Facts/`, `Nodes/`), the 13 v1 external axioms, and all 16 v1 `#node_audit` headline results remain intact and strictly independent of `V01–V03`.

## [1.0.0] - 2026-12-19

### Added
- Initial Lean 4.19.0 release (116 Lean files, ~61,800 lines) formalizing Section 2 (sharp $1/4$-trace and variable-trace $g(\alpha)$ bounds, `Nodes/Quarter.lean`), Section 5 & Appendices A–D (universal prescribed-trace five-block upper bound $4 \le C_3(M) \le C_3^{\mathrm{eq}}(M) \le 5$, closure of universally attainable trace vectors, order-five cyclic averaging, commutator and nilpotent real-part corollaries, `Nodes/L45.lean`–`L47.lean`), and the independent equal-trace six-block precursor (`Nodes/U50.lean`).
