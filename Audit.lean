import Approved
import ApprovedV2
import Nodes.Quarter
import Nodes.U50
import Nodes.L45
import Nodes.L46
import Nodes.L47
import Nodes.L05
import Nodes.Example
import LowerFive.Main
import LowerFive.S7_HaarFreeness
import LowerFive.FourOrMore

/-!
Top-level verification script for the Lean 4 formalization of
"Common Zero Compressions of Trace-Zero Symmetries in II₁ Factors" (v2.1.0).

Running `lake build` (or `lake build Audit`) compiles all 347 library modules
(115 from v1.0.0, 231 from v2.0.0, and `LowerFive.FourOrMore` from v2.1.0) and performs:
  1. `#node_audit` on all 16 v1.0.0 headline declarations (verified strictly within
     the 13 v1 external inputs, with zero dependence on V01–V03);
  2. `#v2_audit` on all 21 v2.0.0 targets (11 public theorems in `LowerFive.Main`,
     2 Chapter 6 microstates bounds, 3 zero-axiom `IsICC` exclusions, and 5
     zero-axiom Haar asymptotic freeness theorems);
  3. `#node_audit` on all 9 v2.1.0 Section 3 declarations in `LowerFive.FourOrMore`
     (`C_m(M) = C_m^eq(M) = ∞` for `m ≥ 4`, `γ_m(M) = 0`, stability, and Prop. 3.4
     exact minima `k = 2, 3, 4`, using only v1 projection axioms `P01–P03`);
  4. Independent pinned signature checks for every public theorem in `LowerFive.Main`;
  5. A self-contained elementary algebraic readback (`AuditReadback`, 6 theorems)
     unrolling all block, orthogonality, trace, and compression conditions directly
     in terms of ring multiplication, `star`, and `F.tau`.
-/

-- ============================================================================
-- Part I (v1.0.0): Section 2 sharp 1/4 & variable-trace bounds
-- ============================================================================
#node_audit Compression.Work.Quarter.inertia_upper
#node_audit Compression.Work.Quarter.inertia_attained
#node_audit Compression.Work.Quarter.quarter_existence_sym
#node_audit Compression.Work.Quarter.quarter_existence_half
#node_audit Compression.Work.Quarter.quarter_sharpness_sym
#node_audit Compression.Work.Quarter.quarter_sharpness_half
#node_audit Compression.Work.Quarter.corollary_two
#node_audit Compression.Work.Quarter.variable_trace_existence
#node_audit Compression.Work.Quarter.variable_trace_sharpness
#node_audit Compression.Work.Quarter.result

-- ============================================================================
-- Part II (v1.0.0): Section 5 & Appendices A–D universal five-block upper bound
-- ============================================================================
#node_audit Compression.Work.U50.bounds_four_to_six_witnesses
#node_audit Compression.Work.L45.bounds_four_to_five_witnesses
#node_audit Compression.Work.L46.prescribed_traces_perm
#node_audit Compression.Work.L46.closure_commonTraces
#node_audit Compression.Work.L47.of_five_blocks
#node_audit Compression.Work.L47.result

-- ============================================================================
-- Part III (v2.0.0): Sharp five-block optimality for P = L(ℤ₂*ℤ₂*ℤ₂) and L(𝔽ₙ)
-- ============================================================================
#v2_audit Compression.LowerFive.Main.exact_five_freeZ2Triple
#v2_audit Compression.LowerFive.Main.exact_five_freeZ2Triple_joint
#v2_audit Compression.LowerFive.Main.exact_five_freeZ2Triple_half
#v2_audit Compression.LowerFive.Main.exact_five_freeGroup
#v2_audit Compression.LowerFive.Main.exact_five_freeGroup_fin
#v2_audit Compression.LowerFive.Main.exact_five_freeGroup_nat
#v2_audit Compression.LowerFive.Main.exists_freeZ2Triple_exact_five
#v2_audit Compression.LowerFive.Main.exists_factor_exact_five
#v2_audit Compression.LowerFive.Main.exists_freeGroup_fin_exact_five
#v2_audit Compression.LowerFive.Main.exists_freeGroup_nat_exact_five
#v2_audit Compression.LowerFive.Main.zenodo_v2_main

-- Chapter 6 microstates kernel dimension lower bounds (exact v1 axioms only, no V01–V03)
#v2_audit Compression.LowerFive.Ch06.freeTriple_microstatesKerLowerBound
#v2_audit Compression.LowerFive.Ch06.freeGroup_microstatesKerLowerBound

-- Soundness boundary checks for IsICC (zero external axioms)
#v2_audit Compression.LowerFive.FactsV2.not_isICC_punit
#v2_audit Compression.LowerFive.FactsV2.not_isICC_finite
#v2_audit Compression.LowerFive.FactsV2.not_isICC_abelian

-- Standalone Haar asymptotic freeness theorems (zero external axioms)
#v2_audit Compression.LowerFive.S7.haarUnitary_pow_trace_tendsto
#v2_audit Compression.LowerFive.S7.haarUnitaries_word_trace_tendsto
#v2_audit Compression.LowerFive.S7.haarReflections_word_trace_tendsto
#v2_audit Compression.LowerFive.S7.haarReflections_finite_words_high_probability
#v2_audit Compression.LowerFive.S7.haarUnitaries_finite_words_high_probability

-- ============================================================================
-- Part III-B (v2.1.0): Section 3 — C_m(M) = C_m^eq(M) = ∞ for m ≥ 4 & Prop. 3.4
-- (Strictly within v1 projection axioms P01–P03; zero dependence on V01–V03)
-- ============================================================================
#node_audit Compression.LowerFive.FourOrMore.matrixEmbedding
#node_audit Compression.LowerFive.FourOrMore.theorem3_1_four_symmetries
#node_audit Compression.LowerFive.FourOrMore.corollary3_2_m_ge_four
#node_audit Compression.LowerFive.FourOrMore.no_universal_bound_m_ge_four
#node_audit Compression.LowerFive.FourOrMore.no_universal_half_bound_m_ge_four
#node_audit Compression.LowerFive.FourOrMore.gamma_m_zero
#node_audit Compression.LowerFive.FourOrMore.remark3_3_approx_stability
#node_audit Compression.LowerFive.FourOrMore.remark3_3_partition_bound
#node_audit Compression.LowerFive.FourOrMore.proposition3_4_triple_exact_2_3_4

-- ============================================================================
-- Part IV: Independent plain-algebraic readback & pinned signature checks
-- ============================================================================
namespace AuditReadback
open Compression Compression.Book Compression.Library Compression.LowerFive

universe u
set_option autoImplicit false

/-- Three self-adjoint idempotents of trace 1/2, stated directly in ring/trace terms. -/
def HalfTriple {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (P : Fin 3 → M) : Prop :=
  ∀ i, P i * P i = P i ∧ star (P i) = P i ∧ (F.tau (P i)).re = 1 / 2

/-- An ordinary n-block simultaneous 1/2-compression partition (arbitrary traces,
zero blocks permitted), stated directly in ring/star terms. -/
def ValidPartition {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (P : Fin 3 → M) {n : ℕ} (E : Fin n → M) : Prop :=
  (∀ j, E j * E j = E j ∧ star (E j) = E j) ∧
  (∀ j k, j ≠ k → E j * E k = 0) ∧
  (∑ j, E j) = 1 ∧
  ∀ j i, E j * P i * E j = (1 / 2 : ℝ) • E j

/-- Existence of five nonzero equal-trace (1/5) simultaneous 1/2-compression blocks. -/
def HasEqualFive {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (P : Fin 3 → M) : Prop :=
  ∃ E : Fin 5 → M, ValidPartition P E ∧ ∀ j, (F.tau (E j)).re = 1 / 5 ∧ E j ≠ 0

/-- A hard triple in `F` admitting five nonzero equal-trace blocks while ruling out
every ordinary simultaneous 1/2-compression partition of size `< 5`. -/
def SharpFiveWitness {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) : Prop :=
  ∃ P : Fin 3 → M, HalfTriple F P ∧ HasEqualFive F P ∧
    ∀ (n : ℕ) (E : Fin n → M), ValidPartition P E → 5 ≤ n

private theorem equalFive_of_equalBlocks {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (P : Fin 3 → M) (h : EqualBlocks F.tr P 5) : HasEqualFive F P := by
  obtain ⟨E, hp, ht, hc⟩ := h
  refine ⟨E, ⟨fun j => ⟨(hp.proj j).sq, (hp.proj j).sa⟩, hp.sep, hp.tot, hc⟩, ?_⟩
  intro j
  have he : (F.tau (E j)).re = 1 / 5 := by
    change F.tr (E j) = 1 / 5
    simpa using ht j
  refine ⟨he, ?_⟩
  intro hzero
  rw [hzero, map_zero] at he
  norm_num at he

private theorem sharpFive_of_main {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M)
    (h : ∃ P : Fin 3 → M, HalfInput F.tr P ∧
          (∀ (n : ℕ) (E : Fin n → M), Partition (1 : M) E →
            (∀ j i, comp (E j) (P i) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
          EqualBlocks F.tr P 5) : SharpFiveWitness F := by
  obtain ⟨P, hp, hmin, h5⟩ := h
  refine ⟨P, fun i => ⟨(hp i).1.sq, (hp i).1.sa, (hp i).2⟩, equalFive_of_equalBlocks F P h5, ?_⟩
  intro n E hE
  exact hmin n E ⟨fun j => ⟨(hE.1 j).1, (hE.1 j).2⟩, hE.2.1, hE.2.2.1⟩ hE.2.2.2

/-- Unrolled universal upper bound (`C₃(M) ≤ C₃^eq(M) ≤ 5`) for every II₁ factor `F`. -/
theorem expanded_upper {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (P : Fin 3 → M) (hp : HalfTriple F P) : HasEqualFive F P :=
  equalFive_of_equalBlocks F P
    (Compression.Work.L45.result F P (fun i => ⟨⟨(hp i).1, (hp i).2.1⟩, (hp i).2.2⟩))

/-- Unrolled sharpness on any given realization of `L(ℤ₂ * ℤ₂ * ℤ₂)` (without V03). -/
theorem arbitrary_z2Triple_realization (D : GroupVNAData Z2TripleGroup) :
    SharpFiveWitness D.F :=
  sharpFive_of_main D.F
    (Main.exact_five_freeZ2Triple_half D _ (by positivity) le_rfl)

/-- Unrolled combined optimality statement (`C₃ = C₃^eq = 5` on `L(ℤ₂*ℤ₂*ℤ₂)` and `L(𝔽ₙ)`,
`2 ≤ n ≤ ∞`, together with universal five-block attainment on every II₁ factor). -/
theorem sharp_unrolled :
    (∀ (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) (P : Fin 3 → M),
      HalfTriple F P → HasEqualFive F P) ∧
    (∃ D : GroupVNAData Z2TripleGroup, SharpFiveWitness D.F) ∧
    (∀ n : ℕ, 2 ≤ n → ∃ D : GroupVNAData (FreeGroup (Fin n)), SharpFiveWitness D.F) ∧
    (∃ D : GroupVNAData (FreeGroup ℕ), SharpFiveWitness D.F) := by
  obtain ⟨_, ⟨D, _, hz⟩, hfin, ⟨G, _, hg⟩⟩ := Main.zenodo_v2_main.{u}
  refine ⟨fun _ _ _ F P hp => expanded_upper F P hp, ⟨D, sharpFive_of_main _ hz⟩, ?_,
    ⟨G, sharpFive_of_main _ hg⟩⟩
  intro n hn
  obtain ⟨H, _, hh⟩ := hfin n hn
  exact ⟨H, sharpFive_of_main _ hh⟩

-- Pinned exact-type regression guards for all 11 public theorems in `LowerFive.Main`.
private def sharp {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) : Prop :=
  (∀ n < 5, ¬ OrdinaryTarget F.tr n) ∧ (∀ n < 5, ¬ Target F.tr n) ∧
  OrdinaryTarget F.tr 5 ∧ Target F.tr 5

private def hardP {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) (P : Fin 3 → M) : Prop :=
  HalfInput F.tr P ∧
  (∀ (n : ℕ) (E : Fin n → M), Partition (1 : M) E →
    (∀ j i, E j * P i * E j = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
  EqualBlocks F.tr P 5

private def hardX {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) (X : Fin 3 → M) : Prop :=
  (¬ ∃ E : Fin 4 → M, Row X 1 E) ∧
  (∀ (n : ℕ) (E : Fin n → M), Row X 1 E → 5 ≤ n) ∧
  EqualZero F.tr X 5 ∧ sharp F

private def realized (Γ : Type) [Group Γ] : Prop :=
  ∃ D : GroupVNAData Γ, sharp D.F ∧ ∃ P, hardP D.F P

private def forFree {ι : Type u} (D : GroupVNAData (FreeGroup ι)) : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ (10 : ℝ)⁻¹ ^ 12 → ∃ X, SymInput D.F.tr X ∧ hardX D.F X

example : ∀ (D : GroupVNAData Z2TripleGroup) (e : ℝ), 0 < e → e ≤ (10 : ℝ)⁻¹ ^ 12 →
    ∃ X, SymInput D.F.tr X ∧ X 0 = D.triple.X₀ 0 ∧
      ‖X 1 - D.triple.X₀ 1‖ < 4 * Real.pi * e ∧
      D.F.n2 (X 2 - D.triple.X₀ 2) = 2 * Real.sqrt e ∧
      D.F.rk (X 2 - D.triple.X₀ 2) = 2 * e ∧ hardX D.F X :=
  @Main.exact_five_freeZ2Triple

example : ∀ (D : GroupVNAData Z2TripleGroup) (e : ℝ), 0 < e → e ≤ (10 : ℝ)⁻¹ ^ 12 →
    ∃ X, SymInput D.F.tr X ∧ X 0 = D.triple.X₀ 0 ∧
      ‖X 1 - D.triple.X₀ 1‖ < 4 * Real.pi * e ∧
      D.F.n2 (X 2 - D.triple.X₀ 2) = 2 * Real.sqrt e ∧
      D.F.rk (X 2 - D.triple.X₀ 2) = 2 * e ∧
      (¬ ∃ E : Fin 4 → D.M, Row X 1 E) ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X 5 ∧ sharp D.F ∧
      hardP D.F (fun i => (1 / 2 : ℝ) • (1 + X i)) :=
  @Main.exact_five_freeZ2Triple_joint

example : ∀ (D : GroupVNAData Z2TripleGroup) (e : ℝ), 0 < e → e ≤ (10 : ℝ)⁻¹ ^ 12 →
    ∃ P, hardP D.F P := @Main.exact_five_freeZ2Triple_half

example : realized Z2TripleGroup := @Main.exists_freeZ2Triple_exact_five

example : ∃ (M : Type) (_ : CStarAlgebra M) (_ : WStarAlgebra M) (F : II1 M),
    sharp F ∧ ∃ P, hardP F P := @Main.exists_factor_exact_five

example : ∀ {ι : Type u} [Countable ι] (a b : ι), a ≠ b →
    ∀ D : GroupVNAData (FreeGroup ι), forFree D := @Main.exact_five_freeGroup.{u}

example : ∀ n : ℕ, 2 ≤ n → ∀ D : GroupVNAData (FreeGroup (Fin n)), forFree D :=
  @Main.exact_five_freeGroup_fin

example : ∀ D : GroupVNAData (FreeGroup ℕ), forFree D := @Main.exact_five_freeGroup_nat

example : ∀ n : ℕ, 2 ≤ n → realized (FreeGroup (Fin n)) := @Main.exists_freeGroup_fin_exact_five

example : realized (FreeGroup ℕ) := @Main.exists_freeGroup_nat_exact_five

example :
    (∀ (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (F : II1 M), Target F.tr 5) ∧
    realized Z2TripleGroup ∧
    (∀ n : ℕ, 2 ≤ n → realized (FreeGroup (Fin n))) ∧
    realized (FreeGroup ℕ) :=
  @Main.zenodo_v2_main.{u}

/-- Unrolled Section 3 unboundedness (`C_m(M) = C_m^eq(M) = ∞` for every `m ≥ 4`),
stated directly in ring, star, and trace terms. -/
theorem m_ge_four_unbounded_sym {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (m : ℕ) (hm : 4 ≤ m) (N : ℕ) :
    ∃ A : Fin m → M,
      (∀ i, star (A i) = A i ∧ A i * A i = 1 ∧ (F.tau (A i)).re = 0) ∧
      ¬ ∃ (n : ℕ) (_ : n ≤ N) (E : Fin n → M),
        (∀ j, star (E j) = E j ∧ E j * E j = E j) ∧
        (∀ j l, j ≠ l → E j * E l = 0) ∧
        (∑ j, E j) = 1 ∧
        ∀ j i, E j * A i * E j = 0 := by
  obtain ⟨A, hA, hN⟩ := FourOrMore.no_universal_bound_m_ge_four F m hm N
  refine ⟨A, hA, ?_⟩
  rintro ⟨n, hn, E, hp, hs, ht, hz⟩
  exact (Nat.not_lt.mpr hn) (hN n E ⟨⟨fun j => ⟨(hp j).2, (hp j).1⟩, hs, ht⟩, hz⟩)

/-- Unrolled Section 3 unboundedness in half-trace projection coordinates. -/
theorem m_ge_four_unbounded_half {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (m : ℕ) (hm : 4 ≤ m) (N : ℕ) :
    ∃ P : Fin m → M,
      (∀ i, star (P i) = P i ∧ P i * P i = P i ∧ (F.tau (P i)).re = 1 / 2) ∧
      ¬ ∃ (n : ℕ) (_ : n ≤ N) (E : Fin n → M),
        (∀ j, star (E j) = E j ∧ E j * E j = E j) ∧
        (∀ j l, j ≠ l → E j * E l = 0) ∧
        (∑ j, E j) = 1 ∧
        ∀ j i, E j * P i * E j = (1 / 2 : ℝ) • E j := by
  obtain ⟨P, hP, hN⟩ := FourOrMore.no_universal_half_bound_m_ge_four F m hm N
  refine ⟨P, fun i => ⟨(hP i).1.sa, (hP i).1.sq, (hP i).2⟩, ?_⟩
  rintro ⟨n, hn, E, hp, hs, ht, hz⟩
  exact (Nat.not_lt.mpr hn) (hN n E ⟨⟨fun j => ⟨(hp j).2, (hp j).1⟩, hs, ht⟩, hz⟩)

/-- Unrolled Proposition 3.4: exact triple minima `k = 2, 3, 4` in every II₁ factor. -/
theorem triple_exact_2_3_4 {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (k : ℕ) (hlo : 2 ≤ k) (hhi : k ≤ 4) :
    ∃ X : Fin 3 → M,
      (∀ i, star (X i) = X i ∧ X i * X i = 1 ∧ (F.tau (X i)).re = 0) ∧
      (∀ (n : ℕ) (E : Fin n → M),
        (∀ j, star (E j) = E j ∧ E j * E j = E j) →
        (∀ j l, j ≠ l → E j * E l = 0) → (∑ j, E j) = 1 →
        (∀ j i, E j * X i * E j = 0) → k ≤ n) ∧
      ∃ E : Fin k → M,
        (∀ j, star (E j) = E j ∧ E j * E j = E j ∧
          E j ≠ 0 ∧ (F.tau (E j)).re = 1 / (k : ℝ)) ∧
        (∀ j l, j ≠ l → E j * E l = 0) ∧ (∑ j, E j) = 1 ∧
        ∀ j i, E j * X i * E j = 0 := by
  obtain ⟨X, hX, hb, E, hE, htr⟩ := FourOrMore.proposition3_4_triple_exact_2_3_4 F k (by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega)
  refine ⟨X, hX, fun n D hp hs ht hz => hb n D
    ⟨⟨fun j => ⟨(hp j).2, (hp j).1⟩, hs, ht⟩, hz⟩, E, ?_, hE.sep, hE.tot, hE.kill⟩
  intro j
  refine ⟨(hE.proj j).sa, (hE.proj j).sq, ?_, htr j⟩
  intro hz
  have he := htr j
  rw [hz, map_zero] at he
  have hkpos : 0 < k := by omega
  exact (by positivity : 0 < 1 / (k : ℝ)).ne he

#v2_audit expanded_upper
#v2_audit arbitrary_z2Triple_realization
#v2_audit sharp_unrolled
#node_audit m_ge_four_unbounded_sym
#node_audit m_ge_four_unbounded_half
#node_audit triple_exact_2_3_4

end AuditReadback
