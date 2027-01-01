import LowerFive.PreMain
import LowerFive.Ch06_MatrixCovering

/-!
# Sharp five-block compression for the three-involution and free group factors

Chapter 6 supplies both initial kernel estimates. The upper bounds in
`Bridge345` and the projection formulation below use `Nodes.L45`.
Only the existence statements and the combined summary require V03.
-/

open Compression Compression.Book Compression.Library
namespace Compression.LowerFive.Main
open Ch02_03_04
universe u
set_option autoImplicit false

/-- The same triple, explicitly expressed in the half-trace projection coordinates `Pᵢ = (1 + Xᵢ)/2` of L45. -/
private theorem half_of_sym_explicit {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) {X : Fin 3 → M} (hX : SymInput F.tr X)
    (lower : ∀ (n : ℕ) (E : Fin n → M), Row X 1 E → 5 ≤ n) :
    HalfInput F.tr (fun i => (1 / 2 : ℝ) • (1 + X i)) ∧
      (∀ (n : ℕ) (E : Fin n → M), Partition (1 : M) E →
        (∀ j i, comp (E j) ((1 / 2 : ℝ) • (1 + X i)) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
      EqualBlocks F.tr (fun i => (1 / 2 : ℝ) • (1 + X i)) 5 := by
  let P : Fin 3 → M := fun i => positiveHalf (X i)
  have hP : HalfInput F.tr P := fun i =>
    ⟨positiveHalf_proj (hX i).1 (hX i).2.1, positiveHalf_trace F (hX i).2.2⟩
  have hc : center P = X := funext fun i => positiveHalf_center (X i)
  refine ⟨hP, ?_, Work.L45.result F P hP⟩
  intro n E hE hcomp
  apply lower n E
  rw [← hc]
  exact ⟨hE, fun j i => (centered_zero_iff (hE.proj j) i).mpr (hcomp j i)⟩

/-- Existential wrapper around `half_of_sym_explicit`. -/
private theorem half_of_sym {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) {X : Fin 3 → M} (hX : SymInput F.tr X)
    (lower : ∀ (n : ℕ) (E : Fin n → M), Row X 1 E → 5 ≤ n) :
    ∃ P : Fin 3 → M, HalfInput F.tr P ∧
      (∀ (n : ℕ) (E : Fin n → M), Partition (1 : M) E →
        (∀ j i, comp (E j) (P i) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
      EqualBlocks F.tr P 5 :=
  ⟨fun i => (1 / 2 : ℝ) • (1 + X i), half_of_sym_explicit F hX lower⟩

/-- Quantitative witnesses around the three canonical reflections. -/
theorem exact_five_freeZ2Triple (D : GroupVNAData Z2TripleGroup)
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧
      X_e 0 = D.triple.X₀ 0 ∧
      ‖X_e 1 - D.triple.X₀ 1‖ < 4 * Real.pi * e ∧
      D.F.n2 (X_e 2 - D.triple.X₀ 2) = 2 * Real.sqrt e ∧
      D.F.rk (X_e 2 - D.triple.X₀ 2) = 2 * e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F :=
  PreMain.freeZ2Triple_exact_five_of_microstates D e he_pos he_le
    (Ch06.freeTriple_microstatesKerLowerBound D.triple _)

/-- Joint witness statement linking the quantitative symmetry triple `X_e` and its
positive half-trace projections `P_e i = (1 / 2) • (1 + X_e i)`. -/
theorem exact_five_freeZ2Triple_joint (D : GroupVNAData Z2TripleGroup)
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧
      X_e 0 = D.triple.X₀ 0 ∧
      ‖X_e 1 - D.triple.X₀ 1‖ < 4 * Real.pi * e ∧
      D.F.n2 (X_e 2 - D.triple.X₀ 2) = 2 * Real.sqrt e ∧
      D.F.rk (X_e 2 - D.triple.X₀ 2) = 2 * e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F ∧
      HalfInput D.F.tr (fun i => (1 / 2 : ℝ) • (1 + X_e i)) ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Partition (1 : D.M) E →
        (∀ j i, comp (E j) ((1 / 2 : ℝ) • (1 + X_e i)) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
      EqualBlocks D.F.tr (fun i => (1 / 2 : ℝ) • (1 + X_e i)) 5 := by
  obtain ⟨X_e, hX, h0, h1, h2, hr, h4, lower, h5, sharp⟩ :=
    exact_five_freeZ2Triple D e he_pos he_le
  obtain ⟨hP, lowerP, eq5P⟩ := half_of_sym_explicit D.F hX lower
  exact ⟨X_e, hX, h0, h1, h2, hr, h4, lower, h5, sharp, hP, lowerP, eq5P⟩

/-- A single half-trace input attains five even for partitions of unequal traces. -/
theorem exact_five_freeZ2Triple_half (D : GroupVNAData Z2TripleGroup)
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    ∃ P_e : Fin 3 → D.M, HalfInput D.F.tr P_e ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Partition (1 : D.M) E →
        (∀ j i, comp (E j) (P_e i) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
      EqualBlocks D.F.tr P_e 5 := by
  obtain ⟨_, hX, _, _, _, _, _, lower, _, _⟩ := exact_five_freeZ2Triple D e he_pos he_le
  exact half_of_sym D.F hX lower

/-- Realize the three-involution group `Z2TripleGroup = ℤ₂ * ℤ₂ * ℤ₂`, keeping the
group-factor representation explicit in the conclusion. -/
theorem exists_freeZ2Triple_exact_five :
    ∃ D : GroupVNAData Z2TripleGroup, Bridge345.ExactFiveFactor D.F ∧
      ∃ P_e : Fin 3 → D.M, HalfInput D.F.tr P_e ∧
        (∀ (n : ℕ) (E : Fin n → D.M), Partition (1 : D.M) E →
          (∀ j i, comp (E j) (P_e i) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
        EqualBlocks D.F.tr P_e 5 := by
  obtain ⟨D⟩ := FactsV2.groupVNAExists z2TripleICC
  obtain ⟨_, hX, _, _, _, _, _, lower, _, sharp⟩ :=
    exact_five_freeZ2Triple D _ (by positivity) le_rfl
  exact ⟨D, sharp, half_of_sym D.F hX lower⟩

/-- Anonymous-factor corollary: there exists a complex II₁ factor whose exact
ordinary and equitracial three-projection compression constant is 5. -/
theorem exists_factor_exact_five :
    ∃ (M : Type) (_ : CStarAlgebra M) (_ : WStarAlgebra M) (F : II1 M),
      Bridge345.ExactFiveFactor F ∧
      ∃ P_e : Fin 3 → M, HalfInput F.tr P_e ∧
        (∀ (n : ℕ) (E : Fin n → M), Partition (1 : M) E →
          (∀ j i, comp (E j) (P_e i) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
        EqualBlocks F.tr P_e 5 := by
  obtain ⟨D, sharp, witness⟩ := exists_freeZ2Triple_exact_five
  exact ⟨D.M, D.cstar, D.wstar, D.F, sharp, witness⟩

/-- Any two distinct members of a countable free basis suffice. -/
theorem exact_five_freeGroup {ι : Type u} [Countable ι] (a b : ι) (hab : a ≠ b)
    (D : GroupVNAData (FreeGroup ι))
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧ ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F :=
  PreMain.freeGroup_exact_five_of_microstates a b hab D e he_pos he_le
    (Ch06.freeGroup_microstatesKerLowerBound D _ hab)

/-- Finite rank n ≥ 2, using the first two generators. -/
theorem exact_five_freeGroup_fin (n : ℕ) (hn : 2 ≤ n)
    (D : GroupVNAData (FreeGroup (Fin n)))
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧ ¬ OrdinaryZero X_e 4 ∧
      (∀ (m : ℕ) (E : Fin m → D.M), Row X_e 1 E → 5 ≤ m) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F :=
  exact_five_freeGroup ⟨0, by omega⟩ ⟨1, by omega⟩
    (fun h => Nat.zero_ne_one (congrArg Fin.val h)) D e he_pos he_le

/-- The countably generated free group. -/
theorem exact_five_freeGroup_nat (D : GroupVNAData (FreeGroup ℕ))
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧ ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F :=
  exact_five_freeGroup 0 1 Nat.zero_ne_one D e he_pos he_le

/-- Keep the group representation in the existential so the rank is explicit. -/
theorem exists_freeGroup_fin_exact_five (n : ℕ) (hn : 2 ≤ n) :
    ∃ D : GroupVNAData (FreeGroup (Fin n)), Bridge345.ExactFiveFactor D.F ∧
      ∃ P_e : Fin 3 → D.M, HalfInput D.F.tr P_e ∧
        (∀ (m : ℕ) (E : Fin m → D.M), Partition (1 : D.M) E →
          (∀ j i, comp (E j) (P_e i) = (1 / 2 : ℝ) • E j) → 5 ≤ m) ∧
        EqualBlocks D.F.tr P_e 5 := by
  obtain ⟨D⟩ := freeGroupFactor (Fin n)
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, fun h => Nat.zero_ne_one (congrArg Fin.val h)⟩
  obtain ⟨_, hX, _, lower, _, sharp⟩ := exact_five_freeGroup_fin n hn D _ (by positivity) le_rfl
  exact ⟨D, sharp, half_of_sym D.F hX lower⟩

/-- A realization of the countably generated case with a sharp projection input. -/
theorem exists_freeGroup_nat_exact_five :
    ∃ D : GroupVNAData (FreeGroup ℕ), Bridge345.ExactFiveFactor D.F ∧
      ∃ P_e : Fin 3 → D.M, HalfInput D.F.tr P_e ∧
        (∀ (n : ℕ) (E : Fin n → D.M), Partition (1 : D.M) E →
          (∀ j i, comp (E j) (P_e i) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
        EqualBlocks D.F.tr P_e 5 := by
  obtain ⟨D⟩ := freeGroupFactor ℕ ⟨0, 1, Nat.zero_ne_one⟩
  obtain ⟨_, hX, _, lower, _, sharp⟩ := exact_five_freeGroup_nat D _ (by positivity) le_rfl
  exact ⟨D, sharp, half_of_sym D.F hX lower⟩

/-- The universal upper bound and all three group-indexed sharpness conclusions
(`L(ℤ₂ * ℤ₂ * ℤ₂)`, `L(𝔽ₙ)` for every `2 ≤ n`, and `L(𝔽_∞)`). -/
theorem zenodo_v2_main :
    (∀ (M : Type u) [CStarAlgebra M] [WStarAlgebra M] (F : II1 M), Target F.tr 5) ∧
    (∃ D : GroupVNAData Z2TripleGroup, Bridge345.ExactFiveFactor D.F ∧
      ∃ P_e : Fin 3 → D.M, HalfInput D.F.tr P_e ∧
        (∀ (n : ℕ) (E : Fin n → D.M), Partition (1 : D.M) E →
          (∀ j i, comp (E j) (P_e i) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
        EqualBlocks D.F.tr P_e 5) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ D : GroupVNAData (FreeGroup (Fin n)), Bridge345.ExactFiveFactor D.F ∧
        ∃ P_e : Fin 3 → D.M, HalfInput D.F.tr P_e ∧
          (∀ (m : ℕ) (E : Fin m → D.M), Partition (1 : D.M) E →
            (∀ j i, comp (E j) (P_e i) = (1 / 2 : ℝ) • E j) → 5 ≤ m) ∧
          EqualBlocks D.F.tr P_e 5) ∧
    (∃ D : GroupVNAData (FreeGroup ℕ), Bridge345.ExactFiveFactor D.F ∧
      ∃ P_e : Fin 3 → D.M, HalfInput D.F.tr P_e ∧
        (∀ (n : ℕ) (E : Fin n → D.M), Partition (1 : D.M) E →
          (∀ j i, comp (E j) (P_e i) = (1 / 2 : ℝ) • E j) → 5 ≤ n) ∧
        EqualBlocks D.F.tr P_e 5) :=
  ⟨fun _ _ _ F => Work.L45.result F, exists_freeZ2Triple_exact_five,
    exists_freeGroup_fin_exact_five, exists_freeGroup_nat_exact_five⟩

end Compression.LowerFive.Main
