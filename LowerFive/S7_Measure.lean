import Approved
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.MeanValue

/-! Compact unitary groups, normalized Haar measure and differentiation on compact spaces. -/

noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev U (n : ℕ) := unitaryGroup (Fin n) ℂ

variable {n : ℕ}

@[simp] lemma val_mul (u v : U n) : (↑(u * v) : M n) = (u : M n) * v := rfl
@[simp] lemma val_inv (u : U n) : (↑u⁻¹ : M n) = star (u : M n) := rfl
@[simp] lemma val_one : (↑(1 : U n) : M n) = 1 := rfl
@[simp] lemma star_val_mul (u : U n) : star (u : M n) * u = 1 := u.prop.1
@[simp] lemma mul_star_val (u : U n) : (u : M n) * star (u : M n) = 1 := u.prop.2

instance unitaryTopGroup (n : ℕ) : IsTopologicalGroup (U n) where
  continuous_inv := continuous_subtype_val.star.subtype_mk _

instance unitaryCompact (n : ℕ) : CompactSpace (U n) := by
  letI : ProperSpace (M n) := FiniteDimensional.proper ℝ _
  apply isCompact_iff_compactSpace.mp
  apply Metric.isCompact_iff_isClosed_bounded.mpr
  constructor
  · exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)
  · apply (Metric.isBounded_closedBall (x := (0 : M n)) (r := 1)).subset
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases subsingleton_or_nontrivial (M n) with h|h
    · rw [Subsingleton.elim x 0, norm_zero]
      exact zero_le_one
    · exact (CStarRing.norm_coe_unitary (⟨x, hx⟩ : U n)).le

instance unitaryMeasurable (n : ℕ) : MeasurableSpace (U n) := borel _
instance unitaryBorel (n : ℕ) : BorelSpace (U n) := ⟨rfl⟩

def whole (n : ℕ) : TopologicalSpace.PositiveCompacts (U n) :=
  ⟨⟨Set.univ, isCompact_univ⟩, by simp⟩

def μU (n : ℕ) : Measure (U n) := Measure.haarMeasure (whole n)

instance unitaryHaar (n : ℕ) : (μU n).IsHaarMeasure := by unfold μU; infer_instance
instance unitaryProb (n : ℕ) : IsProbabilityMeasure (μU n) :=
  ⟨Measure.haarMeasure_self (K₀ := whole n)⟩

theorem haar_unique (ν : Measure (U n)) [ν.IsMulLeftInvariant] [IsProbabilityMeasure ν] :
    ν = μU n := by
  rw [Measure.haarMeasure_unique ν (whole n)]
  change ν Set.univ • μU n = _
  rw [measure_univ, one_smul]

instance unitaryRight (n : ℕ) : (μU n).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    letI := isProbabilityMeasure_map (μ := μU n) (measurable_mul_const g).aemeasurable
    exact haar_unique _

section Compact
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma cint {E : Type} [NormedAddCommGroup E] {f : Ω → E} (h : Continuous f) :
    Integrable f μ := h.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Compact-domain version of the dominated derivative theorem. The slope bound is
obtained by the mean value inequality before applying Bochner dominated convergence. -/
theorem hasDerivAt_integral_of_dominated_loc_of_deriv_le
    {F D : ℝ → Ω → ℂ} (hc : ∀ t, Continuous (F t))
    (hd : ∀ t x, HasDerivAt (fun s => F s x) (D t x) t)
    (C : ℝ) (hb : ∀ t x, ‖D t x‖ ≤ C) :
    HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, D 0 x ∂μ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  let S := fun (t : ℝ) (x : Ω) => slope (fun s => F s x) 0 t
  have hS (t : ℝ) : Continuous (S t) := by
    simp only [S, slope_def_module]
    exact continuous_const.smul ((hc t).sub (hc 0))
  have hlim := tendsto_integral_filter_of_dominated_convergence (μ := μ)
    (F := S) (f := D 0) (l := 𝓝[≠] (0 : ℝ)) (fun _ => C)
    (.of_forall fun t => (hS t).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hne : t ≠ 0 := ht
      refine ae_of_all _ fun x => ?_
      have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun s => F s x) (f' := fun s => D s x)
        (fun s _ => (hd s x).hasDerivWithinAt) (fun s _ => hb s x)
        (Set.mem_univ 0) (Set.mem_univ t)
      simp only [S, slope_def_module, norm_smul, norm_inv, sub_zero] at *
      rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hne), mul_comm]
      exact h)
    (integrable_const C) (ae_of_all _ fun x => (hasDerivAt_iff_tendsto_slope.mp (hd 0 x)))
  refine hlim.congr' (.of_forall fun t => ?_)
  simp only [S, slope_def_module, integral_smul, integral_sub (cint (hc t)) (cint (hc 0))]

/-- An invariant flow with a continuous infinitesimal derivative has zero mean derivative. -/
theorem flow_zero (μ : Measure Ω) [IsFiniteMeasure μ] (T : ℝ → Ω → Ω)
    (hT : ∀ t, Continuous (T t)) (h0 : ∀ x, T 0 x = x)
    (hinv : ∀ t, MeasurePreserving (T t) μ μ)
    {f D : Ω → ℂ} (hf : Continuous f) (hD : Continuous D)
    (hd : ∀ t x, HasDerivAt (fun s => f (T s x)) (D (T t x)) t) :
    ∫ x, D x ∂μ = 0 := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hD.continuousOn
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (F := fun t x => f (T t x)) (D := fun t x => D (T t x))
    (fun t => hf.comp (hT t)) hd C (fun t x => hC _ (Set.mem_univ _))
  have he (t : ℝ) : (∫ x, f (T t x) ∂μ) = ∫ x, f x ∂μ := by
    rw [← integral_map (hinv t).measurable.aemeasurable hf.aestronglyMeasurable, (hinv t).map_eq]
  simp only [he, h0] at h
  exact h.unique (hasDerivAt_const _ _)

end Compact

end Compression.LowerFive.S7
