import LowerFive.S2_RelativeFree
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! A spectral cut in a corner. The scalar measure includes the ambient
zero atom, so the cut explicitly removes zero. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b c H : M}

def cutSet (s : ℝ) := Ioi s \ {0}

theorem measurable_cutSet (s : ℝ) : MeasurableSet (cutSet s) :=
  measurableSet_Ioi.diff (measurableSet_singleton _)

theorem valid_chi_bound (S : Set ℝ) (t : ℝ) : ‖chi S t‖ ≤ 1 := by
  unfold chi
  split <;> simp

theorem cut_continuous (hs : star H = H)
    (hn : ∀ t : ℝ, t ≠ 0 → F.spectral H {t} = 0) :
    Continuous fun s => F.tr (F.spectral H (cutSet s)) := by
  haveI := F.borel.prob hs
  have he : (fun s => F.tr (F.spectral H (cutSet s))) =
      fun s => (∫ u, chi (cutSet s) u ∂F.borel.μ H).re := by
    funext s
    exact congrArg Complex.re (F.borel.trace hs (validChi H (measurable_cutSet s))).2
  rw [he]
  refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun s => ?_)
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun v =>
      (validChi H (measurable_cutSet v)).1.aestronglyMeasurable
  · exact Eventually.of_forall fun v => ae_of_all _ (valid_chi_bound (cutSet v))
  · exact integrable_const _
  · have hne : ∀ᵐ t ∂F.borel.μ H, t ≠ 0 → s ≠ t := by
      by_cases h : s = 0
      · exact ae_of_all _ fun _ ht => h.symm ▸ Ne.symm ht
      have hz := F.spectral_mass hs (measurableSet_singleton s)
      rw [hn s h,map_zero,Measure.real] at hz
      have hμ := (ENNReal.toReal_eq_zero_iff _).mp hz.symm
      have ha : ∀ᵐ t ∂F.borel.μ H, t ∉ ({s} : Set ℝ) :=
        ae_iff.mpr (by simpa using hμ.resolve_right (measure_ne_top _ _))
      filter_upwards [ha] with t ht
      exact fun _ => Ne.symm ht
    filter_upwards [hne] with t ht
    apply tendsto_const_nhds.congr'
    by_cases h : t = 0
    · exact Eventually.of_forall fun v => by simp [chi,cutSet,h]
    · rcases lt_or_gt_of_ne (ht h) with hst|hst
      · filter_upwards [gt_mem_nhds hst] with v hv
        simp [chi,cutSet,hst,hv]
      · filter_upwards [lt_mem_nhds hst] with v hv
        simp [chi,cutSet,not_lt.mpr hst.le,not_lt.mpr hv.le]

theorem exists_cut (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (ha : ∀ t : ℝ, comp b (F.spectral H {t}) = 0)
    {e : ℝ} (he : 0 ≤ e) (hu : e ≤ F.tr b) :
    ∃ s : ℝ, Piece (F.spectral H (cutSet s)) b ∧
      F.tr (F.spectral H (cutSet s)) = e ∧
      H * F.spectral H (cutSet s) = F.spectral H (cutSet s) * H := by
  have hn : ∀ t : ℝ, t ≠ 0 → F.spectral H {t} = 0 := by
    intro t ht
    have he := F.fc_corner_zero hb hH hs (validChi H (measurableSet_singleton t))
      (by simp [chi,Ne.symm ht])
    exact he.trans (ha t)
  have h0 : F.spectral H {0} = 1-b := by rw [spectral_zero_split F hb hH hs,ha,zero_add]
  let a := -‖H‖-1
  have hlo : F.spectral H (cutSet a) = b := by
    have ha' := validChi H (measurable_cutSet a)
    have h0' := validChi H (measurableSet_singleton (0:ℝ))
    have hv : ValidBorel H (fun t => chi (cutSet a) t + chi {0} t) := by
      refine ⟨ha'.1.add h0'.1,1+1,fun t _ => ?_⟩
      exact (norm_add_le _ _).trans (add_le_add (valid_chi_bound _ _) (valid_chi_bound _ _))
    have he := F.borel.agree hs hv (f := _) (g := fun _ => 1)
      ⟨measurable_const,_,fun _ _ => le_rfl⟩ (by
        intro t ht
        have hlt : a < t := by unfold a; linarith [(abs_le.mp ht).1]
        by_cases ht0 : t = 0 <;> simp [chi,cutSet,hlt,ht0])
    rw [F.borel.sum hs ha' h0',F.borel.scalar hs,one_smul] at he
    change F.spectral H (cutSet a) + F.spectral H {0} = 1 at he
    rw [h0] at he
    exact add_right_cancel (he.trans (add_sub_cancel b (1:M)).symm)
  have hhi : F.spectral H (cutSet ‖H‖) = 0 := by
    have he := F.borel.agree hs (validChi H (measurable_cutSet ‖H‖)) (g := fun _ => 0)
      ⟨measurable_const,_,fun _ _ => le_rfl⟩ (by
        intro t ht
        simp [chi,cutSet,not_lt.mpr ((le_abs_self t).trans ht)])
    rw [F.borel.scalar hs,zero_smul] at he
    exact he
  have hle : a ≤ ‖H‖ := by unfold a; linarith [norm_nonneg H]
  obtain ⟨s,_,ht⟩ := intermediate_value_Icc' hle (cut_continuous F hs hn).continuousOn
    (show e ∈ Icc (F.tr (F.spectral H (cutSet ‖H‖))) (F.tr (F.spectral H (cutSet a))) by
      rw [hhi,hlo,map_zero]; exact ⟨he,hu⟩)
  have hv := validChi H (measurable_cutSet s)
  refine ⟨s,?_,ht,(F.fc_commute hs rfl hv).symm⟩
  have hcorner : F.spectral H (cutSet s) = comp b (F.spectral H (cutSet s)) :=
    F.fc_corner_zero hb hH hs hv (by simp [chi,cutSet])
  rw [hcorner]
  exact spectral_corner_piece F hb hH hs (measurable_cutSet s)

end Compression.LowerFive.Ch02_03_04
