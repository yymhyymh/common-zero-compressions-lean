import LowerFive.Spec
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Resolvents in a projection corner, including the contribution of its complement
to the ambient spectral measure. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b H x : M}

def tauL : M →L[ℂ] ℂ := F.tau.mkContinuous 1 fun y =>
  (F.tau_rank y).trans (by
    rw [one_mul]
    exact mul_le_of_le_one_right (norm_nonneg y) (F.rk_le_one y))

theorem tau_sa (hx : star x = x) : F.tau x = (F.tr x : ℂ) := by
  have h := congrArg Complex.im (F.star_eq x)
  rw [hx, Complex.star_def, Complex.conj_im] at h
  exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)

omit [WStarAlgebra M] in
theorem validChi (x : M) {S : Set ℝ} (hs : MeasurableSet S) : ValidBorel x (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

omit [WStarAlgebra M] in
theorem corner_comp (hb : Projection b) (x : M) : InCorner b (comp b x) := by
  unfold comp
  constructor
  · rw [← mul_assoc, ← mul_assoc, hb.sq]
  · rw [mul_assoc, hb.sq]

omit [WStarAlgebra M] in
theorem sa_comp (hb : Projection b) (hx : star x = x) : star (comp b x) = comp b x := by
  rw [comp, star_mul, star_mul, hb.sa, hx, mul_assoc]

theorem spectral_corner_piece (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    {S : Set ℝ} (hS : MeasurableSet S) : Piece (comp b (F.spectral H S)) b := by
  have hc : F.spectral H S * b = b * F.spectral H S :=
    F.fc_commute hs (hH.2.trans hH.1.symm) (validChi H hS)
  have hp := F.spectral_proj hs hS
  have h := corner_comp hb (F.spectral H S)
  refine ⟨⟨?_, sa_comp hb hp.sa⟩, h.2, h.1⟩
  have hh : comp b (F.spectral H S) = b * F.spectral H S := by
    rw [comp, mul_assoc, hc, ← mul_assoc, hb.sq]
  rw [hh, ← mul_assoc, show b * F.spectral H S * b = _ from hh, mul_assoc, hp.sq]

theorem spectral_zero_split (hb : Projection b) (hH : InCorner b H) (hs : star H = H) :
    F.spectral H {0} = comp b (F.spectral H {0}) + (1 - b) := by
  simpa only [II1.spectral, II1.fcCorner, show chi {0} 0 = 1 by simp [chi], one_smul]
    using F.fc_corner hb hH hs (validChi H (measurableSet_singleton 0))

theorem ambient_zero_mass (hb : Projection b) (hH : InCorner b H) (hs : star H = H) :
    1 - F.tr b ≤ F.tr (F.spectral H {0}) := by
  have hp := F.traceFacts.nonneg
    (spectral_corner_piece F hb hH hs (measurableSet_singleton 0)).proj
  rw [spectral_zero_split F hb hH hs, map_add, map_sub, F.traceFacts.one]
  exact le_add_of_nonneg_left hp

def kernel (z : ℂ) (t : ℝ) := (z - t)⁻¹

theorem im_le_dist (z : ℂ) (t : ℝ) : z.im ≤ ‖z - (t : ℂ)‖ := by
  simpa only [Complex.sub_im, Complex.ofReal_im, sub_zero] using
    (le_abs_self _).trans (Complex.abs_im_le_norm (z - t))

omit [WStarAlgebra M] in
theorem validKernel (H : M) {z : ℂ} (hz : 0 < z.im) : ValidBorel H (kernel z) := by
  refine ⟨(measurable_const.sub Complex.measurable_ofReal).inv, z.im⁻¹, fun t _ => ?_⟩
  rw [kernel, norm_inv]
  simpa only [one_div] using one_div_le_one_div_of_le hz (im_le_dist z t)

omit [WStarAlgebra M] in
theorem upper_mem (hs : star H = H) {z : ℂ} (hz : 0 < z.im) : z ∈ resolventSet ℂ H := by
  apply spectrum.not_mem_iff.mp
  intro h
  have he := congrArg Complex.im ((show IsSelfAdjoint H from hs).mem_spectrum_eq_re h)
  exact hz.ne' he

theorem fc_resolvent (hs : star H = H) {z : ℂ} (hz : 0 < z.im) :
    F.fc H (kernel z) = resolvent H z := by
  have v : ValidBorel H (fun t => (t : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖H‖, fun t ht => by simpa using ht⟩
  have k := validKernel H hz
  have c : ValidBorel H (fun _ => z) := ⟨measurable_const, ‖z‖, fun _ _ => le_rfl⟩
  have eq : (fun t => z * kernel z t) = fun t => (1 : ℂ) + t * kernel z t := by
    funext t
    have hn : z - (t : ℂ) ≠ 0 := norm_pos_iff.mp (hz.trans_le (im_le_dist z t))
    exact sub_eq_iff_eq_add'.mp (by rw [← sub_mul, kernel, mul_inv_cancel₀ hn]) |>.trans
      (add_comm _ _)
  have vk : ValidBorel H (fun t => (t : ℂ) * kernel z t) := by
    obtain ⟨R, hR⟩ := k.2
    refine ⟨v.1.mul k.1, ‖H‖ * R, fun t ht => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (by simpa using ht) (hR t ht) (norm_nonneg _) (norm_nonneg _)
  have h1 : ValidBorel H (fun _ => (1 : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  have he : (algebraMap ℂ M z - H) * F.fc H (kernel z) = 1 := by
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, II1.fc, ← F.borel.scalar hs,
      ← F.borel.prod hs c k, eq, F.borel.sum hs h1 vk, F.borel.scalar hs, one_smul,
      F.borel.prod hs v k, F.borel.coord hs, add_sub_cancel_right]
  exact (left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (upper_mem hs hz)) he).symm

def cornerR (b H : M) (z : ℂ) := F.fcCorner b H (kernel z)
def cornerC (b H : M) (z : ℂ) := F.tau (cornerR F b H z)
def cornerG (b H : M) (z : ℂ) := (F.tau b)⁻¹ * cornerC F b H z

theorem cornerR_left (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    {z : ℂ} (hz : 0 < z.im) : cornerR F b H z * (z • b - H) = b := by
  have hr : resolvent H z * (algebraMap ℂ M z - H) = 1 :=
    Ring.inverse_mul_cancel _ (upper_mem hs hz)
  have ht : b * (z • b - H) = (algebraMap ℂ M z - H) * b := by
    rw [mul_sub, sub_mul, mul_smul_comm, hb.sq, hH.1, hH.2, Algebra.algebraMap_eq_smul_one,
      smul_mul_assoc, one_mul]
  rw [cornerR, II1.fcCorner, comp, fc_resolvent F hs hz, mul_assoc, ht, ← mul_assoc,
    mul_assoc b, hr, mul_one, hb.sq]

def upper : Set ℂ := {z | 0 < z.im}

theorem upper_open : IsOpen upper := isOpen_lt continuous_const Complex.continuous_im
theorem upper_preconnected : IsPreconnected upper :=
  (convex_halfSpace_gt Complex.imLm.isLinear 0).isPreconnected

theorem analytic_cornerC (b : M) (hs : star H = H) :
    AnalyticOnNhd ℂ (cornerC F b H) upper := by
  let g := fun z : ℂ => tauL F (b * resolvent H z * b)
  have hg : DifferentiableOn ℂ g upper := by
    intro z hz
    have hr := (spectrum.hasDerivAt_resolvent (upper_mem hs hz)).differentiableAt
    exact ((tauL F).differentiableAt.comp z
      ((differentiableAt_const b).mul hr |>.mul (differentiableAt_const b))).differentiableWithinAt
  apply DifferentiableOn.analyticOnNhd _ upper_open
  apply hg.congr
  intro z hz
  rw [cornerC, cornerR, II1.fcCorner, fc_resolvent F hs hz]
  rfl

/-- Vertical approach to a real point. The multiplier is iε. -/
def stepI (ε : ℝ) := (ε : ℂ) * Complex.I
def vert (t ε : ℝ) := (t : ℂ) + stepI ε

theorem im_vert (t ε : ℝ) : (vert t ε).im = ε := by simp [vert, stepI]

theorem tendsto_step :
    Tendsto stepI (𝓝[>] 0) (𝓝 0) := by
  simpa [stepI] using
    (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto.mul_const
      Complex.I

theorem tendsto_vert (t : ℝ) : Tendsto (vert t) (𝓝[>] 0) (𝓝 (t : ℂ)) := by
  simpa [vert] using tendsto_step.const_add (t : ℂ)

theorem kernel_residue (t u : ℝ) :
    Tendsto (fun ε => stepI ε * kernel (vert t ε) u) (𝓝[>] 0) (𝓝 (chi {t} u)) := by
  by_cases h : u = t
  · subst u
    rw [show chi {t} t = 1 by simp [chi]]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have h0 : 0 < ε := hε
    have hn : stepI ε ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr h0.ne') Complex.I_ne_zero
    simp [kernel, vert, hn]
  · rw [show chi {t} u = 0 by simp [chi, h]]
    have hn : (t : ℂ) - u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Ne.symm h)
    simpa only [zero_mul, kernel] using
      tendsto_step.mul (((tendsto_vert t).sub_const (u : ℂ)).inv₀ hn)

theorem integral_residue (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Tendsto (fun ε => stepI ε * ∫ u, kernel (vert t ε) u ∂μ)
      (𝓝[>] 0) (𝓝 (∫ u, chi {t} u ∂μ)) := by
  simp_rw [← integral_const_mul]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
  · exact Eventually.of_forall fun ε =>
      (measurable_const.mul (measurable_const.sub Complex.measurable_ofReal).inv).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    refine ae_of_all _ fun u => ?_
    have he : 0 < ε := hε
    have hle := im_le_dist (vert t ε) u
    rw [im_vert] at hle
    rw [kernel, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_one (he.trans_le hle)]
    simpa only [stepI, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg he.le] using hle
  · exact integrable_const _
  · exact ae_of_all _ (kernel_residue t)

theorem corner_residue (hb : Projection b) (hH : InCorner b H) (hs : star H = H) (t : ℝ) :
    Tendsto (fun ε => stepI ε * cornerC F b H (vert t ε)) (𝓝[>] 0)
      (𝓝 (F.tau (comp b (F.spectral H {t})))) := by
  haveI := F.borel.prob hs
  have cv (f : ℝ → ℂ) (hf : ValidBorel H f) :
      F.tau (F.fcCorner b H f) = (∫ u, f u ∂F.borel.μ H) - f 0 * F.tau (1 - b) := by
    have h := congrArg F.tau (F.fc_corner hb hH hs hf)
    rw [map_add, map_smul, smul_eq_mul] at h
    rw [← (F.borel.trace hs hf).2]
    exact eq_sub_of_add_eq h.symm
  change Tendsto _ _ (𝓝 (F.tau (F.fcCorner b H (chi {t}))))
  rw [cv _ (validChi _ (measurableSet_singleton t))]
  apply ((integral_residue (F.borel.μ H) t).sub
    ((kernel_residue t 0).mul_const (F.tau (1-b)))).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hz : 0 < (vert t ε).im := (im_vert t ε).symm ▸ (show 0 < ε from hε)
  simp only [cornerC, cornerR, cv _ (validKernel H hz), mul_sub, mul_assoc]

end Compression.LowerFive.Ch02_03_04
