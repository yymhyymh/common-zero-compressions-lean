import LowerFive.S2_Atoms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Interval inversion for the Poisson kernel. An arcsine primitive avoids
any choice of logarithm branch. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

open Real

theorem sin_deriv (x : ℝ) : HasDerivAt Real.sin (Real.cos x) x := by
  have h (z : ℂ) : HasDerivAt Complex.sin (Complex.cos z) z := by
    have h₁ := ((hasDerivAt_id z).neg.mul_const Complex.I).cexp
    have h₂ := ((hasDerivAt_id z).mul_const Complex.I).cexp
    convert ((h₁.sub h₂).mul_const Complex.I).div_const 2 using 1
    simp only [Complex.cos, Function.comp, id, mul_one,one_mul,neg_one_mul]
    rw [sub_mul, mul_assoc, mul_assoc, neg_mul, Complex.I_mul_I]
    ring_nf
    rw [Complex.I_sq]
    ring
  exact (h x).real_of_complex

def poisson (ε u t : ℝ) := ε / ((u-t)^2 + ε^2)

def angle (ε t u : ℝ) := Real.arcsin ((u-t)/Real.sqrt ((u-t)^2+ε^2))

theorem angle_deriv {ε : ℝ} (he : 0 < ε) (t u : ℝ) :
    HasDerivAt (angle ε t) (poisson ε u t) u := by
  let r := Real.sqrt ((u-t)^2 + ε^2)
  have h0 : 0 < (u-t)^2+ε^2 := by positivity
  have hr : 0 < r := Real.sqrt_pos.mpr h0
  have hr2 : r^2 = (u-t)^2+ε^2 := Real.sq_sqrt h0.le
  have hcos : Real.cos (angle ε t u) = ε/r := by
    rw [angle,Real.cos_arcsin,← show r = _ from rfl]
    have hh : 1-((u-t)/r)^2 = (ε/r)^2 := by
      field_simp
      nlinarith
    rw [hh,Real.sqrt_sq (div_pos he hr).le]
  have hi : (u-t)/r ∈ Ioo (-1:ℝ) 1 :=
    ⟨(lt_div_iff₀ hr).mpr (by nlinarith),(div_lt_iff₀ hr).mpr (by nlinarith)⟩
  have hsin : HasDerivAt Real.arcsin (ε/r)⁻¹ ((u-t)/r) := by
    apply HasDerivAt.of_local_left_inverse Real.continuous_arcsin.continuousAt
      (f := Real.sin) _ (div_pos he hr).ne'
    · filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
      exact Real.sin_arcsin hy.1.le hy.2.le
    · rw [← hcos]
      exact sin_deriv _
  have hd := (hasDerivAt_id u).sub_const t
  have hd' := hd.div (((hd.pow 2).add_const (ε^2)).sqrt h0.ne') hr.ne'
  convert hsin.comp u hd' using 1
  change ε / ((u-t)^2+ε^2) = (ε/r)⁻¹ * ((1*r - (u-t)*((↑(2:ℕ)*(u-t)^(2-1)*1)/(2*r)))/r^2)
  norm_num
  rw [← hr2]
  field_simp
  linear_combination -2*r^3*hr2

theorem poisson_continuous {ε : ℝ} (he : 0 < ε) :
    Continuous (Function.uncurry (poisson ε)) := by
  change Continuous (fun x : ℝ × ℝ => ε / ((x.1-x.2)^2+ε^2))
  exact continuous_const.div (by fun_prop) (by intro x; positivity)

theorem poisson_integral {a b ε : ℝ} (he : 0 < ε) (hab : a ≤ b) (t : ℝ) :
    (∫ u in Ioc a b, poisson ε u t) = angle ε t b - angle ε t a := by
  have hc : Continuous (fun u => poisson ε u t) :=
    (poisson_continuous he).comp (continuous_id.prodMk continuous_const)
  rw [← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => angle_deriv he t x)
    (hc.intervalIntegrable _ _)

theorem angle_limit {t u : ℝ} (h : t ≠ u) :
    Tendsto (fun ε => angle ε t u) (𝓝[>] 0)
      (𝓝 (if t < u then Real.pi/2 else -(Real.pi/2))) := by
  have hc : ContinuousAt (fun ε : ℝ => angle ε t u) 0 := by
    apply Real.continuous_arcsin.continuousAt.comp
    exact continuousAt_const.div (by fun_prop)
      (by simpa [Real.sqrt_sq_eq_abs,sub_ne_zero] using Ne.symm h)
  have hd : Tendsto (fun ε => angle ε t u) (𝓝[>] 0) (𝓝 (angle 0 t u)) :=
    hc.continuousWithinAt
  convert hd using 2
  rw [angle,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne h with h|h
  · rw [if_pos h,abs_of_pos (sub_pos.mpr h),div_self (sub_pos.mpr h).ne',Real.arcsin_one]
  · rw [if_neg (not_lt.mpr h.le),abs_of_neg (sub_neg.mpr h),div_neg_eq_neg_div,
      div_self (sub_neg.mpr h).ne,Real.arcsin_neg,Real.arcsin_one]

theorem poisson_limit (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto (fun ε => ∫ u in Ioc a b, ∫ t, poisson ε u t ∂μ)
      (𝓝[>] 0) (𝓝 (μ.real (Ioc a b) * Real.pi)) := by
  let g := fun ε t => angle ε t b - angle ε t a
  have hd : Tendsto (fun ε => ∫ t, g ε t ∂μ) (𝓝[>] 0)
      (𝓝 (∫ t, (Ioc a b).indicator (fun _ => Real.pi) t ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => Real.pi)
    · refine Eventually.of_forall fun ε => Measurable.aestronglyMeasurable ?_
      unfold g angle
      fun_prop
    · refine Eventually.of_forall fun ε => ae_of_all _ fun t => ?_
      have h (x : ℝ) : angle ε t x ∈ Icc (-(Real.pi/2)) (Real.pi/2) := arcsin_mem_Icc _
      rw [Real.norm_eq_abs,abs_le]
      unfold g
      constructor <;> linarith [(h a).1,(h a).2,(h b).1,(h b).2]
    · exact integrable_const _
    · have h₁ : ∀ᵐ t ∂μ, t ≠ a := ae_iff.mpr (by simpa using ha)
      have h₂ : ∀ᵐ t ∂μ, t ≠ b := ae_iff.mpr (by simpa using hb)
      filter_upwards [h₁,h₂] with t ht ht'
      convert (angle_limit (t := t) ht').sub (angle_limit (t := t) ht) using 2
      rcases lt_or_gt_of_ne ht with h|h
      · simp [Set.indicator, h, h.trans hab,not_lt.mpr h.le]
      rcases lt_or_gt_of_ne ht' with k|k
      · simp [Set.indicator,h,k,k.le,not_lt.mpr h.le]
      simp [Set.indicator,h,not_le.mpr k,not_lt.mpr h.le,not_lt.mpr k.le]
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  have hi : Integrable (Function.uncurry (poisson ε)) ((volume.restrict (Ioc a b)).prod μ) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc a b)) := by
      exact ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    refine (integrable_const (ε⁻¹:ℝ)).mono' (poisson_continuous he).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    change ‖ε / ((x.1-x.2)^2 + ε^2)‖ ≤ _
    have hr : 0 < (x.1-x.2)^2 + ε^2 := by positivity
    rw [Real.norm_of_nonneg (div_pos he hr).le,div_le_iff₀ hr,le_inv_mul_iff₀ he] 
    nlinarith [sq_nonneg (x.1-x.2)]
  rw [integral_integral_swap hi]
  exact integral_congr_ae (ae_of_all _ fun t => (poisson_integral he hab.le t).symm)

theorem kernel_im (ε u t : ℝ) : -(kernel (vert u ε) t).im = poisson ε u t := by
  rw [kernel,Complex.inv_im,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,im_vert]
  simp [vert,stepI,poisson,pow_two,neg_div]

variable (F : II1 M) {b H : M}

def puncturedLaw (H : M) := (F.borel.μ H).restrict ({0}ᶜ : Set ℝ)

theorem punctured_trace (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (hz : comp b (F.spectral H {0}) = 0) {f : ℝ → ℂ} (hf : ValidBorel H f) :
    F.tau (F.fcCorner b H f) = ∫ t, f t ∂puncturedLaw F H := by
  have h := congrArg F.tau (F.fc_corner hb hH hs hf)
  have ht := F.borel.trace hs hf
  have hm : F.spectral H {0} = 1-b := by rw [spectral_zero_split F hb hH hs,hz,zero_add]
  have he : (F.borel.μ H).real {0} = F.tr (1-b) := by
    rw [← F.spectral_mass hs (measurableSet_singleton _),hm]
  rw [map_add,map_smul,smul_eq_mul,tau_sa F ((piece_one hb).compl proj_one).proj.sa] at h
  unfold II1.fc at h
  rw [ht.2,← integral_add_compl (measurableSet_singleton (0:ℝ)) ht.1,integral_singleton,he,
    ← Complex.coe_smul,smul_eq_mul,add_comm,mul_comm (↑(F.tr (1-b)):ℂ)] at h
  exact (add_right_cancel h).symm

theorem punctured_mass (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (hz : comp b (F.spectral H {0}) = 0) {s : Set ℝ} (hm : MeasurableSet s) :
    F.tr (comp b (F.spectral H s)) = (puncturedLaw F H).real s := by
  have he := punctured_trace F hb hH hs hz (validChi H hm)
  have hv : chi s = s.indicator (fun _ => (1:ℂ)) := by
    funext t
    by_cases ht : t ∈ s <;> simp [ht,chi]
  conv_rhs at he => rw [hv,integral_indicator_const _ hm,← Complex.coe_smul,smul_eq_mul,mul_one]
  exact congrArg Complex.re he

theorem interval_inversion (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (ha : ∀ t : ℝ, comp b (F.spectral H {t}) = 0)
    {l u : ℝ} (hlu : l < u) :
    Tendsto (fun ε => ∫ x in Ioc l u, -(cornerC F b H (vert x ε)).im)
      (𝓝[>] 0) (𝓝 (F.tr (comp b (F.spectral H (Ioc l u))) * Real.pi)) := by
  haveI := F.borel.prob hs
  haveI : IsFiniteMeasure (puncturedLaw F H) := by unfold puncturedLaw; infer_instance
  have ht (t : ℝ) : puncturedLaw F H {t} = 0 := by
    have he := punctured_mass F hb hH hs (ha 0) (measurableSet_singleton t)
    rw [ha,map_zero,Measure.real] at he
    exact ((ENNReal.toReal_eq_zero_iff _).mp he.symm).resolve_right (measure_ne_top _ _)
  rw [punctured_mass F hb hH hs (ha 0) measurableSet_Ioc]
  apply (poisson_limit _ hlu (ht l) (ht u)).congr'
  filter_upwards [self_mem_nhdsWithin] with ε hε
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  have hv := validKernel H (z := vert x ε) (by rw [im_vert];exact hε)
  have hi : Integrable (kernel (vert x ε)) (puncturedLaw F H) :=
    (F.borel.trace hs hv).1.restrict
  change (∫ t, poisson ε x t ∂puncturedLaw F H) = -(cornerC F b H (vert x ε)).im
  rw [cornerC,cornerR,punctured_trace F hb hH hs (ha 0) hv]
  simp_rw [← kernel_im,integral_neg]
  exact congrArg Neg.neg (Complex.imCLM.integral_comp_comm hi)

end Compression.LowerFive.Ch02_03_04
