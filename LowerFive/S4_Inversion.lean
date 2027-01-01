import LowerFive.Spec
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Scalar Poisson inversion by ordinary Bochner integrals. The primitive
is normalized using the tangent on the first eighth of the unit circle. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Real Set Filter
open scoped Topology
namespace Poisson

def arc (x : ℝ) := ∫ t in (0:ℝ)..x, (1+t^2)⁻¹
theorem arc_zero : arc 0 = 0 := by simp [arc]

theorem arc_der (x : ℝ) : HasDerivAt arc (1+x^2)⁻¹ x := by
  have h : Continuous (fun t : ℝ => (1+t^2)⁻¹) := by
    apply Continuous.inv₀ (by fun_prop)
    intro t
    positivity
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.aestronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

theorem arc_cont : Continuous arc := continuous_iff_continuousAt.mpr fun x =>
  (arc_der x).continuousAt

theorem trig_der (t : ℝ) : HasDerivAt sin (cos t) t ∧ HasDerivAt cos (-sin t) t := by
  have a := ((hasDerivAt_id' (t:ℂ)).neg.mul_const Complex.I).cexp
  have b := ((hasDerivAt_id' (t:ℂ)).mul_const Complex.I).cexp
  have s : HasDerivAt Complex.sin (Complex.cos t) (t:ℂ) := by
    convert (((a.sub b).mul_const Complex.I).div_const 2) using 1
    unfold Complex.cos
    linear_combination (Complex.exp (-(t:ℂ)*Complex.I)+Complex.exp ((t:ℂ)*Complex.I))/2 *
      Complex.I_sq
  have c : HasDerivAt Complex.cos (-Complex.sin t) (t:ℂ) := by
    convert (b.add a).div_const 2 using 1
    unfold Complex.sin
    ring
  exact ⟨s.real_of_complex,by simpa only [Complex.neg_re] using c.real_of_complex⟩

theorem arc_one : arc 1 = π/4 := by
  have der (t : ℝ) (ht : t ∈ uIcc (0:ℝ) (π/4)) : HasDerivAt (arc ∘ tan) 1 t := by
    rw [uIcc_of_le (by positivity)] at ht
    have p : cos t ≠ 0 := (cos_pos_of_mem_Ioo (by
      constructor <;> linarith [ht.1,ht.2,pi_pos])).ne'
    obtain ⟨a,b⟩ := trig_der t
    have h : HasDerivAt tan (1/cos t^2) t := by
      simp only [funext tan_eq_sin_div_cos]
      convert a.div b p using 1
      rw [mul_neg,sub_neg_eq_add,← sq,← sq,cos_sq_add_sin_sq]
    have k := (arc_der (tan t)).comp t h
    rwa [inv_one_add_tan_sq p,one_div,mul_inv_cancel₀ (pow_ne_zero 2 p)] at k
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (1:ℝ)) der intervalIntegrable_const
  simpa only [Function.comp_apply,tan_pi_div_four,tan_zero,arc_zero,sub_zero,
    intervalIntegral.integral_const,smul_eq_mul,mul_one] using h.symm

theorem arc_odd (x : ℝ) : arc (-x) = -arc x := by
  have h (t : ℝ) (_ : t ∈ uIcc (0:ℝ) x) :
      HasDerivAt (fun u => arc (-u) + arc u) 0 t := by
    have k := ((arc_der (-t)).comp t (hasDerivAt_id' t).neg).add (arc_der t)
    simpa only [neg_sq,mul_neg_one,neg_add_cancel,Function.comp_def] using k
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (0:ℝ)) h intervalIntegrable_const
  simp only [intervalIntegral.integral_zero,neg_zero,arc_zero,add_zero,sub_zero] at q
  exact eq_neg_of_add_eq_zero_left q.symm

theorem arc_inv {x : ℝ} (hx : 0 < x) : arc x + arc (1/x) = π/2 := by
  have h (t : ℝ) (ht : t ∈ uIcc (1:ℝ) x) :
      HasDerivAt (fun u => arc u + arc (1/u)) 0 t := by
    have p : 0 < t := lt_of_lt_of_le (lt_min one_pos hx) ht.1
    have hd := (hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) p.ne'
    have k := (arc_der t).add ((arc_der (1/t)).comp t hd)
    convert k using 1
    field_simp
    ring
  have q := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun _ => (0:ℝ)) h intervalIntegrable_const
  rw [intervalIntegral.integral_zero,div_one,arc_one] at q
  linarith

theorem arc_bound (x : ℝ) : |arc x| ≤ π/2 := by
  have nn (x : ℝ) (hx : 0 ≤ x) : 0 ≤ arc x :=
    intervalIntegral.integral_nonneg hx (fun t _ => by positivity)
  have pos (x : ℝ) (hx : 0 < x) : |arc x| ≤ π/2 := by
    rw [abs_of_nonneg (nn _ hx.le)]
    linarith [arc_inv hx,nn (1/x) (by positivity)]
  rcases lt_trichotomy x 0 with h|rfl|h
  · simpa only [arc_odd,abs_neg] using pos (-x) (by linarith)
  · rw [arc_zero,abs_zero]; positivity
  · exact pos _ h

theorem arc_limit {x : ℝ} (hx : 0 < x) :
    Tendsto (fun y => arc (x/y)) (𝓝[>] (0:ℝ)) (𝓝 (π/2)) := by
  have ht : Tendsto (fun y => y/x) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [zero_div] using
      (show Tendsto (fun y : ℝ => y) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).div_const x
  have hu := (arc_cont.tendsto _).comp ht
  rw [arc_zero] at hu
  apply (show Tendsto (fun y => π/2 - arc (y/x)) (𝓝[>] (0:ℝ)) (𝓝 (π/2)) from by
    simpa only [sub_zero] using tendsto_const_nhds.sub hu).congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have q := arc_inv (div_pos hx (show 0 < y from hy))
  rw [one_div, inv_div] at q
  linarith

theorem arc_neg_limit {x : ℝ} (hx : x < 0) :
    Tendsto (fun y => arc (x/y)) (𝓝[>] (0:ℝ)) (𝓝 (-(π/2))) := by
  simpa only [neg_div,arc_odd,neg_neg] using (arc_limit (neg_pos.mpr hx)).neg

def kernel (y t u : ℝ) := y/((t-u)^2+y^2)

theorem kernel_bound {y : ℝ} (hy : 0 < y) (t u : ℝ) :
    ‖kernel y t u‖ ≤ 1/y := by
  unfold kernel
  rw [Real.norm_of_nonneg (by positivity),div_le_div_iff₀ (by positivity) hy]
  nlinarith [sq_nonneg (t-u)]

theorem kernel_integral {y : ℝ} (hy : 0 < y) (a b u : ℝ) :
    (∫ t in a..b, kernel y t u) = arc ((b-u)/y) - arc ((a-u)/y) := by
  have der (t : ℝ) (_ : t ∈ uIcc a b) :
      HasDerivAt (fun v => arc ((v-u)/y)) (kernel y t u) t := by
    convert (arc_der ((t-u)/y)).comp t (((hasDerivAt_id' t).sub_const u).div_const y) using 1
    unfold kernel
    field_simp
    ring
  have cts : Continuous (fun t => kernel y t u) := by
    unfold kernel
    exact continuous_const.div (by fun_prop) (fun t => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt der (cts.intervalIntegrable _ _)

variable {a b : ℝ} {μ : Measure ℝ} [IsFiniteMeasure μ]

theorem swap {y : ℝ} (hy : 0 < y) (hab : a ≤ b) :
    (∫ t in Ioc a b, ∫ u, kernel y t u ∂μ) =
    ∫ u, (arc ((b-u)/y) - arc ((a-u)/y)) ∂μ := by
  have hcts : Continuous (Function.uncurry (kernel y)) := by
    unfold Function.uncurry kernel
    exact continuous_const.div (by fun_prop) (fun _ => by positivity)
  have h : Integrable (Function.uncurry (kernel y)) ((volume.restrict (Ioc a b)).prod μ) :=
    (integrable_const (1/y)).mono' hcts.aestronglyMeasurable
      (Eventually.of_forall fun t => kernel_bound hy t.1 t.2)
  rw [integral_integral_swap h]
  apply integral_congr_ae
  filter_upwards with u
  rw [← intervalIntegral.integral_of_le hab,kernel_integral hy]

theorem limit (hab : a ≤ b) (ha : μ {a} = 0) (hb : μ {b} = 0) :
    Tendsto (fun y => ∫ t in Ioc a b, ∫ u, kernel y t u ∂μ)
      (𝓝[>] (0:ℝ)) (𝓝 (μ.real (Ioc a b) * π)) := by
  let f := fun y u => arc ((b-u)/y) - arc ((a-u)/y)
  let g := (Ioc a b).indicator fun _ => π
  have qa : ∀ᵐ u ∂μ, u ≠ a := by simpa only [ae_iff,not_not] using ha
  have qb : ∀ᵐ u ∂μ, u ≠ b := by simpa only [ae_iff,not_not] using hb
  have hlim : ∀ᵐ u ∂μ, Tendsto (fun y => f y u) (𝓝[>] (0:ℝ)) (𝓝 (g u)) := by
    filter_upwards [qa,qb] with u h₁ h₂
    rcases lt_or_gt_of_ne h₁ with l|l
    · rw [show g u = 0 by simp [g,not_lt.mpr l.le]]
      simpa only [sub_self] using (arc_limit (sub_pos.mpr (l.trans_le hab))).sub
        (arc_limit (sub_pos.mpr l))
    rcases lt_or_gt_of_ne h₂ with r|r
    · rw [show g u = π by simp [g,l,r.le]]
      convert (arc_limit (sub_pos.mpr r)).sub (arc_neg_limit (sub_neg.mpr l)) using 2
      ring
    · rw [show g u = 0 by simp [g,not_le.mpr r]]
      simpa only [sub_self] using (arc_neg_limit (sub_neg.mpr r)).sub
        (arc_neg_limit (sub_neg.mpr (hab.trans_lt r)))
  have hd : Tendsto (fun y => ∫ u, f y u ∂μ) (𝓝[>] (0:ℝ)) (𝓝 (∫ u, g u ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => π)
      _ _ (integrable_const _) hlim
    · filter_upwards with y
      apply Continuous.aestronglyMeasurable
      unfold f
      exact (arc_cont.comp (by fun_prop)).sub (arc_cont.comp (by fun_prop))
    · filter_upwards with y
      filter_upwards with u
      unfold f
      rw [Real.norm_eq_abs]
      apply (abs_sub _ _).trans
      linarith only [arc_bound ((b-u)/y),arc_bound ((a-u)/y)]
  unfold g at hd
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul] at hd
  apply hd.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact (swap hy hab).symm

/-- The normalized square kernel has the same limiting mass on interior points. -/
theorem square_integral {y : ℝ} (hy : 0 < y) (a b u : ℝ) :
    (2*y) * (∫ t in a..b, (kernel y t u)^2) =
    (arc ((b-u)/y) + (b-u)*kernel y b u) -
    (arc ((a-u)/y) + (a-u)*kernel y a u) := by
  let f := fun v => arc ((v-u)/y) + (v-u)*kernel y v u
  have hd (t : ℝ) (_ : t ∈ uIcc a b) :
      HasDerivAt f (2*y*(kernel y t u)^2) t := by
    have h := (hasDerivAt_id' t).sub_const u
    have p : 0 < (t-u)^2+y^2 := by positivity
    have h₁ := (arc_der ((t-u)/y)).comp t (h.div_const y)
    have h₂ := (hasDerivAt_const t y).div ((h.pow 2).add_const (y^2)) p.ne'
    convert h₁.add (h.mul h₂) using 1
    unfold kernel
    field_simp
    ring
  have ct : Continuous (fun t => kernel y t u) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul (ct.pow 2)).intervalIntegrable _ _)

end Poisson
end Compression.LowerFive.Ch12_14
