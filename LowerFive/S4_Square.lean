import LowerFive.S4_Density

/-! The normalized square of the Poisson kernel on the positive window. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Set Real
open scoped Topology
namespace Poisson
def left : ℝ := 1/2 - 1/2048
def right : ℝ := 1/2 + 1/2048
theorem order : left < right := by norm_num [left,right]

def prim (x : ℝ) := arc x + x/(1+x^2)
theorem prim_der (x : ℝ) : HasDerivAt prim (2/(1+x^2)^2) x := by
  have h := hasDerivAt_id' x
  have d := h.div ((h.pow 2).const_add 1) (by positivity)
  convert (arc_der x).add d using 1
  field_simp
  ring

theorem prim_bound (x : ℝ) : |prim x| ≤ π/2 := by
  have l (t : ℝ) (ht : 0 ≤ t) : t/(1+t^2) ≤ arc t := by
    have q : ∫ _ in (0:ℝ)..t, (1+t^2)⁻¹ = t/(1+t^2) := by
      rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,div_eq_mul_inv]
    rw [← q,arc]
    have c : Continuous (fun v : ℝ => (1+v^2)⁻¹) :=
      Continuous.inv₀ (by fun_prop) (fun _ => by positivity)
    apply intervalIntegral.integral_mono_on ht intervalIntegrable_const (c.intervalIntegrable _ _)
    intro v hv
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < 1+v^2)
      (by nlinarith [hv.1,hv.2] : 1+v^2 ≤ 1+t^2)
  have pos (t : ℝ) (ht : 0 < t) : |prim t| ≤ π/2 := by
    have v : t/(1+t^2) = (1/t)/(1+(1/t)^2) := by field_simp; ring
    rw [prim,abs_le]
    constructor
    · linarith [(abs_le.mp (arc_bound t)).1,show 0 ≤ t/(1+t^2) by positivity]
    · linarith [arc_inv ht,l (1/t) (by positivity)]
  rcases lt_trichotomy x 0 with h|rfl|h
  · have e : prim (-x) = -prim x := by rw [prim,prim,arc_odd,neg_sq,neg_div,neg_add]
    simpa only [e,abs_neg] using pos (-x) (by linarith)
  · simp only [prim,arc_zero,zero_div,add_zero,abs_zero]; positivity
  · exact pos x h

theorem frac_limit {x : ℝ} (h : x ≠ 0) :
    Tendsto (fun y : ℝ => (x/y)/(1+(x/y)^2)) (𝓝[>] 0) (𝓝 0) := by
  have c : ContinuousAt (fun y : ℝ => x*y/(y^2+x^2)) 0 :=
    ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
  apply (show Tendsto (fun y : ℝ => x*y/(y^2+x^2)) (𝓝[>] 0) (𝓝 0) by
    simpa using (c.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0)))).congr'
  filter_upwards [heights] with y hy
  have := hy.1
  field_simp
  ring

def weight (y u : ℝ) := (prim ((right-u)/y) - prim ((left-u)/y))/π

theorem continuous_weight (y : ℝ) : Continuous (weight y) := by
  have hp := continuous_iff_continuousAt.mpr (fun x => (prim_der x).continuousAt)
  unfold weight
  apply Continuous.div_const
  exact (hp.comp (by fun_prop)).sub (hp.comp (by fun_prop))

theorem square_normalized {y : ℝ} (h : 0 < y) (u : ℝ) :
    weight y u = (2*y/π) * ∫ t in closedWindow, (kernel y t u)^2 := by
  have e (t : ℝ) : (t-u)*kernel y t u = ((t-u)/y)/(1+((t-u)/y)^2) := by
    unfold kernel
    field_simp
    ring
  have q := square_integral h left right u
  rw [e,e,intervalIntegral.integral_of_le order.le] at q
  change _ = _ * ∫ t in Icc left right, _
  rw [integral_Icc_eq_integral_Ioc,div_mul_eq_mul_div, q,weight,prim,prim]

theorem bound (y u : ℝ) : |weight y u| ≤ 1 := by
  rw [weight,abs_div,abs_of_pos pi_pos,div_le_iff₀ pi_pos,one_mul]
  apply (abs_sub _ _).trans
  linarith [prim_bound ((right-u)/y),prim_bound ((left-u)/y)]

theorem interior {u : ℝ} (hu : u ∈ window) :
    Tendsto (fun y => weight y u) (𝓝[>] 0) (𝓝 1) := by
  have hl : left-u < 0 := sub_neg.mpr hu.1
  have hr : 0 < right-u := sub_pos.mpr hu.2
  have h := (((arc_limit hr).add (frac_limit hr.ne')).sub
    ((arc_neg_limit hl).add (frac_limit hl.ne))).div_const π
  rw [add_zero,add_zero,show (π/2- -(π/2))/π = 1 by field_simp] at h
  exact h

/-- The total mass computation on expanding symmetric intervals. -/
theorem square_total {y u : ℝ} (hy : 0 < y) :
    Tendsto (fun r => ∫ t in (u-r)..(u+r), (kernel y t u)^2)
      atTop (𝓝 (π/(2*y))) := by
  have h : Tendsto (fun r : ℝ => y/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hp : Tendsto (fun r : ℝ => prim (r/y)) atTop (𝓝 (π/2)) := by
    have k := (arc_cont.tendsto 0).comp h
    rw [arc_zero] at k
    have l : Tendsto (fun r : ℝ => (y/r)/(1+(y/r)^2)) atTop (𝓝 0) := by
      simpa using h.div (tendsto_const_nhds.add (h.pow 2)) (by norm_num : 1+(0:ℝ)^2 ≠ 0)
    have g := (tendsto_const_nhds (x:=π/2) |>.sub k).add l
    rw [sub_zero,add_zero] at g
    apply g.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    have e := arc_inv (div_pos hr hy)
    rw [one_div,inv_div] at e
    rw [Function.comp_apply,prim,show π/2-arc (y/r) = arc (r/y) by linarith]
    field_simp
    ring
  have k := (hp.sub hp.neg).div_const (2*y)
  rw [show π/2- -(π/2) = π by ring] at k
  apply k.congr'
  filter_upwards with r
  have eq := square_integral hy (u-r) (u+r) u
  have e : r*kernel y (u+r) u = (r/y)/(1+(r/y)^2) := by
    rw [kernel,add_sub_cancel_left]
    field_simp
    ring
  rw [add_sub_cancel_left,show u-r-u = -r by ring,neg_div,arc_odd,neg_mul,
    show kernel y (u-r) u = kernel y (u+r) u by
      unfold kernel; rw [add_sub_cancel_left,show u-r-u = -r by ring,neg_sq],e] at eq
  rw [prim,div_eq_iff (by positivity : 2*y ≠ 0),mul_comm _ (2*y),eq]
  ring
end Poisson
end Compression.LowerFive.Ch12_14
