import LowerFive.S2_Model

/-! Vanishing above the right band edge. The discriminant enters the
upper half-plane here, so both coordinates of its square root are positive. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

def rootRe (w : ℂ) := Real.sqrt ((‖w‖ + w.re)/2)
def rightRoot (w : ℂ) := (rootRe w : ℂ) + rootIm w * Complex.I

theorem rightRoot_cont : Continuous rightRoot := by
  unfold rightRoot rootRe rootIm
  fun_prop

theorem rightRoot_eq {w : ℂ} (hw : 0 < w.im) : rightRoot w = upperRoot w := by
  let s := w^((2:ℂ)⁻¹)
  have he : s^2 = w := by simp [s]
  obtain ⟨v,hv,hi⟩ : ∃ v : ℂ, v^2=w ∧ 0 < v.im := by
    by_cases h : 0 < s.im
    · exact ⟨_,he,h⟩
    refine ⟨-s,by rw [neg_sq,he],?_⟩
    rw [Complex.neg_im]
    by_contra hn
    have hz : s.im = 0 := by linarith
    rw [← he,pow_two,Complex.mul_im,hz] at hw
    linarith
  have hr : 0 < v.re := by
    rw [← hv,pow_two,Complex.mul_im] at hw
    nlinarith
  rw [upperRoot_eq hv hi,← hv]
  have hre : rootRe (v^2) = v.re := by
    rw [rootRe,norm_pow,Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re,
      show (v.re*v.re+v.im*v.im+(v.re*v.re-v.im*v.im))/2 = v.re^2 by ring,
      Real.sqrt_sq hr.le]
  have him : rootIm (v^2) = v.im := by
    rw [rootIm,norm_pow,Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re,
      show (v.re*v.re+v.im*v.im-(v.re*v.re-v.im*v.im))/2 = v.im^2 by ring,
      Real.sqrt_sq hi.le]
  rw [rightRoot,hre,him,Complex.re_add_im]

def rightDen (σ u ε : ℝ) : ℂ := σ*(2*vert u ε) + rightRoot (radicand σ u ε)
def outside (σ u ε : ℝ) := -(((1-(σ:ℂ)^2) / rightDen σ u ε)).im

variable {u σ ε : ℝ}

set_option maxHeartbeats 600000 in
theorem outside_cont (hs : 0 < σ) (hu : 0 < u) (ε : ℝ) :
    ContinuousAt (fun p : ℝ × ℝ => outside σ p.1 p.2) (u,ε) := by
  have hn : rightDen σ u ε ≠ 0 := by
    have hi : 0 < (rightDen σ u ε).re := by
      simp [rightDen,rightRoot,vert,stepI]
      change 0 < σ*(2*u)+rootRe (radicand σ u ε)
      have hr : 0 ≤ rootRe (radicand σ u ε) := Real.sqrt_nonneg _
      exact add_pos_of_pos_of_nonneg (by positivity) hr
    exact fun h => hi.ne' (by rw [h,Complex.zero_re])
  have hd : Continuous (fun p : ℝ × ℝ => rightDen σ p.1 p.2) := by
    unfold rightDen
    have hv : Continuous (fun p : ℝ × ℝ => vert p.1 p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    exact (continuous_const.mul (continuous_const.mul hv)).add (rightRoot_cont.comp (radicand_cont σ))
  exact (Complex.continuous_im.continuousAt.comp (f := fun p : ℝ × ℝ =>
    (1-(σ:ℂ)^2) / rightDen σ p.1 p.2) (continuousAt_const.div hd.continuousAt hn)).neg

theorem outside_zero (hu : 0 < u) (h : 1-σ^2 ≤ u) : outside σ u 0 = 0 := by
  let d := 4*u*(u-(1-σ^2))
  have hp : 0 ≤ d := mul_nonneg (by positivity) (sub_nonneg.mpr h)
  have he : radicand σ u 0 = (d:ℂ) := by
    simp [d,radicand,vert,stepI]
    ring
  have hi : rootIm (radicand σ u 0) = 0 := by
    rw [rootIm,he,Complex.norm_real,Real.norm_of_nonneg hp,Complex.ofReal_re,
      sub_self,zero_div,Real.sqrt_zero]
  have hz : (rightDen σ u 0).im = 0 := by simp [rightDen,vert,stepI,rightRoot,hi]
  unfold outside
  rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.div_im,hz,
    Complex.ofReal_im,zero_mul,mul_zero,zero_div,sub_zero,neg_zero]

theorem integral_boundary {l r : ℝ} (G : ℝ → ℝ → ℝ)
    (hG : ∀ t ∈ Icc l r, ∀ ε ∈ Icc (0:ℝ) 1,
      ContinuousAt (fun p : ℝ × ℝ => G p.1 p.2) (t,ε)) :
    Tendsto (fun ε => ∫ t in Ioc l r, G t ε) (𝓝[>] 0) (𝓝 (∫ t in Ioc l r, G t 0)) := by
  have hP : ContinuousOn (fun p : ℝ × ℝ => G p.1 p.2)
      ((Icc l r) ×ˢ (Icc 0 1)) :=
    fun p hp => (hG _ hp.1 _ hp.2).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hP
  haveI : IsFiniteMeasure (volume.restrict (Ioc l r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hε : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Icc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with ε hε hε'
    exact ⟨le_of_lt hε,le_of_lt hε'⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · filter_upwards [hε] with ε he
    have hc : ContinuousOn (fun t => G t ε) (Ioc l r) := by
      intro t ht
      exact ((hG t (Ioc_subset_Icc_self ht) _ he).comp
        (f := fun t => (t,ε)) (by fun_prop)).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [hε] with ε he
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hB (t,ε) ⟨Ioc_subset_Icc_self ht,he⟩
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((hG t (Ioc_subset_Icc_self ht) _ ⟨le_rfl,zero_le_one⟩).comp
      (f := fun ε => (t,ε)) (by fun_prop)).continuousWithinAt

variable (F : II1 M) {b c : M}

theorem outside_profile (hb : Projection b) (hc : Projection c)
    (hr : F.tr b = (1-σ)/2) (hs : 0 ≤ σ) (hs' : σ < 1)
    (h : Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ)
    (hu : 1-σ^2 < u) (he : 0 < ε) :
    -(cornerC F b (comp b c) (vert u ε)).im = outside σ u ε := by
  have hsa : star ((2:ℝ) • c - 1) = (2:ℝ) • c - 1 := by simp [hc.sa]
  have hx : ((2:ℝ) • c - 1)*((2:ℝ) • c - 1) = 1 := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hc.sq,mul_one,one_mul]
    module
  have hz : 0 < (vert u ε).im := by rwa [im_vert]
  have hz' : 0 < (2*vert u ε-1).im := by simp [im_vert]; positivity
  have hτ := (tau_sa F hb.sa).trans (congrArg Complex.ofReal hr)
  have hτ' : F.tau b ≠ 0 := by rw [hτ]; exact_mod_cast (by linarith : (1-σ)/2 ≠ 0)
  have hrad : 0 < (radicand σ u ε).im := by
    have heq : (radicand σ u ε).im = 4*ε*(2*u-(1-σ^2)) := by
      simp [radicand,vert,stepI,Complex.mul_im,Complex.mul_re,pow_two]
      ring
    rw [heq]
    exact mul_pos (by positivity) (by nlinarith)
  have hg := equal_cauchy F hb hsa hx hr hs hs' h hz'
  rw [cornerG] at hg
  replace hg := congrArg (F.tau b * ·) hg
  dsimp only at hg
  rw [mul_inv_cancel_left₀ hτ',sub_add_cancel,sub_sub,
    show (2:ℂ)*vert u ε - (1+1) = 2*vert u ε - 2 by ring,
    show ((2:ℂ)*vert u ε)*((2:ℂ)*vert u ε-2+2*(σ:ℂ)^2) = radicand σ u ε from rfl,
    ← rightRoot_eq hrad,hτ] at hg
  rw [affine_cauchy F hb hc hz,hg,outside]
  unfold rightDen
  push_cast
  congr 2
  ring

theorem outside_mass (hb : Projection b) (hc : Projection c)
    (hr : F.tr b = (1-σ)/2) (hs : 0 < σ) (hs' : σ < 1)
    (h : Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ)
    {l r : ℝ} (hl : 1-σ^2 < l) (hlr : l < r) :
    F.tr (comp b (F.spectral (comp b c) (Ioc l r))) = 0 := by
  have hsa : star ((2:ℝ) • c - 1) = (2:ℝ) • c - 1 := by simp [hc.sa]
  have hx : ((2:ℝ) • c - 1)*((2:ℝ) • c - 1) = 1 := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hc.sq,mul_one,one_mul]
    module
  have ha := projection_compression_atomless F hb hc
    (compression_atomless F hb hsa hx hr hs.le (by linarith) (by linarith) h)
  have hi := interval_inversion F hb (corner_comp hb c) (sa_comp hb hc.sa) ha hlr
  have hl0 : 0 < l := by nlinarith
  have he : Tendsto (fun ε => ∫ t in Ioc l r, -(cornerC F b (comp b c) (vert t ε)).im)
      (𝓝[>] 0) (𝓝 (∫ t in Ioc l r,outside σ t 0)) := by
    apply (integral_boundary (outside σ) (l := l) (r := r) (fun t ht ε _ =>
      outside_cont hs (hl0.trans_le ht.1) ε)).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (outside_profile F hb hc hr hs.le hs' h (hl.trans ht.1) hε).symm
  have heq := tendsto_nhds_unique hi he
  have ho : (∫ t in Ioc l r, outside σ t 0) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact outside_zero (hl0.trans ht.1) (hl.trans ht.1).le
  exact (mul_eq_zero.mp (heq.trans ho)).resolve_right Real.pi_ne_zero

end Compression.LowerFive.Ch02_03_04
