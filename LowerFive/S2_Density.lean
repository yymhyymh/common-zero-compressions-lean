import LowerFive.S2_Poisson
import LowerFive.S2_Branch
import LowerFive.S2_Atoms

/-! Boundary values and a continuous strictly positive density for the
compressed projection on the interior of its band. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b c H : M} {z : ℂ}

theorem cornerR_right (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (hz : 0 < z.im) : (z • b - H) * cornerR F b H z = b := by
  have hr : InCorner b (cornerR F b H z) := corner_comp hb _
  have he : H * cornerR F b H z = cornerR F b H z * H := by
    have hc : F.fc H (kernel z) * H = H * F.fc H (kernel z) := F.fc_commute hs rfl (validKernel _ hz)
    rw [cornerR,II1.fcCorner,comp,← mul_assoc,← mul_assoc,hH.2,← hc,mul_assoc,hH.2,
      mul_assoc _ b H,hH.1,mul_assoc, hc,← mul_assoc,hH.1]
  have hl := cornerR_left F hb hH hs hz
  rw [mul_sub,mul_smul_comm,hr.2] at hl
  rw [sub_mul,smul_mul_assoc,hr.1,he,hl]

theorem affine_cauchy (hb : Projection b) (hc : Projection c) (hz : 0 < z.im) :
    cornerC F b (comp b c) z =
      2 * cornerC F b (comp b ((2:ℝ) • c - 1)) (2*z-1) := by
  have hz' : 0 < (2*z-1).im := by simp; positivity
  have hx : star ((2:ℝ) • c - 1) = (2:ℝ) • c - 1 := by simp [hc.sa]
  let V := comp b c
  let H := comp b ((2:ℝ) • c - 1)
  have he : (2*z-1) • b - H = (2:ℂ) • (z • b - V) := by
    unfold H V
    rw [comp_sub,comp_smul,comp_id hb, ← Complex.coe_smul (2:ℝ),Complex.ofReal_ofNat]
    module
  have h₁ : cornerR F b H (2*z-1) * ((2*z-1) • b-H) = b :=
    cornerR_left F hb (corner_comp hb _) (sa_comp hb hx) hz'
  have h₂ : (z • b-V) * cornerR F b V z = b :=
    cornerR_right F hb (corner_comp hb _) (sa_comp hb hc.sa) hz
  have hu := congrArg (· * cornerR F b V z) h₁
  dsimp only at hu
  have hH : InCorner b (cornerR F b H (2*z-1)) := corner_comp hb _
  have hV : InCorner b (cornerR F b V z) := corner_comp hb _
  rw [he,mul_smul_comm,smul_mul_assoc,mul_assoc,h₂,hH.2,hV.1] at hu
  simpa only [map_smul,smul_eq_mul] using (congrArg F.tau hu).symm

def rootIm (w : ℂ) : ℝ := Real.sqrt ((‖w‖ - w.re)/2)
def bandRoot (w : ℂ) : ℂ := ((w.im / (2*rootIm w) : ℝ):ℂ) + rootIm w * Complex.I

theorem rootIm_pos {w : ℂ} (hw : w.re < 0) : 0 < rootIm w :=
  Real.sqrt_pos.mpr (by linarith [norm_nonneg w])

theorem bandRoot_cont {w : ℂ} (hw : w.re < 0) : ContinuousAt bandRoot w := by
  have h : Continuous rootIm := by unfold rootIm; fun_prop
  have hi := rootIm_pos hw
  unfold bandRoot
  fun_prop (disch := positivity)

theorem bandRoot_eq {w y : ℂ} (hy : y^2 = w) (hi : 0 < y.im) : bandRoot w = y := by
  subst w
  have he : rootIm (y^2) = y.im := by
    rw [rootIm, norm_pow,Complex.sq_norm,Complex.normSq_apply,pow_two,Complex.mul_re,
      show (y.re*y.re+y.im*y.im-(y.re*y.re-y.im*y.im))/2 = y.im^2 by ring,
      Real.sqrt_sq hi.le]
  apply Complex.ext
  · simp only [bandRoot,Complex.add_re,Complex.ofReal_re,Complex.mul_re,
      Complex.I_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
    rw [he,div_eq_iff (by positivity),pow_two,Complex.mul_im]
    ring
  · simp only [bandRoot,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,zero_mul,add_zero,zero_add,he]

theorem upperRoot_band {w : ℂ} (hw : w.re < 0) : upperRoot w = bandRoot w := by
  let s := w^((2:ℂ)⁻¹)
  have he : s^2 = w := by simp [s]
  by_cases h : 0 < s.im
  · exact (upperRoot_eq he h).trans (bandRoot_eq he h).symm
  · have hn : 0 < (-s).im := by
      rw [Complex.neg_im]
      have hr := congrArg Complex.re he
      rw [pow_two,Complex.mul_re] at hr
      by_contra h'
      have h0 : s.im = 0 := by linarith
      rw [h0] at hr
      nlinarith
    have h' : (-s)^2 = w := by rw [neg_sq,he]
    exact (upperRoot_eq h' hn).trans (bandRoot_eq h' hn).symm

def radicand (σ u ε : ℝ) : ℂ :=
  ((2:ℂ)*vert u ε)*((2:ℂ)*vert u ε-2+2*(σ:ℂ)^2)

def denominator (σ u ε : ℝ) : ℂ :=
  (σ:ℂ)*(2*vert u ε) + bandRoot (radicand σ u ε)

def profile (σ u ε : ℝ) :=
  (-(((1-(σ:ℂ)^2) / denominator σ u ε)).im)

def density (σ u : ℝ) := profile σ u 0 / Real.pi

variable {u σ ε : ℝ}

theorem band_re (hu : u ∈ Ioo 0 (1-σ^2)) (ε : ℝ) :
    (radicand σ u ε).re < 0 := by
  have he : (radicand σ u ε).re = 4*u*(u-(1-σ^2))-4*ε^2 := by
    simp [radicand,vert,stepI,Complex.mul_re,Complex.mul_im,pow_two]
    ring
  rw [he]
  have hn := mul_neg_of_pos_of_neg (by linarith [hu.1] : 0 < 4*u) (sub_neg.mpr hu.2)
  nlinarith

theorem denominator_im (hu : u ∈ Ioo 0 (1-σ^2)) (hs : 0 ≤ σ) (he : 0 ≤ ε) :
    0 < (denominator σ u ε).im := by
  have hm : 0 < (bandRoot (radicand σ u ε)).im := by
    simpa only [bandRoot,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,zero_mul,add_zero,zero_add] using rootIm_pos (band_re hu ε)
  rw [denominator,Complex.add_im]
  apply add_pos_of_nonneg_of_pos _ hm
  simp only [Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.im_ofNat,
    Complex.re_ofNat,im_vert,zero_mul,add_zero]
  positivity

theorem radicand_cont (σ : ℝ) : Continuous (fun p : ℝ × ℝ => radicand σ p.1 p.2) := by
  have h : Continuous (fun p : ℝ × ℝ => vert p.1 p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  exact (continuous_const.mul h).mul (((continuous_const.mul h).sub continuous_const).add continuous_const)

theorem profile_cont (hu : u ∈ Ioo 0 (1-σ^2)) (hs : 0 ≤ σ) (he : 0 ≤ ε) :
    ContinuousAt (fun p : ℝ × ℝ => profile σ p.1 p.2) (u,ε) := by
  have hn : denominator σ u ε ≠ 0 := by
    intro h
    have hi := denominator_im hu hs he
    rw [h,Complex.zero_im] at hi
    exact lt_irrefl _ hi
  have hc : ContinuousAt (fun p : ℝ × ℝ => bandRoot (radicand σ p.1 p.2)) (u,ε) := by
    have ht := (radicand_cont σ).continuousAt (x := (u,ε))
    exact ContinuousAt.comp (x := (u,ε)) (g := bandRoot)
      (f := fun p : ℝ × ℝ => radicand σ p.1 p.2) (bandRoot_cont (band_re hu ε)) ht
  have hd : ContinuousAt (fun p : ℝ × ℝ => denominator σ p.1 p.2) (u,ε) := by
    unfold denominator
    apply ContinuousAt.add _ hc
    unfold vert stepI
    fun_prop
  exact (Complex.continuous_im.continuousAt.comp (f := fun p : ℝ × ℝ =>
    (1-(σ:ℂ)^2) / denominator σ p.1 p.2) (continuousAt_const.div hd hn)).neg

theorem density_continuous (hs : 0 ≤ σ) :
    ContinuousOn (density σ) (Ioo 0 (1-σ^2)) := by
  intro u hu
  apply ContinuousAt.continuousWithinAt
  exact ((profile_cont hu hs le_rfl).comp
    (f := fun v => (v,(0:ℝ))) (by fun_prop)).div_const _

theorem density_positive (hs : 0 ≤ σ) (hs' : σ < 1) (hu : u ∈ Ioo 0 (1-σ^2)) :
    0 < density σ u := by
  have hi := denominator_im hu hs (le_refl (0:ℝ))
  have hn : denominator σ u 0 ≠ 0 := fun h => hi.ne' (by rw [h,Complex.zero_im])
  have hp := Complex.normSq_pos.mpr hn
  have he : 0 < 1-σ^2 := by nlinarith
  unfold density profile
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one,← Complex.ofReal_sub,Complex.div_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,_root_.zero_sub,neg_neg]
  positivity

theorem compressed_profile (hb : Projection b) (hc : Projection c)
    (hr : F.tr b = (1-σ)/2) (hs : 0 ≤ σ) (hs' : σ < 1)
    (h : Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ)
    (hu : u ∈ Ioo 0 (1-σ^2)) (he : 0 < ε) :
    -(cornerC F b (comp b c) (vert u ε)).im = profile σ u ε := by
  have hsa : star ((2:ℝ) • c - 1) = (2:ℝ) • c - 1 := by simp [hc.sa]
  have hx : ((2:ℝ) • c - 1)*((2:ℝ) • c - 1) = 1 := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hc.sq,mul_one,one_mul]
    module
  have hz : 0 < (vert u ε).im := by rwa [im_vert]
  have hz' : 0 < (2*vert u ε-1).im := by simp [im_vert]; positivity
  have hτ := (tau_sa F hb.sa).trans (congrArg Complex.ofReal hr)
  have hτ' : F.tau b ≠ 0 := by rw [hτ]; exact_mod_cast (by linarith : (1-σ)/2 ≠ 0)
  have hg := equal_cauchy F hb hsa hx hr hs hs' h hz'
  rw [cornerG] at hg
  replace hg := congrArg (F.tau b * ·) hg
  dsimp only at hg
  rw [mul_inv_cancel_left₀ hτ',sub_add_cancel,sub_sub,
    show (2:ℂ)*vert u ε - (1+1) = 2*vert u ε - 2 by ring,
    show ((2:ℂ)*vert u ε)*((2:ℂ)*vert u ε-2+2*(σ:ℂ)^2) = radicand σ u ε from rfl,
    upperRoot_band (band_re hu ε),hτ] at hg
  rw [affine_cauchy F hb hc hz,hg,profile]
  unfold denominator
  push_cast
  congr 2
  ring

theorem profile_integral {l r : ℝ} (hs : 0 ≤ σ) (hl : 0 < l) (hr : r < 1-σ^2) :
    Tendsto (fun ε => ∫ t in Ioc l r, profile σ t ε) (𝓝[>] 0)
      (𝓝 (∫ t in Ioc l r, profile σ t 0)) := by
  have hu (t : ℝ) (ht : t ∈ Icc l r) : t ∈ Ioo 0 (1-σ^2) :=
    ⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  have hP : ContinuousOn (fun p : ℝ × ℝ => profile σ p.1 p.2)
      ((Icc l r) ×ˢ (Icc 0 1)) :=
    fun p hp => (profile_cont (hu p.1 hp.1) hs hp.2.1).continuousWithinAt
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hP
  haveI : IsFiniteMeasure (volume.restrict (Ioc l r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => B)
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hc : ContinuousOn (fun t => profile σ t ε) (Ioc l r) := by
      intro t ht
      exact ((profile_cont (hu t (Ioc_subset_Icc_self ht)) hs (le_of_lt hε)).comp
        (f := fun t => (t,ε)) (by fun_prop)).continuousWithinAt
    exact hc.aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with ε hε hε'
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hB (t,ε) ⟨Ioc_subset_Icc_self ht,le_of_lt hε,le_of_lt hε'⟩
  · exact integrable_const _
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact ((profile_cont (hu t (Ioc_subset_Icc_self ht)) hs le_rfl).comp
      (f := fun ε => (t,ε)) (by fun_prop)).continuousWithinAt

/-- Exact interval masses in the open band for the unnormalized corner trace. -/
theorem projection_density (hb : Projection b) (hc : Projection c)
    (hr : F.tr b = (1-σ)/2) (hs : 0 ≤ σ) (hs' : σ < 1)
    (h : Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ)
    {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hu : r < 1-σ^2) :
    F.tr (comp b (F.spectral (comp b c) (Ioc l r))) = ∫ t in Ioc l r, density σ t := by
  have hsa : star ((2:ℝ) • c - 1) = (2:ℝ) • c - 1 := by simp [hc.sa]
  have hx : ((2:ℝ) • c - 1)*((2:ℝ) • c - 1) = 1 := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hc.sq,mul_one,one_mul]
    module
  have ha := projection_compression_atomless F hb hc
    (compression_atomless F hb hsa hx hr hs (by linarith) (by linarith) h)
  have hi := interval_inversion F hb (corner_comp hb c) (sa_comp hb hc.sa) ha hlr
  have he : Tendsto (fun ε => ∫ t in Ioc l r, -(cornerC F b (comp b c) (vert t ε)).im)
      (𝓝[>] 0) (𝓝 (∫ t in Ioc l r,profile σ t 0)) := by
    apply (profile_integral hs hl hu).congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (compressed_profile F hb hc hr hs hs' h ⟨hl.trans ht.1,ht.2.trans_lt hu⟩ hε).symm
  unfold density
  rw [integral_div,eq_div_iff Real.pi_ne_zero]
  exact tendsto_nhds_unique hi he

/-- Density with respect to the original trace. Divide by (1-σ)/2
to normalize the corner. -/
theorem density_formula (hu : u ∈ Ioo 0 (1-σ^2)) :
    density σ u = Real.sqrt (u*(1-σ^2-u)) / (2*Real.pi*u*(1-u)) := by
  let a := u*(1-σ^2-u)
  have ha : 0 < a := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hd : radicand σ u 0 = ((-4*a:ℝ):ℂ) := by
    simp [radicand,vert,stepI,a]
    ring
  have him : rootIm (radicand σ u 0) = 2*Real.sqrt a := by
    rw [hd,rootIm,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (by linarith : -4*a < 0),
      Complex.ofReal_re,show (-(-4*a)-(-4*a))/2 = 2^2 * a by ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hbr : (bandRoot (radicand σ u 0)).re = 0 := by
    simp only [bandRoot,Complex.add_re,Complex.ofReal_re,Complex.mul_re,Complex.I_re,
      Complex.ofReal_im,mul_zero,zero_mul,sub_zero,add_zero,hd,zero_div]
  have hbi : (bandRoot (radicand σ u 0)).im = 2*Real.sqrt a := by
    simp only [bandRoot,Complex.add_im,Complex.ofReal_im,Complex.mul_im,Complex.ofReal_re,
      Complex.I_im,mul_one,zero_mul,add_zero,zero_add,him]
  have hre : (denominator σ u 0).re = σ*(2*u) := by simp [denominator,hbr,vert,stepI]
  have hi : (denominator σ u 0).im = 2*Real.sqrt a := by simp [denominator,hbi,vert,stepI]
  have hsq : Complex.normSq (denominator σ u 0) = 4*(1-σ^2)*u*(1-u) := by
    rw [Complex.normSq_apply,hre,hi]
    have ht := Real.sq_sqrt ha.le
    unfold a at *
    linear_combination 4*ht
  have hx : 0 < 1-σ^2 := hu.1.trans hu.2
  unfold density profile
  rw [← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,Complex.div_im,
    Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,_root_.zero_sub,neg_neg,hsq,hi]
  rw [show 4*(1-σ^2)*u*(1-u) = (1-σ^2)*(4*u*(1-u)) by ring, mul_div_mul_left _ _ hx.ne']
  have hu0 := hu.1
  have hu1 : 0 < 1-u := by nlinarith [hu.2]
  change 2 * Real.sqrt a / (4*u*(1-u)) / Real.pi = Real.sqrt a / (2*Real.pi*u*(1-u))
  field_simp
  ring

end Compression.LowerFive.Ch02_03_04
