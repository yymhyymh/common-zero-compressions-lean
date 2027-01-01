import LowerFive.S4_Uniform
import LowerFive.S4_PoissonLimit

/-! Cauchy–Schwarz in the trace and on the real interval. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work Filter MeasureTheory
open scoped Topology

namespace Poisson
/-- The integral on the entire real line, with Lebesgue integrability. -/
theorem square_integral_real {y u : ℝ} (hy : 0 < y) :
    Integrable (fun t => (kernel y t u)^2) ∧
      (∫ t, (kernel y t u)^2) = Real.pi/(2*y) := by
  let f := fun t => (kernel y t u)^2
  have hf : Continuous f := by
    unfold f kernel
    exact (continuous_const.div (by fun_prop) (fun _ => by positivity)).pow _
  have hn {μ : Measure ℝ} : 0 ≤ᶠ[ae μ] f := Eventually.of_forall (fun _ => sq_nonneg _)
  let I := fun n : ℕ => Set.Ioc (u-n) (u+n)
  let g := fun t => ENNReal.ofReal (f t)
  have h : Tendsto (fun n => ∫⁻ t, (I n).indicator g t) atTop (𝓝 (∫⁻ t, g t)) := by
    apply lintegral_tendsto_of_tendsto_of_monotone
    · exact fun n => (hf.measurable.ennreal_ofReal.indicator measurableSet_Ioc).aemeasurable
    · filter_upwards with t
      intro m n hmn
      change (I m).indicator g t ≤ (I n).indicator g t
      have h' : (m:ℝ) ≤ n := by exact_mod_cast hmn
      by_cases hm : t ∈ I m
      · have hnt : t ∈ I n := ⟨by linarith [hm.1],by linarith [hm.2]⟩
        rw [Set.indicator_of_mem hm,Set.indicator_of_mem hnt]
      · rw [Set.indicator_of_not_mem hm]; exact bot_le
    · filter_upwards with t
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop |t-u|)] with n hn'
      exact (Set.indicator_of_mem (show t ∈ I n from
        ⟨by linarith [(abs_lt.mp hn').1],by linarith [(abs_lt.mp hn').2]⟩) g).symm
  have mass : (∫⁻ t, g t) = ENNReal.ofReal (Real.pi/(2*y)) := by
    apply tendsto_nhds_unique h
    apply (ENNReal.tendsto_ofReal ((square_total (u:=u) hy).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ)))).congr'
    filter_upwards with n
    rw [Function.comp_apply,intervalIntegral.integral_of_le (by linarith [(Nat.cast_nonneg (α:=ℝ) n)]),
      lintegral_indicator (show MeasurableSet (I n) from measurableSet_Ioc)]
    exact ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Ioc hn
  constructor
  · exact ⟨hf.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hn).mpr
      (lt_top_iff_ne_top.mpr (mass.trans_ne ENNReal.ofReal_ne_top))⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hn hf.aestronglyMeasurable,mass,
      ENNReal.toReal_ofReal (by positivity)]
end Poisson

theorem width : volume.real closedWindow = 1/1024 := by
  rw [closedWindow,Real.volume_real_Icc]
  norm_num

theorem integral_cs {f : ℝ → ℂ} {q : ℝ → ℝ} {C : ℝ} (hf : Continuous f) (hq : Continuous q)
    (h : ∀ t ∈ closedWindow, ‖f t‖^2 ≤ C*q t) :
    ‖∫ t in closedWindow, f t‖^2 ≤ (C/1024) * ∫ t in closedWindow, q t := by
  let D := 1024 * ∫ t in closedWindow, ‖f t‖
  let μ := volume.restrict closedWindow
  have hint : Integrable q μ := hq.integrableOn_Icc
  have h1 : Integrable (fun t => ‖f t‖) μ := hf.norm.integrableOn_Icc
  have hc : Integrable (fun _ => D^2) μ := by
    unfold μ closedWindow
    exact continuous_const.integrableOn_Icc
  have s := integral_mono_ae (h1.const_mul (2*D)) (hc.add (hint.const_mul C)) (by
    filter_upwards [ae_restrict_mem (show MeasurableSet closedWindow from measurableSet_Icc)]
      with t ht
    change 2*D*‖f t‖ ≤ D^2+C*q t
    nlinarith only [h t ht,sq_nonneg (D-‖f t‖)])
  simp only [Pi.add_apply] at s
  rw [integral_const_mul,integral_add hc (hint.const_mul C),integral_const_mul] at s
  unfold μ at s
  rw [setIntegral_const,width,smul_eq_mul] at s
  have l := norm_integral_le_integral_norm (μ:=volume.restrict closedWindow) f
  apply (pow_le_pow_left₀ (norm_nonneg _) l 2).trans
  unfold D at s
  linarith only [s]

namespace Pullback
open Common
variable {W : CommonPieceWitness F e} {T : Pullback W} {b : M} {y : ℝ}

theorem Opposite.kernel_bound (h : T.Opposite b) :
    ∃ C : ℝ, 0 < C ∧ ∀ y : ℝ, 0 < y → y ≤ 1/2048 →
      ∀ t ∈ closedWindow, F.n2sq (T.K y t b) ≤ C := by
  obtain ⟨C,hc,hq⟩ := h.square
  refine ⟨C,hc,?_⟩
  intro y hy hu t ht
  have k := disk_mem ht ⟨hy.le,hu⟩
  rw [disk,Metric.mem_closedBall,dist_eq_norm] at k
  have m := hq _ k (by rw [height_im];exact hy)
  rw [height_im] at m
  rw [T.K_norm hy]
  exact m

variable (T) in
theorem rootK_continuous (hy : 0 < y) : Continuous (T.rootK y) := by
  let L : C(T.box,ℝ) →ₗ[ℝ] M :=
    { toFun := fun f => T.realFC (fun u => f (T.clamp u))
      map_add' := fun f g => T.realFC_sum (f.continuous.comp T.clamp_cont)
        (g.continuous.comp T.clamp_cont)
      map_smul' := fun c f => T.realFC_scale c (f.continuous.comp T.clamp_cont) }
  have bound (f : C(T.box,ℝ)) : ‖L f‖ ≤ 1 * ‖f‖ := by
    rw [one_mul]
    apply F.borel.bound T.selfadj (valid_cont _ (Complex.continuous_ofReal.comp
      (f.continuous.comp T.clamp_cont)))
    intro u _
    simpa only [Function.comp_apply,Complex.norm_real] using f.norm_coe_le_norm (T.clamp u)
  let R : C(ℝ,C(T.box,ℝ)) :=
    ContinuousMap.curry (⟨fun p => Real.sqrt (Poisson.kernel y p.1 p.2),by
      unfold Poisson.kernel
      exact (continuous_const.div (by fun_prop) (fun _ => by positivity)).sqrt⟩ :
        C(ℝ × T.box,ℝ))
  have eq (t : ℝ) : T.rootK y t = T.g*(L (R t)) := by
    apply congrArg (T.g * ·)
    have hf : Continuous (Poisson.kernel y t) := continuous_const.div (by fun_prop)
      (fun _ => by positivity)
    apply F.borel.agree T.selfadj (valid_cont _ (Complex.continuous_ofReal.comp hf.sqrt))
      (valid_cont _ (Complex.continuous_ofReal.comp ((R t).continuous.comp T.clamp_cont)))
    intro u hu
    change (Real.sqrt (Poisson.kernel y t u):ℂ) = (R t (T.clamp u):ℂ)
    rw [clamp,Set.projIcc_of_mem _ (show u ∈ Set.Icc (-‖T.H‖) ‖T.H‖ from abs_le.mp hu)]
    rfl
  rw [funext eq]
  exact continuous_const.mul ((L.mkContinuous 1 bound).continuous.comp R.continuous)

variable (T) in
theorem K_integrable (hy : 0 < y) (b : M) :
    IntegrableOn (fun t => F.n2sq (T.K y t b)) closedWindow := by
  have c : Continuous F.tau := by
    apply (F.tau.mkContinuous 1 _).continuous
    intro x
    rw [one_mul]
    exact (F.tau_rank x).trans (mul_le_of_le_one_right (norm_nonneg _) (F.rk_le_one x))
  have h := T.rootK_continuous hy
  have k : Continuous (fun t => T.K y t b) :=
    (h.mul continuous_const).mul (h.comp continuous_neg)
  exact (Complex.continuous_re.comp (c.comp (k.star.mul k))).integrableOn_Icc

theorem Opposite.kernel_integral (h : T.Opposite b) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ y : ℝ, 0 < y → y ≤ 1/2048 →
      (∫ t in closedWindow, F.n2sq (T.K y t b)) ≤ C' := by
  obtain ⟨C,hc,k⟩ := h.kernel_bound
  refine ⟨C/1024,by positivity,fun y hy hu => ?_⟩
  have c : Integrable (fun _ => C) (volume.restrict closedWindow) :=
    continuous_const.integrableOn_Icc
  have m := integral_mono_ae (T.K_integrable hy b).integrable c
    ((ae_restrict_mem (show MeasurableSet closedWindow from measurableSet_Icc)).mono (k y hy hu))
  rw [setIntegral_const,width,smul_eq_mul] at m
  linarith only [m]

theorem Opposite.integrated_cs (h : T.Opposite b) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ y : ℝ, 0 < y → y ≤ 1/2048 →
      ‖T.pair b (Poisson.weight y)‖^2 ≤ (2*y/Real.pi)*C'*F.n2sq T.v := by
  obtain ⟨C,hc,k⟩ := h.kernel_bound
  refine ⟨C/1024,by positivity,?_⟩
  intro y hy hu
  let q := fun t => F.n2sq (T.K y t T.v)
  have kv (t : ℝ) : (T.pair T.v (sectionFn y t)).re = q t := by
    rw [← show F.tau (star (T.K y t T.v)*T.K y t T.v) = T.pair T.v (sectionFn y t)
      from T.K_v_inner hy t _]
    rfl
  have qcts : Continuous q := by
    rw [← funext kv]
    exact Complex.continuous_re.comp (T.curve_cont hy _)
  have hpoint (t : ℝ) (ht : t ∈ closedWindow) :
      ‖T.pair b (sectionFn y t)‖^2 ≤ C*q t := by
    rw [← show F.tau (star (T.K y t b)*T.K y t T.v) = T.pair b (sectionFn y t)
      from T.K_v_inner hy t _]
    exact (F.traceCS _ _).trans
      (mul_le_mul_of_nonneg_right (k y hy hu t ht) (F.n2sq_nonneg _))
  have s := integral_cs (T.curve_cont hy b) qcts hpoint
  have d : 0 < 2*y/Real.pi := by positivity
  rw [← T.pair_integral hy b,norm_smul,Real.norm_of_nonneg d.le,mul_pow]
  apply (mul_le_mul_of_nonneg_left s (sq_nonneg _)).trans
  calc
    _ = (2*y/Real.pi)*(C/1024)*((2*y/Real.pi)*(∫ t in closedWindow, q t)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (T.K_v_integral hy) (by positivity)

theorem Opposite.orth_integral (h : T.Opposite b) : F.tau (star b*T.v) = 0 := by
  obtain ⟨C,_,k⟩ := h.integrated_cs
  have lim₀ : Tendsto (fun y : ℝ => (2*y/Real.pi)*C*F.n2sq T.v)
      (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous (fun y : ℝ => (2*y/Real.pi)*C*F.n2sq T.v) := by fun_prop
    simpa using (c.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).tendsto
  have hz : ‖F.tau (star b*T.v)‖^2 ≤ 0 :=
    le_of_tendsto_of_tendsto ((T.pair_limit b).norm.pow 2) lim₀
      (heights.mono fun y hy => k y hy.1 hy.2)
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (F.tau (star b*T.v))])

variable (T) in
theorem orthogonal_integral : L2OrthogonalTo F (allAlg W : Set M) T.v := by
  intro b hb
  obtain ⟨h,_⟩ := T.all_poly (ι:=Samples W) hb
  have k := (T.finite_opposite h).orth_integral
  have wv : W.w*T.v = T.v := by
    calc
      _ = W.w*(T.g*T.v) := by rw [T.v_corner.1]
      _ = _ := by rw [← mul_assoc,T.piece.left,T.v_corner.1]
  rwa [star_mul,(w_proj W).sa,mul_assoc,wv] at k

end Pullback
end Compression.LowerFive.Ch12_14
