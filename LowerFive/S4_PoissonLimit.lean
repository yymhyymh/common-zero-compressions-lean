import LowerFive.S4_Bochner

/-! Dominated convergence on the one-variable trace measure of H. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)
variable {y t : ℝ}


theorem v_final : T.v*star T.v = T.cut := by
  rw [v,star_mul,T.cut_proj.sa,T.saJ,← mul_assoc,mul_assoc T.cut T.J T.J,
    show T.J*T.J = T.g from T.sqJ,T.cut_piece.right,T.cut_proj.sq]

theorem pair_v {f : ℝ → ℝ} (hf : Continuous f) :
    T.pair T.v f = ((∫ u in window, f u ∂(F.borel.μ T.H) : ℝ) : ℂ) := by
  have v : ValidBorel T.H (fun u => (f u:ℂ)) := valid_cont _ (Complex.continuous_ofReal.comp hf)
  have hχ := valid_chi T.H window_open.measurableSet
  have ht := (F.borel.trace T.selfadj (valid_mul v hχ)).2
  rw [pair,F.cyclic,mul_assoc,T.v_final,realFC,cut,II1.spectral,II1.fc,II1.fc,
    ← F.borel.prod T.selfadj v hχ,ht]
  have eq : (fun u => (f u:ℂ)*chi window u) = window.indicator (fun u => (f u:ℂ)) := by
    funext u
    by_cases h : u ∈ window <;> simp [chi,h]
  rw [eq,integral_indicator window_open.measurableSet,integral_complex_ofReal]

theorem realFC_one : T.realFC (fun _ => 1) = 1 := by
  simp only [realFC,II1.fc,Complex.ofReal_one,F.borel.scalar T.selfadj,one_smul]

theorem residual {f : ℝ → ℝ} (hf : Continuous f) :
    F.n2sq (T.realFC f*T.v-T.v) =
      ∫ u in window, (f u-1)^2 ∂(F.borel.μ T.H) := by
  let r := fun u => f u - 1
  have h : Continuous r := hf.sub continuous_const
  have hv : ValidBorel T.H (fun u => (r u:ℂ)) := valid_cont _ (Complex.continuous_ofReal.comp h)
  have H : T.realFC r*T.v = T.realFC f*T.v - T.v := by
    have a := T.realFC_sum h (continuous_const (y:=(1:ℝ)))
    simp only [r,sub_add_cancel,T.realFC_one] at a
    change T.realFC f = T.realFC r + 1 at a
    rw [a,add_mul,one_mul,add_sub_cancel_right]
  have sq : star (T.realFC r)*T.realFC r = T.realFC (fun u => (r u)^2) := by
    unfold realFC II1.fc
    rw [← F.borel.adj T.selfadj hv]
    simp only [Complex.star_def,Complex.conj_ofReal]
    rw [← F.borel.prod T.selfadj hv hv]
    simp only [sq,Complex.ofReal_mul]
  apply Complex.ofReal_injective
  rw [← H,← (U08.tau_moments F _).2,star_mul,mul_assoc,← mul_assoc (star (T.realFC r)),sq]
  exact T.pair_v (h.pow 2)

theorem pair_limit (b : M) :
    Tendsto (fun y => T.pair b (Poisson.weight y)) (𝓝[>] (0:ℝ))
      (𝓝 (F.tau (star b*T.v))) := by
  haveI := F.borel.prob T.selfadj
  have lim : Tendsto (fun y => F.n2sq (T.realFC (Poisson.weight y)*T.v-T.v))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simp only [T.residual (Poisson.continuous_weight _)]
    have m : Tendsto (fun y => ∫ u in window, (Poisson.weight y u-1)^2 ∂(F.borel.μ T.H))
        (𝓝[>] (0:ℝ)) (𝓝 (∫ _ in window, (0:ℝ) ∂(F.borel.μ T.H))) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun _ => (4:ℝ)) _ _
        (integrable_const _) _
      · filter_upwards with y
        exact (((Poisson.continuous_weight y).sub continuous_const).pow 2).aestronglyMeasurable
      · filter_upwards with y
        filter_upwards with u
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith [abs_le.mp (Poisson.bound y u)]
      · filter_upwards [ae_restrict_mem window_open.measurableSet] with u hu
        simpa using ((Poisson.interior hu).sub_const 1).pow 2
    simpa only [integral_zero] using m
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have L := lim.sqrt.const_mul (F.n2 b)
  rw [Real.sqrt_zero,mul_zero] at L
  apply squeeze_zero (fun _ => norm_nonneg _) _ L
  intro y
  rw [pair,← map_sub,← mul_sub]
  exact trace_cs F _ _

theorem weight_upper (y : ℝ) :
    (T.pair T.v (Poisson.weight y)).re ≤ F.n2sq T.v := by
  haveI := F.borel.prob T.selfadj
  rw [T.pair_v (Poisson.continuous_weight y),Complex.ofReal_re,T.v_mass,cut,
    F.spectral_mass T.selfadj window_open.measurableSet]
  have h := integral_mono_of_nonneg
    (f:=fun u => |Poisson.weight y u|) (μ:=(F.borel.μ T.H).restrict window)
    (Eventually.of_forall fun u => abs_nonneg _) (integrable_const (1:ℝ))
    (Eventually.of_forall (Poisson.bound y))
  have k := norm_integral_le_integral_norm (μ:=(F.borel.μ T.H).restrict window) (Poisson.weight y)
  rw [setIntegral_const,smul_eq_mul,mul_one] at h
  simp only [Real.norm_eq_abs] at k
  exact (le_abs_self _).trans (k.trans h)

theorem K_v_integral (hy : 0 < y) :
    (2*y/Real.pi) * (∫ t in closedWindow, F.n2sq (T.K y t T.v)) ≤ F.n2sq T.v := by
  have h := T.pair_integral hy T.v
  have k (t : ℝ) : (T.pair T.v (sectionFn y t)).re = F.n2sq (T.K y t T.v) := by
    rw [← show F.tau (star (T.K y t T.v)*T.K y t T.v) = T.pair T.v (sectionFn y t)
      from T.K_v_inner hy t _]
    rfl
  have i : Integrable (fun t => T.pair T.v (sectionFn y t)) (volume.restrict closedWindow) :=
    (T.curve_cont hy _).integrableOn_Icc
  have e := Complex.reCLM.integral_comp_comm i
  change (∫ t in closedWindow, (T.pair T.v (sectionFn y t)).re) =
    (∫ t in closedWindow, T.pair T.v (sectionFn y t)).re at e
  simp only [k] at e
  rw [e]
  have l := T.weight_upper y
  rw [← h,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at l
  exact l

end Pullback
end Compression.LowerFive.Ch12_14
