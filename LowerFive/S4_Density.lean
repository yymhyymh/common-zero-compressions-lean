import LowerFive.S4_Inversion
import LowerFive.S4_Mass

/-! The ambient trace measure on the closed positive window. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open MeasureTheory Filter Set Metric
open scoped Topology

def closedWindow := Icc (1/2-1/2048:ℝ) (1/2+1/2048)
def disk := closedBall ((1/2:ℝ):ℂ) (1/1024)

theorem disk_mem {t y : ℝ} (ht : t ∈ closedWindow) (hy : y ∈ Icc (0:ℝ) (1/2048)) :
    atHeight t y ∈ disk := by
  rw [disk,mem_closedBall,dist_eq_norm]
  apply in_disk
  · rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  · rw [abs_of_nonneg hy.1]; exact hy.2

theorem closed_mem {t : ℝ} (ht : t ∈ closedWindow) : (t:ℂ) ∈ disk := by
  simpa [atHeight] using disk_mem ht (show (0:ℝ) ∈ Icc 0 (1/2048) by constructor <;> norm_num)

theorem heights : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y ∧ y ≤ 1/2048 :=
  (eventually_mem_set.mpr self_mem_nhdsWithin).and
    (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by norm_num)))

theorem vertical_limit {t : ℝ} (ht : t ∈ closedWindow) :
    Tendsto (atHeight t) (𝓝[>] (0:ℝ)) (𝓝[disk] (t:ℂ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : Continuous (atHeight t) := by unfold atHeight; fun_prop
    simpa only [atHeight,Complex.ofReal_zero,zero_mul,add_zero] using
      (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  · exact heights.mono fun _ h => disk_mem ht ⟨h.1.le,h.2⟩

theorem disk_integral_limit {a b : ℝ} (ha : a ∈ closedWindow) (hb : b ∈ closedWindow)
    {f : ℂ → ℝ} (hf : ContinuousOn f disk) :
    Tendsto (fun y => ∫ t in Ioc a b, f (atHeight t y))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ t in Ioc a b, f (t:ℂ))) := by
  have sub (t : ℝ) (ht : t ∈ Ioc a b) : t ∈ closedWindow :=
    ⟨ha.1.trans ht.1.le,ht.2.trans hb.2⟩
  obtain ⟨C,bd⟩ := (isCompact_closedBall _ _).exists_bound_of_continuousOn hf
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C) _ _ (integrable_const _) _
  rotate_left 2
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact (hf _ (closed_mem (sub t ht))).tendsto.comp (vertical_limit (sub t ht))
  · filter_upwards [heights] with y hy
    have h : Continuous (fun t => atHeight t y) := by unfold atHeight; fun_prop
    exact (hf.comp h.continuousOn fun t ht => disk_mem (sub t ht) ⟨hy.1.le,hy.2⟩).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [heights] with y hy
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact bd _ (disk_mem (sub t ht) ⟨hy.1.le,hy.2⟩)

namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)

theorem measure_atomless {t : ℝ} (ht : t ∈ closedWindow) : F.borel.μ T.H {t} = 0 := by
  haveI := F.borel.prob T.selfadj
  rw [← measureReal_eq_zero_iff,← F.spectral_mass T.selfadj (measurableSet_singleton t)]
  have h : |t-1/2| ≤ 1/2048 := by
    rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  have p := F.traceFacts.nonneg (F.spectral_proj T.selfadj (measurableSet_singleton t))
  by_contra hn
  have l := lt_of_le_of_ne p (Ne.symm hn)
  let y := min (1/2048) (F.tr (F.spectral T.H {t}) / 48)
  have hy : 0 < y := by unfold y; positivity
  have b := T.local_ball h hy (min_le_left _ _) (measurableSet_singleton t)
    (by intro u hu; rw [Set.mem_singleton_iff.mp hu,sub_self,abs_zero]; exact hy.le)
  have : y ≤ F.tr (F.spectral T.H {t}) / 48 := min_le_right _ _
  linarith

theorem ambient_poisson {z : ℂ} (hz : 0 < z.im) :
    (∫ u, Poisson.kernel z.im z.re u ∂(F.borel.μ T.H)) =
      -(F.tau (T.G z) + z⁻¹ * ((1 - F.tr T.g : ℝ):ℂ)).im := by
  have v := valid_cont T.H (kern_cont hz.ne')
  obtain ⟨int,trace⟩ := F.borel.trace T.selfadj v
  have h : F.tau T.g = (F.tr T.g : ℂ) :=
    (Complex.conj_eq_iff_re.mp ((F.star_eq T.g).symm.trans
      (congrArg F.tau T.piece.proj.sa))).symm
  have q : F.tau (T.G z) + z⁻¹ * ((1 - F.tr T.g : ℝ):ℂ) =
      ∫ u, kern z u ∂(F.borel.μ T.H) := by
    rw [← trace,← II1.fc,F.fc_corner (x:=T.H) (p:=T.g) T.piece.proj T.inc T.selfadj v,map_add,map_smul,
      map_sub,F.one,h,Complex.ofReal_sub,Complex.ofReal_one,smul_eq_mul]
    simp [kern,G]
  rw [q]
  have eq : (fun u => Poisson.kernel z.im z.re u) = fun u => -Complex.imCLM (kern z u) := by
    funext u
    change _ = -((z-u)⁻¹ : ℂ).im
    rw [Complex.inv_im,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.ofReal_re,Complex.ofReal_im,sub_zero,neg_div,neg_neg,Poisson.kernel,sq,sq]
  rw [eq,integral_neg,Complex.imCLM.integral_comp_comm int]
  rfl

theorem ambient_lower {z : ℂ} (hz : z ∈ disk) (hy : 0 < z.im) :
    F.tr W.w/20 ≤ -(F.tau (T.G z) + z⁻¹ * ((1 - F.tr T.g : ℝ):ℂ)).im := by
  rw [disk,mem_closedBall,dist_eq_norm] at hz
  have h := (T.density_bounds hz hy).1
  rw [T.poisson hy.ne'] at h
  rw [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,
    Complex.inv_im]
  have n := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) (Complex.normSq_nonneg z)
  linarith [mul_nonpos_of_nonpos_of_nonneg n (sub_nonneg.mpr (F.trace_le_one T.piece.proj))]

theorem boundary :
    ∃ f : ℂ → ℝ, ContinuousOn f disk ∧
    ∀ z ∈ disk, 0 < z.im →
      (∫ u, Poisson.kernel z.im z.re u ∂(F.borel.μ T.H)) = f z ∧ F.tr W.w/20 ≤ f z := by
  obtain ⟨β,hβ,spec⟩ := branch (t := 1/2) (s := s W) (.inl rfl) (small_s W).1 (small_s W).2
  let A := fun z => 2*z-1-β z
  let K := fun z => z-β z
  have hh (z : ℂ) (h : z ∈ disk) : 0 < z.re ∧ -1/1024 ≤ z.im := by
    rw [disk,mem_closedBall,dist_eq_norm] at h
    have r := abs_le.mp ((Complex.abs_re_le_norm _).trans h)
    have i := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
    rw [Complex.sub_re,Complex.ofReal_re] at r
    rw [Complex.sub_im,Complex.ofReal_im] at i
    constructor <;> linarith
  have az (z : ℂ) (h : z ∈ disk) : A z ≠ 0 := by
    intro eq
    have i := congrArg Complex.im eq
    simp [A,two_mul] at i
    linarith [(hh z h).2,(spec z h).2.2.2]
  have kz (z : ℂ) (h : z ∈ disk) : K z ≠ 0 := by
    intro eq
    have i := congrArg Complex.im eq
    simp [K] at i
    linarith [(hh z h).2,(spec z h).2.2.2]
  have nz (z : ℂ) (h : z ∈ disk) : z ≠ 0 := by
    have := (hh z h).1
    rintro rfl
    simp at this
  let f := fun z => -((F.tr W.w:ℂ)*(2*(s W:ℂ)*(A z)⁻¹+(p (s W):ℂ)*(K z)⁻¹) +
    z⁻¹ * ((1 - F.tr T.g : ℝ):ℂ)).im
  refine ⟨f,?_,?_⟩
  · have ac : ContinuousOn A disk := ((continuousOn_const.mul continuousOn_id).sub
      continuousOn_const).sub hβ
    have kc : ContinuousOn K disk := continuousOn_id.sub hβ
    exact (Complex.continuous_im.comp_continuousOn
      ((continuousOn_const.mul ((continuousOn_const.mul (ac.inv₀ az)).add
        (continuousOn_const.mul (kc.inv₀ kz)))).add
        ((continuousOn_id.inv₀ nz).mul continuousOn_const))).neg
  intro z h hy
  obtain ⟨he,hb,lo,hi⟩ := spec z h
  have ub : ‖β z‖ ≤ 9/8 := by
    rw [mem_closedBall,dist_eq_norm] at hb
    linarith [norm_sub_norm_le (β z) (center (1/2)),(center_info (t:=1/2) (.inl rfl)).2.1]
  let U : Point (s W) (1/2) := ⟨z,β z,.inl rfl,(small_s W).1,(small_s W).2,
    by simpa only [disk,mem_closedBall,dist_eq_norm] using h,he,ub,
    by rw [abs_of_neg (by linarith : (β z).im < 0)];linarith,
    by rw [abs_lt]; constructor <;> linarith, mul_nonpos_of_nonneg_of_nonpos hy.le (by linarith)⟩
  have tr := T.G_trace U hy.ne'
  rw [ν,Compression.Work.U08.cornerTau_apply,inv_mul_eq_iff_eq_mul₀
    (Complex.ofReal_ne_zero.mpr (tw_pos W).ne')] at tr
  change F.tau (T.G z) = (F.tr W.w:ℂ)*(2*(s W:ℂ)*(A z)⁻¹+(p (s W):ℂ)*(K z)⁻¹) at tr
  unfold f
  rw [← tr]
  exact ⟨T.ambient_poisson hy,T.ambient_lower h hy⟩

/-- The continuous density, characterized on all half-open subintervals
of the closed window. Endpoints themselves have zero mass. -/
theorem continuous_density :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ closedWindow ∧
      (∀ t ∈ closedWindow, 0 < ρ t) ∧
      ∀ a ∈ closedWindow, ∀ b ∈ closedWindow, a ≤ b →
        F.tr (F.spectral T.H (Ioc a b)) = ∫ t in Ioc a b, ρ t := by
  haveI := F.borel.prob T.selfadj
  obtain ⟨f,hf,eq⟩ := T.boundary
  refine ⟨fun t => f t / Real.pi,?_,?_,?_⟩
  · exact (hf.comp Complex.continuous_ofReal.continuousOn fun _ ht =>
      closed_mem ht).div_const _
  · intro t ht
    have lim : Tendsto (fun y => f (atHeight t y)) (𝓝[>] (0:ℝ)) (𝓝 (f t)) :=
      (hf _ (closed_mem ht)).tendsto.comp (vertical_limit ht)
    apply div_pos _ Real.pi_pos
    refine lt_of_lt_of_le (div_pos (tw_pos W) (by norm_num : (0:ℝ) < 20)) (ge_of_tendsto lim ?_)
    filter_upwards [heights] with y hy
    exact (eq _ (disk_mem ht ⟨hy.1.le,hy.2⟩) (by rw [height_im]; exact hy.1)).2
  intro a ha b hb hab
  have lim := disk_integral_limit ha hb hf
  have lim' := Poisson.limit hab (T.measure_atomless ha) (T.measure_atomless hb)
  have h : (F.borel.μ T.H).real (Ioc a b) * Real.pi = ∫ t in Ioc a b, f t := by
    apply tendsto_nhds_unique lim' (lim.congr' _)
    filter_upwards [heights] with y hy
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h : t ∈ closedWindow := ⟨ha.1.trans ht.1.le,ht.2.trans hb.2⟩
    simpa only [height_re,height_im] using
      (eq _ (disk_mem h ⟨hy.1.le,hy.2⟩) (by rw [height_im];exact hy.1)).1.symm
  rw [F.spectral_mass T.selfadj measurableSet_Ioc,integral_div,eq_div_iff Real.pi_ne_zero]
  exact h

end Pullback
end Compression.LowerFive.Ch12_14
