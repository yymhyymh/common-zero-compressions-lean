import LowerFive.S2_Fiber

/-! Stability of the generated algebra under one-variable spectral cuts in L². -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable {F : II1 M} {x H : M} {S : Set M}

theorem n2_add (F : II1 M) (a b : M) : F.n2 (a+b) ≤ F.n2 a + F.n2 b := by
  have h (a b : M) : F.tr (star a*b) ≤ F.n2 a * F.n2 b := by
    have ht := F.traceCS a b
    rw [← F.n2_sq,← F.n2_sq,← mul_pow] at ht
    exact (Complex.re_le_norm _).trans ((sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp ht)
  have he : F.n2 (a+b)^2 ≤ (F.n2 a + F.n2 b)^2 := by
    rw [F.n2_sq, II1.n2sq,star_add,add_mul,mul_add,mul_add,map_add,map_add,map_add,
      ← II1.n2sq,← II1.n2sq,← F.n2_sq,← F.n2_sq]
    nlinarith [h a b,h b a]
  exact (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _))).mp he

theorem n2_le (F : II1 M) (x : M) : F.n2 x ≤ ‖x‖ := by
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
  rw [Real.sq_sqrt (F.n2sq_nonneg x)]
  calc
    _ ≤ ‖F.tau (star x*x)‖ := Complex.re_le_norm _
    _ ≤ ‖star x*x‖*F.rk (star x*x) := F.tau_rank _
    _ ≤ ‖star x*x‖ := mul_le_of_le_one_right (norm_nonneg _) (F.rk_le_one _)
    _ = _ := by rw [CStarRing.norm_star_mul_self,pow_two]

theorem closure_trans {T : Set M} (hx : InL2Closure F T x)
    (h : ∀ y ∈ T, InL2Closure F S y) : InL2Closure F S x := by
  intro ε hε
  obtain ⟨y,hy,he⟩ := hx _ (half_pos hε)
  obtain ⟨z,hz,he'⟩ := h y hy _ (half_pos hε)
  refine ⟨z,hz,?_⟩
  have ht := n2_add F (x-y) (y-z)
  rw [sub_add_sub_cancel] at ht
  linarith

omit [WStarAlgebra M] in
theorem validContinuous (H : M) {f : ℝ → ℝ} (hf : Continuous f) :
    ValidBorel H (fun t => (f t:ℂ)) := by
  obtain ⟨R,hR⟩ := (isCompact_Icc (a := -‖H‖) (b := ‖H‖)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨Complex.measurable_ofReal.comp hf.measurable,R,fun t ht => by
    rw [Complex.norm_real]; exact hR t (abs_le.mp ht)⟩

variable (F : II1 M)

theorem fc_polynomial_mem (A : StarSubalgebra ℂ M) (hH : H ∈ A) (hs : star H = H)
    (p : Polynomial ℝ) : F.fc H (fun t => ((p.eval t : ℝ):ℂ)) ∈ A := by
  have hp (n : ℕ) : F.fc H (fun t => ((t^n:ℝ):ℂ)) = H^n := by
    unfold II1.fc
    induction n with
    | zero => simp only [pow_zero,Complex.ofReal_one,F.borel.scalar hs,one_smul]
    | succ n ih =>
      simp only [pow_succ,Complex.ofReal_mul]
      rw [F.borel.prod hs (validContinuous H (f := fun t => t^n) (continuous_id.pow n))
        (validContinuous H (f := fun t => t) continuous_id),ih,F.borel.coord hs]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,Complex.ofReal_add,II1.fc]
    rw [F.borel.sum hs (validContinuous H p.continuous) (validContinuous H q.continuous)]
    exact A.add_mem hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial,Complex.ofReal_mul,II1.fc]
    unfold II1.fc at hp
    rw [F.borel.prod hs (validContinuous H (continuous_const (y := c)))
      (validContinuous H (f := fun t => t^n) (continuous_id.pow n)),F.borel.scalar hs,hp,
      smul_mul_assoc,one_mul]
    exact A.smul_mem (A.pow_mem hH n) _

theorem fc_continuous_mem (A : StarSubalgebra ℂ M) (hH : H ∈ A) (hs : star H = H)
    {f : ℝ → ℝ} (hf : Continuous f) :
    InL2Closure F A (F.fc H (fun t => (f t:ℂ))) := by
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn (-‖H‖) ‖H‖ f hf.continuousOn
    (ε/2) (half_pos hε)
  refine ⟨_,fc_polynomial_mem F A hH hs p,lt_of_le_of_lt (n2_le F _) ?_⟩
  rw [norm_sub_rev]
  have hv := validContinuous H (p.continuous.sub hf)
  have eq : F.fc H (fun t => ((p.eval t-f t : ℝ):ℂ)) + F.fc H (fun t => (f t:ℂ)) =
      F.fc H (fun t => ((p.eval t : ℝ):ℂ)) := by
    unfold II1.fc
    rw [← F.borel.sum hs hv (validContinuous H hf)]
    simp only [Complex.ofReal_sub,sub_add_cancel]
  rw [← eq,add_sub_cancel_right]
  refine lt_of_le_of_lt (F.borel.bound hs hv ?_) (half_lt_self hε)
  intro t ht
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (hp t (abs_le.mp ht)).le

omit [WStarAlgebra M] in
theorem validDiff (H : M) {f g : ℝ → ℂ} (hf : ValidBorel H f) (hg : ValidBorel H g) :
    ValidBorel H (fun t => f t - g t) := by
  obtain ⟨R,hR⟩ := hf.2
  obtain ⟨B,hB⟩ := hg.2
  exact ⟨hf.1.sub hg.1,R+B,fun t ht =>
    (norm_sub_le _ _).trans (add_le_add (hR t ht) (hB t ht))⟩

theorem fc_sub (hs : star H = H) {f g : ℝ → ℂ} (hf : ValidBorel H f) (hg : ValidBorel H g) :
    F.fc H (fun t => f t - g t) = F.fc H f - F.fc H g := by
  apply eq_sub_of_add_eq
  unfold II1.fc
  rw [← F.borel.sum hs (validDiff H hf hg) hg]
  simp only [sub_add_cancel]

theorem fc_limit (hs : star H = H) {f : ℝ → ℂ} {g : ℕ → ℝ → ℂ}
    (hf : ValidBorel H f) (hg : ∀ n, ValidBorel H (g n))
    (hb : ∀ n t, ‖f t - g n t‖ ≤ 2)
    (ht : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (f t))) :
    Tendsto (fun n => F.n2 (F.fc H f - F.fc H (g n))) atTop (𝓝 0) := by
  haveI := F.borel.prob hs
  let k := fun n t => f t - g n t
  let a := fun n t => star (k n t) * k n t
  have hv (n : ℕ) : ValidBorel H (k n) := validDiff H hf (hg n)
  have hw (n : ℕ) : ValidBorel H (fun t => star (k n t)) := by
    refine ⟨continuous_star.measurable.comp (hv n).1,2,fun t _ => ?_⟩
    rw [norm_star]
    exact hb n t
  have hle (n : ℕ) (t : ℝ) : ‖a n t‖ ≤ 4 := by
    unfold a
    rw [norm_mul,norm_star]
    exact (mul_self_le_mul_self (norm_nonneg _) (hb n t)).trans (by norm_num)
  have va (n : ℕ) : ValidBorel H (a n) :=
    ⟨(hw n).1.mul (hv n).1, 4,fun t _ => hle n t⟩
  have eq (n : ℕ) : F.n2 (F.fc H f - F.fc H (g n)) =
      Real.sqrt (∫ t, a n t ∂F.borel.μ H).re := by
    rw [← (F.borel.trace hs (va n)).2, show a n = fun t => star (k n t) * k n t from rfl,
      F.borel.prod hs (hw n) (hv n), F.borel.adj hs (hv n), ← fc_sub F hs hf (hg n)]
    rfl
  have hu : Tendsto (fun n => ∫ t, a n t ∂F.borel.μ H) atTop (𝓝 0) := by
    have ht' (t : ℝ) : Tendsto (fun n => a n t) atTop (𝓝 0) := by
      have ht'' := (tendsto_const_nhds (x := f t)).sub (ht t)
      simpa [a,k] using ht''.star.mul ht''
    simpa using tendsto_integral_of_dominated_convergence (μ := F.borel.μ H)
      (F := a) (f := fun _ => 0) (fun _ => 4)
      (fun n => (va n).1.aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ (hle n)) (ae_of_all _ ht')
  simp_rw [eq]
  simpa using (Real.continuous_sqrt.tendsto _).comp ((Complex.continuous_re.tendsto _).comp hu)

def ramp (s : ℝ) (n : ℕ) (t : ℝ) := min 1 (n * max 0 (min (t-s) |t|))

theorem ramp_continuous (s : ℝ) (n : ℕ) : Continuous (ramp s n) := by
  unfold ramp
  fun_prop

theorem ramp_limit (s t : ℝ) :
    Tendsto (fun n => (ramp s n t : ℂ)) atTop (𝓝 (chi (cutSet s) t)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : t ∈ cutSet s
  · obtain ⟨hs,ht⟩ := (show s < t ∧ t ≠ 0 from h)
    have h0 := lt_min (sub_pos.mpr hs) (abs_pos.mpr ht)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
      (1 / min (t-s) |t|))] with n hn
    simp [chi,h,ramp,max_eq_right h0.le,min_eq_left ((div_le_iff₀ h0).mp hn)]
  · refine Eventually.of_forall fun n => ?_
    have he : min (t-s) |t| ≤ 0 := by
      by_cases h' : s < t
      · have h0 : t = 0 := by by_contra hn; exact h ⟨h',hn⟩
        exact min_le_of_right_le (by simp [h0])
      exact min_le_of_left_le (sub_nonpos.mpr (not_lt.mp h'))
    simp [chi,h,ramp,max_eq_left he]

theorem cut_mem (A : StarSubalgebra ℂ M) (hH : H ∈ A) (hs : star H = H) (s : ℝ) :
    InL2Closure F A (F.spectral H (cutSet s)) := by
  let g := fun n t => (ramp s n t : ℂ)
  have hb (n : ℕ) (t : ℝ) : ‖chi (cutSet s) t - g n t‖ ≤ 2 := by
    have h : ‖g n t‖ ≤ 1 := by
      unfold g
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
      · exact min_le_left _ _
      · unfold ramp
        positivity
    exact (norm_sub_le _ _).trans (by linarith [valid_chi_bound (cutSet s) t])
  have ht := fc_limit F hs (validChi H (measurable_cutSet s))
    (fun n => validContinuous H (ramp_continuous s n)) hb (ramp_limit s)
  refine closure_trans (T := Set.range (fun n => F.fc H (g n))) ?_ ?_
  · intro ε hε
    obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
    exact ⟨_,⟨n,rfl⟩,hn⟩
  · rintro _ ⟨n,rfl⟩
    exact fc_continuous_mem F A hH hs (ramp_continuous s n)

end Compression.LowerFive.Ch02_03_04
