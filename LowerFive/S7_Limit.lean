import LowerFive.S7_Variation

/-! Limits of the contracted identities on a sequence of compact probability spaces. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate


variable {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)] [∀ j, BorelSpace (Ω j)]
  {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
  {N : ℕ → ℕ}

def Small (μ : ∀ j, Measure (Ω j)) (f : ∀ j, Ω j → ℂ) : Prop :=
  (∀ j, Continuous (f j)) ∧ Tendsto (fun j => ∫ x, f j x ∂μ j) atTop (𝓝 0)

def Vanish (μ : ∀ j, Measure (Ω j)) (A : ∀ j, Ω j → U (N j)) : Prop :=
  Tendsto (fun j => ∫ x, ‖τ (A j x)‖ ^ 2 ∂μ j) atTop (𝓝 0)

variable {f g : ∀ j, Ω j → ℂ} {A B w : ∀ j, Ω j → U (N j)}

omit [∀ j, CompactSpace (Ω j)] [∀ j, BorelSpace (Ω j)] [∀ j, IsProbabilityMeasure (μ j)] in
lemma small_zero : Small μ (fun _ _ => 0) :=
  ⟨fun _ => continuous_const, by simp⟩

lemma Small.add (hf : Small μ f) (hg : Small μ g) :
    Small μ (fun j x => f j x + g j x) := by
  refine ⟨fun j => (hf.1 j).add (hg.1 j), ?_⟩
  simp_rw [integral_add (cint (hf.1 _)) (cint (hg.1 _))]
  simpa using hf.2.add hg.2

lemma Small.sub (hf : Small μ f) (hg : Small μ g) :
    Small μ (fun j x => f j x - g j x) := by
  refine ⟨fun j => (hf.1 j).sub (hg.1 j), ?_⟩
  simp_rw [integral_sub (cint (hf.1 _)) (cint (hg.1 _))]
  simpa using hf.2.sub hg.2

omit [∀ j, CompactSpace (Ω j)] [∀ j, BorelSpace (Ω j)] in
lemma small_error (hN : Tendsto N atTop atTop) (hA : ∀ j, Continuous (A j)) :
    Small μ (fun j x => ((N j : ℂ)^2)⁻¹ * τ (A j x)) := by
  refine ⟨fun j => continuous_const.mul (ctr (hA j)), ?_⟩
  have ht : Tendsto (fun j => (N j : ℝ)⁻¹ ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp hN)).pow 2)
  refine squeeze_zero_norm (fun j => ?_) ht
  have h (x : Ω j) : ‖((N j : ℂ)^2)⁻¹ * τ (A j x)‖ ≤ (N j : ℝ)⁻¹ ^ 2 := by
    rw [norm_mul, norm_inv, norm_pow, Complex.norm_natCast, inv_pow]
    exact mul_le_of_le_one_right (by positivity) (tr_bound _)
  simpa [Measure.real] using norm_integral_le_of_norm_le_const (ae_of_all (μ j) h)

lemma mean_le_rms {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) [IsProbabilityMeasure ν]
    {r : X → ℝ} (h : Continuous r) :
    (∫ x, r x ∂ν) ≤ Real.sqrt (∫ x, r x ^ 2 ∂ν) := by
  let m := ∫ x, r x ∂ν
  have h₁ := integral_mono (μ := ν)
    (cint ((continuous_const.mul h).sub continuous_const) :
      Integrable (fun x => 2 * m * r x - m ^ 2) ν)
    (cint (h.pow 2)) (fun x => by
      change 2 * m * r x - m ^ 2 ≤ r x ^ 2
      nlinarith [sq_nonneg (r x - m)])
  rw [integral_sub (cint (continuous_const.mul h)) (integrable_const _),
    integral_const_mul, integral_const] at h₁
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h₁
  have h₂ : m^2 ≤ ∫ x, r x ^ 2 ∂ν := by
    change 2 * m * m - m ^ 2 ≤ _ at h₁
    linarith
  exact (le_abs_self m).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h₂)

lemma small_insert (hN : Tendsto N atTop atTop) (hw : ∀ j, Continuous (w j))
    (hA : ∀ j, Continuous (A j)) (hB : ∀ j, Continuous (B j)) (ha : Vanish μ A) :
    Small μ (fun j x => loop (w j x) (fun H =>
      (A j x : M (N j)) * H * (B j x : M (N j)))) := by
  simp only [loop_insert]
  apply Small.sub
  · have hc (j : ℕ) := ((ctr (hA j)).mul (ctr (hB j))).mul (ctr (hw j).inv)
    refine ⟨hc, ?_⟩
    have ht := Real.continuous_sqrt.continuousAt.tendsto.comp (show
      Tendsto (fun j => ∫ x, ‖τ (A j x)‖ ^ 2 ∂μ j) atTop (𝓝 0) from ha)
    rw [Real.sqrt_zero] at ht
    refine squeeze_zero_norm (fun j => ?_) ht
    refine (norm_integral_le_integral_norm _).trans
      ((integral_mono (cint (hc j).norm) (cint (ctr (hA j)).norm) ?_).trans
        (mean_le_rms (μ j) (ctr (hA j)).norm))
    intro x
    simp only [norm_mul]
    exact (mul_le_of_le_one_right (by positivity) (tr_bound _)).trans
      (mul_le_of_le_one_right (norm_nonneg _) (tr_bound _))
  · exact small_error hN (fun j =>
      (hw j).mul ((((hB j).mul (hw j).inv).mul (hw j).inv).mul (hA j)))

/-- The cut before the very first letter has empty prefix. -/
lemma vanish_of_leading [∀ j, NeZero (N j)] (hN : Tendsto N atTop atTop)
    (hw : ∀ j, Continuous (w j))
    (hl : Small μ (fun j x => loop (w j x) (fun H => H * (w j x : M (N j))))) :
    Vanish μ w := by
  have hlead (j : ℕ) (x : Ω j) :
      loop (w j x) (fun H => H * (w j x : M (N j))) =
        (↑(‖τ (w j x)‖ ^ 2) : ℂ) -
        ((N j : ℂ)^2)⁻¹ * τ (w j x * (w j x * (w j x)⁻¹ * (w j x)⁻¹ * 1)) := by
    simpa only [val_one, one_mul, tr_one, tr_sq] using loop_insert (w j x) 1 (w j x)
  have he := small_error (μ := μ) hN (A := fun j x =>
      w j x * (w j x * (w j x)⁻¹ * (w j x)⁻¹ * 1))
    (fun j => (hw j).mul ((((hw j).mul (hw j).inv).mul (hw j).inv).mul continuous_const))
  have ht := (hl.add he).2
  simp only [hlead, sub_add_cancel, integral_complex_ofReal] at ht
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using
    (Complex.continuous_re.continuousAt.tendsto.comp ht)

omit [∀ j, CompactSpace (Ω j)] [∀ j, BorelSpace (Ω j)] [∀ j, IsProbabilityMeasure (μ j)] in
lemma small_of_mean_zero (hc : ∀ j, Continuous (f j))
    (h : ∀ j, ∫ x, f j x ∂μ j = 0) : Small μ f := by
  exact ⟨hc, by simp [h]⟩

end Compression.LowerFive.S7
