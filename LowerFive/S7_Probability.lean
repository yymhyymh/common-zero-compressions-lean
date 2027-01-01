import LowerFive.S7_Unitaries
import LowerFive.S7_Reflections

/-! Markov's inequality and a finite union bound for both ensembles. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

open scoped ENNReal

variable {α : Type} {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)] [∀ j, BorelSpace (Ω j)]
  {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
  {f : ∀ j, Ω j → α → ℂ}

lemma single_bad {w : α} {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ j, Continuous (fun x => f j x w))
    (ht : Tendsto (fun j => ∫ x, ‖f j x w‖ ^ 2 ∂μ j) atTop (𝓝 0)) :
    Tendsto (fun j => (μ j).real {x | ‖f j x w‖ < ε}ᶜ) atTop (𝓝 0) := by
  have hb := ht.div_const (ε ^ 2)
  rw [zero_div] at hb
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) hb
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := μ j)
    (ae_of_all _ fun x => sq_nonneg ‖f j x w‖) (cint ((hc j).norm.pow 2)) (ε ^ 2)
  rw [le_div_iff₀ (by positivity : 0 < ε ^ 2), mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (measure_ne_top _ _)) (sq_nonneg ε)) hmarkov
  intro x hx
  exact pow_le_pow_left₀ hε.le (le_of_not_gt hx) 2

lemma finite_bad (W : List α) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ j w, Continuous (fun x => f j x w))
    (ht : ∀ w ∈ W, Tendsto (fun j => ∫ x, ‖f j x w‖ ^ 2 ∂μ j) atTop (𝓝 0)) :
    Tendsto (fun j => (μ j).real {x | ∀ w ∈ W, ‖f j x w‖ < ε}ᶜ) atTop (𝓝 0) := by
  induction W with
  | nil => simp
  | cons a W ih =>
    obtain ⟨ha, hw⟩ := List.forall_mem_cons.mp ht
    have h := (single_bad (μ := μ) (f := f) (w := a) hε (fun j => hc j a) ha).add (ih hw)
    rw [zero_add] at h
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun j => ?_) h
    simp only [List.forall_mem_cons, Set.setOf_and, Set.compl_inter]
    exact measureReal_union_le _ _

theorem finite_good (W : List α) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ j w, Continuous (fun x => f j x w))
    (ht : ∀ w ∈ W, Tendsto (fun j => ∫ x, ‖f j x w‖ ^ 2 ∂μ j) atTop (𝓝 0)) :
    Tendsto (fun j => μ j {x | ∀ w ∈ W, ‖f j x w‖ < ε}) atTop (𝓝 1) := by
  have h := finite_bad (f := f) (μ := μ) W hε hc ht
  have hm (j : ℕ) : MeasurableSet {x | ∀ w ∈ W, ‖f j x w‖ < ε} := by
    clear ht h
    induction W with
    | nil => simp
    | cons a W ih =>
      simp only [List.forall_mem_cons, Set.setOf_and]
      exact (isOpen_lt (hc j a).norm continuous_const).measurableSet.inter ih
  have ht' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
  simp only [measureReal_compl (hm _), measureReal_univ_eq_one, sub_sub_cancel, sub_zero] at ht'
  simpa only [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _), ENNReal.ofReal_one]
    using ENNReal.tendsto_ofReal ht'

theorem haarReflections_finite_words_high_probability
    (W : List (List (Fin 3))) (hW : ∀ w ∈ W, w ≠ [] ∧ w.Chain' (· ≠ ·))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j : ℕ => (Measure.pi fun _ : Fin 3 => μU (2 * (j + 1)))
      {x | ∀ w ∈ W, ‖trN (2 * (j + 1)) (evalReflections x w)‖ < ε}) atTop (𝓝 1) := by
  refine finite_good (μ := fun j => law 3 (2 * (j + 1)))
    (f := fun j x w => trN (2 * (j + 1)) (evalReflections x w)) W hε ?_ ?_
  · exact fun _ w => ctr (word_cont reflection_cont w)
  · exact fun w hw => haarReflections_word_trace_tendsto w (hW w hw).1 (hW w hw).2

theorem haarReflections_finite_words_eventually_half
    (W : List (List (Fin 3))) (hW : ∀ w ∈ W, w ≠ [] ∧ w.Chain' (· ≠ ·))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (1 : ℝ≥0∞) / 2 ≤
      (Measure.pi fun _ : Fin 3 => μU (2 * (j + 1)))
        {x | ∀ w ∈ W, ‖trN (2 * (j + 1)) (evalReflections x w)‖ < ε} :=
  ((haarReflections_finite_words_high_probability W hW ε hε).eventually_const_lt
    (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)).mono fun _ h => h.le

theorem haarUnitaries_finite_words_high_probability {d : ℕ}
    (W : List (List (Fin d × ℤ)))
    (hW : ∀ w ∈ W, w ≠ [] ∧ (∀ p ∈ w, p.2 ≠ 0) ∧ w.Chain' (fun p q => p.1 ≠ q.1))
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun j : ℕ => (Measure.pi fun _ : Fin d => μU (j + 1))
      {x | ∀ w ∈ W, ‖trN (j + 1) (evalUnitaries x w)‖ < ε}) atTop (𝓝 1) := by
  refine finite_good (μ := fun j => law d (j + 1))
    (f := fun j x w => trN (j + 1) (evalUnitaries x w)) W hε ?_ ?_
  · exact fun _ w => ctr (word_cont powerBlock_cont w)
  · exact fun w hw => haarUnitaries_word_trace_tendsto w (hW w hw).1 (hW w hw).2.1 (hW w hw).2.2

theorem haarUnitaries_finite_words_eventually_half {d : ℕ}
    (W : List (List (Fin d × ℤ)))
    (hW : ∀ w ∈ W, w ≠ [] ∧ (∀ p ∈ w, p.2 ≠ 0) ∧ w.Chain' (fun p q => p.1 ≠ q.1))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, (1 : ℝ≥0∞) / 2 ≤ (Measure.pi fun _ : Fin d => μU (j + 1))
      {x | ∀ w ∈ W, ‖trN (j + 1) (evalUnitaries x w)‖ < ε} :=
  ((haarUnitaries_finite_words_high_probability W hW ε hε).eventually_const_lt
    (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top)).mono fun _ h => h.le

end Compression.LowerFive.S7
