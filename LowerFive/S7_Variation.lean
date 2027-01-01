import LowerFive.S7_Trace

/-! Differentiation of the adjoint along a unitary curve and the averaged loop identity. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {n : ℕ}

theorem inverse_variation {w : ℝ → U n} {D : M n} {t : ℝ}
    (hd : HasDerivAt (fun s => (w s : M n)) D t) :
    HasDerivAt (fun s => (↑(w s)⁻¹ : M n))
      (-(star (w t : M n) * D * star (w t : M n))) t := by
  have hs : HasDerivAt (fun s => star (w s : M n)) (star D) t :=
    (starL' ℝ (A := M n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have hh := hd.mul hs
  simp only [mul_star_val] at hh
  have hz := hh.unique (hasDerivAt_const t (1 : M n))
  have he := congrArg (fun X => star (w t : M n) * X) hz
  simp only [mul_add, ← mul_assoc, star_val_mul, one_mul, mul_zero] at he
  rw [← eq_neg_of_add_eq_zero_right he]
  exact hs

theorem entry_variation (a b : Fin n) {w : ℝ → U n} {D : M n} {t : ℝ}
    (hd : HasDerivAt (fun s => (w s : M n)) D t) :
    HasDerivAt (fun s => (w s : M n) a b * τ (w s)⁻¹)
      (entryVar (w t) a b D) t := by
  have h₁ : HasDerivAt (fun s => (w s : M n) a b) (D a b) t :=
    (entryLinearMap ℝ ℂ a b).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hd
  have h₂ : HasDerivAt (fun s => (↑(w s)⁻¹ : M n).trace)
      (-(star (w t : M n) * D * star (w t : M n))).trace t :=
    (traceLinearMap (Fin n) ℝ ℂ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (inverse_variation hd)
  simpa only [entryVar, τ, trN, trace_neg, mul_neg, sub_eq_add_neg] using
    h₁.mul (h₂.const_mul (n : ℂ)⁻¹)

variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- Invariance of all matrix entries gives the averaged contracted identity. -/
theorem loop_mean_zero (μ : Measure Ω) [IsFiniteMeasure μ]
    (T : ∀ H : M n, star H = -H → ℝ → Ω → Ω)
    (hc : ∀ H h t, Continuous (T H h t))
    (h0 : ∀ H h x, T H h 0 x = x)
    (hm : ∀ H h t, MeasurePreserving (T H h t) μ μ)
    {w : Ω → U n} {D : Ω → M n → M n} (hw : Continuous w)
    (hD : ∀ H, Continuous fun x => D x H)
    (ha : ∀ x H K, D x (H + K) = D x H + D x K)
    (hi : ∀ x, ∀ H : M n, D x (Complex.I • H) = Complex.I • D x H)
    (hd : ∀ H h t x, HasDerivAt (fun s => (w (T H h s x) : M n))
      (D (T H h t x) H) t) :
    ∫ x, loop (w x) (D x) ∂μ = 0 := by
  have hzero (a b : Fin n) : ∫ x, entryVar (w x) a b (D x (E a b)) ∂μ = 0 := by
    refine integral_complex_zero (D := fun H x => entryVar (w x) a b (D x H))
      (fun H => cin_entryVar hw (hD H) a b) ?_ ?_ ?_ _
    · intro H h
      exact flow_zero μ (T H h) (hc H h) (h0 H h) (hm H h)
        (f := fun x => (w x : M n) a b * τ (w x)⁻¹)
        (((continuous_subtype_val.comp hw).matrix_elem a b).mul (ctr hw.inv))
        (cin_entryVar hw (hD H) a b) (fun t x => entry_variation a b (hd H h t x))
    · intro H K x
      simp only [ha, entryVar_add]
    · intro H x
      simp only [hi, entryVar_smul]
  unfold loop scaledSum
  rw [integral_const_mul, integral_finset_sum]
  · have each (a : Fin n) :
        (∫ x, ∑ b, entryVar (w x) a b (D x (E a b)) ∂μ) = 0 := by
      rw [integral_finset_sum _ (fun b _ => cint (cin_entryVar hw (hD _) a b))]
      simp only [hzero, Finset.sum_const_zero]
    simp only [each, Finset.sum_const_zero, mul_zero]
  · exact fun a _ => cint (continuous_finset_sum _ fun b _ => cin_entryVar hw (hD _) a b)

end Compression.LowerFive.S7
