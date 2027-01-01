import LowerFive.S7_Flow

/-! Real tangent derivatives and their complex-linear extension to the full matrix algebra. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

open Complex (I)
variable {n : ℕ}

lemma star_E (a b : Fin n) : star (E a b) = E b a := by
  simp [E, Matrix.star_eq_conjTranspose, conjTranspose_stdBasisMatrix]

lemma matrix_unit_decomposition (a b : Fin n) :
    (E a b - E b a) + I • ((-I) • (E a b + E b a)) = E a b + E a b := by
  simpa only [skewA, skewB, star_E] using skew_decompose (E a b)

variable (D : M n →ₗ[ℝ] ℂ)

lemma extend_add (H K : M n) :
    extend D (H + K) = extend D H + extend D K := by
  have ha : skewA (H + K) = skewA H + skewA K := by
    rw [skewA, skewA, skewA, star_add]
    abel
  have hb : skewB (H + K) = skewB H + skewB K := by
    rw [skewB, skewB, skewB, star_add, ← smul_add]
    congr 1
    abel
  simp only [extend, ha, hb, map_add]
  ring

lemma extend_real (r : ℝ) (H : M n) :
    extend D (r • H) = (r : ℂ) * extend D H := by
  have ha : skewA (r • H) = r • skewA H := by
    rw [skewA, star_smul, star_trivial, skewA, smul_sub]
  have hb : skewB (r • H) = r • skewB H := by
    rw [skewB, star_smul, star_trivial, ← smul_add, smul_comm, skewB]
  simp only [extend, ha, hb, map_smul, Complex.real_smul]
  ring

lemma extend_I (H : M n) :
    extend D (I • H) = I * extend D H := by
  have ha : skewA (I • H) = -skewB H := by
    rw [skewA, star_smul, Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add,
      skewB, neg_smul, neg_neg, smul_add]
  have hb : skewB (I • H) = skewA H := by
    rw [skewB, star_smul, Complex.star_def, Complex.conj_I, neg_smul I (star H), ← sub_eq_add_neg,
      ← smul_sub, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, skewA]
  simp only [extend, ha, hb, map_neg]
  rw [mul_div_assoc', mul_add, ← mul_assoc I I, Complex.I_mul_I]
  ring

/-- Complex linearity is asserted only after extending the skew directions. -/
def extendL : M n →ₗ[ℂ] ℂ where
  toFun := extend D
  map_add' := extend_add D
  map_smul' z H := by
    change extend D (z • H) = z * extend D H
    conv_lhs => rw [← Complex.re_add_im z, add_smul, MulAction.mul_smul, Complex.coe_smul,
      Complex.coe_smul, extend_add, extend_real, extend_real, extend_I]
    conv_rhs => rw [← Complex.re_add_im z]
    ring

theorem extendL_skew {H : M n} (h : Hᴴ = -H) : extendL D H = D H := by
  change star H = -H at h
  change extend D H = D H
  simp only [extend, skewA, skewB, h, sub_neg_eq_add, add_neg_cancel, smul_zero, map_zero, map_add]
  ring

def tangentD (f : M n → ℂ) (both : Bool) (u : U n) : M n →ₗ[ℝ] ℂ :=
  (fderiv ℝ f u).toLinearMap.comp
    (if both then LinearMap.mulRight ℝ (u : M n) - LinearMap.mulLeft ℝ (u : M n)
     else LinearMap.mulRight ℝ (u : M n))

lemma tangentD_apply (f : M n → ℂ) (both : Bool) (u : U n) (H : M n) :
    tangentD f both u H =
      fderiv ℝ f u (if both then H * (u : M n) - (u : M n) * H else H * (u : M n)) := by
  cases both <;> rfl

theorem haar_extended_ibp {f : M n → ℂ} (hf : ContDiff ℝ 1 f) (both : Bool) (H : M n) :
    ∫ u : U n, extendL (tangentD f both u) H ∂μU n = 0 := by
  refine integral_extend_zero (D := fun K u => tangentD f both u K) ?_ ?_ H
  · intro K
    simp only [tangentD_apply]
    apply ((hf.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply
    cases both <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
  · intro K h
    simp only [tangentD_apply]
    cases both
    · exact haar_left_ibp hf h
    · exact haar_conj_ibp hf h

end Compression.LowerFive.S7
