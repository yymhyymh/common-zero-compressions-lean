import LowerFive.S7_Measure

/-! The two Haar variations. Complexification is on the Lie algebra variable. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {n : ℕ}
open NormedSpace

def rot (H : M n) (h : star H = -H) (t : ℝ) : U n :=
  ⟨exp ℝ (t • H), exp_mem_unitary_of_mem_skewAdjoint ℝ
    (skewAdjoint.mem_iff.mpr (by rw [star_smul, star_trivial, h, smul_neg]))⟩

@[simp] lemma rot_zero {H : M n} (h : star H = -H) : rot H h 0 = 1 := by
  apply Subtype.ext
  change exp ℝ ((0 : ℝ) • H) = (1 : M n)
  rw [zero_smul, exp_zero]

lemma rot_deriv {H : M n} (h : star H = -H) (t : ℝ) :
    HasDerivAt (fun s => (rot H h s : M n)) (H * (rot H h t : M n)) t :=
  hasDerivAt_exp_smul_const' H t

lemma rot_inv_deriv {H : M n} (h : star H = -H) (t : ℝ) :
    HasDerivAt (fun s => (↑(rot H h s)⁻¹ : M n)) ((↑(rot H h t)⁻¹ : M n) * -H) t := by
  have e (s : ℝ) : (↑(rot H h s)⁻¹ : M n) = exp ℝ (s • -H) := by
    change star (exp ℝ (s • H)) = _
    rw [star_exp, star_smul, star_trivial, h]
  simp only [e]
  exact hasDerivAt_exp_smul_const _ _

lemma left_deriv {H : M n} (h : star H = -H) (u : U n) (t : ℝ) :
    HasDerivAt (fun s => (↑(rot H h s * u) : M n)) (H * (↑(rot H h t * u) : M n)) t := by
  simpa only [val_mul, mul_assoc] using (rot_deriv h t).mul_const (u : M n)

def act (v u : U n) := v * u * v⁻¹

lemma act_deriv {H : M n} (h : star H = -H) (u : U n) (t : ℝ) :
    HasDerivAt (fun s => (↑(act (rot H h s) u) : M n))
      (H * (↑(act (rot H h t) u) : M n) - (↑(act (rot H h t) u) : M n) * H) t := by
  simpa only [act, val_mul, mul_assoc, mul_neg, sub_eq_add_neg] using
    (left_deriv h u t).mul (rot_inv_deriv h t)

theorem haar_left_ibp {f : M n → ℂ} (hf : ContDiff ℝ 1 f) {H : M n}
    (h : Hᴴ = -H) :
    ∫ u : U n, fderiv ℝ f u (H * (u : M n)) ∂μU n = 0 := by
  refine flow_zero (μU n) (fun t u => rot H h t * u)
    (fun _ => continuous_const.mul continuous_id) (by simp)
    (fun _ => measurePreserving_mul_left _ _) (f := fun u => f u)
    (hf.continuous.comp continuous_subtype_val)
    (((hf.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply
      (continuous_const.mul continuous_subtype_val)) ?_
  intro t u
  exact ((hf.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt t (left_deriv h u t)

theorem haar_conj_ibp {f : M n → ℂ} (hf : ContDiff ℝ 1 f) {H : M n}
    (h : Hᴴ = -H) :
    ∫ u : U n, fderiv ℝ f u (H * (u : M n) - (u : M n) * H) ∂μU n = 0 := by
  refine flow_zero (μU n) (fun t => act (rot H h t))
    (fun _ => (continuous_const.mul continuous_id).mul continuous_const)
    (by simp [act]) (fun _ => (measurePreserving_mul_right _ _).comp
      (measurePreserving_mul_left _ _)) (f := fun u => f u)
    (hf.continuous.comp continuous_subtype_val)
    (((hf.continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply
      ((continuous_const.mul continuous_subtype_val).sub
        (continuous_subtype_val.mul continuous_const))) ?_
  intro t u
  exact ((hf.differentiable le_rfl) _).hasFDerivAt.comp_hasDerivAt t (act_deriv h u t)

def E (a b : Fin n) : M n := stdBasisMatrix a b 1

def skewA (H : M n) := H - star H
def skewB (H : M n) := (-Complex.I) • (H + star H)

lemma skewA_star (H : M n) : star (skewA H) = -skewA H := by
  simp [skewA]
lemma skewB_star (H : M n) : star (skewB H) = -skewB H := by
  rw [skewB, star_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
    star_add, star_star, add_comm, neg_smul, neg_neg]

lemma skew_decompose (H : M n) : skewA H + Complex.I • skewB H = H + H := by
  rw [skewA, skewB, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  abel

/-- Extending a real directional derivative from skew matrices. -/
def extend (D : M n → ℂ) (H : M n) :=
  (D (skewA H) + Complex.I * D (skewB H)) / 2

lemma extend_eq {D : M n → ℂ}
    (ha : ∀ X Y, D (X + Y) = D X + D Y)
    (hi : ∀ X, D (Complex.I • X) = Complex.I * D X) (H : M n) :
    extend D H = D H := by
  rw [extend, ← hi, ← ha, skew_decompose, ha]
  ring

section
variable {Ω : Type} [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem integral_extend_zero {D : M n → Ω → ℂ} (hc : ∀ H, Continuous (D H))
    (h : ∀ H, star H = -H → ∫ x, D H x ∂μ = 0) (H : M n) :
    ∫ x, extend (fun K => D K x) H ∂μ = 0 := by
  simp only [extend, div_eq_mul_inv]
  rw [integral_mul_const, integral_add (cint (hc _)) (cint (continuous_const.mul (hc _))),
    integral_const_mul, h _ (skewA_star H), h _ (skewB_star H)]
  simp

theorem integral_complex_zero {D : M n → Ω → ℂ} (hc : ∀ H, Continuous (D H))
    (h : ∀ H, star H = -H → ∫ x, D H x ∂μ = 0)
    (ha : ∀ X Y x, D (X + Y) x = D X x + D Y x)
    (hi : ∀ X x, D (Complex.I • X) x = Complex.I * D X x) (H : M n) :
    ∫ x, D H x ∂μ = 0 := by
  have he (x : Ω) := extend_eq (D := fun K => D K x)
    (fun X Y => ha X Y x) (fun X => hi X x) H
  simpa only [he] using integral_extend_zero hc h H
end

def scaledSum (n : ℕ) (F : Fin n → Fin n → ℂ) : ℂ :=
  ((n : ℂ)^2)⁻¹ * ∑ a, ∑ b, F a b

theorem haar_ibp_units {f : Fin n → Fin n → M n → ℂ} (hf : ∀ a b, ContDiff ℝ 1 (f a b))
    (conjugate : Bool) :
    scaledSum n (fun a b => ∫ u : U n, extend (fun H : M n =>
      fderiv ℝ (f a b) u (if conjugate then H * (u : M n) - (u : M n) * H else H * (u : M n)))
      (E a b) ∂μU n) = 0 := by
  have he (a b : Fin n) : (∫ u : U n, extend (fun H : M n =>
      fderiv ℝ (f a b) u (if conjugate then H * (u : M n) - (u : M n) * H else H * (u : M n)))
      (E a b) ∂μU n) = 0 := by
    apply integral_extend_zero
    · intro H
      apply (((hf a b).continuous_fderiv le_rfl).comp continuous_subtype_val).clm_apply
      cases conjugate <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    · intro H h
      cases conjugate
      · exact haar_left_ibp (hf a b) h
      · exact haar_conj_ibp (hf a b) h
  simp only [scaledSum, he, Finset.sum_const_zero, mul_zero]

end Compression.LowerFive.S7
