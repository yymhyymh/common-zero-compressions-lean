import LowerFive.S6_Transfer

/-! Translations of Haar measure. For a countable alphabet, Fubini
gives inversion invariance directly on continuous test functions. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
open MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
variable {ι : Type u} {n : ℕ}

abbrev Obs (ι : Type u) (n : ℕ) := C(Ensemble ι n, Mat n)
abbrev Func (ι : Type u) (n : ℕ) := C(Ensemble ι n, ℂ)

theorem left_integral (u : Ensemble ι n) {f : Ensemble ι n → ℂ} (hf : Continuous f) :
    (∫ q, f (u*q) ∂haar ι n) = ∫ q, f q ∂haar ι n := by
  rw [← integral_map (φ := fun x => u*x) (continuous_const.mul continuous_id |>.aemeasurable)
    hf.aestronglyMeasurable, Measure.IsMulLeftInvariant.map_mul_left_eq_self]

theorem inv_integral [Countable ι] {f : Ensemble ι n → ℂ} (hf : Continuous f) :
    (∫ q, f q⁻¹ ∂haar ι n) = ∫ q, f q ∂haar ι n := by
  let μ := haar ι n
  have H (y : Ensemble ι n) : (∫ x, f (x⁻¹*y) ∂μ) = ∫ x, f x⁻¹ ∂μ := by
    have h := left_integral y (f := fun x => f (x⁻¹*y))
      (hf.comp (continuous_inv.mul continuous_const))
    simpa [mul_assoc,μ] using h.symm
  have hc : Continuous (Function.uncurry (fun x y : Ensemble ι n => f (x⁻¹*y))) :=
    hf.comp (continuous_fst.inv.mul continuous_snd)
  have hi := hc.integrable_of_hasCompactSupport (μ := μ.prod μ)
    (HasCompactSupport.of_compactSpace _)
  have h := integral_integral_swap (f := fun x y => f (x⁻¹*y)) hi
  simp only [H,show ∀ u, (∫ y, f (u*y) ∂μ) = ∫ y, f y ∂μ from fun u => left_integral u hf,
    integral_const,measureReal_univ_eq_one,one_smul] at h
  exact h.symm

theorem right_integral [Countable ι] (u : Ensemble ι n) {f : Ensemble ι n → ℂ} (hf : Continuous f) :
    (∫ q, f (q*u) ∂haar ι n) = ∫ q, f q ∂haar ι n := by
  rw [← inv_integral (f := fun q => f (q*u)) (hf.comp (continuous_id.mul continuous_const))]
  have h := left_integral u⁻¹ (f := fun q => f q⁻¹) (hf.comp continuous_inv)
  simp only [mul_inv_rev,inv_inv] at h
  exact h.trans (inv_integral hf)

structure Shift (ι : Type u) (n : ℕ) where
  act : ℝ → C(Ensemble ι n, Ensemble ι n)
  zero : ∀ q, act 0 q = q
  preserve : ∀ t (f : Func ι n), (∫ q, f (act t q) ∂haar ι n) = ∫ q, f q ∂haar ι n

def expect (ι : Type u) (n : ℕ) : Func ι n →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    ({ toFun := fun f => ∫ q, f q ∂haar ι n
       map_add' := by
         intro f g
         exact integral_add (f.continuous.integrable_of_hasCompactSupport
           (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
           (HasCompactSupport.of_compactSpace _))
       map_smul' := fun z f => integral_smul z f } : Func ι n →ₗ[ℂ] ℂ) 1 (by
      intro f
      rw [one_mul]
      simpa using norm_integral_le_of_norm_le_const (μ := haar ι n)
        (f := f) (Eventually.of_forall (fun q => f.norm_coe_le_norm q)))

theorem expect_apply (f : Func ι n) : expect ι n f = ∫ q, f q ∂haar ι n := rfl

theorem Shift.vanish (s : Shift ι n) {f d : Func ι n}
    (h : HasDerivAt (fun t => f.comp (s.act t)) d 0) : expect ι n d = 0 := by
  have H := ((expect ι n).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun t => ∫ q, f (s.act t q) ∂haar ι n) (expect ι n d) 0 at H
  simp only [s.preserve] at H
  exact H.unique (hasDerivAt_const _ _)


end Compression.LowerFive.Ch06
