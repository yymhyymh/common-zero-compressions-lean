import LowerFive.S6_Spectrum
import LowerFive.S6_Nets

/-! Low singular coordinates and the quantitative inverse estimate on their complement. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix InnerProductSpace ComplexOrder
open Module
variable {ι κ τ : Type*} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq τ]

abbrev Eu (ι : Type*) := EuclideanSpace ℂ ι

theorem toLin_mul (A : Matrix ι κ ℂ) (B : Matrix κ τ ℂ) (x : Eu τ) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B x) = Matrix.toEuclideanLin (A*B) x := by
  simp only [Matrix.toEuclideanLin_apply,Equiv.apply_symm_apply,Matrix.mulVec_mulVec]

theorem gram_form (D : Matrix κ ι ℂ) (x : Eu ι) :
    ⟪x, Matrix.toEuclideanLin (Dᴴ * D) x⟫_ℂ = (‖Matrix.toEuclideanLin D x‖^2 : ℝ) := by
  rw [← toLin_mul,Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_right,inner_self_eq_norm_sq_to_K]
  simp

theorem unit_norm (U : Matrix ι ι ℂ) (h : Uᴴ * U = 1) (x : Eu ι) :
    ‖Matrix.toEuclideanLin U x‖ = ‖x‖ := by
  have hh := gram_form U x
  rw [h,Matrix.toEuclideanLin_apply,Matrix.one_mulVec,Equiv.symm_apply_apply,
    inner_self_eq_norm_sq_to_K] at hh
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply Complex.ofReal_injective
  simpa using hh.symm

theorem eig_form (D : Matrix κ ι ℂ) (x : Eu ι) :
    let h := Matrix.isHermitian_transpose_mul_self D
    let v := Matrix.toEuclideanLin (star (h.eigenvectorUnitary : Matrix ι ι ℂ)) x
    ‖Matrix.toEuclideanLin D x‖^2 = ∑ i, h.eigenvalues i * ‖v i‖^2 := by
  intro h v
  let U := (h.eigenvectorUnitary : Matrix ι ι ℂ)
  have hu : U * star U = 1 := h.eigenvectorUnitary.property.2
  have hh : Matrix.toEuclideanLin U v = x := by
    unfold v
    rw [toLin_mul,hu,Matrix.toEuclideanLin_apply,Matrix.one_mulVec,Equiv.symm_apply_apply]
  have he : (D*U)ᴴ * (D*U) = Matrix.diagonal (fun i => (h.eigenvalues i : ℂ)) := by
    rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Uᴴ Dᴴ D]
    exact h.star_mul_self_mul_eq_diagonal
  apply Complex.ofReal_injective
  conv_lhs => rw [← hh, toLin_mul, ← gram_form,he]
  rw [EuclideanSpace.inner_eq_star_dotProduct,Complex.ofReal_sum]
  unfold dotProduct
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((Matrix.diagonal (fun j => (h.eigenvalues j : ℂ))).mulVec (fun j => v j)) i *
    star (v i) = _
  rw [Matrix.mulVec_diagonal,mul_assoc,Complex.star_def,Complex.mul_conj',
    Complex.ofReal_mul]
  simp

def lowMap (D : Matrix κ ι ℂ) (a : ℝ) (x : Eu ι) : Eu (low D a) :=
  let h := Matrix.isHermitian_transpose_mul_self D
  let v := Matrix.toEuclideanLin (star (h.eigenvectorUnitary : Matrix ι ι ℂ)) x
  (EuclideanSpace.equiv _ _).symm fun i => v i

theorem lowMap_sub (D : Matrix κ ι ℂ) (a : ℝ) (x y : Eu ι) :
    lowMap D a (x-y) = lowMap D a x - lowMap D a y := by
  simp only [lowMap,map_sub]
  rfl

theorem lowMap_bounds (D : Matrix κ ι ℂ) (a : ℝ) (x : Eu ι) :
    ‖lowMap D a x‖ ≤ ‖x‖ ∧
      a^2 * (‖x‖^2 - ‖lowMap D a x‖^2) ≤ ‖Matrix.toEuclideanLin D x‖^2 := by
  let h := Matrix.isHermitian_transpose_mul_self D
  let U := (h.eigenvectorUnitary : Matrix ι ι ℂ)
  let v := Matrix.toEuclideanLin (star U) x
  have hv : ‖x‖^2 = ∑ i, ‖v i‖^2 := by
    rw [← PiLp.norm_sq_eq_of_L2 _ v]
    have hu : (star U)ᴴ * star U = 1 := by
      rw [← Matrix.star_eq_conjTranspose, star_star]
      exact h.eigenvectorUnitary.property.2
    rw [show ‖v‖ = ‖x‖ from unit_norm _ hu x]
  have hl : ‖lowMap D a x‖^2 = ∑ i ∈ low D a, ‖v i‖^2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_coe_sort (low D a) (fun i => ‖v i‖^2)
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [hv,hl]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  · have he (i) : 0 ≤ h.eigenvalues i :=
      (Matrix.posSemidef_conjTranspose_mul_self D).eigenvalues_nonneg i
    rw [hv,hl, eig_form]
    change a^2 * ((∑ i, ‖v i‖^2) - ∑ i ∈ low D a, ‖v i‖^2) ≤ ∑ i, h.eigenvalues i * ‖v i‖^2
    rw [low,Finset.sum_filter,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with hi
    · rw [sub_self,mul_zero]; exact mul_nonneg (he _) (sq_nonneg _)
    · rw [sub_zero]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact (lt_of_not_ge hi).le.trans_eq (abs_of_nonneg (he i))

end Compression.LowerFive.Ch06
