import LowerFive.S6_LowRank
import LowerFive.S6_Inverse
import LowerFive.S6_Cayley

/-! Spectral truncation in normalized Hilbert–Schmidt distance. Cutting
the singular values handles arbitrary complex displacements directly. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix Matrix.L2OpNorm ComplexOrder

theorem flat_mul_left (A B : Mat n) : ‖flat (A*B)‖ ≤ ‖A‖*‖flat B‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [flat_sq,mul_pow,flat_sq,Finset.sum_comm,
    Finset.sum_comm (f := fun i j => ‖B i j‖^2), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  let v := (EuclideanSpace.equiv (Fin n) ℂ).symm (fun i => B i j)
  have he := pow_le_pow_left₀ (norm_nonneg _) (Matrix.l2_opNorm_mulVec A v) 2
  rw [mul_pow,PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2] at he
  exact he

theorem flat_mul_right (A B : Mat n) : ‖flat (A*B)‖ ≤ ‖flat A‖*‖B‖ := by
  rw [← flat_star,star_mul,mul_comm]
  exact (flat_mul_left _ _).trans_eq (by rw [flat_star,norm_star])

theorem diag_bound {d : Fin n → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) :
    ‖Matrix.diagonal d‖ ≤ 1 := by
  change ‖applyMat (Matrix.diagonal d)‖ ≤ 1
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_le_sum fun i _ => ?_
  change ‖((Matrix.diagonal d).mulVec (fun j => x j)) i‖^2 ≤ _
  rw [Matrix.mulVec_diagonal,norm_mul]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) (hd i)) 2

theorem gram_trace (A : Mat n) :
    (∑ i, (Matrix.isHermitian_transpose_mul_self A).eigenvalues i) = ‖flat A‖^2 := by
  let h := Matrix.isHermitian_transpose_mul_self A
  have e := congrArg (fun B : Mat n => B.trace.re) h.star_mul_self_mul_eq_diagonal
  dsimp only at e
  rw [Matrix.trace_mul_cycle,h.eigenvectorUnitary.property.2,one_mul,Matrix.trace_diagonal,
    Complex.re_sum] at e
  change (Aᴴ * A).trace.re = ∑ i, h.eigenvalues i at e
  refine e.symm.trans ?_
  rw [flat_sq,Finset.sum_comm]
  simp only [Matrix.trace, Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Complex.re_sum,Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re]

theorem spectral_truncation (A : Mat n) {r : ℝ} (hr : 0 < r)
    (ha : ‖flat A‖ ≤ r * Real.sqrt n) :
    ∃ B : Mat n, ‖B‖ ≤ Real.sqrt r ∧ ‖flat B‖ ≤ r * Real.sqrt n ∧
      ((A-B).rank : ℝ) ≤ r*n ∧ ‖A-B‖ ≤ ‖A‖ := by
  classical
  let h := Matrix.isHermitian_transpose_mul_self A
  let U := (h.eigenvectorUnitary : Mat n)
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hv : U * star U = 1 := h.eigenvectorUnitary.property.2
  let d := fun i => if h.eigenvalues i ≤ r then (1:ℂ) else 0
  let P := U * Matrix.diagonal d * star U
  let D := Matrix.diagonal (fun i => 1 - d i)
  have e : 1-P = U * D * star U := by
    unfold D P
    rw [← Matrix.diagonal_sub (fun _ => 1) d,Matrix.diagonal_one,mul_sub,mul_one,sub_mul,hv]
  have hiso (Z : Mat n) : ‖U*Z*star U‖ = ‖Z‖ :=
    (norm_unit_right (star h.eigenvectorUnitary) (U*Z)).trans (norm_unit_left h.eigenvectorUnitary Z)
  have normP : ‖P‖ ≤ 1 := by
    unfold P
    rw [hiso]
    apply diag_bound
    intro i
    unfold d
    split_ifs <;> simp
  refine ⟨A * P,?_,(flat_mul_right _ _).trans ((mul_le_of_le_one_right
    (norm_nonneg _) normP).trans ha),?_,?_⟩
  · change ‖applyMat (A*P)‖ ≤ _
    apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    let v := Matrix.toEuclideanLin (star U) x
    have hh : ‖v‖ = ‖x‖ := unit_norm _ (by rw [← Matrix.star_eq_conjTranspose,star_star,hv]) _
    have he : Matrix.toEuclideanLin (star U) (Matrix.toEuclideanLin P x) =
        Matrix.toEuclideanLin (Matrix.diagonal d) v := by
      unfold v P
      rw [toLin_mul,toLin_mul,← Matrix.mul_assoc,← Matrix.mul_assoc,hu,one_mul]
    apply le_of_sq_le_sq _ (by positivity)
    change ‖Matrix.toEuclideanLin (A*P) x‖^2 ≤ _
    rw [← toLin_mul,eig_form]
    change ∑ i, h.eigenvalues i *
      ‖Matrix.toEuclideanLin (star U) (Matrix.toEuclideanLin P x) i‖^2 ≤ _
    rw [he,mul_pow,Real.sq_sqrt hr.le,← hh,PiLp.norm_sq_eq_of_L2,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change h.eigenvalues i * ‖((Matrix.diagonal d).mulVec (fun j => v j)) i‖^2 ≤ _
    rw [Matrix.mulVec_diagonal]
    unfold d
    split_ifs with hi
    · rw [one_mul]; exact mul_le_mul_of_nonneg_right hi (sq_nonneg _)
    · simp only [zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero]; positivity
  · rw [show A - A*P = A * (1-P) by rw [mul_sub,mul_one], e]
    have hle := (Matrix.rank_mul_le_right A _).trans
      ((Matrix.rank_mul_le_left _ (star U)).trans (Matrix.rank_mul_le_right U D))
    apply (Nat.cast_le.mpr hle).trans
    apply le_of_mul_le_mul_right _ hr
    unfold D
    rw [Matrix.rank_diagonal,Fintype.card_subtype,← nsmul_eq_mul,← Finset.sum_const,
      Finset.sum_filter]
    apply (Finset.sum_le_sum (g := fun i => h.eigenvalues i) ?_).trans
    · rw [show ∑ i, h.eigenvalues i = ‖flat A‖^2 from gram_trace A]
      have hh := pow_le_pow_left₀ (norm_nonneg _) ha 2
      rw [mul_pow,Real.sq_sqrt (by positivity)] at hh
      linarith only [hh]
    · intro i _
      split_ifs with hi
      · by_contra! hj
        exact hi (by simp [d,hj.le])
      · exact (Matrix.posSemidef_conjTranspose_mul_self A).eigenvalues_nonneg i
  · rw [show A - A*P = A * (1-P) by rw [mul_sub,mul_one],e]
    apply (norm_mul_le _ _).trans
    apply mul_le_of_le_one_right (norm_nonneg _)
    rw [hiso]
    apply diag_bound
    intro i
    unfold d
    split_ifs <;> simp

end Compression.LowerFive.Ch06
