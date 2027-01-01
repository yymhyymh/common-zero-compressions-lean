import LowerFive.S5_MatrixRank

/-! Subtract successive vertical directions with the unnormalised matrix trace. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5

variable {A : Type u} [CStarAlgebra A] [WStarAlgebra A]
  {G : II1 A} {N k : ℕ} {hN : 0 < N}

def Vertical (D : Fin m → Fin k → A) (S : Finset (Fin k)) (v : Fin k → A) : Prop :=
  act D v = 0 ∧ ∀ j ∈ S, v j = 0

/-- Successive scalar observations. After an observation has been made,
the next estimate is needed only on its kernel. -/
inductive Cost (G : II1 A) : ((Fin k → A) → Prop) → ℝ → Prop
  | zero {V} (hh : ∀ v, V v → v = 0) : Cost G V 0
  | step {V} {f : (Fin k → A) → A} {p : A} {b : ℝ}
      (hf : RowForm f) (hp : Projection p) (hs : ∀ v, V v → p * f v = f v)
      (hnext : Cost G (fun v => V v ∧ f v = 0) b) : Cost G V (G.tr p + b)

namespace Amp
variable (B : MatrixFactorData G N hN)

theorem coord_eval (hk : k ≤ N) (S : Finset (Fin k)) (v : Fin k → A)
    (j : Fin N) (i : Fin k) (hi : i ∈ S) :
    B.e (idx hk i) (idx hk i) * (coordProj B hk S * col B hk v j) =
      cell B (idx hk i) j (v i) := by
  have hs : B.e (idx hk i) (idx hk i) * coordProj B hk S = B.e (idx hk i) (idx hk i) := by
    change _ * (∑ a ∈ S, B.e (idx hk a) (idx hk a)) = _
    simp [Finset.mul_sum,B.mul_e,idx_eq,hi]
  rw [← mul_assoc,hs]
  simpa [cell] using cell_col B hk v j (idx hk i) i 1

/-- The exact projected dimension is controlled by observations on the vertical
space. No closure of an algebraic image is used in the argument. -/
theorem cost_bound (hk : k ≤ N) {V : (Fin k → A) → Prop} {b : ℝ} (cost : Cost G V b)
    {P : B.MN} (hp : Piece P (domProj B hk))
    (h : ∀ v j, P * col B hk v j = col B hk v j → V v) :
    (N:ℝ) * B.FN.tr P ≤ b := by
  induction cost generalizing P with
  | zero hh =>
    have he : P = 0 := by
      apply test_cols B
      intro j
      obtain ⟨v,hv⟩ := select_col B hk hp.left j
      rw [hv,col_eq_zero]
      exact hh v (h v j (by rw [← hv,← mul_assoc,hp.proj.sq]))
    rw [he,map_zero,mul_zero]
  | @step V f p b hf hpr hs _ ih =>
    obtain ⟨a,ha⟩ := hf
    let i : Fin N := ⟨0,hN⟩
    let Y := encodeMatrix B (show 1 ≤ N from hN) hk (fun _ => a)
    have hy (v : Fin k → A) (j : Fin N) : Y * col B hk v j = cell B i j (f v) := by
      unfold Y
      rw [mat_col,col,Fin.sum_univ_one,← ha]
      rfl
    have hr : cell B i i p * (Y * P) = Y * P := by
      apply sub_eq_zero.mp
      apply test_cols B
      intro j
      obtain ⟨v,hv⟩ := select_col B hk hp.left j
      have hh := h v j (by rw [← hv,← mul_assoc,hp.proj.sq])
      rw [sub_mul,mul_assoc,mul_assoc,hv,hy,cell_mul,if_pos rfl,hs v hh,sub_self]
    have he := B.FN.rk_mul_left (cell B i i p) (Y * P)
    rw [hr] at he
    have hd := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) N)
    rw [cell_rank,G.rk_proj hpr] at hd
    obtain ⟨q,hq,hz,ht,_⟩ := B.FN.kernelIn hp.proj Y
    have hq' := ih (hq.trans hp) (by
      intro v j hv
      exact ⟨h v j (by rw [← hv,← mul_assoc,hq.left]),cell_inj B i j
        (by rw [← hy,← hv,← mul_assoc,hz,zero_mul])⟩)
    rw [ht,mul_sub] at hq'
    linarith only [hq',hd]

theorem projected_bound (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) {b : ℝ} (cost : Cost G (Vertical D S) b) :
    matrixKerDim B hm hk D - b ≤ matrixProjKerDim B hm hk D S := by
  let K := ker B hm hk D
  let Y := coordProj B hk S
  have hp := ker_piece B hm hk D
  obtain ⟨q,hq,hz,ht,_⟩ := B.FN.kernelIn hp.proj Y
  have hq' := cost_bound B hk cost (hq.trans hp) (by
    intro v j hv
    refine ⟨(ker_col B hm hk D v j).mp (by rw [← hv,← mul_assoc,hq.left]), ?_⟩
    intro i hi
    apply cell_inj B (idx hk i) j
    have he : coordProj B hk S * col B hk v j = 0 := by
      rw [← hv,← mul_assoc,hz,zero_mul]
    rw [← coord_eval B hk S v j i hi,he,mul_zero])
  rw [ht,mul_sub,ker_trace] at hq'
  rw [matrixProjKerDim,mat_dom]
  exact sub_le_comm.mp hq'

end Amp
end S5
end Compression.LowerFive
