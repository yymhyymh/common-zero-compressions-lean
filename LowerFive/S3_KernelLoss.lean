import LowerFive.S3_EvenFlip
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical
open MulOpposite
variable {a : Fin 3} {U V K : M} {h : Fin 4 → M}
variable (T : TensorOpData F)

def kernelOp (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (U : M) (h : Fin 4 → M) :=
  ∑ i, rect T (U * col W P a i) (h i)

theorem op_rank (hP : Row W.X 1 P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) :
    theta/16*F.tr K ≤ T.FA.rk (kernelOp T W P a U h) := by
  have each (i : Fin 4) : theta*F.rk (h i) ≤ 4*T.FA.rk (kernelOp T W P a U h) := by
    by_cases hi : active W P a i
    · exact (mul_le_mul_of_nonneg_right (hu.live i hi) (F.rk_nonneg _)).trans
        (four_flips T hP hu h i)
    · rw [hh.live i hi,(U08.rk_eq_zero_iff F 0).mpr rfl,mul_zero]
      exact mul_nonneg (by norm_num) (T.FA.rk_nonneg _)
  have he := Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)
  rw [← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at he
  push_cast at he
  have b := mul_le_mul_of_nonneg_left hh.bound (show 0 ≤ theta by unfold theta; norm_num)
  linarith only [he,b]


theorem span_bound (hh : Columns W P a U V K h) : F.tr V ≤ 4*e := by
  have hc : (count W P a:ℝ) ≤ 4 := by
    exact_mod_cast ((Finset.card_le_univ (Finset.univ.filter (active W P a))).trans
      (by simp : Fintype.card (Fin 4) ≤ 4))
  linarith only [hh.mass,F.traceFacts.nonneg hh.core,mul_le_mul_of_nonneg_right hc W.he_pos.le]

theorem kernel_support (hP : Row W.X 1 P) (hu : ActiveOn W P a U) (hh : Columns W P a U V K h) :
    let A := kernelOp T W P a U h
    A*rect T (W.Q a) W.E=A ∧ rect T U K*A=A := by
  intro A
  have uq := hu.cut.1.trans (G_piece hP a)
  have c (i) : col W P a i*W.Q a = col W P a i := by
    cases i using Fin.cases with
    | zero => exact (qHalf W a).1.sq
    | succ k => simpa [col] using (Tj_corner W P a k).2
  unfold A kernelOp
  constructor
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [rect_mul,mul_assoc,c,hh.target]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [rect_mul,← mul_assoc,hu.cut.1.proj.sq,hh.initial]

def trimmed (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (U V : M) (h : Fin 4 → M) :=
  (1-T.L V)*kernelOp T W P a U h

theorem rank_trim (hP : Row W.X 1 P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) :
    (theta/16-20*e)*F.tr K ≤ T.FA.rk (trimmed T W P a U V h) := by
  let A := kernelOp T W P a U h
  have u : rect T U K*A=A := (kernel_support T hP hu hh).2
  have hv : T.L V*A=rect T V K*A := by
    calc
      T.L V*A = T.L V*(rect T U K*A) := by rw [u]
      _ = _ := by rw [← mul_assoc,rect_left,hh.span.right]
  have cost := T.FA.rk_mul_left (rect T V K) A
  rw [rect_rank,F.rk_proj hh.span.proj,F.rk_proj hh.core,← hv] at cost
  have hb := T.FA.rk_add ((1-T.L V)*A) (T.L V*A)
  rw [show (1-T.L V)*A + T.L V*A = A by rw [sub_mul,one_mul,sub_add_cancel]] at hb
  have h0 : theta/16*F.tr K ≤ T.FA.rk A := op_rank T hP hu hh
  change _ ≤ T.FA.rk ((1-T.L V)*A)
  linarith only [h0,hb,cost,mul_le_mul_of_nonneg_right (span_bound hh) (F.traceFacts.nonneg hh.core),
    mul_nonneg W.he_pos.le (F.traceFacts.nonneg hh.core)]
