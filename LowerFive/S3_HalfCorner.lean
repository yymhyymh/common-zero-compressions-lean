import LowerFive.Spec
import Nodes.U06
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.LinearCombination
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

theorem subOfFix {p q : M} (hp : Projection p) (hq : Projection q) (h : q*p=p) :
    Piece p q := ⟨hp, by simpa only [star_mul,hp.sa,hq.sa] using congrArg star h, h⟩

theorem oneP : Projection (1 : M) := ⟨one_mul _,star_one _⟩

theorem complP {p : M} (h : Projection p) : Projection (1-p) :=
  (Piece.compl (show Piece p 1 from ⟨h, mul_one _, one_mul _⟩) oneP).proj

theorem qPiece (W : CommonPieceWitness F e) (a : Fin 3) : Piece W.E (W.Q a) := by
  rw [W.Q_def]
  exact subOfFix W.projE (merge_proj W.projE (W.projq a) (W.orth_Eq a))
    (by rw [add_mul,W.projE.sq,rev_prod W.projE (W.projq a) (W.orth_Eq a),add_zero])

theorem qHalf (W : CommonPieceWitness F e) : HalfInput F.tr W.Q := by
  intro a
  rw [W.Q_def,map_add,W.trE,W.trq]
  exact ⟨merge_proj W.projE (W.projq a) (W.orth_Eq a), by ring⟩

def R (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (l : Fin 4) :=
  (2 : ℝ) • comp (W.Q a) (P l)
def D (P : Fin 4 → M) (j : Fin 3) := (2 : ℝ) • (P 0 + P j.succ) - 1
def Tj (W : CommonPieceWitness F e) (P : Fin 4 → M) (a j : Fin 3) :=
  comp (W.Q a) (D P j)
def sign4 (l : Fin 4) (j : Fin 3) : ℝ := if l = 0 ∨ l = j.succ then 1 else -1
def v (F : II1 M) (P : Fin 4 → M) := ∑ l, (F.tr (P l) - 1/4)^2

theorem pairProj (h : Partition 1 P) (j : Fin 3) : Projection (P 0 + P j.succ) :=
  merge_proj (h.proj _) (h.proj _) (h.sep _ _ (Fin.succ_ne_zero j).symm)

theorem reflection {p : M} (hp : Projection p) :
    star ((2:ℝ) • p - 1) = (2:ℝ) • p - 1 ∧ ((2:ℝ) • p - 1)*((2:ℝ) • p - 1)=1 := by
  constructor
  · simp [hp.sa]
  · rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hp.sq,one_mul,mul_one]
    module

theorem D_symm (h : Partition 1 P) (j : Fin 3) : star (D P j) = D P j ∧ D P j * D P j = 1 :=
  reflection (pairProj h j)

theorem trace_sum (F : II1 M) (h : Partition 1 P) : ∑ l, F.tr (P l) = 1 := by
  rw [← map_sum,h.tot,F.traceFacts.one]

section RowFacts
variable (hP : Row W.X 1 P)
include hP

theorem half (a : Fin 3) (l : Fin 4) : comp (P l) (W.Q a) = (1/2:ℝ) • P l :=
  (centered_zero_iff (P := W.Q) (hP.proj l) a).mp (by rw [center, ← W.X_def]; exact hP.kill l a)

theorem R_piece (a : Fin 3) (l : Fin 4) : Piece (R W P a l) (W.Q a) := by
  have hq := (qHalf W a).1
  have hp := hP.proj l
  have hh : P l * W.Q a * P l = (1/2:ℝ) • P l := half hP a l
  unfold R comp
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [smul_mul_assoc,mul_smul_comm]
    have hc : W.Q a * P l * W.Q a * (W.Q a * P l * W.Q a) =
        W.Q a * (P l * W.Q a * P l) * W.Q a := by
      simp only [← mul_assoc]
      rw [mul_assoc _ (W.Q a) (W.Q a),hq.sq]
    rw [hc,hh,mul_smul_comm,smul_mul_assoc]
    norm_num [smul_smul]
  · simp [star_mul,hq.sa,hp.sa,mul_assoc]
  · rw [smul_mul_assoc,mul_assoc,hq.sq]
  · rw [mul_smul_comm,← mul_assoc,← mul_assoc,hq.sq]

theorem R_trace (a : Fin 3) (l : Fin 4) : F.tr (R W P a l) = F.tr (P l) := by
  have eq : F.tr (W.Q a * P l * W.Q a) = F.tr (comp (P l) (W.Q a)) := by
    rw [comp,F.traceFacts.cyclic _ (W.Q a),← mul_assoc,(qHalf W a).1.sq,
        F.traceFacts.cyclic _ (P l), F.traceFacts.cyclic (P l * W.Q a),← mul_assoc,(hP.proj l).sq]
  rw [R,comp,map_smul,eq,half hP,map_smul,smul_eq_mul,smul_eq_mul]
  ring

theorem t_bounds (l : Fin 4) : 0 ≤ F.tr (P l) ∧ F.tr (P l) ≤ 1/2 := by
  refine ⟨F.traceFacts.nonneg (hP.proj _),?_⟩
  rw [← R_trace hP 0, ← (qHalf W 0).2]
  exact F.piece_trace (R_piece hP _ _) (qHalf W _).1

theorem R_sum (a : Fin 3) : ∑ l, R W P a l = (2:ℝ) • W.Q a := by
  simp only [R,comp,← Finset.smul_sum,← Finset.sum_mul,← Finset.mul_sum,hP.tot,
    mul_one,(qHalf W a).1.sq]

omit hP in
theorem Tj_eq (W : CommonPieceWitness F e) (P : Fin 4 → M) (a j : Fin 3) :
    Tj W P a j = R W P a 0 + R W P a j.succ - W.Q a := by
  rw [Tj,D,comp_sub,comp_smul,comp_add,smul_add,comp_id (qHalf W a).1]; rfl

theorem hadamard (a : Fin 3) (l : Fin 4) :
    (2:ℝ) • R W P a l = W.Q a + ∑ j, sign4 l j • Tj W P a j := by
  have hh := R_sum hP a
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at hh ⊢
  rw [← sub_eq_zero] at hh
  fin_cases l <;> norm_num [sign4,Tj_eq,Fin.succ] at * <;>
    first | (rw [← add_zero ((2:ℝ) • _),← hh]; module) | (rw [← sub_zero ((2:ℝ) • _),← hh]; module)


theorem Tj_sa (a j : Fin 3) : star (Tj W P a j) = Tj W P a j := by
  simp [Tj,comp,star_mul,(qHalf W a).1.sa,(D_symm hP.toPartition j).1,mul_assoc]

omit hP in
theorem Tj_corner (W : CommonPieceWitness F e) (P : Fin 4 → M) (a j : Fin 3) :
    InCorner (W.Q a) (Tj W P a j) := by
  unfold Tj comp
  exact ⟨by rw [← mul_assoc,← mul_assoc,(qHalf W a).1.sq],
    by rw [mul_assoc,(qHalf W a).1.sq]⟩

theorem signed_sq (a : Fin 3) (l : Fin 4) :
    (∑ j, sign4 l j • Tj W P a j)^2 = W.Q a := by
  have h := R_piece hP a l
  rw [eq_sub_of_add_eq' (hadamard hP a l).symm,pow_two,sub_mul,mul_sub,mul_sub,
    smul_mul_assoc,mul_smul_comm,h.proj.sq,smul_mul_assoc,h.right,
    mul_smul_comm,h.left,(qHalf W a).1.sq]
  module

omit hP in
theorem four_sq {x y z q : M}
    (a : (x+(y+z))^2 = q) (b : (x+(-y + -z))^2 = q)
    (c : (-x+(y + -z))^2 = q) (d : (-x+(-y+z))^2 = q) :
    x^2+(y^2+z^2) = q ∧ x*y+y*x=0 ∧ x*z+z*x=0 ∧ y*z+z*y=0 := by
  have twice {r s : M} (hr : r+r=s+s) : r=s := by
    apply smul_right_injective M (by norm_num : (2:ℝ) ≠ 0)
    simpa only [two_smul] using hr
  refine ⟨twice (twice ?_), twice (twice ?_), twice (twice ?_), twice (twice ?_)⟩
  · linear_combination (norm := noncomm_ring) a + b + c + d
  · linear_combination (norm := noncomm_ring) a - b - c + d
  · linear_combination (norm := noncomm_ring) a - b + c - d
  · linear_combination (norm := noncomm_ring) a + b - c - d

theorem clifford (a : Fin 3) :
    (∑ j, (Tj W P a j)^2) = W.Q a ∧
    ∀ j k, j ≠ k → Tj W P a j * Tj W P a k + Tj W P a k * Tj W P a j = 0 := by
  have h := @four_sq M _ _ (Tj W P a 0) (Tj W P a 1) (Tj W P a 2) (W.Q a)
    (by simpa [Fin.sum_univ_succ,sign4] using signed_sq hP a 0)
    (by simpa [Fin.sum_univ_succ,sign4] using signed_sq hP a 1)
    (by simpa [Fin.sum_univ_succ,sign4] using signed_sq hP a 2)
    (by simpa [Fin.sum_univ_succ,sign4] using signed_sq hP a 3)
  refine ⟨by simpa [Fin.sum_univ_succ] using h.1,?_⟩
  intro j k hj
  obtain ⟨_,h₁,h₂,h₃⟩ := h
  fin_cases j <;> fin_cases k <;> first | exact (hj rfl).elim | assumption | (rw [add_comm]; assumption)

theorem traceT (a j : Fin 3) :
    F.tr (Tj W P a j) = F.tr (P 0) + F.tr (P j.succ) - 1/2 := by
  rw [Tj_eq,map_sub,map_add,R_trace hP,R_trace hP,(qHalf W a).2]

theorem traceT_sq (a : Fin 3) : ∑ j, F.tr (Tj W P a j)^2 = v F P := by
  have ht := trace_sum F hP.toPartition
  unfold v
  simp only [traceT hP,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at ht ⊢
  rw [eq_sub_of_add_eq ht]
  ring

end RowFacts

