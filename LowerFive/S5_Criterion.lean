import LowerFive.S5_Elimination
import LowerFive.S5_GroupCase

/-! Sufficient conditions for the unrestricted quantifiers in Spec.

A row combination that eliminates the auxiliary columns may impose a
condition on the displayed variables. Reduction asks for a finite true
reference table with certified witnesses that accounts for all such rows.
The two universal reduction conditions below are separate research
hypotheses. The total microstate bound provides no such certificate here. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 140000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5


variable {A : Type u} [CStarAlgebra A] [WStarAlgebra A]
  {G : II1 A} {N k : ℕ} {hN : 0 < N}

namespace Amp
variable (B : MatrixFactorData G N hN)

theorem row_count (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) :
    (S.card:ℝ) - m ≤ matrixProjKerDim B hm hk D S := by
  rw [projection_formula]
  apply sub_le_sub_left
  have hh : B.FN.rk (residual B hm hk D S) ≤ B.FN.tr (domProj B hm) := by
    apply le_trans (B.FN.rk_mul_right _ (encodeMatrix B hm hk D))
    exact B.FN.piece_trace ((B.FN.ls_spec _).least _ (dom_proj B hm)
      (dom_mat B hm hk D)) (dom_proj B hm)
  exact (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)).trans_eq (dom_trace B hm)

theorem full_projection (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) (h : ∀ u, ∃ w, mask S w = 0 ∧ act D w = u) :
    matrixProjKerDim B hm hk D S = S.card := by
  let C : Fin 0 → Fin k → A := Fin.elim0
  apply le_antisymm
  · rw [projection_formula]
    exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (B.FN.rk_nonneg _))
  · have he := elimination_le B hm (Nat.zero_le _) hk (eliminates_surjective D C S h)
    rw [(empty_system B (Nat.zero_le _) hk C S).2.1] at he
    exact he

end Amp

variable {x : (Fin r → M) → Fin n → M} {R : Finset (Fin (2*n))}
  {aux : Fin r → M} {ps : List (StarPoly n)} {W : CommonPieceWitness F e}
  {P : Fin 4 → M} {B C : M} {G₀ : FreeTriple F} {g : Fin 2 → M}

/-- A criterion on row combinations for a single list. Only the auxiliary
tuple can change in the reference list. -/
def Reduction (T : TensorOpData F) (x : (Fin r → M) → Fin n → M)
    (R : Finset (Fin (2*n))) (aux : Fin r → M) (ps : List (StarPoly n)) : Prop :=
  ∃ (other : Fin r → M) (qs : List (StarPoly n)), Certified F (x other) R ∧
    TrueOn (x other) qs ∧ Eliminates (jac T (x aux) ps) (jac T (x other) qs) R

theorem reduction_certified (T : TensorOpData F) (hc : Certified F (x aux) R)
    (ht : TrueOn (x aux) ps) : Reduction T x R aux ps := by
  refine ⟨aux,ps,hc,ht,?_⟩
  intro a _ v hv
  rw [hv]
  simp [Amp.dot]

theorem reduction_surjective (other : Fin r → M) (hc : Certified F (x other) R)
    (hs : ∀ u, ∃ w, Amp.mask R w = 0 ∧ act (jac T (x aux) ps) w = u) :
    Reduction T x R aux ps :=
  ⟨other,[],hc,by simp [TrueOn],eliminates_surjective _ _ _ hs⟩

theorem reduction_apply {b : ℝ} (hamp : Amplifications T) (h : Reduction T x R aux ps)
    (base : ∀ (other : Fin r → M) qs, Certified F (x other) R → TrueOn (x other) qs →
      Projected T (x other) qs R b) :
    Projected T (x aux) ps R b := by
  obtain ⟨other,qs,hc,ht,he⟩ := h
  exact reduced_bound hamp (base other qs hc ht) he

def NoFlagReduction (T : TensorOpData F) (W : CommonPieceWitness F e) : Prop :=
  ∀ r (aux : Fin r → M) ps, TrueOn (vars4 W aux) ps →
    Reduction T (vars4 W) (coords (4+r) 8) aux ps

def BaseReduction (T : TensorOpData F) (W : CommonPieceWitness F e) (P : Fin 4 → M) : Prop :=
  ∀ r (aux : Fin r → M) ps, TrueOn (vars8 W P aux) ps →
    Reduction T (vars8 W P) (coords (8+r) 16) aux ps

theorem no_flag_of_reduction (hamp : Amplifications T) (h : CertifiedNoFlag F T e W)
    (hr : NoFlagReduction T W) : NoFlagDerivLowerBound F T e W := by
  intro r aux ps vars ht N hN MF hm hk D baseCoords
  have low := reduction_apply hamp (hr r aux ps ht) (h r) N hN MF hm hk
  unfold jac coords at low
  exact low

theorem base_of_reduction (hamp : Amplifications T) (h : CertifiedBase F T e W P)
    (hr : BaseReduction T W P) : BaseDerivLowerBound F T e W P := by
  intro r aux ps vars ht N hN MF hm hk D baseCoords
  have low := reduction_apply hamp (hr r aux ps ht) (h r) N hN MF hm hk
  unfold jac coords at low
  exact low

theorem triple_no_flag_of_reduction (o : Rows W B C) (h : Linked G₀ W B C)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T G₀.X₀ (3/2))
    (hr : NoFlagReduction T W) : NoFlagDerivLowerBound F T e W :=
  no_flag_of_reduction hamp (triple_no_flag_bound o h hamp hbase) hr

theorem triple_base_of_reduction (o : Rows W B C) (h : Linked G₀ W B C)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T G₀.X₀ (3/2))
    (hP : Row W.X 1 P) (hr : BaseReduction T W P) : BaseDerivLowerBound F T e W P :=
  base_of_reduction hamp (triple_base_bound o h hamp hbase hP) hr

theorem group_no_flag_of_reduction (o : Rows W B C) (h : GroupRows W B C g)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T g 2)
    (hr : NoFlagReduction T W) : NoFlagDerivLowerBound F T e W :=
  no_flag_of_reduction hamp (group_no_flag_bound o h hamp hbase) hr

theorem group_base_of_reduction (o : Rows W B C) (h : GroupRows W B C g)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T g 2)
    (hd : PolyDense F g ∨ Moves F g) (hP : Row W.X 1 P)
    (hr : BaseReduction T W P) : BaseDerivLowerBound F T e W P :=
  base_of_reduction hamp (group_base_bound o h hamp hbase hd hP) hr

end S5
end Compression.LowerFive

