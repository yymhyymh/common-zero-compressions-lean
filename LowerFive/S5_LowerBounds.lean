import LowerFive.S5_FreeSigns
import LowerFive.S5_ObservedJump
import LowerFive.S5_Criterion

/-! Simultaneous conclusions under a single reduction assumption for the
four observed projections. This assumption has not been established for
general auxiliary tuples. It contains no dimension inequalities. -/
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


variable {W : CommonPieceWitness F e} {B C : M} {g : Fin 2 → M} {G : FreeTriple F}

theorem triple_result (o : Rows W B C) (h : Linked G W B C)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T G.X₀ (3/2))
    (hred : NoFlagReduction T W) :
    NoFlagDerivLowerBound F T e W ∧
    ∀ P, Row W.X 1 P → BaseDerivLowerBound F T e W P := by
  have hn := triple_no_flag_of_reduction o h hamp hbase hred
  exact ⟨hn,fun _ => base_of_no_flag hn⟩

theorem group_result (o : Rows W B C) (h : GroupRows W B C g)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T g 2)
    (hred : NoFlagReduction T W) :
    NoFlagDerivLowerBound F T e W ∧
    ∀ P, Row W.X 1 P → BaseDerivLowerBound F T e W P := by
  have hn := group_no_flag_of_reduction o h hamp hbase hred
  exact ⟨hn,fun _ => base_of_no_flag hn⟩

theorem basis_result {Γ ι : Type u} [Group Γ] (D : GroupVNAData Γ)
    {g : ι → Γ} {a b : ι} {T : TensorOpData D.F} {W : CommonPieceWitness D.F e} {B C : D.M}
    (hg : FreeBasis g) (hab : a ≠ b) (o : Rows W B C) (ht : D.F.tr B = 1/2)
    (h₁ : W.Q 0 * lam D (g a) = lam D (g a) * W.Q 0)
    (h₂ : B * lam D (g b) = lam D (g b) * B)
    (h₃ : sym C = lam D (g a)^2 *
      (lam D (g b)^2 * sym (W.Q 0) * star (lam D (g b)^2)) * star (lam D (g a)^2))
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound D.F T (pairGen D g a b) 2)
    (hred : NoFlagReduction T W) :
    NoFlagDerivLowerBound D.F T e W ∧
    ∀ P, Row W.X 1 P → BaseDerivLowerBound D.F T e W P :=
  group_result o (rows_from_basis D hg hab o ht h₁ h₂ h₃) hamp hbase hred

end S5
end Compression.LowerFive

