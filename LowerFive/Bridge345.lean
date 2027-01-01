import ApprovedV2
import Nodes.L45
import LowerFive.Ch05_06_17_DerivLower
import LowerFive.Ch07_08_09_10_11_ForcePaired
import LowerFive.Ch12_13_14_KillPaired
import LowerFive.Ch16_FreeGroupEmbed
import LowerFive.Bridge345Paired

/-!
# From the microstate bounds to the sharp five-block targets

Chapter 49 observes the fifth projection and both slots belonging to it.
Chapters 7–11 use certified finite tables, including the actual common range
of the columns. The supplied microstate bound is used at the original tuple.
For a free basis of any cardinality, the two specified generators satisfy
the movement criterion of Chapter 17.
-/

noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Bridge345
universe u
set_option autoImplicit false

/-- The least universal number of blocks, both ordinary and equitracial. -/
def ExactFiveFactor {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) : Prop :=
  (∀ n < 5, ¬ OrdinaryTarget F.tr n) ∧ (∀ n < 5, ¬ Target F.tr n) ∧
    OrdinaryTarget F.tr 5 ∧ Target F.tr 5

variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

/-- Chapter 49 needs a single short table with zero bonus. -/
theorem triple_short10 {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e}
    {T : TensorOpData F} {FT : FreeTriple F} {B C : M}
    (o : S5.Rows W B C) (h : S5.Linked FT W B C) (amp : S5.Amplifications T)
    (hMicro : MicrostatesKerLowerBound F T FT.X₀ (3/2)) : Short10 T W := by
  intro w D ht hc
  simpa only [add_zero] using S5.triple_short D o h amp hMicro ht hc
    (bonus := 0) (Or.inl rfl)

theorem group_short10 {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e}
    {T : TensorOpData F} {g : Fin 2 → M} {B C : M}
    (o : S5.Rows W B C) (rows : S5.GroupRows W B C g) (amp : S5.Amplifications T)
    (hMicro : MicrostatesKerLowerBound F T g 2) : Short10 T W := by
  intro w D ht hc
  simpa only [add_zero] using S5.group_short D o rows amp hMicro ht hc
    (bonus := 0) (Or.inl rfl)

theorem assemble {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {T : TensorOpData F}
    (hMF : S5.Amplifications T) (low : Short10 T W)
    (base : ∀ P : Fin 4 → M, Row W.X 1 P → S5.CertifiedBase F T e W P) :
    ¬ OrdinaryZero W.X 4 ∧ (∀ (n : ℕ) (E : Fin n → M), Row W.X 1 E → 5 ≤ n) ∧
      EqualZero F.tr W.X 5 ∧ ExactFiveFactor F := by
  have h4 : ¬ OrdinaryZero W.X 4 := by
    rintro ⟨P,hP⟩
    exact Ch12_14.no_paired_flag4 F e W P
      (force_paired_of_certified hMF hP (base P hP) low)
  have ge := no_ordinaryZero_four_imp_ge_five h4
  have sharp (n : ℕ) (hn : n < 5) : ¬ OrdinaryTarget F.tr n := by
    intro h
    have hX : center W.Q = W.X := funext fun a => (W.X_def a).symm
    have hz := (ordinaryZero_iff_ordinaryBlocks W.Q n).mpr (h W.Q (Ch07_11.qHalf W))
    rw [hX] at hz
    obtain ⟨E,hE⟩ := hz
    exact Nat.not_lt_of_ge (ge n E hE) hn
  exact ⟨h4,ge,L45.equalZero_five F W.X W.hX,sharp,
    fun n hn h => sharp n hn (target_imp_ordinaryTarget h),
    target_imp_ordinaryTarget (L45.result F),L45.result F⟩

/-- Free generating triple, at the microstate dimension 3/2. -/
theorem no_row_four_of_freeTriple_microstates
    (F : II1 M) (FT : FreeTriple F) (e : ℝ) (W : CommonPieceWitness F e)
    (B C : M) (o : S5.Rows W B C) (h : S5.Linked FT W B C)
    (hMicro : MicrostatesKerLowerBound F (Classical.choice (FactsV2.tensorOpExists F))
      FT.X₀ (3/2)) :
    ¬ OrdinaryZero W.X 4 ∧ (∀ (n : ℕ) (E : Fin n → M), Row W.X 1 E → 5 ≤ n) ∧
      EqualZero F.tr W.X 5 ∧ ExactFiveFactor F := by
  let T := Classical.choice (FactsV2.tensorOpExists F)
  have amp : S5.Amplifications T := FactsV2.matrixFactorExists T.FA
  exact assemble amp (triple_short10 o h amp hMicro) fun _ hP =>
    S5.triple_base_bound o h amp hMicro hP

/-- Two distinct members of a free basis, at the microstate dimension 2.
The other basis elements, if any, need no additional hypotheses. -/
theorem no_row_four_of_freeGroup_microstates
    {Γ ι : Type u} [Group Γ] (D : GroupVNAData Γ) (g : ι → Γ) (a b : ι)
    (hg : S5.FreeBasis g) (hab : a ≠ b) (e : ℝ) (W : CommonPieceWitness D.F e)
    (B C : D.M) (o : S5.Rows W B C) (ht : D.F.tr B = 1/2)
    (h₁ : W.Q 0 * S5.lam D (g a) = S5.lam D (g a) * W.Q 0)
    (h₂ : B * S5.lam D (g b) = S5.lam D (g b) * B)
    (h₃ : S5.sym C = S5.lam D (g a)^2 *
      (S5.lam D (g b)^2 * S5.sym (W.Q 0) * star (S5.lam D (g b)^2)) *
        star (S5.lam D (g a)^2))
    (hMicro : MicrostatesKerLowerBound D.F (Classical.choice (FactsV2.tensorOpExists D.F))
      (S5.pairGen D g a b) 2) :
    ¬ OrdinaryZero W.X 4 ∧ (∀ (n : ℕ) (E : Fin n → D.M), Row W.X 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr W.X 5 ∧ ExactFiveFactor D.F := by
  let T := Classical.choice (FactsV2.tensorOpExists D.F)
  have amp : S5.Amplifications T := FactsV2.matrixFactorExists T.FA
  have rows := S5.rows_from_basis D hg hab o ht h₁ h₂ h₃
  exact assemble amp (group_short10 o rows amp hMicro) fun _ hP =>
    S5.group_base_bound o rows amp hMicro (Or.inr (S5.pair_moves D hg hab)) hP

/-! Audit the bridge helpers as well as both final results. -/
#v2_audit table10
#v2_audit core10
#v2_audit certified10
#v2_audit bound10
#v2_audit Short10
#v2_audit rank_obstruction
#v2_audit not_all_small
#v2_audit no_tier7

#v2_audit Slot
#v2_audit slot_base
#v2_audit ClosedTable
#v2_audit Gen
#v2_audit ClosedTable.union
#v2_audit ClosedTable.extend
#v2_audit empty_closed
#v2_audit Gen.orig
#v2_audit Gen.E
#v2_audit Gen.Q
#v2_audit Gen.flag
#v2_audit Gen.one
#v2_audit Gen.scale
#v2_audit Gen.zero
#v2_audit Gen.starred
#v2_audit Gen.compl_rs
#v2_audit Gen.mul
#v2_audit Gen.add
#v2_audit Gen.sub
#v2_audit Gen.rs
#v2_audit Gen.ls
#v2_audit Gen.sum
#v2_audit close_finite
#v2_audit certified_cover
#v2_audit Inputs
#v2_audit Valid
#v2_audit rule_gen
#v2_audit Valid.union
#v2_audit Valid.biUnion
#v2_audit valid_empty
#v2_audit certified_table

#v2_audit Gen.point
#v2_audit windows
#v2_audit spectral_cells
#v2_audit gram_zero
#v2_audit tied_lap
#v2_audit boxes_on_lap

#v2_audit valid_atom
#v2_audit valid_cell
#v2_audit joint_on_kernel
#v2_audit valid_off
#v2_audit split_inverse
#v2_audit pay_cut
#v2_audit certified_inner

#v2_audit Gen.compression
#v2_audit gen_D
#v2_audit gen_T
#v2_audit gen_col
#v2_audit gen_G
#v2_audit gen_generators
#v2_audit certified_active
#v2_audit gen_range
#v2_audit rangeRules
#v2_audit pricedRules
#v2_audit valid_flag
#v2_audit valid_marks
#v2_audit valid_product
#v2_audit valid_half
#v2_audit valid_slice
#v2_audit valid_moment
#v2_audit valid_range
#v2_audit valid_priced
#v2_audit range_diff

#v2_audit pay_range
#v2_audit pay_certified_row
#v2_audit certified_price
#v2_audit certified_freeze
#v2_audit certified_ceiling
#v2_audit force_paired_of_certified

#v2_audit ExactFiveFactor
#v2_audit triple_short10
#v2_audit group_short10
#v2_audit assemble
#v2_audit no_row_four_of_freeTriple_microstates
#v2_audit no_row_four_of_freeGroup_microstates

end Compression.LowerFive.Bridge345
