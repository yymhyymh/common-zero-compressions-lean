import LowerFive.S6_Induction
import LowerFive.S6_Rotation

/-! A left translation differentiates a positive letter. A right
translation differentiates a negative letter by the same rule. -/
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

open scoped Classical

def flipSign (a : ι × Bool) := (a.1, !a.2)

def freeLetters : Letters ι (ι × Bool) :=
  fun _ b => cond b.2 (coord b.1) (star (coord b.1))

theorem free_good : GoodLetters (freeLetters (ι := ι)) := by
  rintro j ⟨i, _|_⟩
  · exact unitary.star_mem (coord_unit i)
  · exact coord_unit i

theorem free_star (j : ℕ) (b : ι × Bool) :
    freeLetters j (flipSign b) = star (freeLetters j b) := by
  rcases b with ⟨b,_|_⟩ <;> simp [flipSign,freeLetters]

theorem free_rotate [Countable ι] (j : ℕ) (a : ι × Bool) :
    Rotates (freeLetters j) a (flipSign a) := by
  intro H hh
  rcases a with ⟨a,_|_⟩
  · refine ⟨rightShift a hh,?_⟩
    rintro ⟨b,_|_⟩
    · simpa [freeLetters,flipSign] using right_coord a b hh
    · simpa [freeLetters,flipSign] using Moves.opposite hh (right_coord a b hh)
  · refine ⟨leftShift a hh,?_⟩
    rintro ⟨b,_|_⟩
    · simpa [freeLetters,flipSign] using Moves.opposite hh (left_coord a b hh)
    · simpa [freeLetters,flipSign] using left_coord a b hh

theorem free_reduced (w : List (ι × Bool)) :
    ∃ t, FreeGroup.mk w = FreeGroup.mk t ∧ t.Chain' (fun a b => flipSign a ≠ b) := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    by_cases hc : w.Chain' (fun a b => flipSign a ≠ b)
    · exact ⟨w,rfl,hc⟩
    rw [List.chain'_iff_forall_rel_of_append_cons_cons] at hc
    push_neg at hc
    obtain ⟨⟨a,s⟩,b,p,z,rfl,rfl⟩ := hc
    obtain ⟨t,ht,hr⟩ := ih (p++z) (by
      change (p++z).length < (p ++ (a,s) :: flipSign (a,s) :: z).length
      simp; omega)
    refine ⟨t,Eq.trans ?_ ht,hr⟩
    exact Quot.sound (FreeGroup.Red.Step.not (L₁ := p) (L₂ := z) (x := a) (b := s))

theorem free_eval (j : ℕ) (w : List (ι × Bool)) (q : Ensemble ι (j+j)) :
    words freeLetters w j q = (FreeGroup.lift q (FreeGroup.mk w)).val := by
  rw [words,read_eval,FreeGroup.lift.mk]
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,ih]
    rcases b with ⟨b,_|_⟩ <;> rfl

theorem unitary_haar_limit (ι : Type u) [Countable ι] : UnitaryHaarLimit ι := by
  rintro ⟨w⟩ hg
  change FreeGroup.mk w ≠ 1 at hg
  obtain ⟨t,he,ht⟩ := free_reduced w
  have hn : t ≠ [] := by
    rintro rfl
    exact hg he
  have h := haar_words free_good flipSign free_star free_rotate (by
    rintro ⟨b,_|_⟩ h <;> simp [flipSign] at h) t hn ht
  change MeanSquare (ι := ι) (fun _ q => trn ((FreeGroup.lift q (FreeGroup.mk w)).val))
  rw [he]
  simpa only [Vanishes,free_eval] using h


end Compression.LowerFive.Ch06
