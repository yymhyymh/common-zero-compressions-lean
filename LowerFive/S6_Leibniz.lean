import LowerFive.S6_Contraction

/-! A word derivative is a signed sum of insertions. The accumulator
is the part preceding the letter currently being differentiated. -/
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

variable {L : Type v}
open scoped Classical

def readWord (x : L → Obs ι n) (w : List L) : Obs ι n := (w.map x).prod

@[simp] theorem read_nil (x : L → Obs ι n) : readWord x [] = 1 := rfl

@[simp] theorem read_cons (x : L → Obs ι n) (a : L) (w : List L) :
    readWord x (a :: w) = x a * readWord x w := rfl

@[simp] theorem read_append (x : L → Obs ι n) (w t : List L) :
    readWord x (w++t) = readWord x w * readWord x t := by simp [readWord]

theorem read_unit {x : L → Obs ι n} (hx : ∀ b, x b ∈ unitary (Obs ι n)) (w : List L) :
    readWord x w ∈ unitary (Obs ι n) := by
  induction w with
  | nil => exact one_mem _
  | cons a w ih => exact mul_mem (hx a) ih

theorem read_eval (x : L → Obs ι n) (w : List L) (q : Ensemble ι n) :
    readWord x w q = (w.map fun b => x b q).prod := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [ih]

def sweep (x : L → Obs ι n) (a r : L) (U : Obs ι n) : List L → Variation ι n
  | [] => 0
  | b :: w =>
    (if b = a then insertion U (x b * readWord x w) else 0) -
    (if b = r then insertion (U * x b) (readWord x w) else 0) +
    sweep x a r (U * x b) w

def Rotates (x : L → Obs ι n) (a r : L) : Prop :=
  ∀ H : Mat n, star H = -H → ∃ s : Shift ι n, ∀ b,
    Moves s (x b) ((if b = a then fixed ι H * x b else 0) -
      (if b = r then x b * fixed ι H else 0))

theorem sweep_rule {x : L → Obs ι n} {a r : L} {H : Mat n} {s : Shift ι n}
    (h : ∀ b, Moves s (x b) ((if b = a then fixed ι H * x b else 0) -
        (if b = r then x b * fixed ι H else 0))) (w : List L) :
    ∃ D, Moves s (readWord x w) D ∧ ∀ U, sweep x a r U w H = U * D := by
  induction w with
  | nil =>
    refine ⟨0,?_,fun U => (mul_zero U).symm⟩
    exact Moves.constant s 1
  | cons b w ih =>
    obtain ⟨D,hd,he⟩ := ih
    refine ⟨_,(h b).mul hd,?_⟩
    intro U
    rw [sweep,LinearMap.add_apply,LinearMap.sub_apply,he]
    split_ifs <;> simp only [insertion,LinearMap.coe_mk,AddHom.coe_mk,LinearMap.zero_apply,
      mul_add,mul_sub,sub_mul,mul_assoc,zero_mul,mul_zero] <;> rfl

theorem word_equation {x : L → Obs ι n} {a r : L}
    (hu : ∀ b, x b ∈ unitary (Obs ι n)) (hx : Rotates x a r) (w : List L) :
    contraction (readWord x w) (sweep x a r 1 w) = 0 := by
  apply contraction_zero (read_unit hu w)
  intro H hH
  obtain ⟨s,h⟩ := hx H hH
  obtain ⟨D,hd,he⟩ := sweep_rule (a := a) (r := r) (H := H) h w
  rw [he, one_mul]
  exact ⟨s,hd⟩

end Compression.LowerFive.Ch06
