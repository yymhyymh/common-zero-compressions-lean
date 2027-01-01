import LowerFive.S6_Induction
import LowerFive.S6_Rotation

/-! Alternating words in conjugates of the balanced reflection. -/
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

def symLetters : Letters (Fin 3) (Fin 3) :=
  fun j b => coord b * fixed _ (reflection j) * star (coord b)

theorem sym_eval (j : ℕ) (q : Ensemble (Fin 3) (j+j)) (b : Fin 3) :
    symLetters j b q = signs (reflection j) q b := rfl

theorem sym_self (j : ℕ) (b : Fin 3) : star (symLetters j b) = symLetters j b :=
  ContinuousMap.ext fun q => (orbit_sym (reflection_half j) (q b)).1

theorem sym_good : GoodLetters symLetters := by
  intro j b
  have hh : symLetters j b * symLetters j b = 1 :=
    ContinuousMap.ext fun q => (orbit_sym (reflection_half j) (q b)).2
  exact ⟨by rw [sym_self,hh],by rw [sym_self,hh]⟩

theorem orbit_rotate (Y : Mat n) (a : ι) :
    Rotates (fun b => coord b * fixed ι Y * star (coord b)) a a := by
  classical
  intro H hh
  refine ⟨leftShift a hh,?_⟩
  intro b
  have h := left_coord a b hh
  have g := (h.mul (Moves.constant _ Y)).mul (Moves.opposite hh h)
  by_cases e : b = a
  · simp only [if_pos e,mul_zero,add_zero, mul_assoc] at g
    simp only [if_pos e,sub_eq_add_neg,mul_assoc]
    have hn (X Y : Obs ι n) : X * (-Y) = -(X * Y) := by
      apply ContinuousMap.ext
      intro q
      exact mul_neg (X q) (Y q)
    simpa only [hn,mul_assoc] using g
  · simp only [if_neg e,zero_mul,mul_zero,neg_zero,add_zero] at g
    simp only [if_neg e,sub_zero]
    exact g

theorem sym_rotate (j : ℕ) (a : Fin 3) : Rotates (symLetters j) a a :=
  orbit_rotate (reflection j) a

theorem half_trace {X : Mat n} (hx : Half X) : X.trace = 0 := by
  obtain ⟨J,hj,he⟩ := hx.2.2
  have h : X.trace = - X.trace := by
    calc
      X.trace = (J * (J * X)).trace := by rw [← mul_assoc,hj,one_mul]
      _ = ((J * X) * J).trace := Matrix.trace_mul_comm _ _
      _ = - X.trace := by rw [he,neg_mul,mul_assoc,hj,mul_one,Matrix.trace_neg]
  linear_combination h / 2

theorem sym_singleton (a : Fin 3) : Vanishes (words symLetters [a]) := by
  have h (j : ℕ) (q : Ensemble (Fin 3) (j+j)) : trn (symLetters j a q) = 0 := by
    change trn ((q a).val * reflection j * star (q a).val) = 0
    rw [trn,Matrix.trace_mul_comm,← mul_assoc,(q a).property.1,one_mul,
      half_trace (reflection_half j),zero_div]
  simp only [Vanishes, MeanSquare, words,read_cons,read_nil,mul_one,h,norm_zero,
    zero_pow (by decide : 2 ≠ 0),integral_zero]
  exact tendsto_const_nhds

theorem reflection_haar_limit : ReflectionHaarLimit := by
  intro w hw hc
  have h := haar_words sym_good id (fun j b => (sym_self j b).symm)
    sym_rotate (fun b _ => sym_singleton b) w hw hc
  simpa only [Vanishes, words,read_eval,sym_eval] using h


end Compression.LowerFive.Ch06
