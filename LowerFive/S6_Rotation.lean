import LowerFive.S6_Shift

/-! The flows on a single coordinate implement left multiplication,
right multiplication by an inverse, and conjugation. -/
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

def coord (i : ι) : Obs ι n := ⟨fun q => (q i).val,continuous_subtype_val.comp (continuous_apply i)⟩

theorem coord_unit (i : ι) : coord (n := n) i ∈ unitary (Obs ι n) := by
  constructor
  · exact ContinuousMap.ext fun q => (q i).property.1
  · exact ContinuousMap.ext fun q => (q i).property.2

open scoped Classical

def onCoord (a : ι) {H : Mat n} (hh : star H = -H) (t : ℝ) : Ensemble ι n :=
  fun b => if b = a then turn hh t else 1

def leftShift (a : ι) {H : Mat n} (hh : star H = -H) : Shift ι n where
  act t := ⟨fun q => onCoord a hh t * q,continuous_const.mul continuous_id⟩
  zero q := by simp [show onCoord a hh 0 = 1 from funext fun i => by simp [onCoord]]
  preserve t f := left_integral _ f.continuous

def rightShift [Countable ι] (a : ι) {H : Mat n} (hh : star H = -H) : Shift ι n where
  act t := ⟨fun q => q * (onCoord a hh t)⁻¹,continuous_id.mul continuous_const⟩
  zero q := by simp [show onCoord a hh 0 = 1 from funext fun i => by simp [onCoord]]
  preserve t f := right_integral _ f.continuous

theorem left_coord (a b : ι) {H : Mat n} (hh : star H = -H) :
    Moves (leftShift a hh) (coord b) (if b = a then fixed ι H * coord b else 0) := by
  by_cases e : b = a
  · rw [if_pos e]
    have h := (turn_deriv (ι := ι) hh).mul_const (coord b)
    have he : (fun t => (coord b).comp ((leftShift a hh).act t)) =
        (fun t => fixed ι (turn hh t).val * coord b) := by
      funext t
      apply ContinuousMap.ext
      intro q
      change (onCoord a hh t b).val * (q b).val = _
      rw [onCoord,if_pos e]
      rfl
    unfold Moves
    rw [he]
    exact h
  · rw [if_neg e]
    have he : (fun t => (coord b).comp ((leftShift a hh).act t)) =
        (fun _ : ℝ => coord (n := n) b) := by
      funext t
      apply ContinuousMap.ext
      intro q
      change (onCoord a hh t b).val * (q b).val = (q b).val
      rw [onCoord,if_neg e]
      exact one_mul _
    unfold Moves
    rw [he]
    exact hasDerivAt_const _ _

theorem right_coord [Countable ι] (a b : ι) {H : Mat n} (hh : star H = -H) :
    Moves (rightShift a hh) (star (coord b))
      (if b = a then fixed ι H * star (coord b) else 0) := by
  have he : (fun t => (star (coord b)).comp ((rightShift a hh).act t)) =
      (fun t => fixed ι (onCoord a hh t b).val * star (coord b)) := by
    funext t
    apply ContinuousMap.ext
    intro q
    change star ((q b).val * star (onCoord a hh t b).val) = _
    rw [star_mul,star_star]
    rfl
  unfold Moves
  rw [he]
  by_cases e : b = a
  · simp only [onCoord,if_pos e]
    exact (turn_deriv (ι := ι) hh).mul_const (star (coord b))
  · simp only [onCoord,if_neg e]
    exact hasDerivAt_const _ _

theorem Moves.opposite {s : Shift ι n} {H : Mat n} (hh : star H = -H)
    {X : Obs ι n} {p : Prop} [Decidable p]
    (h : Moves s X (if p then fixed ι H * X else 0)) :
    Moves s (star X) (-(if p then star X * fixed ι H else 0)) := by
  have g := h.adjoint
  have e : star (fixed ι H) = -fixed ι H := ContinuousMap.ext fun _ => hh
  have em : star X * (-fixed ι H) = -(star X * fixed ι H) := by
    apply ContinuousMap.ext
    intro q
    exact mul_neg (star (X q)) H
  split_ifs at * <;> simpa only [star_mul,e,em,star_zero,neg_zero] using g


end Compression.LowerFive.Ch06
