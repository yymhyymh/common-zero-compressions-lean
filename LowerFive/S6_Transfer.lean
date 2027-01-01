import LowerFive.S6_OrbitBalls
import LowerFive.Mathlib.GroupTheory.FreeGroup.Basic

/-! Reduction to two scalar normalized Haar integrals. All completions,
entropy estimates and dimension comparisons are internal. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm
open MeasureTheory

variable {ι : Type u}

/-- The mean-square statement of §6.1, on independent conjugates. -/
def ReflectionHaarLimit : Prop :=
  ∀ w : List (Fin 3), w ≠ [] → w.Chain' (· ≠ ·) →
    MeanSquare (ι := Fin 3) (fun j q => trn (w.map (signs (reflection j) q)).prod)

/-- The mean-square statement of §17.1, on the original free generators. -/
def UnitaryHaarLimit (ι : Type u) : Prop :=
  ∀ g : FreeGroup ι, g ≠ 1 →
    MeanSquare (ι := ι) (fun _ q => trn ((FreeGroup.lift q g).val))

theorem trn_continuous (n : ℕ) : Continuous (trn (n := n)) := by
  unfold trn Matrix.trace
  simp only [Matrix.diag_apply]
  fun_prop

theorem signs_word_continuous (j : ℕ) (w : List (Fin 3)) :
    Continuous (fun q : Ensemble (Fin 3) (j+j) => (w.map (signs (reflection j) q)).prod) := by
  induction w with
  | nil => exact continuous_const
  | cons i w ih =>
    exact ((continuous_apply i).comp (signs_continuous (reflection j))).mul ih

theorem lift_continuous (n : ℕ) (g : FreeGroup ι) :
    Continuous (fun q : Ensemble ι n => FreeGroup.lift q g) := by
  induction g using FreeGroup.induction_on with
  | C1 => simp [continuous_const]
  | Cp a =>
    change Continuous (fun q : Ensemble ι n => FreeGroup.lift q (FreeGroup.of a))
    simp only [FreeGroup.lift.of]
    exact continuous_apply a
  | Ci a h => simp only [map_inv]; exact h.inv
  | Cm a b h k => simp only [map_mul]; exact h.mul k

theorem orbit_sym {X : Mat n} (hx : Half X) (q : U n) :
    star (orbit X q) = orbit X q ∧ orbit X q * orbit X q = 1 := by
  unfold orbit
  constructor
  · rw [star_mul,star_star, star_mul,hx.1,mul_assoc]
  · simp only [mul_assoc,← mul_assoc (star q.val) q.val,q.property.1,one_mul,
      ← mul_assoc X X,hx.2.1,q.property.2]

theorem reflection_transfer (h : ReflectionHaarLimit) (G : FreeTriple F) (T : TensorOpData F) :
    MicrostatesKerLowerBound F T G.X₀ (3/2) := by
  have hs : Reflections (s := order) symSample :=
    fun i j => orbit_sym (reflection_half i.1) (i.2 j)
  have hm : ReflectionMoments (s := order) (likely (Fin 3)) symSample := by
    intro w hw hc
    exact mean_to_likely (ι := Fin 3) (f := fun j q => trn (w.map (signs (reflection j) q)).prod)
      (fun j => (trn_continuous _).comp (signs_word_continuous j w))
      (h w hw hc)
  refine from_word_law (likely_pos _) (sym_law G hs (likely_pos _) hm)
    (sym_dense G symSample) ?_ signs_wide T
  intro j
  exact ⟨[j],by simp, funext fun i => by simp⟩

def groupSample (p : Sample ι) : FreeGroup ι →* unitary (Mat (order p)) :=
  FreeGroup.lift p.2

theorem unitary_transfer (h : UnitaryHaarLimit ι) (D : GroupVNAData (FreeGroup ι))
    (T : TensorOpData D.F) {a b : ι} (hab : a ≠ b) :
    MicrostatesKerLowerBound D.F T
      ![(D.lam (FreeGroup.of a) : D.M), (D.lam (FreeGroup.of b) : D.M)] 2 := by
  have hm : GroupMoments (s := order) (likely ι) groupSample := by
    intro g hg
    exact mean_to_likely (ι := ι) (f := fun _ q => trn ((FreeGroup.lift q g).val))
      (fun j => (trn_continuous _).comp (continuous_subtype_val.comp (lift_continuous (j+j) g))) (h g hg)
  refine from_word_law (likely_pos _) (group_law D (likely_pos _) hm)
    (group_dense D groupSample) ?_ (pair_wide a b hab) T
  intro j
  refine ⟨FreeGroup.of (![a,b] j),?_,?_⟩
  · fin_cases j <;> rfl
  · funext p
    simp only [groupSample,FreeGroup.lift.of,select]

end Compression.LowerFive.Ch06
