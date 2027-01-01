import LowerFive.S6_Mean
import LowerFive.S6_Contraction

/-! A proper split has a shorter nonempty factor, while the initial
insertion recovers the mean square up to a term bounded by 1/n². -/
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

abbrev Series (ι : Type u) := ∀ j : ℕ, Obs ι (j+j)
abbrev Directions (ι : Type u) := ∀ j : ℕ, Variation ι (j+j)

def IsUnitSeries (X : Series ι) := ∀ j, X j ∈ unitary (Obs ι (j+j))
def Vanishes (X : Series ι) := MeanSquare (ι := ι) (fun j q => trn (X j q))
def Negligible (X : Series ι) (D : Directions ι) :=
  Tendsto (fun j => contraction (X j) (D j)) atTop (𝓝 0)

variable {X A B : Series ι} {D E : Directions ι}

theorem negligible_zero (X : Series ι) : Negligible X 0 := by
  simp [Negligible,tendsto_const_nhds]

theorem Negligible.plus (h : Negligible X D) (g : Negligible X E) :
    Negligible X (fun j => D j + E j) := by
  unfold Negligible at *
  simpa only [map_add,zero_add] using h.add g

theorem Negligible.minus (h : Negligible X D) (g : Negligible X E) :
    Negligible X (fun j => D j - E j) := by
  unfold Negligible at *
  have he (j) : contraction (X j) (D j - E j) = contraction (X j) (D j) - contraction (X j) (E j) :=
    map_sub (contraction (X j)) (D j) (E j)
  simp only [he]
  simpa only [sub_zero] using h.sub g

theorem split_iff (hx : IsUnitSeries X) (ha : IsUnitSeries A) (hb : IsUnitSeries B) :
    Negligible X (fun j => insertion (A j) (B j)) ↔
    Tendsto (fun j => expect ι _ (obsTrace (A j) * obsTrace (B j) * obsTrace (star (X j))))
      atTop (𝓝 0) := by
  have h := error_small (ι := ι)
    (f := fun j => obsTrace (star (X j) * (A j * X j * B j) * star (X j))) (by
      intro j q
      exact trn_unit (obs_unit (mul_mem (mul_mem (unitary.star_mem (hx j))
        (mul_mem (mul_mem (ha j) (hx j)) (hb j))) (unitary.star_mem (hx j))) q))
  unfold Negligible
  simp only [contraction_insert, map_sub]
  constructor
  · intro g
    simpa only [sub_add_cancel,add_zero] using g.add h
  · intro g
    simpa only [sub_zero] using g.sub h

theorem split_small (hx : IsUnitSeries X) (ha : IsUnitSeries A) (hb : IsUnitSeries B)
    (hs : Vanishes A) : Negligible X (fun j => insertion (A j) (B j)) := by
  apply (split_iff hx ha hb).mpr
  apply expect_small (ι := ι) (f := fun j => obsTrace (A j)) hs
  intro j q
  simp only [ContinuousMap.mul_apply,norm_mul,obsTrace_eval]
  apply (mul_le_of_le_one_right (by positivity)
    (trn_unit (obs_unit (unitary.star_mem (hx j)) q))).trans
  exact mul_le_of_le_one_right (norm_nonneg _) (trn_unit (obs_unit (hb j) q))

theorem initial_split (hx : IsUnitSeries X)
    (h : Negligible X (fun j => insertion 1 (X j))) : Vanishes X := by
  have g := (split_iff (A := 1) hx (fun _ => one_mem _) hx).mp h
  unfold Vanishes MeanSquare
  apply tendsto_ofReal_iff.mp
  rw [Complex.ofReal_zero]
  apply g.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  rw [expect_apply, ← first_moment (X j)]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Pi.one_apply,ContinuousMap.mul_apply,obsTrace_eval,ContinuousMap.one_apply,
    trn_one (show 0 < j+j by omega), one_mul,ContinuousMap.star_apply]


end Compression.LowerFive.Ch06
