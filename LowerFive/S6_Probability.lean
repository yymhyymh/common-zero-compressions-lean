import LowerFive.S6_Charts

/-! Normalized Haar probability on a tuple of unitaries, and the filter
of events whose complements have outer probability tending to zero. -/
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

scoped instance unit_inv : ContinuousInv (U n) := by
  constructor
  apply continuous_induced_rng.mpr
  exact (continuous_subtype_val (p := fun x : Mat n => x ∈ unitary (Mat n))).star

scoped instance unit_group : IsTopologicalGroup (U n) := .mk

scoped instance unit_compact : CompactSpace (U n) := by
  apply isCompact_iff_compactSpace.mp
  change IsCompact {x : Mat n | star x*x = 1 ∧ x*star x = 1}
  apply (isCompact_closedBall (0:Mat n) 1).of_isClosed_subset
  · exact (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)
  · intro x hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact unit_bound hx.1

abbrev Ensemble (ι : Type v) (n : ℕ) := ι → U n

scoped instance ensMeas {ι : Type v} : MeasurableSpace (Ensemble ι n) := borel _
scoped instance ensBorel {ι : Type v} : BorelSpace (Ensemble ι n) := ⟨rfl⟩

def whole (G : Type*) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    TopologicalSpace.PositiveCompacts G :=
  ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩

def haar (ι : Type v) (n : ℕ) : Measure (Ensemble ι n) :=
  Measure.haarMeasure (whole _)

variable {ι : Type v}

scoped instance haar_one : IsProbabilityMeasure (haar ι n) :=
  ⟨Measure.haarMeasure_self (K₀ := whole _)⟩

scoped instance haar_invariant : (haar ι n).IsMulLeftInvariant := by
  unfold haar
  infer_instance

theorem translate_prob (u : Ensemble ι n) (A : Set (Ensemble ι n)) :
    (haar ι n).real ((u * ·) ⁻¹' A) = (haar ι n).real A := by
  rw [Measure.real,measure_preimage_mul]; rfl

abbrev Sample (ι : Type v) := Σ j : ℕ, Ensemble ι (j+j)
def order (p : Sample ι) := p.1+p.1

def likely (ι : Type v) : Filter (Sample ι) where
  sets := {S | ∀ ε : ℝ, 0 < ε → ∀ᶠ j : ℕ in atTop,
    (haar ι (j+j)).real {w | (⟨j,w⟩ : Sample ι) ∉ S} ≤ ε}
  univ_sets := by
    intro ε he
    simp [he.le]
  sets_of_superset := by
    intro S V h h' ε he
    filter_upwards [h ε he] with j hj
    refine le_trans (measureReal_mono ?_) hj
    intro w hk hs
    exact hk (h' hs)
  inter_sets := by
    intro S V h h' ε he
    filter_upwards [h (ε/2) (half_pos he),h' (ε/2) (half_pos he)] with j hj hk
    refine (measureReal_mono (μ := haar ι (j+j)) (s₂ :=
        {w | (⟨j,w⟩ : Sample ι) ∉ S} ∪ {w | (⟨j,w⟩ : Sample ι) ∉ V}) ?_).trans
      ((measureReal_union_le _ _).trans ((add_le_add hj hk).trans_eq (add_halves ε)))
    intro w hw
    exact not_and_or.mp hw

theorem likely_pos (ι : Type v) : ∀ᶠ p in likely ι, 0 < order p := by
  intro ε he
  filter_upwards [eventually_gt_atTop (0:ℕ)] with j hj
  simp [order,hj,he.le]

def MeanSquare (f : ∀ j : ℕ, Ensemble ι (j+j) → ℂ) : Prop :=
  Tendsto (fun j => ∫ w, ‖f j w‖^2 ∂haar ι (j+j)) atTop (𝓝 0)

theorem mean_to_likely {f : ∀ j : ℕ, Ensemble ι (j+j) → ℂ}
    (hf : ∀ j, Continuous (f j)) (h : MeanSquare f) :
    Tendsto (fun p : Sample ι => f p.1 p.2) (likely ι) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he δ hd
  filter_upwards [h.eventually_lt_const (show 0 < ε^2 * δ by positivity)] with j hj
  have hi : Integrable (fun w => ‖f j w‖^2) (haar ι (j+j)) :=
    ((hf j).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall (fun w => sq_nonneg ‖f j w‖)) hi (ε^2)
  have hu := le_of_mul_le_mul_left (hh.trans hj.le) (pow_pos he 2)
  apply le_trans _ hu
  refine measureReal_mono ?_
  intro w hw
  change ¬dist (f j w) 0 < ε at hw
  rw [dist_zero_right,not_lt] at hw
  exact pow_le_pow_left₀ he.le hw 2

end Compression.LowerFive.Ch06
