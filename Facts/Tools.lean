import Facts.Scale
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.CStarAlgebra.Exponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section
namespace Compression.Library

/-- Euclidean sphere written in coordinate form. Do not use the sup norm
sphere of an unbundled finite product by mistake. -/
def coordSphere (n : ℕ) : Set (Fin (n+1) → ℝ) := {z | ∑ i, (z i)^2 = 1}

/-- A01. Classical Borsuk-Ulam, in the odd-zero formulation. -/
axiom borsukUlam (n : ℕ) (f : (Fin (n+1) → ℝ) → (Fin n → ℝ))
    (hc : ContinuousOn f (coordSphere n))
    (ho : ∀ z ∈ coordSphere n, f (-z) = -(f z)) :
    ∃ z ∈ coordSphere n, f z = 0

open Metric
universe u v
variable {E : Type u} {G : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [NormedSpace ℝ G] in
/-- Banach contraction in a ball, with the actual estimate used for U14. -/
theorem half_contract {a : ℝ} (ha : 0 ≤ a) (f : G → G)
    (first : ‖f 0‖ ≤ a/2)
    (lip : ∀ x ∈ closedBall (0:G) a, ∀ y ∈ closedBall (0:G) a,
      ‖f x - f y‖ ≤ (1/2:ℝ) * ‖x-y‖) :
    ∃ w ∈ closedBall (0:G) a, f w=w ∧ ‖w‖ ≤ 2 * ‖f 0‖ := by
  let s := closedBall (0:G) a
  have z : (0:G) ∈ s := mem_closedBall_self ha
  have estimate (x : G) (hx : x ∈ s) : ‖f x‖ ≤ (1/2:ℝ)*‖x‖ + ‖f 0‖ := by
    have h := lip x hx 0 z
    rw [sub_zero] at h
    calc
      ‖f x‖ = ‖(f x - f 0) + f 0‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x-f 0‖ + ‖f 0‖ := norm_add_le _ _
      _ ≤ _ := add_le_add h le_rfl
  have maps : Set.MapsTo f s s := by
    intro x hx
    have he := estimate x hx
    have ht : ‖x‖ ≤ a := by simpa only [s,mem_closedBall,dist_zero_right] using hx
    change f x ∈ closedBall (0:G) a
    rw [mem_closedBall,dist_zero_right]
    linarith only [first,he,ht]
  let k : NNReal := ⟨1/2, by norm_num⟩
  have con : ContractingWith k (Set.MapsTo.restrict f s s maps) := by
    refine ⟨?_, LipschitzWith.of_dist_le_mul ?_⟩
    · change (1/2:ℝ) < 1
      norm_num
    · intro x y
      change dist (f x.val) (f y.val) ≤ (1/2:ℝ)*dist x.val y.val
      rw [dist_eq_norm,dist_eq_norm]
      exact lip _ x.property _ y.property
  obtain ⟨w,hw,hfix,_⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete maps con z (edist_ne_top _ _)
  change f w=w at hfix
  refine ⟨w,hw,hfix,?_⟩
  have hw' := estimate w hw
  rw [hfix] at hw'
  linarith only [hw']

/-- U14. An operator-norm estimate for the derivative on the *whole* ball,
not merely surjectivity at one point. -/
theorem small_residual (Φ : E → G) (R : G →L[ℝ] E) (D : G → E →L[ℝ] G)
    {a : ℝ} (ha : 0 ≤ a) (h0 : ‖Φ 0‖ ≤ a/2)
    (hd : ∀ w ∈ closedBall (0:G) a, HasFDerivAt Φ (D w) (R w))
    (hbd : ∀ w ∈ closedBall (0:G) a,
      ‖ContinuousLinearMap.id ℝ G - (D w).comp R‖ ≤ (1/2:ℝ)) :
    ∃ w ∈ closedBall (0:G) a, Φ (R w) = 0 ∧
      ‖w‖ ≤ 2 * ‖Φ 0‖ ∧ ‖R w‖ ≤ 2 * ‖R‖ * ‖Φ 0‖ := by
  let f : G → G := fun w => w - Φ (R w)
  let δ := fun w => ContinuousLinearMap.id ℝ G - (D w).comp R
  have df : ∀ w ∈ closedBall (0:G) a,
      HasFDerivWithinAt f (δ w) (closedBall (0:G) a) w := by
    intro w hw
    exact ((hasFDerivAt_id (𝕜:=ℝ) w).sub ((hd w hw).comp w R.hasFDerivAt)).hasFDerivWithinAt
  have lc : ∀ x ∈ closedBall (0:G) a, ∀ y ∈ closedBall (0:G) a,
      ‖f x - f y‖ ≤ (1/2:ℝ) * ‖x-y‖ := by
    intro x hx y hy
    exact (convex_closedBall (0:G) a).norm_image_sub_le_of_norm_hasFDerivWithin_le
      df hbd hy hx
  have hf0 : ‖f 0‖ = ‖Φ 0‖ := by simp only [f,map_zero,zero_sub,norm_neg]
  obtain ⟨w,hw,hfix,hb⟩ := half_contract ha f (hf0.le.trans h0) lc
  rw [hf0] at hb
  have hzero : Φ (R w) = 0 := sub_eq_self.mp hfix
  refine ⟨w,hw,hzero,hb,?_⟩
  calc
    ‖R w‖ ≤ ‖R‖ * ‖w‖ := R.le_opNorm w
    _ ≤ ‖R‖ * (2 * ‖Φ 0‖) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ = _ := by rw [← mul_assoc,mul_comm ‖R‖]

end Compression.Library
end
