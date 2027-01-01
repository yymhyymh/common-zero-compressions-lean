import LowerFive.S6_Haar

/-! Bounds for normalized traces and scalar integrals. -/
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

theorem trn_unit {A : Mat n} (h : A ∈ unitary (Mat n)) : ‖trn A‖ ≤ 1 := by
  by_cases hn : n = 0
  · subst n
    simp [trn]
  rw [trn,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  refine (norm_sum_le _ _).trans ?_
  apply (Finset.sum_le_sum (fun i _ =>
    entry_norm_bound_of_unitary (U := A) h i i)).trans
  simp

theorem trn_star_eq (A : Mat n) : trn (star A) = conj (trn A) := by
  simp [trn,Matrix.star_eq_conjTranspose,Matrix.trace_conjTranspose]

theorem obs_unit {X : Obs ι n} (h : X ∈ unitary (Obs ι n)) (q : Ensemble ι n) :
    X q ∈ unitary (Mat n) :=
  ⟨congrArg (fun f : Obs ι n => f q) h.1,congrArg (fun f : Obs ι n => f q) h.2⟩

theorem expect_small {f g : ∀ j : ℕ, Func ι (j+j)}
    (hf : MeanSquare (ι := ι) (fun j q => f j q)) (hg : ∀ j q, ‖g j q‖ ≤ ‖f j q‖) :
    Tendsto (fun j => expect ι _ (g j)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hf.eventually_lt_const (show 0 < ε^2 by positivity)] with j hj
  rw [dist_zero_right,expect_apply]
  let μ := haar ι (j+j)
  let k := fun q => ‖f j q‖^2
  have hi : Integrable k μ :=
    ((f j).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hu : Integrable (fun q => ‖g j q‖) μ :=
    (g j).continuous.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h : (∫ q, 2*ε*‖g j q‖ ∂μ) ≤ ∫ q, k q + ε^2 ∂μ := by
    apply integral_mono (hu.const_mul _) (hi.add (integrable_const _))
    intro q
    change 2*ε*‖g j q‖ ≤ ‖f j q‖^2 + ε^2
    nlinarith [sq_nonneg (‖f j q‖-ε),hg j q]
  rw [integral_const_mul,integral_add hi (integrable_const _), integral_const,
    measureReal_univ_eq_one,one_smul] at h
  refine (norm_integral_le_integral_norm _).trans_lt ?_
  change (∫ q, k q ∂μ) < ε^2 at hj
  change (∫ q, ‖g j q‖ ∂μ) < ε
  nlinarith

theorem first_moment (X : Obs ι n) :
    (∫ q, trn (X q) * trn (star (X q)) ∂haar ι n) =
    Complex.ofReal (∫ q, ‖trn (X q)‖^2 ∂haar ι n) := by
  simp only [trn_star_eq,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [integral_complex_ofReal]

theorem error_small {f : ∀ j : ℕ, Func ι (j+j)} (h : ∀ j q, ‖f j q‖ ≤ 1) :
    Tendsto (fun j => expect ι _ ((((j+j:ℕ):ℂ)^2)⁻¹ • f j)) atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => ((j+j:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (fun j => Nat.le_add_right j j) tendsto_id)
  refine squeeze_zero_norm (a := fun j => (((j+j:ℕ):ℝ)^2)⁻¹) ?_
    (tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp ht))
  intro j
  rw [map_smul,norm_smul,norm_inv,norm_pow,Complex.norm_natCast]
  apply mul_le_of_le_one_right (by positivity)
  simpa using norm_integral_le_of_norm_le_const (μ := haar ι (j+j)) (f := f j)
    (Eventually.of_forall (h j))

end Compression.LowerFive.Ch06
