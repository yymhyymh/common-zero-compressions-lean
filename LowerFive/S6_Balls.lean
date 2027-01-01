import LowerFive.S6_Cayley
import LowerFive.S6_Probability
import LowerFive.S6_Comparison

/-! Haar mass via disjoint translates of a packing in tangent coordinates.
All centers may lie outside the orbit. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open MeasureTheory Module
open scoped Matrix.L2OpNorm

variable {ι : Type v}

def BallBound (f : Ensemble ι n → Tuple m n) (d : ℝ) : Prop :=
  ∀ c : Tuple m n, ∀ t : ℝ, 0 < t →
    (haar ι n).real {w | ‖f w - c‖ ≤ t} ≤ Real.exp (d * Real.log (16*t))

theorem chart_mass {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f : Ensemble ι n → Tuple m n) (hf : Continuous f)
    (hi : ∀ q u v, ‖f (q*u)-f (q*v)‖ = ‖f u-f v‖)
    (g : {x : E // ‖x‖ ≤ 1/4} → Ensemble ι n)
    (hg : ∀ x y, ‖x.val-y.val‖ ≤ ‖f (g x)-f (g y)‖)
    {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ finrank ℝ E) : BallBound f d := by
  classical
  intro c t ht
  let μ := haar ι n
  let S := {w | ‖f w - c‖ ≤ t}
  by_cases h : 1 ≤ 16*t
  · exact measureReal_le_one.trans (Real.one_le_exp (mul_nonneg hd (Real.log_nonneg h)))
  have hp : 0 < 16*t := by positivity
  have le : (16*t)^finrank ℝ E ≤ Real.exp (d*Real.log (16*t)) := by
    rw [← Real.exp_log hp,← Real.exp_nat_mul,Real.log_exp,Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_right hd' (Real.log_nonpos hp.le (le_of_not_ge h))
  apply le_trans _ le
  by_cases hs : S.Nonempty
  case neg =>
    change μ.real S ≤ _
    rw [Set.not_nonempty_iff_eq_empty.mp hs,measureReal_empty]
    positivity
  obtain ⟨w,hw⟩ := hs
  have hms : MeasurableSet S :=
    (isClosed_le (hf.sub continuous_const).norm continuous_const).measurableSet
  obtain ⟨A,hA,hsep,hnet,_⟩ := maximal_net (S := {x : E | ‖x‖ ≤ 1/4})
    (show 0 < 4*t by positivity) (fun B hB hb =>
      volume_bound (r := (4*t)/2) (t := 1/4) (by positivity) (by norm_num) hB
        (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]))
  have hc := ball_lower (by positivity : 0 < 4*t) (by norm_num : (0:ℝ) < 1/4) hnet
  let u := fun x : A => g ⟨x,hA x x.property⟩
  let z := fun x : A => w * (u x)⁻¹
  let T := fun x : A => (z x * ·) ⁻¹' S
  have hh (x : A) (y : Ensemble ι n) (hy : y ∈ T x) : ‖f y-f (u x)‖ ≤ 2*t := by
    rw [← hi (z x), show z x * u x = w by simp [z,mul_assoc]]
    exact near_sub (z := c) hy hw
  have hdj : (Finset.univ : Finset A).toSet.PairwiseDisjoint T := by
    intro x _ y _ hxy
    apply Set.disjoint_left.mpr
    intro v hv hv'
    have h₁ := hsep x x.property y y.property (fun e => hxy (Subtype.ext e))
    have h₂ : ‖x.val-y.val‖ ≤ ‖f (u x)-f (u y)‖ := hg ⟨x,hA _ x.property⟩ ⟨y,hA _ y.property⟩
    have h₃ := hh x v hv
    rw [norm_sub_rev] at h₃
    linarith [hh y v hv', norm_sub_le_norm_sub_add_norm_sub (f (u x)) (f v) (f (u y))]
  have hprob : μ.real (⋃ x ∈ (Finset.univ : Finset A), T x) ≤ 1 := measureReal_le_one
  rw [measureReal_biUnion_finset hdj
    (fun x _ => hms.preimage ((continuous_const (y := z x)).mul continuous_id).measurable)] at hprob
  have htrans (x : A) : μ.real (T x) = μ.real S := translate_prob (z x) S
  simp only [htrans,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hprob
  rw [show 1/4/(4*t) = (16*t)⁻¹ by field_simp; ring, inv_pow] at hc
  have hbound := (mul_le_mul_of_nonneg_right hc (measureReal_nonneg (μ := μ) (s := S))).trans hprob
  rw [inv_mul_le_iff₀ (pow_pos hp _),mul_one] at hbound
  exact hbound

theorem wide_of_balls {b : ℝ} (f : ∀ j : ℕ, Ensemble ι (j+j) → Tuple m (j+j))
    (hf : ∀ j, 0 < j → BallBound (f j) (b*((j+j:ℕ):ℝ)^2)) :
    Wide (s := order) (likely ι) (fun p => f p.1 p.2) b := by
  refine ⟨b*Real.log 16 + Real.log 2,?_⟩
  intro t c ht A hA hnet
  obtain ⟨j,hj,hj'⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hnet (1/2) (by norm_num))).exists
  let μ := haar ι (j+j)
  let B := fun x => {w | ‖f j w-x‖ ≤ t}
  let V := ⋃ x ∈ A (j+j), B x
  have hm : μ.real Vᶜ ≤ 1/2 := by
    refine le_trans (measureReal_mono ?_) hj'
    intro w hw
    change ¬ ∃ x ∈ A (j+j), ‖f j w - x‖ ≤ t
    rintro ⟨x,hx,h⟩
    exact hw (Set.mem_iUnion₂.mpr ⟨x,hx,h⟩)
  have hl : 1/2 ≤ μ.real V := by
    have h := measureReal_union_le (μ := μ) V Vᶜ
    rw [Set.union_compl_self,measureReal_univ_eq_one] at h
    linarith
  let q := ((j+j:ℕ):ℝ)^2
  have hu : 1/2 ≤ Real.exp (c*q) * Real.exp (b*q*Real.log (16*t)) := by
    apply (hl.trans (measureReal_biUnion_finset_le (μ := μ) _ B)).trans
    apply (Finset.sum_le_sum (fun x _ => hf j hj x t ht)).trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (hA _ (by omega)) (Real.exp_pos _).le
  rw [← Real.exp_add,show (1:ℝ)/2 = Real.exp (-Real.log 2) by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div]] at hu
  have hq : 1 ≤ q := by
    have h₁ : 1 ≤ ((j+j:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ j+j)
    unfold q; nlinarith
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hq)
  rw [Real.exp_le_exp,Real.log_mul (by norm_num) ht.ne'] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hq (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end Compression.LowerFive.Ch06
