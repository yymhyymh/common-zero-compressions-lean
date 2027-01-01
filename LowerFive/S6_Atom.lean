import LowerFive.S6_Interface

/-! Approximating a kernel from above using a single polynomial test.
The even power stays nonnegative on the entire real line, so there is no
norm hypothesis on the approximating Gram matrices. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open MeasureTheory

omit [WStarAlgebra M] in
theorem validCont (x : M) {f : ℝ → ℂ} (hf : Continuous f) : ValidBorel x f := by
  obtain ⟨b,hb⟩ := isCompact_Icc (a := -‖x‖) (b := ‖x‖) |>.exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨hf.measurable, b, fun t ht => hb _ (abs_le.mp ht)⟩

theorem validAtom (x : M) : ValidBorel x (chi {0}) := by
  refine ⟨Measurable.ite (measurableSet_singleton _) measurable_const measurable_const,
    1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

theorem kernel_atom (F : II1 M) (d : M) :
    F.spectral (star d * d) {0} = 1 - F.rs d := by
  let z := star d * d
  let p := F.spectral z {0}
  have hz : star z = z := by simp [z]
  have hp : Projection p := F.spectral_proj hz (measurableSet_singleton _)
  have hz0 : z * p = 0 := by
    have h := F.borel.prod hz (validCont z Complex.continuous_ofReal) (validAtom z)
    have h0 : (fun t : ℝ => (t : ℂ) * chi {0} t) = fun _ => (0 : ℂ) := by
      funext t
      by_cases ht : t = 0 <;> simp [chi,ht]
    rw [h0, F.borel.scalar hz, zero_smul, F.borel.coord hz] at h
    exact h.symm
  have hd : d * p = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, mul_assoc, ← mul_assoc (star d), hz0, mul_zero]
  have hp' := (show Piece p 1 from ⟨hp,mul_one _,one_mul _⟩).compl
    (show Projection (1:M) from ⟨one_mul _,star_one _⟩)
  have hr := (F.rs_spec d).least _ hp'.proj (by rw [mul_sub,mul_one,hd,sub_zero])
  have hpr : p * F.rs d = 0 := by
    have h := hr.left
    rw [sub_mul, one_mul, sub_eq_self] at h
    exact h
  have hzx : z * (1 - F.rs d) = (1 - F.rs d) * 0 := by
    rw [show z = star d * d from rfl, mul_assoc, mul_sub, mul_one,
      (F.rs_spec d).fix, sub_self, mul_zero, mul_zero]
  have h := F.borel.intertwine hz (star_zero M) hzx (validAtom z) (validAtom 0)
  change p * (1 - F.rs d) = _ * F.fc 0 (chi {0}) at h
  rw [F.fc_zero (validAtom (0:M)).1, mul_sub, mul_one, hpr, sub_zero] at h
  simpa only [chi, Set.mem_singleton_iff, if_true, one_smul, mul_one] using h

def test (c : ℝ) (k : ℕ) (t : ℝ) := (1 - c * (t*t)) ^ (2*k)

def testOp {A : Type*} [Ring A] [Algebra ℂ A] (c : ℝ) (k : ℕ) (x : A) : A :=
  (1 + (-(c:ℂ)) • (x*x)) ^ (2*k)

theorem testOp_fc (F : II1 M) {z : M} (hz : star z = z) (c : ℝ) (k : ℕ) :
    F.borel.val z (fun t => (test c k t : ℂ)) = testOp c k z := by
  let f := fun t : ℝ => (1:ℂ) + (-(c:ℂ)) * ((t:ℂ)*t)
  have cf : Continuous f := by unfold f; fun_prop
  have ef : F.borel.val z f = 1 + (-(c:ℂ)) • (z*z) := by
    unfold f
    rw [F.borel.sum hz (validCont z continuous_const) (validCont z (by fun_prop)),
      F.borel.scalar hz, one_smul,
      F.borel.prod hz (validCont z continuous_const) (validCont z (by fun_prop)),
      F.borel.scalar hz, smul_mul_assoc, one_mul,
      F.borel.prod hz (validCont z Complex.continuous_ofReal)
        (validCont z Complex.continuous_ofReal), F.borel.coord hz]
  have ep (l : ℕ) : F.borel.val z (fun t => f t ^ l) = (1 + (-(c:ℂ)) • (z*z)) ^ l := by
    induction l with
    | zero => simp only [pow_zero,F.borel.scalar hz,one_smul]
    | succ l ih =>
      simp only [pow_succ]
      rw [F.borel.prod hz (validCont z (cf.pow l)) (validCont z cf), ih, ef]
  simpa only [test, Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_neg, Complex.ofReal_one, testOp, sub_eq_add_neg, f, neg_mul] using ep (2*k)

theorem trace_test_limit (F : II1 M) (d : M) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun k => F.tr (testOp c k (star d*d))) atTop
      (𝓝 (1 - F.rk d)) := by
  let z := star d * d
  have hz : star z = z := by simp [z]
  let μ := F.borel.μ z
  haveI : IsProbabilityMeasure μ := F.borel.prob hz
  let c := (‖z‖ ^ 2 + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  let f := fun k t => (test c k t : ℂ)
  have hf (k) : ValidBorel z (f k) := validCont z (by unfold f test; fun_prop)
  have hsup : ∀ᵐ t ∂μ, |t| ≤ ‖z‖ := by
    rw [ae_iff]
    simpa only [not_le] using F.borel.support hz
  have hb (t : ℝ) (ht : |t| ≤ ‖z‖) : 0 ≤ 1 - c * (t*t) := by
    apply sub_nonneg.mpr
    rw [show c = _ from rfl, inv_mul_le_iff₀ (by positivity : 0 < ‖z‖ ^ 2 + 1)]
    nlinarith [sq_abs t, pow_le_pow_left₀ (abs_nonneg t) ht 2]
  have hlim : Tendsto (fun k => ∫ t, f k t ∂μ) atTop (𝓝 (∫ t, chi {0} t ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun k => (F.borel.trace hz (hf k)).1.aestronglyMeasurable) (integrable_const _)
    · intro k
      filter_upwards [hsup] with t ht
      simp only [f, test, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (pow_nonneg (hb t ht) (2*k))]
      exact pow_le_one₀ (hb t ht) (sub_le_self _ (mul_nonneg hc.le (mul_self_nonneg _)))
    · filter_upwards [hsup] with t ht
      by_cases he : t = 0
      · subst t
        simp [chi,f,test,tendsto_const_nhds]
      have hn : ‖(1 - c * (t*t))^2‖ < 1 := by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have := hb t ht
        have : 1 - c * (t*t) < 1 := sub_lt_self _ (mul_pos hc (mul_self_pos.mpr he))
        nlinarith
      have hl := Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hn)
      simpa only [Function.comp_def,chi, Set.mem_singleton_iff, if_neg he,
        Complex.ofReal_zero,f,test,pow_mul] using hl
  have hval : (fun k => ∫ t, f k t ∂μ) = fun k => F.tau (testOp c k z) := by
    funext k
    exact (F.borel.trace hz (hf k)).2.symm.trans (congrArg F.tau (testOp_fc F hz c k))
  rw [hval, ← (F.borel.trace hz (validAtom z)).2] at hlim
  have h := Complex.continuous_re.continuousAt.tendsto.comp hlim
  change Tendsto (fun k => F.tr (testOp c k z)) atTop (𝓝 (F.tr (F.spectral (star d*d) {0}))) at h
  rw [kernel_atom, map_sub, F.traceFacts.one, ← F.rk_right] at h
  exact h

end Compression.LowerFive.Ch06
