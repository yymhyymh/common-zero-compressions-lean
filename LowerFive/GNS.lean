import ApprovedV2
import LowerFive.Mathlib.Analysis.InnerProductSpace.Completion
import LowerFive.Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-! Tracial GNS completion, with the two commuting actions. -/
noncomputable section
namespace Compression.LowerFive
open Library UniformSpace
open scoped CStarAlgebra InnerProductSpace
universe u v w
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

theorem n2_left (a x : M) : F.n2 (a*x) ≤ ‖a‖ * F.n2 x := by
  letI := CStarAlgebra.spectralOrder M
  letI := CStarAlgebra.spectralOrderedRing M
  let b := algebraMap ℝ M (‖a‖ ^ 2) - star a * a
  have hb : 0 ≤ b := sub_nonneg.mpr CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have h : 0 ≤ F.tr (star (CFC.sqrt b * x) * (CFC.sqrt b * x)) := F.positive _
  rw [star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := b))).star_eq,
      mul_assoc, ← mul_assoc (CFC.sqrt b), CFC.sqrt_mul_sqrt_self b hb] at h
  dsimp only [b] at h
  rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_sub,
    mul_smul_comm, map_sub, map_smul, smul_eq_mul, mul_assoc (star a), ← mul_assoc (star x) (star a)] at h
  apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
  change F.n2 (a*x) * F.n2 (a*x) ≤ ‖a‖ * F.n2 x * (‖a‖ * F.n2 x)
  rw [← sq, ← sq, mul_pow, F.n2_sq, F.n2_sq, II1.n2sq, star_mul]
  exact sub_nonneg.mp h

theorem n2_star (x : M) : F.n2 (star x) = F.n2 x := by
  unfold II1.n2 II1.n2sq
  rw [star_star, F.traceFacts.cyclic]

theorem n2_right (a x : M) : F.n2 (x*a) ≤ ‖a‖ * F.n2 x := by
  simpa only [← star_mul, n2_star, norm_star] using n2_left F (star a) (star x)

/-- The underlying vector space with the trace norm. -/
def PreL2 (_ : II1 M) := M

instance : AddCommGroup (PreL2 F) := inferInstanceAs (AddCommGroup M)
instance : Module ℂ (PreL2 F) := inferInstanceAs (Module ℂ M)

def pre : M ≃ₗ[ℂ] PreL2 F := LinearEquiv.refl ℂ M

def preCore : InnerProductSpace.Core ℂ (PreL2 F) where
  inner x y := F.tau (star ((pre F).symm x) * ((pre F).symm y))
  conj_inner_symm := by
    intro x y
    change star (F.tau (star ((pre F).symm y) * ((pre F).symm x))) = _
    rw [← F.star_eq, star_mul, star_star]
  re_inner_nonneg x := F.positive x
  add_left := by
    intro x y z
    change F.tau (star (((pre F).symm x) + ((pre F).symm y)) * ((pre F).symm z)) = _
    rw [star_add, add_mul, map_add]
  smul_left := by
    intro x y r
    change F.tau (star (r • ((pre F).symm x)) * ((pre F).symm y)) = _
    rw [star_smul, smul_mul_assoc, map_smul]
    rfl
  definite := by
    intro x hx
    exact F.faithful x (congrArg Complex.re hx)

instance : NormedAddCommGroup (PreL2 F) := (preCore F).toNormedAddCommGroup
instance : InnerProductSpace ℂ (PreL2 F) := InnerProductSpace.ofCore (preCore F)

abbrev L2 := Completion (PreL2 F)

def ι : M →ₗ[ℂ] L2 F where
  toFun x := ((pre F x) : L2 F)
  map_add' x y := Completion.coe_add (pre F x) (pre F y)
  map_smul' r x := Completion.coe_smul r (pre F x)

theorem norm_ι (x : M) : ‖ι F x‖ = F.n2 x := Completion.norm_coe (pre F x)

theorem inner_ι (x y : M) : ⟪ι F x, ι F y⟫_ℂ = F.tau (star x * y) :=
  Completion.inner_coe (𝕜 := ℂ) (pre F x) (pre F y)

theorem traceCS_ι (x y : M) :
    ‖⟪ι F x, ι F y⟫_ℂ‖ ^ 2 ≤ ‖ι F x‖ ^ 2 * ‖ι F y‖ ^ 2 := by
  rw [inner_ι, norm_ι, norm_ι, F.n2_sq, F.n2_sq]
  exact F.traceCS x y

theorem dense_ι : DenseRange (ι F) := Completion.denseRange_coe (α := PreL2 F)

theorem ι_injective : Function.Injective (ι F) := by
  intro x y h
  apply sub_eq_zero.mp
  apply F.n2_zero
  rw [← norm_ι, map_sub, h, sub_self, norm_zero]

def extendL2 (f : M →ₗ[ℂ] M) (c : ℝ) (h : ∀ x, F.n2 (f x) ≤ c * F.n2 x) :
    L2 F →L[ℂ] L2 F :=
  let p : PreL2 F →ₗ[ℂ] PreL2 F := f
  let e : PreL2 F →L[ℂ] L2 F := Completion.toComplL
  (e.comp (p.mkContinuous c h)).extend e Completion.denseRange_coe
    ((Completion.toComplₗᵢ (𝕜 := ℂ) (E := PreL2 F)).isometry.isUniformInducing)

theorem extendL2_ι (f : M →ₗ[ℂ] M) (c : ℝ) (h : ∀ x, F.n2 (f x) ≤ c * F.n2 x)
    (x : M) : extendL2 F f c h (ι F x) = ι F (f x) := by
  let p : PreL2 F →ₗ[ℂ] PreL2 F := f
  let e : PreL2 F →L[ℂ] L2 F := Completion.toComplL
  exact (e.comp (p.mkContinuous c h)).extend_eq e Completion.denseRange_coe
    ((Completion.toComplₗᵢ (𝕜 := ℂ) (E := PreL2 F)).isometry.isUniformInducing) x

theorem norm_extendL2 (f : M →ₗ[ℂ] M) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, F.n2 (f x) ≤ c * F.n2 x) : ‖extendL2 F f c h‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro x
  refine (dense_ι F).induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro y
  rw [extendL2_ι, norm_ι, norm_ι]
  exact h y

def L_op (a : M) := extendL2 F (LinearMap.mulLeft ℂ a) ‖a‖ (n2_left F a)
def R_op (a : M) := extendL2 F (LinearMap.mulRight ℂ a) ‖a‖ (n2_right F a)

theorem L_op_ι (a x : M) : L_op F a (ι F x) = ι F (a*x) := extendL2_ι _ _ _ _ _
theorem R_op_ι (a x : M) : R_op F a (ι F x) = ι F (x*a) := extendL2_ι _ _ _ _ _

theorem norm_L_op (a : M) : ‖L_op F a‖ ≤ ‖a‖ := norm_extendL2 _ _ (norm_nonneg _) _
theorem norm_R_op (a : M) : ‖R_op F a‖ ≤ ‖a‖ := norm_extendL2 _ _ (norm_nonneg _) _

theorem L_R_comm (a b : M) (ξ : L2 F) :
    L_op F a (R_op F b ξ) = R_op F b (L_op F a ξ) := by
  refine (dense_ι F).induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [L_op_ι, R_op_ι, L_op_ι, R_op_ι, mul_assoc]

open MeasureTheory Filter Topology MulOpposite

namespace Diagonal
variable {F : II1 M} (T : TensorOpData F) {S J : M}

section
omit [WStarAlgebra M]

theorem vc (x : M) (c : ℂ) : ValidBorel x (fun _ => c) :=
  ⟨measurable_const, ‖c‖, fun _ _ => le_rfl⟩

theorem vx (x : M) : ValidBorel x (fun t => (t : ℂ)) :=
  ⟨Complex.continuous_ofReal.measurable, ‖x‖, by simp [Complex.norm_real]⟩

theorem vi (x : M) {I : Set ℝ} (hI : MeasurableSet I) : ValidBorel x (chi I) := by
  classical
  refine ⟨?_, 1, fun t _ => ?_⟩
  · exact Measurable.ite hI measurable_const measurable_const
  · simp only [chi]; split <;> simp

variable {f g : ℝ → ℂ}

theorem vm (h : ValidBorel S f) (k : ValidBorel S g) :
    ValidBorel S (fun t => f t * g t) := by
  obtain ⟨hf,C,hC⟩ := h
  obtain ⟨hg,D,hD⟩ := k
  refine ⟨hf.mul hg, C*D, fun t ht => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hC t ht) (hD t ht) (norm_nonneg _) ((norm_nonneg _).trans (hC t ht))

theorem va (h : ValidBorel S f) (k : ValidBorel S g) :
    ValidBorel S (fun t => f t + g t) := by
  obtain ⟨hf,C,hC⟩ := h
  obtain ⟨hg,D,hD⟩ := k
  exact ⟨hf.add hg, C+D, fun t ht => (norm_add_le _ _).trans (add_le_add (hC t ht) (hD t ht))⟩

theorem vp (h : ValidBorel S f) (n : ℕ) : ValidBorel S (fun t => f t ^ n) := by
  induction n with
  | zero => simpa using vc S 1
  | succ n ih => simpa only [pow_succ] using vm ih h

theorem vs (h : ValidBorel S f) : ValidBorel S (fun t => star (f t)) := by
  obtain ⟨hf,C,hC⟩ := h
  exact ⟨(continuous_star.measurable.comp hf), C, fun t ht => by rw [norm_star]; exact hC t ht⟩

end
variable {f : ℝ → ℂ}

theorem fc_pow (hS : star S = S) (h : ValidBorel S f) (n : ℕ) :
    F.borel.val S (fun t => f t ^ n) = (F.borel.val S f)^n := by
  induction n with
  | zero => simp only [pow_zero, F.borel.scalar hS, one_smul]
  | succ n ih => simp only [pow_succ, F.borel.prod hS (vp h n) h, ih]

/-- Finite separated sums, evaluated on the right spectral variable. -/
inductive Slice (J : M) : T.A → (ℝ → M) → Prop
  | atom (a : M) (g : ℝ → ℂ) (h : ValidBorel J g) :
      Slice J (T.L a * T.R (op (F.borel.val J g))) (fun t => g t • a)
  | add {x y : T.A} {f g : ℝ → M} : Slice J x f → Slice J y g →
      Slice J (x+y) (fun t => f t + g t)

variable {T} {x y : T.A} {a b : ℝ → M}

theorem Slice.trace (hj : star J = J) (h : Slice T J x a) :
    Integrable (fun t => F.tau (a t)) (F.borel.μ J) ∧
      T.FA.tau x = ∫ t, F.tau (a t) ∂(F.borel.μ J) := by
  induction h with
  | atom z g hg =>
    obtain ⟨hi,he⟩ := F.borel.trace hj hg
    simp only [map_smul, smul_eq_mul, T.prod_tau, he, integral_mul_const]
    exact ⟨hi.mul_const _, mul_comm _ _⟩
  | add _ _ ih ik =>
    simp only [map_add, integral_add ih.1 ik.1, ih.2, ik.2]
    exact ⟨ih.1.add ik.1, trivial⟩

theorem Slice.mul (hj : star J = J) (h : Slice T J x a) (k : Slice T J y b) :
    Slice T J (x*y) (fun t => a t * b t) := by
  induction h with
  | add _ _ ih ik =>
    simp only [add_mul]
    exact .add ih ik
  | atom z f hf =>
    induction k with
    | add _ _ ih ik =>
      simp only [mul_add]
      exact .add ih ik
    | atom u g hg =>
      have he := Slice.atom (T := T) (J := J) (z*u) _ (vm hg hf)
      rw [F.borel.prod hj hg hf, T.R_mul, map_mul] at he
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (f _)]
      rw [mul_assoc, ← mul_assoc (T.R _), ← T.comm, mul_assoc (T.L u), ← mul_assoc]
      exact he

theorem Slice.adjoint (hj : star J = J) (h : Slice T J x a) :
    Slice T J (star x) (fun t => star (a t)) := by
  induction h with
  | add _ _ ih ik => simp only [star_add]; exact .add ih ik
  | atom z f hf =>
    have he := Slice.atom (T := T) (J := J) (star z) _ (vs hf)
    rw [F.borel.adj hj hf, T.comm, T.R_star, T.L_star] at he
    simp only [star_mul, star_smul]
    exact he

variable (T)

theorem slice_L (hj : star J = J) (z : M) : Slice T J (T.L z) (fun _ => z) := by
  simpa only [F.borel.scalar hj, one_smul, op_one, map_one, mul_one] using
    Slice.atom (T := T) (J := J) z _ (vc J 1)

theorem slice_one (hj : star J = J) : Slice T J 1 (fun _ => 1) := by
  simpa only [map_one] using slice_L T hj 1

theorem slice_diff (hj : star J = J) (S : M) :
    Slice T J (T.L S - T.R (op J)) (fun t => S - (t : ℂ) • (1:M)) := by
  have he := Slice.atom (T := T) (J := J) (-1) _ (vx J)
  rw [F.borel.coord hj, map_neg, map_one, neg_mul, one_mul] at he
  simp only [sub_eq_add_neg, ← smul_neg]
  exact .add (slice_L T hj S) he

def damp {A : Type u} [CStarAlgebra A] (c : ℂ) (d : A) := (1:A) + c • (d*d)

theorem slice_damp (hj : star J = J) (S : M) (c : ℂ) (n : ℕ) :
    Slice T J (damp c (T.L S - T.R (op J)) ^ n)
      (fun t => damp c (S - (t : ℂ) • (1:M)) ^ n) := by
  have hc := slice_L T hj (c • (1:M))
  rw [map_smul, map_one] at hc
  have hd := slice_diff T hj S
  have hw := Slice.add (slice_one T hj) (hc.mul hj (hd.mul hj hd))
  simp only [smul_mul_assoc, one_mul] at hw
  induction n with
  | zero => simpa only [pow_zero] using slice_one T hj
  | succ n ih => simp only [pow_succ]; exact ih.mul hj hw

theorem supported (hj : star J = J) : ∀ᵐ t ∂(F.borel.μ J), |t| ≤ ‖J‖ := by
  rw [ae_iff]
  simpa only [not_le] using F.borel.support hj

def rate (S J : M) : ℝ := ((‖S‖ + ‖J‖)^2 + 1)⁻¹
def weight (S J : M) (t s : ℝ) : ℂ :=
  1 + (-(rate S J : ℂ)) * (((s:ℂ) + -(t:ℂ)) * ((s:ℂ) + -(t:ℂ)))

omit [WStarAlgebra M] in
theorem weight_bound {t s : ℝ} (ht : |t| ≤ ‖J‖) (hs : |s| ≤ ‖S‖) :
    ‖weight S J t s‖ ≤ 1 ∧ (s ≠ t → ‖weight S J t s‖ < 1) := by
  have hd : (s-t)^2 ≤ (‖S‖+‖J‖)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add hs ht)) 2
  have hp : 0 < rate S J := by unfold rate; positivity
  have h0 : 0 ≤ 1 - rate S J * (s-t)^2 := by
    rw [sub_nonneg, rate, inv_mul_le_iff₀ (by positivity : 0 < (‖S‖+‖J‖)^2 + 1)]
    linarith
  have eq : weight S J t s = ((1 - rate S J * (s-t)^2 : ℝ) : ℂ) := by
    simp [weight, sq, sub_eq_add_neg]
  rw [eq, Complex.norm_real, Real.norm_of_nonneg h0]
  exact ⟨sub_le_self _ (mul_nonneg hp.le (sq_nonneg _)),
    fun h => sub_lt_self _ (mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))⟩

def kernel (S J : M) (I : Set ℝ) (t : ℝ) (n : ℕ) (s : ℝ) : ℂ :=
  chi I s * weight S J t s ^ n

variable {I : Set ℝ}

theorem kernel_fc (hS : star S = S) (hI : MeasurableSet I) (J : M) (t : ℝ) (n : ℕ) :
    ValidBorel S (kernel S J I t n) ∧
    F.borel.val S (kernel S J I t n) =
      F.spectral S I * damp (-(rate S J : ℂ)) (S - (t : ℂ) • (1:M)) ^ n := by
  have d := va (vx S) (vc S (-(t:ℂ)))
  have w := va (vc S 1) (vm (vc S (-(rate S J : ℂ))) (vm d d))
  refine ⟨vm (vi S hI) (vp w n), ?_⟩
  unfold kernel weight
  rw [F.borel.prod hS (vi S hI) (vp w n), fc_pow hS w,
    F.borel.sum hS (vc S 1) (vm (vc S (-(rate S J : ℂ))) (vm d d)), F.borel.prod hS (vc _ _) (vm d d),
    F.borel.prod hS d d, F.borel.sum hS (vx S) (vc _ _), F.borel.coord hS]
  simp only [F.borel.scalar hS, one_smul, smul_mul_assoc, one_mul, neg_mul, neg_smul, sub_eq_add_neg, damp]
  rfl

theorem kernel_limit (hS : star S = S) (hI : MeasurableSet I)
    (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0) {t : ℝ} (ht : |t| ≤ ‖J‖) :
    let z := fun n : ℕ => F.spectral S I * damp (-(rate S J : ℂ)) (S - (t:ℂ) • 1) ^ n
    (∀ n, ‖F.tau (star (z n) * z n)‖ ≤ 1) ∧
      Tendsto (fun n => F.tau (star (z n) * z n)) atTop (𝓝 0) := by
  intro z
  letI := F.borel.prob hS
  let μ := F.borel.μ S
  let k := kernel S J I t
  let f := fun n s => star (k n s) * k n s
  have he (n : ℕ) : Integrable (f n) μ ∧ F.tau (star (z n) * z n) = ∫ s, f n s ∂μ := by
    obtain ⟨hv,hv'⟩ := kernel_fc (F := F) hS hI J t n
    have hc := F.borel.trace hS (vm (vs hv) hv)
    rw [F.borel.prod hS (vs hv) hv, F.borel.adj hS hv, hv'] at hc
    exact hc
  have hb (n : ℕ) : ∀ᵐ s ∂μ, ‖f n s‖ ≤ 1 := by
    filter_upwards [supported (F := F) hS] with s hs
    have h : ‖k n s‖ ≤ 1 := by
      dsimp only [k,kernel,chi]
      split
      · rw [one_mul, norm_pow]
        exact pow_le_one₀ (norm_nonneg _) (weight_bound ht hs).1
      · simp
    dsimp only [f]
    rw [norm_mul, norm_star]
    exact mul_le_one₀ h (norm_nonneg _) h
  simp_rw [(he _).2]
  constructor
  · intro n
    simpa [μ] using norm_integral_le_of_norm_le_const (hb n)
  have hn : ∀ᵐ s ∂μ, s ∈ I → s ≠ t := by
    by_cases hi : t ∈ I
    · have hz := ha t hi
      rw [F.spectral_mass hS (measurableSet_singleton t), measureReal_eq_zero_iff] at hz
      apply ae_iff.mpr
      apply measure_mono_null _ hz
      intro s hs
      by_contra h
      exact hs (fun _ => h)
    · exact Eventually.of_forall fun s hs e => hi (e ▸ hs)
  have hl : ∀ᵐ s ∂μ, Tendsto (fun n => f n s) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [supported (F := F) hS, hn] with s hs hn'
    have hh : Tendsto (fun n => k n s) atTop (𝓝 (0:ℂ)) := by
      by_cases hi : s ∈ I
      · simpa [k,kernel,chi,hi] using
          tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((weight_bound ht hs).2 (hn' hi))
      · simp [k,kernel,chi,hi,tendsto_const_nhds]
    simpa only [star_zero, zero_mul] using hh.star.mul hh
  simpa using tendsto_integral_of_dominated_convergence (μ := μ) (F := f) (f := fun _ => 0)
    (fun _ => 1) (fun n => (he n).1.aestronglyMeasurable) (integrable_const _) hb hl

/-- Independent spectral variables give zero diagonal mass on an atomless left window. -/
theorem tensor_decay (hS : star S = S) (hj : star J = J) (hI : MeasurableSet I)
    (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0) :
    Tendsto (fun n : ℕ => T.FA.n2 (T.L (F.spectral S I) *
      damp (-(rate S J : ℂ)) (T.L S - T.R (op J)) ^ n)) atTop (𝓝 0) := by
  letI := F.borel.prob hj
  let p := F.spectral S I
  let z := fun n : ℕ => T.L p * damp (-(rate S J : ℂ)) (T.L S - T.R (op J)) ^ n
  let v := fun (n : ℕ) (t : ℝ) => p * damp (-(rate S J : ℂ)) (S - (t:ℂ) • 1) ^ n
  let f := fun n t => F.tau (star (v n t) * v n t)
  have he (n : ℕ) : Integrable (f n) (F.borel.μ J) ∧
      T.FA.tau (star (z n) * z n) = ∫ t, f n t ∂(F.borel.μ J) := by
    have h := (slice_L T hj p).mul hj (slice_damp T hj S (-(rate S J : ℂ)) n)
    exact ((h.adjoint hj).mul hj h).trace hj
  have hb (n : ℕ) : ∀ᵐ t ∂(F.borel.μ J), ‖f n t‖ ≤ 1 := by
    filter_upwards [supported (F := F) hj] with t ht
    exact (kernel_limit hS hI ha ht).1 n
  have hl : ∀ᵐ t ∂(F.borel.μ J), Tendsto (fun n => f n t) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [supported (F := F) hj] with t ht
    exact (kernel_limit hS hI ha ht).2
  have hh : Tendsto (fun n => T.FA.tau (star (z n) * z n)) atTop (𝓝 0) := by
    simp_rw [(he _).2]
    simpa using tendsto_integral_of_dominated_convergence (μ := F.borel.μ J) (F := f)
      (f := fun _ => 0) (fun _ => 1) (fun n => (he n).1.aestronglyMeasurable)
      (integrable_const _) hb hl
  have hr := (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp hh
  simpa only [Function.comp_def, Complex.zero_re, Real.sqrt_zero] using hr

end Diagonal

open Diagonal

theorem L_op_mul (a b : M) (ξ : L2 F) :
    L_op F (a*b) ξ = L_op F a (L_op F b ξ) := by
  refine (dense_ι F).induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [L_op_ι, L_op_ι, L_op_ι, mul_assoc]

theorem L_op_sub (a b : M) (ξ : L2 F) :
    L_op F (a-b) ξ = L_op F a ξ - L_op F b ξ := by
  refine (dense_ι F).induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [L_op_ι, L_op_ι, L_op_ι, sub_mul, map_sub]

theorem L_op_one (ξ : L2 F) : L_op F 1 ξ = ξ := by
  refine (dense_ι F).induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [L_op_ι, one_mul]

theorem inner_mul (a b : M) (ξ : L2 F) :
    ⟪ι F (star a * b), ξ⟫_ℂ = ⟪ι F b, L_op F a ξ⟫_ℂ := by
  refine (dense_ι F).induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [L_op_ι, inner_ι, inner_ι, star_mul, star_star, mul_assoc]

theorem damp_fix (d : M) (c : ℂ) (ξ : L2 F) (h : L_op F d ξ = 0) (n : ℕ) :
    L_op F (damp c d ^ n) ξ = ξ := by
  have he (v : L2 F) : L_op F (damp c d) v = v + c • L_op F d (L_op F d v) := by
    refine (dense_ι F).induction_on v (isClosed_eq (L_op F _).continuous
      (continuous_id.add (((L_op F d).continuous.comp (L_op F d).continuous).const_smul c))) ?_
    intro x
    simp only [L_op_ι, damp, add_mul, one_mul, smul_mul_assoc, mul_assoc, map_add, map_smul]
  induction n with
  | zero => rw [pow_zero, L_op_one]
  | succ n ih => rw [pow_succ', L_op_mul, ih, he, h, map_zero, smul_zero, add_zero]

theorem L_op_of_decay (p d : M) {c : ℂ} (ξ : L2 F) (h : L_op F d ξ = 0)
    (hd : Tendsto (fun n : ℕ => F.n2 (p * damp c d ^ n)) atTop (𝓝 0)) :
    L_op F p ξ = 0 := by
  apply ext_inner_left ℂ
  intro v
  rw [inner_zero_right]
  refine (dense_ι F).induction_on v (isClosed_eq (by fun_prop) continuous_const) ?_
  intro b
  have hb : ∀ n : ℕ, ‖⟪ι F b, L_op F p ξ⟫_ℂ‖ ≤
      ‖b‖ * F.n2 (p * damp c d ^ n) * ‖ξ‖ := by
    intro n
    have he := inner_mul F (p * damp c d ^ n) b ξ
    rw [L_op_mul, damp_fix F d c ξ h] at he
    rw [← he]
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [norm_ι]
    exact (n2_right F _ _).trans (by rw [n2_star])
  have ht := (hd.const_mul ‖b‖).mul_const ‖ξ‖
  rw [mul_zero, zero_mul] at ht
  exact norm_le_zero_iff.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds ht hb)

variable {F} (T : TensorOpData F)

theorem tensor_diagonal_zero {S J : M} {I : Set ℝ} (hS : star S = S) (hj : star J = J)
    (hI : MeasurableSet I) (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0)
    (ξ : L2 T.FA) (h : L_op T.FA (T.L S) ξ = L_op T.FA (T.R (op J)) ξ) :
    L_op T.FA (T.L (F.spectral S I)) ξ = 0 :=
  L_op_of_decay T.FA _ (T.L S - T.R (op J)) ξ
    (by rw [L_op_sub, h, sub_self]) (tensor_decay T hS hj hI ha)

/-- The coarse space is the closed span of the elementary tensors. This definition
does not need the ambient tensor factor to be generated by its two legs. -/
def coarseSpace (B : Set M) : Submodule ℂ (L2 T.FA) :=
  (Submodule.span ℂ {z | ∃ a ∈ B, ∃ b ∈ B, z = ι T.FA (T.L a * T.R (op b))}).topologicalClosure

theorem coarse_inner (a b c d : M) :
    ⟪ι T.FA (T.L a * T.R (op b)), ι T.FA (T.L c * T.R (op d))⟫_ℂ =
      ⟪ι F a, ι F c⟫_ℂ * ⟪ι F b, ι F d⟫_ℂ := by
  rw [inner_ι, inner_ι, inner_ι, star_mul, ← T.L_star, ← T.R_star,
      ← T.comm, mul_assoc, ← mul_assoc (T.R _), ← T.comm, mul_assoc (T.L c),
      ← mul_assoc, ← map_mul, ← T.R_mul, T.prod_tau, F.cyclic d]

/-- Closed sub-bimodule and a two-sided isometric embedding into a Hilbert sum.
The intertwining identities are expressed in the ambient completion, coordinatewise. -/
structure CoarseEmbedding (B : Set M) (K : Submodule ℂ (L2 F)) (κ : Type v) where
  closed : IsClosed (K : Set (L2 F))
  emb : K →ₗᵢ[ℂ] lp (fun _ : κ => ↥(coarseSpace T B)) 2
  left : ∀ a ∈ B, ∀ ξ : K, L_op F a ξ ∈ K
  right : ∀ a ∈ B, ∀ ξ : K, R_op F a ξ ∈ K
  map_left : ∀ a (ha : a ∈ B) (ξ : K) (j : κ),
    (emb ⟨_,left a ha ξ⟩ j).val = L_op T.FA (T.L a) (emb ξ j).val
  map_right : ∀ a (ha : a ∈ B) (ξ : K) (j : κ),
    (emb ⟨_,right a ha ξ⟩ j).val = L_op T.FA (T.R (op a)) (emb ξ j).val

variable {T} {B : Set M} {K : Submodule ℂ (L2 F)} {κ : Type v} {I : Set ℝ}
    {S J : M}

theorem coarse_window_zero (E : CoarseEmbedding T B K κ)
    (hS : star S = S) (hj : star J = J) (hI : MeasurableSet I)
    (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0) (hs : S ∈ B) (hJ : J ∈ B)
    (hp : F.spectral S I ∈ B) (ξ : K) (h : L_op F S ξ = R_op F J ξ) :
    L_op F (F.spectral S I) ξ = 0 := by
  have hξ : (⟨_,E.left S hs ξ⟩ : K) = ⟨_,E.right J hJ ξ⟩ := Subtype.ext h
  have hz : E.emb ⟨_,E.left _ hp ξ⟩ = 0 := by
    apply lp.ext
    funext j
    apply Subtype.ext
    rw [E.map_left _ hp]
    have he : L_op T.FA (T.L S) (E.emb ξ j).val =
        L_op T.FA (T.R (op J)) (E.emb ξ j).val := by
      rw [← E.map_left _ hs, ← E.map_right _ hJ, hξ]
    exact tensor_diagonal_zero T hS hj hI ha _ he
  exact congrArg (fun z : K => z.val) (E.emb.injective (hz.trans (map_zero E.emb).symm))

theorem spectral_univ (F : II1 M) (hS : star S = S) : F.spectral S Set.univ = 1 := by
  have he : chi Set.univ = fun _ => 1 := by funext t; simp [chi]
  rw [II1.spectral, II1.fc, he, F.borel.scalar hS, one_smul]

theorem coarse_commute_zero (E : CoarseEmbedding T B K κ)
    (hS : star S = S) (ha : ∀ t, F.tr (F.spectral S {t}) = 0)
    (hs : S ∈ B) (ξ : K) (h : L_op F S ξ = R_op F S ξ) : ξ = 0 := by
  apply E.emb.injective
  rw [map_zero]
  apply lp.ext
  funext j
  apply Subtype.ext
  have hξ : (⟨_,E.left S hs ξ⟩ : K) = ⟨_,E.right S hs ξ⟩ := Subtype.ext h
  have he : L_op T.FA (T.L S) (E.emb ξ j).val =
      L_op T.FA (T.R (op S)) (E.emb ξ j).val := by
    rw [← E.map_left _ hs, ← E.map_right _ hs, hξ]
  have hh := tensor_diagonal_zero T hS hS MeasurableSet.univ (fun t _ => ha t) _ he
  rw [spectral_univ F hS, map_one, L_op_one] at hh
  exact hh

/-- The orthogonal complement of the GNS span of the smaller algebra. -/
def perp (F : II1 M) (B : Set M) := (Submodule.span ℂ (ι F '' B))ᗮ

theorem mem_perp {y : M} (h : L2OrthogonalTo F B y) : ι F y ∈ perp F B := by
  rw [perp, Submodule.mem_orthogonal]
  intro z hz
  refine Submodule.span_induction (p := fun z _ => ⟪z, ι F y⟫_ℂ = 0) ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨x,hx,rfl⟩
    rw [inner_ι, h x hx]
  · exact inner_zero_left _
  · intro x y _ _ hx hy
    rw [inner_add_left, hx, hy, add_zero]
  · intro a x _ hx
    rw [inner_smul_left, hx, mul_zero]

/-- Self-adjoint anti-intertwining on a spectral window. No atomlessness
on the reflected window is required. -/
theorem coarse_antidiag_zero (E : CoarseEmbedding T B (perp F B) κ)
    (hS : star S = S) (hI : IsOpen I) (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0)
    (hs : S ∈ B) (hn : -S ∈ B) (hp : F.spectral S I ∈ B) {y : M}
    (hy : L2OrthogonalTo F B y) (he : S * y = -y * S) : F.spectral S I * y = 0 := by
  have hh : L_op F S (ι F y) = R_op F (-S) (ι F y) := by
    rw [L_op_ι, R_op_ι, he, neg_mul, mul_neg]
  have hz := coarse_window_zero E hS (by rw [star_neg, hS] : star (-S) = -S)
    hI.measurableSet ha hs hn hp ⟨_,mem_perp hy⟩ hh
  apply ι_injective F
  rw [map_zero, ← L_op_ι]
  exact hz

end Compression.LowerFive

namespace Compression.LowerFive
open Library Book Diagonal
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M}
  {T : TensorOpData F} {κ : Type v} {B : Set M} {g S U : M} {I : Set ℝ}

theorem spectral_point (F : II1 M) (hS : star S = S) (t : ℝ) :
    S * F.spectral S {t} = (t:ℂ) • F.spectral S {t} := by
  have hv := vi S (measurableSet_singleton t)
  have he : (fun s : ℝ => (s:ℂ)*chi {t} s) = fun s => (t:ℂ)*chi {t} s := by
    funext s
    by_cases h : s = t <;> simp [chi,h]
  have h := F.borel.prod hS (vx S) hv
  rw [he,F.borel.coord hS,F.borel.prod hS (vc S _) hv,F.borel.scalar hS,
    smul_mul_assoc,one_mul] at h
  exact h.symm

theorem spectral_compl (F : II1 M) (hS : star S = S) (hI : MeasurableSet I) :
    F.spectral S Iᶜ = 1 - F.spectral S I := by
  have h := F.borel.sum hS (vi S hI.compl) (vi S hI)
  have he : (fun s => chi Iᶜ s + chi I s) = fun _ => 1 := by
    funext s
    by_cases h : s ∈ I <;> simp [chi,h]
  rw [he,F.borel.scalar hS,one_smul] at h
  exact eq_sub_of_add_eq h.symm

theorem spectral_zero_compl (hS : star S = S) (hg : Projection g)
    (hc : InCorner g S) (h : F.spectral S {0} * g = 0) :
    F.spectral S ({0}ᶜ : Set ℝ) = g := by
  have he := F.fc_corner hg hc hS (vi S (measurableSet_singleton 0))
  change F.spectral S {0} = g * F.spectral S {0} * g + chi {0} 0 • ((1:M)-g) at he
  rw [mul_assoc, h, mul_zero, zero_add,show chi {0} 0 = 1 by simp [chi],one_smul] at he
  rw [spectral_compl F hS (measurableSet_singleton 0),he,sub_sub_cancel]

/-- No eigenprojection in the corner. This condition is intrinsic for a
unitary, whose spectrum need not be real. -/
def AtomlessIn (g U : M) : Prop :=
  ∀ (lam : ℂ) (z : M), g*z = z → U*z = lam • z → z = 0

omit [WStarAlgebra M] in
theorem unitary_quadratic (hU : InCorner g U) (hu : U * star U = g)
    (ha : AtomlessIn g U) (t : ℂ) (z : M) (hz : g*z = z)
    (he : (U + star U)*z = t • z) : z = 0 := by
  let d := t^2 - 4
  let c := d ^ (1/2:ℂ)
  have hc : c^2 = t^2 - 4 := by
    unfold c
    rw [← Complex.cpow_mul_nat]
    norm_num [d]
  let a := (t+c)/2
  let b := (t-c)/2
  have hsum : a+b = t := by unfold a b; ring
  have hprod : a*b = 1 := by
    calc
      a*b = (t^2-c^2)/4 := by unfold a b; ring
      _ = 1 := by rw [hc]; ring
  have h := congrArg (U * ·) he
  dsimp only at h
  rw [add_mul,mul_add,← mul_assoc U (star U),hu,hz,mul_smul_comm,← hsum,
    add_smul] at h
  have hh : U*z - b • z = 0 := by
    apply ha a
    · rw [mul_sub,← mul_assoc,hU.1,mul_smul_comm,hz]
    · rw [mul_sub,mul_smul_comm,smul_sub,smul_smul,hprod,one_smul,
        eq_sub_iff_add_eq,sub_add_eq_add_sub,sub_eq_iff_eq_add,h]
  exact ha b z hz (sub_eq_zero.mp hh)

theorem real_no_atom (F : II1 M) (hg : Projection g) (hU : InCorner g U)
    (hu : U * star U = g) (ha : AtomlessIn g U) (t : ℝ) :
    F.spectral (U + star U) {t} * g = 0 := by
  have hS : star (U + star U) = U + star U := by rw [star_add,star_star,add_comm]
  have h1 : g * star U = star U := by
    simpa only [star_mul,hg.sa] using congrArg star hU.2
  have h2 : star U * g = star U := by
    simpa only [star_mul,hg.sa] using congrArg star hU.1
  have he := F.fc_commute hS (a := g)
    (by rw [add_mul,mul_add,hU.1,hU.2,h1,h2]) (vi _ (measurableSet_singleton t))
  change F.spectral (U+star U) {t} * g = g * F.spectral (U+star U) {t} at he
  apply unitary_quadratic hU hu ha t
  · rw [← mul_assoc,← he,mul_assoc,hg.sq]
  · rw [← mul_assoc,spectral_point F hS,smul_mul_assoc]

theorem coarse_corner_zero {K : Submodule ℂ (L2 F)} (E : CoarseEmbedding T B K κ)
    (hg : Projection g) (hS : star S = S) (hc : InCorner g S)
    (ha : ∀ t, F.spectral S {t} * g = 0) (hs : S ∈ B) (hgb : g ∈ B)
    (ξ : K) (h : L_op F S ξ = R_op F S ξ) (hξ : L_op F g ξ = ξ) : ξ = 0 := by
  have hp (t : ℝ) (ht : t ∈ ({0}ᶜ : Set ℝ)) : F.tr (F.spectral S {t}) = 0 := by
    have h0 : chi {t} 0 = 0 := by
      have hn : t ≠ 0 := ht
      simp [chi,Ne.symm hn]
    have he := F.fc_corner_zero hg hc hS (vi S (measurableSet_singleton t)) h0
    change F.spectral S {t} = g * F.spectral S {t} * g at he
    rw [mul_assoc,ha t,mul_zero] at he
    rw [he,map_zero]
  have he := spectral_zero_compl hS hg hc (ha 0)
  have hh := coarse_window_zero E hS hS (measurableSet_singleton 0).compl hp
    hs hs (he.symm ▸ hgb) ξ h
  rw [he,hξ] at hh
  exact Subtype.ext hh

omit [WStarAlgebra M] in
theorem unitary_corner_real (hg : Projection g) (hu : InCorner g U) :
    InCorner g (U + star U) := by
  have h1 : g * star U = star U := by
    simpa only [star_mul,hg.sa] using congrArg star hu.2
  have h2 : star U * g = star U := by
    simpa only [star_mul,hg.sa] using congrArg star hu.1
  exact ⟨by rw [mul_add,hu.1,h1],by rw [add_mul,hu.2,h2]⟩

theorem R_op_mul (F : II1 M) (a b : M) (ξ : L2 F) :
    R_op F (a*b) ξ = R_op F b (R_op F a ξ) := by
  refine (dense_ι F).induction_on ξ (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro x
  rw [R_op_ι,R_op_ι,R_op_ι,mul_assoc]

theorem coarse_unitary_zero {K : Submodule ℂ (L2 F)} (D : CoarseEmbedding T B K κ)
    (hg : Projection g) (hU : InCorner g U) (h1 : U*star U = g) (h2 : star U*U = g)
    (ha : AtomlessIn g U) (hgb : g ∈ B) (hub : U + star U ∈ B)
    (ξ : K) (hl : L_op F g ξ = ξ) (hr : R_op F g ξ = ξ)
    (he : L_op F U ξ = R_op F U ξ) : ξ = 0 := by
  have hs : L_op F (star U) ξ = R_op F (star U) ξ := by
    have h := congrArg (fun z => R_op F (star U) (L_op F (star U) z)) he
    dsimp only at h
    rw [← L_op_mul,h2,hl,← L_R_comm,← R_op_mul,h1,hr] at h
    exact h.symm
  have hsum (z : L2 F) :
      L_op F (U+star U) z - R_op F (U+star U) z =
      L_op F U z + L_op F (star U) z - (R_op F U z + R_op F (star U) z) := by
    refine (dense_ι F).induction_on z (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro x
    simp only [L_op_ι,R_op_ι,add_mul,mul_add,map_add]
  refine coarse_corner_zero D hg (by rw [star_add,star_star,add_comm] : star (U+star U) = U+star U)
    (unitary_corner_real hg hU) (real_no_atom F hg hU h1 ha) hub hgb ξ ?_ hl
  rw [← sub_eq_zero,hsum,hs,he,sub_self]

end Compression.LowerFive
