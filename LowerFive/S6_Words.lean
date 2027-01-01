import LowerFive.S6_Moments
import LowerFive.S6_Cutoff

/-! A common word calculus for the two ensembles. The span below consists
of honest finite linear combinations, including the auxiliary approximants. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open Compression.Work
open scoped Matrix.L2OpNorm

variable {α : Type v} {s : α → ℕ} {L : Filter α}
  {S : M → (∀ i, Mat (s i)) → Prop}

/-- A word and its finite matrix realizations. -/
def WordLaw (F : II1 M) (L : Filter α) (S : M → (∀ i, Mat (s i)) → Prop) : Prop :=
  S 1 1 ∧
  (∀ {x y X Y}, S x X → S y Y → S (x*y) (X*Y)) ∧
  (∀ {x X}, S x X → S (star x) (star X)) ∧
  (∀ {x X}, S x X → (∀ i, ‖X i‖ ≤ 1) ∧ Tendsto (fun i => trn (X i)) L (𝓝 (F.tau x)))

inductive Hull (S : M → (∀ i, Mat (s i)) → Prop) : M → (∀ i, Mat (s i)) → Prop
  | word {x X} : S x X → Hull S x X
  | zero : Hull S 0 0
  | add {x X y Y} : Hull S x X → Hull S y Y → Hull S (x+y) (X+Y)
  | smul (c : ℂ) {x X} : Hull S x X → Hull S (c • x) (c • X)

def DenseWords (F : II1 M) (S : M → (∀ i, Mat (s i)) → Prop) : Prop :=
  ∀ y : M, ∀ ε : ℝ, 0 < ε → ∃ x X, Hull S x X ∧ F.n2 (x-y) < ε

namespace Hull

variable {x y : M} {X Y : ∀ i, Mat (s i)}

theorem sum {ι : Type*} (t : Finset ι) {f : ι → M} {g : ι → ∀ i, Mat (s i)}
    (hf : ∀ j, Hull S (f j) (g j)) : Hull S (∑ j ∈ t, f j) (∑ j ∈ t, g j) := by
  classical
  induction t using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero
  | @insert j t hj ih => rw [Finset.sum_insert hj,Finset.sum_insert hj]; exact (hf j).add ih

theorem mul (law : WordLaw F L S) (hx : Hull S x X) (hy : Hull S y Y) :
    Hull S (x*y) (X*Y) := by
  induction hx with
  | zero => rw [zero_mul,zero_mul]; exact zero
  | add _ _ ha hb => rw [add_mul,add_mul]; exact ha.add hb
  | smul c _ ha => rw [smul_mul_assoc,smul_mul_assoc]; exact ha.smul _
  | word ha =>
    induction hy with
    | zero => rw [mul_zero,mul_zero]; exact zero
    | add _ _ hb hc => rw [mul_add,mul_add]; exact hb.add hc
    | smul c _ hb => rw [mul_smul_comm,mul_smul_comm]; exact hb.smul _
    | word hb => exact word (law.2.1 ha hb)

theorem adjoint (law : WordLaw F L S) (hx : Hull S x X) :
    Hull S (star x) (star X) := by
  induction hx with
  | zero => rw [star_zero,star_zero]; exact zero
  | add _ _ ha hb => rw [star_add,star_add]; exact ha.add hb
  | smul c _ ha => rw [star_smul,star_smul]; exact ha.smul _
  | word h => exact word (law.2.2.1 h)

theorem power (law : WordLaw F L S) (hx : Hull S x X) (j : ℕ) :
    Hull S (x^j) (X^j) := by
  induction j with
  | zero => rw [pow_zero,pow_zero]; exact word law.1
  | succ j ih => rw [pow_succ,pow_succ]; exact ih.mul law hx

theorem mono_eq {A : Type*} [CStarAlgebra A] (c : ℝ) (j : ℕ) (a : A) :
    cfc (fun t : ℝ => c * t^j) (star a*a) = (c:ℂ) • (star a*a)^j := by
  rw [cfc_const_mul c (fun t => t^j) _, cfc_pow_id (R := ℝ) _ _ (by simp [IsSelfAdjoint]),
    Complex.coe_smul]

theorem poly (law : WordLaw F L S) (hx : Hull S x X) (p : Polynomial ℝ) :
    Hull S (cfc p.eval (star x*x)) (fun i => cfc p.eval (star (X i)*X i)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,cfc_add _ _ _ p.continuous.continuousOn q.continuous.continuousOn]
    exact hp.add hq
  | monomial j c =>
    have ha := ((hx.adjoint law).mul law hx).power law j
    simp only [Polynomial.eval_monomial,mono_eq]
    exact ha.smul (c:ℂ)

theorem bound (law : WordLaw F L S) (hx : Hull S x X) :
    ∃ b : ℝ, 0 ≤ b ∧ ‖x‖ ≤ b ∧ ∀ i, ‖X i‖ ≤ b := by
  induction hx with
  | zero => exact ⟨0,le_rfl,by simp,by simp⟩
  | @word x X h => exact ⟨max 1 ‖x‖, le_trans zero_le_one (le_max_left _ _),
      le_max_right _ _,fun i => ((law.2.2.2 h).1 i).trans (le_max_left _ _)⟩
  | add _ _ ha hb =>
    obtain ⟨a,ha,ha',ha''⟩ := ha
    obtain ⟨b,hb,hb',hb''⟩ := hb
    exact ⟨a+b,add_nonneg ha hb,(norm_add_le _ _).trans (add_le_add ha' hb'),
      fun i => (norm_add_le _ _).trans (add_le_add (ha'' i) (hb'' i))⟩
  | @smul c x X _ ha =>
    obtain ⟨a,ha,ha',ha''⟩ := ha
    refine ⟨‖c‖*a,by positivity,?_,?_⟩
    · exact (norm_smul_le c x).trans (mul_le_mul_of_nonneg_left ha' (norm_nonneg c))
    · intro i
      change ‖c • X i‖ ≤ _
      exact (norm_smul_le c (X i)).trans (mul_le_mul_of_nonneg_left (ha'' i) (norm_nonneg c))

theorem limit (law : WordLaw F L S) (hx : Hull S x X) :
    Tendsto (fun i => trn (X i)) L (𝓝 (F.tau x)) := by
  induction hx with
  | word h => exact (law.2.2.2 h).2
  | zero => simp [trn,tendsto_const_nhds]
  | add _ _ ha hb => simpa only [trn,Pi.add_apply,Matrix.trace_add,add_div,map_add] using ha.add hb
  | smul c _ ha =>
    simpa only [trn,Pi.smul_apply,Matrix.trace_smul,map_smul,smul_eq_mul,mul_div_assoc]
      using ha.const_mul c

theorem moments (law : WordLaw F L S) {z : Fin m → M} {Z : ∀ i, Fin m → Mat (s i)}
    (hz : ∀ j, Hull S (z j) (fun i => Z i j)) : Moments L Z F z := by
  intro p
  apply limit law
  induction p with
  | const c => exact (word law.1).smul c
  | var j => exact hz j
  | varStar j => exact (hz j).adjoint law
  | add p q hp hq => exact hp.add hq
  | neg p hp =>
    simp only [eval]
    simpa only [neg_one_smul] using hp.smul (-1)
  | mul p q hp hq => exact hp.mul law hq

end Hull

theorem cut_cap {A : Type*} [CStarAlgebra A] {b η r : ℝ} (hb : 0 ≤ b)
    (hη : 0 < η) (hu : η ≤ 1) (hr : 0 ≤ r) (p : Polynomial ℝ)
    (hp : ∀ t ∈ Set.Icc (-(b^2)) (b^2), |p.eval t - clamp r t| < η / (b+1))
    (a : A) (ha : ‖a‖ ≤ b) : ‖a * cfc p.eval (star a*a)‖ ≤ r+2 := by
  have h := cut_poly_error hb hη p hp a ha
  have h' := norm_sub_norm_le (a * cfc p.eval (star a*a)) (cut r a)
  have hh := norm_cut r hr a
  linarith

/-- One norm cap works at every precision, in the factor and at every sample. -/
theorem bounded_approximation (law : WordLaw F L S) (dense : DenseWords F S)
    (y : M) {ε : ℝ} (he : 0 < ε) :
    ∃ x X, Hull S x X ∧ F.n2 (x-y) < ε ∧ ‖x‖ ≤ 2*‖y‖+3 ∧ ∀ i, ‖X i‖ ≤ 2*‖y‖+3 := by
  obtain ⟨z,Z,hz,he'⟩ := dense y (ε/6) (by positivity)
  let r := 2*‖y‖+1
  have hr : 0 ≤ r := by unfold r; positivity
  let η := min 1 (ε/2)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨b,hb,h₁,h₂⟩ := hz.bound law
  obtain ⟨p,hp⟩ := cut_approx (r := r) hb hη
  rw [show 2*‖y‖+3 = r+2 by unfold r; ring]
  have hu : η ≤ 1 := min_le_left _ _
  refine ⟨_,_,hz.mul law (hz.poly law p),?_,cut_cap hb hη hu hr p hp z h₁,
    fun i => cut_cap hb hη hu hr p hp (Z i) (h₂ i)⟩
  rw [show z * cfc p.eval (star z*z) - y =
    (z * cfc p.eval (star z*z) - cut r z) + (cut r z - y) from (sub_add_sub_cancel _ _ _).symm]
  have h := (n2_le F _).trans (cut_poly_error hb hη p hp z h₁)
  have hh : F.n2 (cut r z - y) ≤ 3 * F.n2 (z-y) := cut_close F z y
  exact (n2_add F _ _).trans_lt (by linarith [show η ≤ ε/2 from min_le_right _ _])

end Compression.LowerFive.Ch06
