import LowerFive.S6_Interface
import Nodes.U29

/-! Uniformly bounded polynomial approximation. The cutoff is applied on
the right to x* x, so one may use non-self-adjoint auxiliary variables. -/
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

theorem n2_add (F : II1 M) (x y : M) : F.n2 (x+y) ≤ F.n2 x + F.n2 y := by
  simpa only [add_sub_cancel_right] using U29.n2_le_sub_add F (x+y) y

theorem n2_le (F : II1 M) (x : M) : F.n2 x ≤ ‖x‖ := by
  apply (U08.n2_le_sqrt_rk_mul_norm F x).trans
  exact mul_le_of_le_one_left (norm_nonneg x) (by simpa using Real.sqrt_le_sqrt (F.rk_le_one x))

theorem n2_neg (F : II1 M) (x : M) : F.n2 (-x) = F.n2 x := by
  simp [II1.n2,II1.n2sq]

def clamp (r t : ℝ) := max 0 (min 1 (r^2 + 1 - t))

theorem clamp_cont (r : ℝ) : Continuous (clamp r) := by unfold clamp; fun_prop

theorem clamp_range (r t : ℝ) : 0 ≤ clamp r t ∧ clamp r t ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem clamp_small {r t : ℝ} (h : t ≤ r^2) : clamp r t = 1 :=
  (congrArg (max (0:ℝ)) (min_eq_left (by linarith : 1 ≤ r^2+1-t))).trans
    (max_eq_right zero_le_one)

section CFC
variable {A : Type*} [CStarAlgebra A]
local instance : PartialOrder A := CStarAlgebra.spectralOrder A
local instance : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A

def cut (r : ℝ) (x : A) := x * cfc (clamp r) (star x*x)

theorem square_formula (x : A) {f : ℝ → ℝ} (hf : Continuous f) :
    star (x * cfc f (star x*x)) * (x * cfc f (star x*x)) =
      cfc (fun t => f t * (t * f t)) (star x*x) := by
  have hs : IsSelfAdjoint (cfc f (star x*x)) := cfc_predicate f _
  rw [star_mul,hs.star_eq, cfc_mul f (fun t => t * f t) _ hf.continuousOn
      (continuous_id.mul hf).continuousOn, cfc_mul (fun t => t) f _ continuous_id.continuousOn hf.continuousOn,
      cfc_id' ℝ _ (by simp [IsSelfAdjoint])]
  simp only [mul_assoc]

theorem norm_cut (r : ℝ) (hr : 0 ≤ r) (x : A) : ‖cut r x‖ ≤ r+1 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq, ← CStarRing.norm_star_mul_self,cut,square_formula x (clamp_cont r)]
  apply norm_cfc_le (sq_nonneg _)
  intro t ht
  have ht' : 0 ≤ t := spectrum_nonneg_of_nonneg (star_mul_self_nonneg x) ht
  obtain ⟨hl,hu⟩ := clamp_range r t
  rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  by_cases h : t ≤ r^2+1
  · exact (mul_le_of_le_one_left (by positivity) hu).trans
      ((mul_le_of_le_one_right ht' hu).trans (by nlinarith))
  · have hc : clamp r t = 0 := max_eq_left ((min_le_right _ _).trans (by linarith))
    rw [hc,zero_mul]
    exact sq_nonneg _

theorem tail_bound (x : A) (r : ℝ) :
    let v := 1 - cfc (clamp r) (star x*x)
    ‖v‖ ≤ 1 ∧ r^2 • (star v * v) ≤ star (x*v) * (x*v) := by
  let f := fun t => 1 - clamp r t
  have hf : Continuous f := continuous_const.sub (clamp_cont r)
  have he : 1 - cfc (clamp r) (star x*x) = cfc f (star x*x) := by
    unfold f
    rw [cfc_sub _ _ _ continuous_const.continuousOn (clamp_cont r).continuousOn,
      cfc_const_one ℝ _ (by simp [IsSelfAdjoint])]
  dsimp only
  rw [he]
  constructor
  · apply norm_cfc_le zero_le_one
    intro t _
    obtain ⟨hl,hu⟩ := clamp_range r t
    rw [Real.norm_eq_abs]
    unfold f
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · have hs : IsSelfAdjoint (cfc f (star x*x)) := cfc_predicate f _
    rw [square_formula x hf,hs.star_eq,← cfc_mul f f _ hf.continuousOn hf.continuousOn,
      ← cfc_const_mul (r^2) _ _ (hf.mul hf).continuousOn]
    apply sub_nonneg.mp
    rw [← cfc_sub (fun t => f t * (t * f t)) (fun t => r^2 * (f t * f t)) _ (hf.mul (continuous_id.mul hf)).continuousOn
      (continuous_const.mul (hf.mul hf)).continuousOn]
    apply cfc_nonneg
    intro t _
    by_cases ht : t ≤ r^2
    · simp [f,clamp_small ht]
    · have := mul_nonneg (sub_nonneg.mpr (le_of_not_ge ht)) (sq_nonneg (f t))
      nlinarith only [this]

theorem cut_approx {r b ε : ℝ} (hb : 0 ≤ b) (he : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ t ∈ Set.Icc (-(b^2)) (b^2),
      |p.eval t - clamp r t| < ε / (b+1) :=
  exists_polynomial_near_of_continuousOn _ _ _ (clamp_cont r).continuousOn _ (by positivity)

theorem cut_poly_error {r b ε : ℝ} (hb : 0 ≤ b) (he : 0 < ε) (p : Polynomial ℝ)
    (hp : ∀ t ∈ Set.Icc (-(b^2)) (b^2), |p.eval t - clamp r t| < ε / (b+1))
    (x : A) (hx : ‖x‖ ≤ b) : ‖x * cfc p.eval (star x*x) - cut r x‖ ≤ ε := by
  rcases subsingleton_or_nontrivial A with h|h
  · rw [Subsingleton.elim (_ - _ : A) 0, norm_zero]; exact he.le
  rw [cut, ← mul_sub, ← cfc_sub _ _ _ p.continuous.continuousOn (clamp_cont r).continuousOn]
  have bound : ‖cfc (fun t => p.eval t - clamp r t) (star x*x)‖ ≤ ε / (b+1) := by
    apply norm_cfc_le (by positivity)
    intro t ht
    rw [Real.norm_eq_abs]
    apply (hp _ _).le
    apply abs_le.mp
    have h := spectrum.norm_le_norm_of_mem ht
    rw [Real.norm_eq_abs, CStarRing.norm_star_mul_self, ← sq] at h
    exact h.trans (pow_le_pow_left₀ (norm_nonneg x) hx 2)
  exact (norm_mul_le _ _).trans ((mul_le_mul (hx.trans (le_add_of_nonneg_right zero_le_one))
    bound (norm_nonneg _) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))

end CFC

section Approx
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

theorem tr_mono (F : II1 M) {a b : M} (h : a ≤ b) : F.tr a ≤ F.tr b := by
  have k := F.n2sq_nonneg (CFC.sqrt (b-a))
  rw [II1.n2sq,(IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq,
    CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h),map_sub] at k
  exact sub_nonneg.mp k

theorem cut_close (F : II1 M) (x y : M) :
    F.n2 (cut (2*‖y‖+1) x - y) ≤ 3 * F.n2 (x-y) := by
  let r := 2*‖y‖+1
  let v := 1 - cfc (clamp r) (star x*x)
  obtain ⟨hv,h⟩ := tail_bound x r
  have hsq : (r * F.n2 v)^2 ≤ F.n2 (x*v)^2 := by
    rw [mul_pow, F.n2_sq, F.n2_sq, II1.n2sq, II1.n2sq, ← smul_eq_mul, ← map_smul]
    exact tr_mono F h
  have hl := le_of_sq_le_sq hsq (show 0 ≤ F.n2 (x*v) from Real.sqrt_nonneg _)
  have hv' : F.n2 (x*v) ≤ F.n2 (x-y) + ‖y‖ * F.n2 v := by
    rw [show x*v = (x-y)*v + y*v by rw [sub_mul,sub_add_cancel]]
    exact (n2_add F _ _).trans (add_le_add ((U08.n2_mul_right F _ _).trans
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) hv)) (U08.n2_mul_left F _ _))
  have htail : F.n2 (x*v) ≤ 2 * F.n2 (x-y) := by
    unfold r at hl
    linarith only [hl,hv',show 0 ≤ F.n2 v from Real.sqrt_nonneg _]
  rw [show cut (2*‖y‖+1) x - y = (x-y) + -(x*v) by
    change x * cfc (clamp r) (star x*x) - y = _
    unfold v
    rw [mul_sub,mul_one]; abel]
  exact (n2_add F _ _).trans (by rw [n2_neg]; linarith)

end Approx

end Compression.LowerFive.Ch06
