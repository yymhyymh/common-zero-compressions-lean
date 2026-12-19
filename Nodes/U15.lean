import Approved
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.NoncommRing
open Compression Metric NormedSpace
noncomputable section
namespace Compression.Work.U15
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u v
variable {M : Type u} [CStarAlgebra M] {x y : M} {R : ℝ}

/- §5.4. 元素用 C* 范数，导数用底层实 Banach 空间上的算子范数。
Bounds 的三个常数依次控制函数、导数和导数的 Lipschitz 常数。
即使集合不凸也显式保存函数本身的两点估计。 -/
structure Bounds (f : M → M) (s : Set M) (a b d : ℝ) : Prop where
  diff : ∀ x ∈ s, DifferentiableAt ℝ f x
  val : ∀ x ∈ s, ‖f x‖ ≤ a
  der : ∀ x ∈ s, ‖fderiv ℝ f x‖ ≤ b
  lip : ∀ x ∈ s, ∀ y ∈ s, ‖f x - f y‖ ≤ b * ‖x - y‖
  lipD : ∀ x ∈ s, ∀ y ∈ s, ‖fderiv ℝ f x - fderiv ℝ f y‖ ≤ d * ‖x - y‖

private theorem prod_bound {p q : M} {a b : ℝ} (hp : ‖p‖ ≤ a) (hq : ‖q‖ ≤ b) :
    ‖p*q‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul hp hq (norm_nonneg _) ((norm_nonneg _).trans hp))

private theorem prod_sub {p q r t : M} {a b c d : ℝ} (hp : ‖p‖ ≤ a) (ht : ‖t‖ ≤ b)
    (hpr : ‖p-r‖ ≤ c) (hqt : ‖q-t‖ ≤ d) : ‖p*q-r*t‖ ≤ a*d+c*b := by
  rw [show p*q-r*t = p*(q-t)+(p-r)*t by noncomm_ring]
  exact (norm_add_le _ _).trans (add_le_add (prod_bound hp hqt) (prod_bound hpr ht))

variable {s : Set M} {f g : M → M} {a b d A B D : ℝ}

private theorem applied {L : M →L[ℝ] M} (h : ‖L‖ ≤ a) (z : M) :
    ‖L z‖ ≤ a * ‖z‖ := (L.le_opNorm z).trans (by gcongr)

theorem Bounds.mul (hf : Bounds f s a b d) (hg : Bounds g s A B D) :
    Bounds (fun z => f z * g z) s (a*A) (a*B+b*A) (a*D+2*b*B+d*A) := by
  have eqn (z) (hz : z ∈ s) (h : M) :
      fderiv ℝ (fun w => f w * g w) z h =
      f z * fderiv ℝ g z h + fderiv ℝ f z h * g z := by
    rw [((hf.diff z hz).hasFDerivAt.mul' (hg.diff z hz).hasFDerivAt).fderiv]
    rfl
  refine ⟨fun z hz => (hf.diff z hz).mul (hg.diff z hz),
    fun z hz => prod_bound (hf.val z hz) (hg.val z hz), ?_, ?_, ?_⟩
  · intro z hz
    have ha := (norm_nonneg _).trans (hf.val z hz)
    have hb := (norm_nonneg _).trans (hf.der z hz)
    have hA := (norm_nonneg _).trans (hg.val z hz)
    have hB := (norm_nonneg _).trans (hg.der z hz)
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro h
    rw [eqn z hz]
    exact ((norm_add_le _ _).trans (add_le_add (prod_bound (hf.val z hz)
      (applied (hg.der z hz) h)) (prod_bound (applied (hf.der z hz) h)
        (hg.val z hz)))).trans_eq (by ring)
  · intro z hz w hw
    exact (prod_sub (hf.val z hz) (hg.val w hw) (hf.lip z hz w hw)
      (hg.lip z hz w hw)).trans_eq (by ring)
  · intro z hz w hw
    have H := hf.lipD z hz w hw
    have K := hg.lipD z hz w hw
    have ha := (norm_nonneg _).trans (hf.val z hz)
    have hb := (norm_nonneg _).trans (hf.der z hz)
    have hA := (norm_nonneg _).trans (hg.val z hz)
    have hB := (norm_nonneg _).trans (hg.der z hz)
    have hd := (norm_nonneg _).trans H
    have hD := (norm_nonneg _).trans K
    apply ContinuousLinearMap.opNorm_le_bound
    · linarith only [mul_nonneg ha hD, mul_nonneg hd hA,
        mul_nonneg (mul_nonneg hb hB) (norm_nonneg (z-w))]
    intro h
    rw [ContinuousLinearMap.sub_apply, eqn z hz, eqn w hw, add_sub_add_comm]
    exact ((norm_add_le _ _).trans (add_le_add
      (prod_sub (hf.val z hz) (applied (hg.der w hw) h) (hf.lip z hz w hw) (applied K h))
      (prod_sub (applied (hf.der z hz) h) (hg.val w hw) (applied H h)
        (hg.lip z hz w hw)))).trans_eq (by ring)

private theorem affine_bounds (hf : ∀ z, HasFDerivAt f (fderiv ℝ f 0) z)
    (hv : ∀ z ∈ s, ‖f z‖ ≤ a) (hb : 0 ≤ b)
    (hn : ∀ h, ‖fderiv ℝ f 0 h‖ ≤ b * ‖h‖)
    (hl : ∀ z w, ‖f z - f w‖ ≤ b * ‖z-w‖) : Bounds f s a b 0 := by
  refine ⟨fun z _ => (hf z).differentiableAt, hv, fun z _ => ?_, fun z _ w _ => hl z w, ?_⟩
  · rw [(hf z).fderiv]
    exact ContinuousLinearMap.opNorm_le_bound _ hb hn
  · intro z _ w _
    simp only [(hf z).fderiv, (hf w).fderiv, sub_self, norm_zero, zero_mul, le_refl]

private theorem linear_bounds (L : M →L[ℝ] M) (hv : ∀ z ∈ s, ‖z‖ ≤ R)
    (hn : ∀ z, ‖L z‖ ≤ ‖z‖) : Bounds L s R 1 0 := by
  apply affine_bounds _ (fun z hz => (hn z).trans (hv z hz)) zero_le_one
  · intro h
    rw [L.hasFDerivAt.fderiv, one_mul]
    exact hn h
  · intro z w
    rw [← map_sub, one_mul]
    exact hn _
  · intro z
    rw [L.hasFDerivAt.fderiv]
    exact L.hasFDerivAt

private theorem const_bounds (p : M) (hp : ‖p‖ ≤ a) : Bounds (fun _ => p) s a 0 0 := by
  refine ⟨fun _ _ => differentiableAt_const _, fun _ _ => hp, ?_, ?_, ?_⟩ <;> simp

def disk (R : ℝ) : Set M := {z | ‖z‖ ≤ R}

def p₁ (R : ℝ) (n : ℕ) := (n : ℝ) * R^(n-1)
def p₂ (R : ℝ) (n : ℕ) := (n : ℝ) * (n-1 : ℕ) * R^(n-2)

private theorem one_bound : ‖(1 : M)‖ ≤ 1 := by
  nontriviality M
  exact (norm_one (α := M)).le

theorem pow_bounds (R : ℝ) (n : ℕ) :
    Bounds (fun z : M => z^n) (disk R) (R^n) (p₁ R n) (p₂ R n) := by
  induction n with
  | zero => simpa [p₁, p₂] using const_bounds (s := disk R) (1 : M) one_bound
  | succ n ih =>
    have hi : Bounds (fun z : M => z) (disk R) R 1 0 :=
      linear_bounds (ContinuousLinearMap.id ℝ M) (fun _ h => h) (fun _ => le_rfl)
    have e := ih.mul hi
    rw [show p₁ R (n+1) = R^n*1 + p₁ R n*R by
          cases n <;> simp [p₁, pow_succ]
          ring,
        show p₂ R (n+1) = R^n*0+2*p₁ R n*1+p₂ R n*R by
          match n with
          | 0 | 1 | _+2 => simp [p₁, p₂, pow_succ] <;> ring]
    simpa only [pow_succ] using e

/-- 每个插入位置给出一个实连续线性映射。 -/
def powD (m : ℕ) (x : M) : M →L[ℝ] M :=
  ∑ j : Fin m, ContinuousLinearMap.mulLeftRight ℝ M (x^(j : ℕ)) (x^(m-1-(j : ℕ)))

theorem powD_apply (m : ℕ) (x h : M) :
    powD m x h = ∑ j : Fin m, x^(j : ℕ)*h*x^(m-1-(j : ℕ)) := by
  rw [powD, ContinuousLinearMap.sum_apply]
  rfl

theorem hasFDerivAt_pow (m : ℕ) (x : M) :
    HasFDerivAt (fun z : M => z^m) (powD m x) x := by
  induction m with
  | zero => simpa [powD] using (hasFDerivAt_const (𝕜 := ℝ) (1 : M) x)
  | succ m ih =>
    simp only [pow_succ]
    convert ih.mul' (hasFDerivAt_id (𝕜 := ℝ) x) using 1
    ext h
    change powD (m+1) x h = x^m*h + powD m x h*x
    rw [powD_apply, powD_apply, Finset.sum_mul, Fin.sum_univ_castSucc, add_comm (x^m*h)]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Nat.add_sub_cancel, mul_assoc, ← pow_succ]
      rw [show m-1-i.val+1 = m-i.val by omega]
      rfl
    · simp

private theorem series_bounds (w q : ℕ → ℝ) (hw : ∀ n, ‖w n‖ ≤ q n)
    (h₀ : HasSum (fun n => q n * R^n) a)
    (h₁ : HasSum (fun n => q n * p₁ R n) b)
    (h₂ : HasSum (fun n => q n * p₂ R n) d)
    (hu : ∃ r > R, Summable fun n => q n * p₁ r n) :
    Bounds (fun z : M => ∑' n, w n • z^n) (disk R) a b d := by
  let F := fun (n : ℕ) (z : M) => w n • z^n
  let J := fun (n : ℕ) (z : M) => w n • powD n z
  have v (z : M) (hz : z ∈ disk R) (n : ℕ) : ‖F n z‖ ≤ q n * R^n := by
    rw [show F n z = w n • z^n from rfl, norm_smul]
    exact mul_le_mul (hw n) ((pow_bounds R n).val z hz) (norm_nonneg _) ((norm_nonneg _).trans (hw n))
  have j (r : ℝ) (z : M) (hz : z ∈ disk r) (n : ℕ) : ‖J n z‖ ≤ q n * p₁ r n := by
    dsimp [J]
    erw [norm_smul (w n) (powD n z)]
    rw [← (hasFDerivAt_pow n z).fderiv]
    exact mul_le_mul (hw n) ((pow_bounds r n).der z hz) (norm_nonneg _) ((norm_nonneg _).trans (hw n))
  have vs (z) (hz : z ∈ disk R) := (Summable.of_norm_bounded _ h₀.summable (v z hz)).hasSum
  have js (z) (hz : z ∈ disk R) := (Summable.of_norm_bounded _ h₁.summable (j R z hz)).hasSum
  have hd (z) (hz : z ∈ disk R) :
      HasFDerivAt (fun t => ∑' n, F n t) (∑' n, J n z) z := by
    obtain ⟨r, hr, hs⟩ := hu
    have hin : z ∈ ball (0 : M) r := mem_ball_zero_iff.mpr (lt_of_le_of_lt hz hr)
    exact hasFDerivAt_tsum_of_isPreconnected (f := F) (f' := J) hs isOpen_ball
      (convex_ball (0 : M) r).isPreconnected
      (fun n t _ => (hasFDerivAt_pow n t).const_smul (w n))
      (fun n t ht => j r t (mem_ball_zero_iff.mp ht).le n) hin (vs z hz).summable hin
  change Bounds (fun t => ∑' n, F n t) _ _ _ _
  refine ⟨fun z hz => (hd z hz).differentiableAt,
    fun z hz => (vs z hz).norm_le_of_bounded h₀ (v z hz), ?_, ?_, ?_⟩
  · intro z hz
    rw [(hd z hz).fderiv]
    exact (js z hz).norm_le_of_bounded h₁ (j R z hz)
  · intro z hz t ht
    apply ((vs z hz).sub (vs t ht)).norm_le_of_bounded (h₁.mul_right ‖z-t‖)
    intro n
    dsimp [F]
    rw [← smul_sub, norm_smul, mul_assoc]
    exact mul_le_mul (hw n) ((pow_bounds R n).lip z hz t ht) (norm_nonneg _)
      ((norm_nonneg _).trans (hw n))
  · intro z hz t ht
    rw [(hd z hz).fderiv, (hd t ht).fderiv]
    apply ((js z hz).sub (js t ht)).norm_le_of_bounded (h₂.mul_right ‖z-t‖)
    intro n
    dsimp [J]
    erw [← smul_sub (w n) (powD n z) (powD n t), norm_smul (w n) (powD n z - powD n t), mul_assoc]
    rw [← (hasFDerivAt_pow n z).fderiv, ← (hasFDerivAt_pow n t).fderiv]
    exact mul_le_mul (hw n) ((pow_bounds R n).lipD z hz t ht) (norm_nonneg _)
      ((norm_nonneg _).trans (hw n))

private def fac (n : ℕ) := (n.factorial : ℝ)⁻¹

private theorem exp_sums (r : ℝ) :
    HasSum (fun n => fac n * r^n) (Real.exp r) ∧
    HasSum (fun n => fac n * p₁ r n) (Real.exp r) ∧
    HasSum (fun n => fac n * p₂ r n) (Real.exp r) := by
  have h : HasSum (fun n => fac n * r^n) (Real.exp r) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (expSeries_hasSum_exp r).congr_fun (fun n => by rw [expSeries_apply_eq]; rfl)
  refine ⟨h, ?_, ?_⟩
  · have u : HasSum (fun n => fac (n+1) * p₁ r (n+1)) (Real.exp r) := by
      apply h.congr_fun
      intro n
      simp [fac, p₁, Nat.factorial_succ]
      field_simp
      ring
    simpa [p₁] using (hasSum_nat_add_iff (f := fun n => fac n * p₁ r n) 1).mp u
  · have u : HasSum (fun n => fac (n+2) * p₂ r (n+2)) (Real.exp r) := by
      apply h.congr_fun
      intro n
      simp [fac, p₂, Nat.factorial_succ]
      field_simp
      ring
    simpa [p₂, Finset.sum_range_succ] using
      (hasSum_nat_add_iff (f := fun n => fac n * p₂ r n) 2).mp u

def expOp (z : M) := exp ℝ z
def conjExp (X K : M) := expOp (-K) * X * expOp K

theorem expOp_unitary {K : M} (h : star K = -K) :
    star (expOp K) = expOp (-K) ∧ expOp (-K)*expOp K = 1 ∧ expOp K*expOp (-K) = 1 := by
  unfold expOp
  rw [star_exp, h, ← exp_add_of_commute (Commute.refl K).neg_left,
    ← exp_add_of_commute (Commute.refl K).neg_right]
  simp

theorem expOp_bounds (R : ℝ) :
    Bounds (expOp : M → M) (disk R) (Real.exp R) (Real.exp R) (Real.exp R) := by
  unfold expOp
  rw [exp_eq_tsum]
  exact series_bounds fac fac (fun n => by rw [Real.norm_of_nonneg (by unfold fac; positivity)])
    (exp_sums R).1 (exp_sums R).2.1 (exp_sums R).2.2
    ⟨R+1, by linarith, (exp_sums (R+1)).2.1.summable⟩

theorem differentiable_expOp : Differentiable ℝ (expOp : M → M) :=
  fun z => (expOp_bounds ‖z‖).diff z (show ‖z‖ ≤ ‖z‖ from le_rfl)

theorem hasFDerivAt_conjExp_zero (X : M) :
    HasFDerivAt (conjExp X) (ContinuousLinearMap.mul ℝ M X -
      (ContinuousLinearMap.mul ℝ M).flip X) 0 := by
  have h : HasFDerivAt expOp (1 : M →L[ℝ] M) 0 := hasFDerivAt_exp_zero
  have k : HasFDerivAt expOp (1 : M →L[ℝ] M) (-(0 : M)) := by simpa using h
  have hn := k.comp (0 : M) (hasFDerivAt_id (𝕜 := ℝ) (0 : M)).neg
  convert (hn.mul' (hasFDerivAt_const X _)).mul' h using 1
  ext z
  change X*z - z*X = (expOp (-0)*X)*z + (expOp (-0)*(0 : M)+(-z)*X)*expOp 0
  simp [expOp, sub_eq_add_neg]

private theorem comp_bound {L K : M →L[ℝ] M} (h : ‖L‖ ≤ a) (k : ‖K‖ ≤ b) :
    ‖L.comp K‖ ≤ a*b :=
  (L.opNorm_comp_le K).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

theorem Bounds.comp {t : Set M} (hf : Bounds f t a b d) (hg : Bounds g s A B D)
    (h : Set.MapsTo g s t) (hd : 0 ≤ d) :
    Bounds (fun z => f (g z)) s a (b*B) (b*D+d*B*B) := by
  have eqn (z) (hz : z ∈ s) : fderiv ℝ (fun w => f (g w)) z =
      (fderiv ℝ f (g z)).comp (fderiv ℝ g z) :=
    ((hf.diff _ (h hz)).hasFDerivAt.comp z (hg.diff _ hz).hasFDerivAt).fderiv
  refine ⟨fun z hz => (hf.diff _ (h hz)).comp z (hg.diff _ hz),
    fun z hz => hf.val _ (h hz), ?_, ?_, ?_⟩
  · intro z hz
    rw [eqn z hz]
    exact comp_bound (hf.der _ (h hz)) (hg.der z hz)
  · intro z hz w hw
    rw [mul_assoc]
    exact (hf.lip _ (h hz) _ (h hw)).trans (mul_le_mul_of_nonneg_left (hg.lip z hz w hw)
      ((norm_nonneg _).trans (hf.der _ (h hz))))
  · intro z hz w hw
    rw [eqn z hz, eqn w hw, ← sub_add_sub_cancel _ ((fderiv ℝ f (g z)).comp (fderiv ℝ g w)),
      ← ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.sub_comp]
    exact ((norm_add_le _ _).trans (add_le_add
      (comp_bound (hf.der _ (h hz)) (hg.lipD z hz w hw))
      (comp_bound ((hf.lipD _ (h hz) _ (h hw)).trans
        (mul_le_mul_of_nonneg_left (hg.lip z hz w hw) hd)) (hg.der w hw)))).trans_eq (by ring)

theorem conjExp_bounds (X : M) (R : ℝ) :
    Bounds (conjExp X) (disk R) (Real.exp (2*R)*‖X‖)
      (2*Real.exp (2*R)*‖X‖) (4*Real.exp (2*R)*‖X‖) := by
  have hn := linear_bounds (s := disk R) (-ContinuousLinearMap.id ℝ M)
    (R := R) (fun _ hz => hz) (fun z => (norm_neg z).le)
  have he := (expOp_bounds (M := M) R).comp hn (fun z hz =>
    (norm_neg z).le.trans hz) (Real.exp_pos _).le
  have u := (he.mul (const_bounds X le_rfl)).mul (expOp_bounds R)
  rw [two_mul, Real.exp_add]
  convert u using 1 <;> ring

/- §5.5. 几何级数使用 Banach 代数的 Ring.inverse，在可逆集上计算。 -/
theorem geometric_inverse {H : Type*} [NormedRing H] [CompleteSpace H] {V : H}
    (h : ‖V‖ < 1) : IsUnit (1-V) ∧ Ring.inverse (1-V) = ∑' n : ℕ, V^n :=
  ⟨(Units.oneSub V h).isUnit, (hasSum_geom_series_inverse V h).tsum_eq.symm⟩

private theorem geo_bound {H : Type*} [NormedRing H] [CompleteSpace H] {T : H}
    (ho : ‖(1 : H)‖ ≤ 1) (h : ‖1-T‖ ≤ R) (hr : R < 1) :
    IsUnit T ∧ ‖Ring.inverse T‖ ≤ (1-R)⁻¹ := by
  have u := geometric_inverse (h.trans_lt hr)
  rw [sub_sub_cancel] at u
  refine ⟨u.1, ?_⟩
  rw [u.2]
  have k := tsum_geometric_le_of_norm_lt_one (1-T) (h.trans_lt hr)
  have hi := one_div_le_one_div_of_le (sub_pos.mpr hr) (sub_le_sub_left h 1)
  rw [one_div, one_div] at hi
  linarith

theorem hasFDerivAt_inverse {T : M} (hu : IsUnit T) :
    HasFDerivAt Ring.inverse
      (-(ContinuousLinearMap.mulLeftRight ℝ M (Ring.inverse T) (Ring.inverse T))) T := by
  obtain ⟨u, rfl⟩ := hu
  rw [Ring.inverse_unit]
  exact hasFDerivAt_ringInverse u

theorem inverse_apply {T : M} (hu : IsUnit T) (h : M) :
    fderiv ℝ Ring.inverse T h = -Ring.inverse T * h * Ring.inverse T := by
  rw [(hasFDerivAt_inverse hu).fderiv, neg_mul, neg_mul]
  rfl

theorem inverse_bounds (h : ∀ z ∈ s, IsUnit z ∧ ‖Ring.inverse z‖ ≤ a) :
    Bounds Ring.inverse s a (a*a) (2*a^3) := by
  have lip (z) (hz : z ∈ s) (w) (hw : w ∈ s) :
      ‖Ring.inverse z - Ring.inverse w‖ ≤ a*a*‖z-w‖ := by
    rw [show Ring.inverse z - Ring.inverse w = Ring.inverse z*(w-z)*Ring.inverse w by
      rw [mul_sub, sub_mul, mul_assoc, Ring.mul_inverse_cancel w (h w hw).1,
        Ring.inverse_mul_cancel z (h z hz).1, mul_one, one_mul]]
    exact (prod_bound (prod_bound (h z hz).2 (norm_sub_rev w z).le) (h w hw).2).trans_eq (by ring)
  refine ⟨fun z hz => (hasFDerivAt_inverse (h z hz).1).differentiableAt,
    fun z hz => (h z hz).2, ?_, lip, ?_⟩
  · intro z hz
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_self_nonneg a)
    intro v
    rw [inverse_apply (h z hz).1, neg_mul, neg_mul, norm_neg]
    exact (prod_bound (prod_bound (h z hz).2 (le_refl ‖v‖)) (h z hz).2).trans_eq (by ring)
  · intro z hz w hw
    have ha := (norm_nonneg _).trans (h z hz).2
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.sub_apply, inverse_apply (h z hz).1, inverse_apply (h w hw).1,
      neg_mul, neg_mul, neg_mul, neg_mul, ← neg_sub_neg, neg_neg, neg_neg, norm_sub_rev]
    have k := prod_bound (lip z hz w hw) (le_refl ‖v‖)
    rw [sub_mul] at k
    refine (prod_sub (prod_bound (h z hz).2 (le_refl ‖v‖)) (h w hw).2 k
      (lip z hz w hw)).trans_eq ?_
    ring

theorem inverse_ball_bounds (hr : R < 1) :
    Bounds (Ring.inverse : M → M) {z | ‖1-z‖ ≤ R}
      (1-R)⁻¹ ((1-R)⁻¹*(1-R)⁻¹) (2*((1-R)⁻¹)^3) :=
  inverse_bounds (fun _ hz => geo_bound one_bound hz hr)

/-- 中心二项系数除以 4ⁿ。 -/
def coeff (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ) / 4^n

private theorem coeff_le (n : ℕ) : ‖coeff n‖ ≤ 1 := by
  unfold coeff
  rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity), one_mul]
  by_cases h : n = 0
  · simp [h, Nat.centralBinom_zero]
  rw [Nat.centralBinom_eq_two_mul_choose]
  have k := (Nat.choose_le_two_pow (2*n) n (by omega)).le
  rw [pow_mul, show (2 : ℕ)^2 = 4 by decide] at k
  exact_mod_cast k

private theorem coeff_step (n : ℕ) :
    (n+1 : ℝ)*coeff (n+1) = (n+1/2 : ℝ)*coeff n := by
  have h : (n+1 : ℝ)*Nat.centralBinom (n+1) = 2*(2*n+1 : ℝ)*Nat.centralBinom n := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold coeff
  rw [← mul_div_assoc, h, pow_succ]
  ring

/-- 卷积递推。把 n+1 分配到两个指标，各自降一阶。 -/
theorem coeff_convolution (n : ℕ) :
    ∑ p ∈ Finset.antidiagonal n, coeff p.1 * coeff p.2 = 1 := by
  induction n with
  | zero => simp [coeff, Nat.centralBinom_zero]
  | succ n ih =>
    apply mul_left_cancel₀ (show (n+1 : ℝ) ≠ 0 by positivity)
    calc
      _ = ∑ p ∈ Finset.antidiagonal (n+1),
          ((p.1 : ℝ)*coeff p.1*coeff p.2 + coeff p.1*((p.2 : ℝ)*coeff p.2)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro p hp
        rw [← show (p.1 : ℝ)+p.2 = n+1 by exact_mod_cast Finset.mem_antidiagonal.mp hp]
        ring
      _ = ∑ p ∈ Finset.antidiagonal n, (n+1 : ℝ)*(coeff p.1*coeff p.2) := by
        rw [Finset.sum_add_distrib, Finset.Nat.sum_antidiagonal_succ,
          Finset.Nat.sum_antidiagonal_succ' (f := fun p => coeff p.1*((p.2 : ℝ)*coeff p.2))]
        simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_add, Nat.cast_one,
          coeff_step, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        rw [← show (p.1 : ℝ)+p.2 = n by exact_mod_cast Finset.mem_antidiagonal.mp hp]
        ring
      _ = _ := by rw [← Finset.mul_sum, ih]

def invSqrtOneSub (V : M) := ∑' j : ℕ, coeff j • V^j
def invSqrt (c : ℝ) (T : M) := (Real.sqrt c)⁻¹ • invSqrtOneSub (1-c⁻¹ • T)

theorem invSqrtOneSub_sq (h : ‖x‖ < 1) :
    invSqrtOneSub x * invSqrtOneSub x = Ring.inverse (1-x) := by
  have hs : Summable (fun n => ‖coeff n • x^n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _
      (summable_geometric_of_lt_one (norm_nonneg x) h)
    intro n
    rw [norm_smul]
    exact (mul_le_mul (coeff_le n) ((pow_bounds ‖x‖ n).val x
      (show ‖x‖ ≤ ‖x‖ from le_rfl)) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  unfold invSqrtOneSub
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs hs, (geometric_inverse h).2]
  apply tsum_congr
  intro n
  calc
    _ = (∑ p ∈ Finset.antidiagonal n, coeff p.1 * coeff p.2) • x^n := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro p hp
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Finset.mem_antidiagonal.mp hp]
    _ = _ := by rw [coeff_convolution, one_smul]

theorem invSqrtOneSub_star (h : star x = x) : star (invSqrtOneSub x) = invSqrtOneSub x := by
  simp [invSqrtOneSub, tsum_star, star_smul, star_pow, h]

theorem invSqrtOneSub_commute (h : Commute x y) : Commute x (invSqrtOneSub y) :=
  Commute.tsum_right _ (fun n => (h.pow_right n).smul_right (coeff n))

theorem invSqrt_commute (c : ℝ) (h : Commute x y) : Commute x (invSqrt c y) :=
  (invSqrtOneSub_commute ((Commute.one_right x).sub_right (h.smul_right c⁻¹))).smul_right _

theorem invSqrt_star (c : ℝ) (h : star x = x) : star (invSqrt c x) = invSqrt c x := by
  rw [invSqrt, star_smul, star_trivial, invSqrtOneSub_star (by simp [star_smul, h])]

private theorem geom_der (hr : ‖R‖ < 1) :
    HasSum (p₁ R) (1/(1-R)^2) ∧ HasSum (p₂ R) (2/(1-R)^3) := by
  constructor
  · have k : HasSum (fun n => p₁ R (n+1)) (1/(1-R)^2) := by
      apply (hasSum_choose_mul_geometric_of_norm_lt_one 1 hr).congr_fun
      intro n
      simp [p₁]
    simpa [p₁] using (hasSum_nat_add_iff (f := p₁ R) 1).mp k
  · have k : HasSum (fun n => p₂ R (n+2)) (2/(1-R)^3) := by
      rw [show 2/(1-R)^3 = 2*(1/(1-R)^(2+1)) by ring]
      apply ((hasSum_choose_mul_geometric_of_norm_lt_one 2 hr).mul_left 2).congr_fun
      intro n
      simp [p₂, Nat.cast_choose_two]
      ring
    simpa [p₂, Finset.sum_range_succ] using (hasSum_nat_add_iff (f := p₂ R) 2).mp k

theorem invSqrtOneSub_bounds (h₀ : 0 ≤ R) (hr : R < 1) :
    Bounds (invSqrtOneSub : M → M) (disk R) (1-R)⁻¹ (1/(1-R)^2) (2/(1-R)^3) := by
  have h := geom_der (show ‖R‖ < 1 by rwa [Real.norm_of_nonneg h₀])
  obtain ⟨r, hR, hr'⟩ := exists_between hr
  have k := geom_der (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg (h₀.trans hR.le)])
  apply series_bounds coeff (fun _ => 1) coeff_le
  · simpa using hasSum_geometric_of_lt_one h₀ hr
  · simpa using h.1
  · simpa using h.2
  · exact ⟨r, hR, by simpa using k.1.summable⟩

variable {c l U : ℝ}

private theorem scaled (hc : 0 < c) (h : ‖1-c⁻¹ • x‖ < 1) :
    invSqrt c x * invSqrt c x * x = 1 ∧ x * invSqrt c x * invSqrt c x = 1 := by
  have hu := (geometric_inverse h).1
  rw [sub_sub_cancel] at hu
  have e : invSqrt c x * invSqrt c x * x = 1 := by
    rw [invSqrt, smul_mul_assoc, mul_smul_comm, smul_smul, ← mul_inv, ← sq,
      Real.sq_sqrt hc.le, invSqrtOneSub_sq h, sub_sub_cancel, smul_mul_assoc,
      ← mul_smul_comm, Ring.inverse_mul_cancel _ hu]
  exact ⟨e, by rw [(invSqrt_commute c (Commute.refl x)).eq, mul_assoc,
    (invSqrt_commute c (Commute.refl x)).eq, ← mul_assoc, e]⟩

theorem invSqrt_bounds (hc : 0 < c) (h₀ : 0 ≤ R) (hr : R < 1) :
    Bounds (invSqrt c : M → M) {z | ‖1-c⁻¹ • z‖ ≤ R}
      ((Real.sqrt c)⁻¹*(1-R)⁻¹) ((Real.sqrt c)⁻¹*((1/(1-R)^2)*c⁻¹))
      ((Real.sqrt c)⁻¹*(2/(1-R)^3*c⁻¹*c⁻¹)) := by
  let t : Set M := {z | ‖1-c⁻¹ • z‖ ≤ R}
  have h (z : M) := ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul c⁻¹).const_sub (1 : M)
  have ha : Bounds (fun z => 1-c⁻¹ • z) t R c⁻¹ 0 := by
    refine affine_bounds (fun z => ?_) (fun _ hz => hz) (by positivity) ?_ ?_
    · change HasFDerivAt _ (fderiv ℝ (fun z : M => 1-c⁻¹ • id z) 0) z
      rw [(h 0).fderiv]
      exact h z
    · intro z
      change ‖fderiv ℝ (fun z : M => 1-c⁻¹ • id z) 0 z‖ ≤ _
      rw [(h 0).fderiv]
      change ‖-(c⁻¹ • z)‖ ≤ _
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
    · intro z w
      rw [sub_sub_sub_cancel_left, ← smul_sub, norm_smul, norm_sub_rev, Real.norm_of_nonneg (by positivity)]
  have hu := (invSqrtOneSub_bounds h₀ hr).comp ha (fun _ hz => hz)
    (by have := sub_pos.mpr hr; positivity)
  let k := (Real.sqrt c)⁻¹
  have hk : 0 ≤ k := by unfold k; positivity
  have hb : Bounds (fun z : M => k • z) (disk (1-R)⁻¹) (k*(1-R)⁻¹) k 0 := by
    have u (z : M) := (hasFDerivAt_id (𝕜 := ℝ) z).const_smul k
    apply affine_bounds _ _ hk
    · intro z
      change ‖fderiv ℝ (fun z : M => k • id z) 0 z‖ ≤ _
      rw [(u 0).fderiv]
      change ‖k • z‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg hk]
    · intro z w
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hk]
    · intro z
      change HasFDerivAt _ (fderiv ℝ (fun z : M => k • id z) 0) z
      rw [(u 0).fderiv]
      exact u z
    · intro z hz
      rw [norm_smul, Real.norm_of_nonneg hk]
      exact mul_le_mul_of_nonneg_left hz hk
  simpa only [zero_mul, mul_zero, add_zero, zero_add] using
    hb.comp hu (fun z hz => hu.val z hz) le_rfl

theorem differentiableAt_invSqrtOneSub (h : ‖x‖ < 1) :
    DifferentiableAt ℝ invSqrtOneSub x :=
  (invSqrtOneSub_bounds (norm_nonneg x) h).diff x (show ‖x‖ ≤ ‖x‖ from le_rfl)

theorem invSqrt_neighborhood {r : ℝ} (hc : 0 < c)
    (h : ‖1-c⁻¹ • x‖ + c⁻¹*r ≤ R) (hy : ‖y-x‖ ≤ r) : ‖1-c⁻¹ • y‖ ≤ R := by
  rw [show (1 : M)-c⁻¹ • y = (1-c⁻¹ • x) - c⁻¹ • (y-x) by rw [smul_sub]; abel]
  refine (norm_sub_le _ _).trans (le_trans ?_ h)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  gcongr

/- 谱序仅在本命名空间局部使用。正下界 l，选 c = 2U。 -/
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

theorem spectral_disk [Nontrivial M] (hl : 0 < l) (lo : l • (1 : M) ≤ x)
    (hi : x ≤ U • (1 : M)) :
    0 < 2*U ∧ ‖1-(2*U)⁻¹ • x‖ ≤ 1-l/(2*U) ∧ 1-l/(2*U) < 1 := by
  have hlu := (smul_le_smul_iff_of_pos_right (show (0 : M) < 1 from zero_lt_one)).mp
    (lo.trans hi)
  have hU := hl.trans_le hlu
  have hc : 0 < 2*U := by positivity
  have h₁ : (2*U)⁻¹ • x ≤ (1 : M) := by
    have e := smul_le_smul_of_nonneg_left
      (hi.trans (smul_le_smul_of_nonneg_right (show U ≤ 2*U by linarith) zero_le_one))
      (inv_nonneg.mpr hc.le)
    rwa [inv_smul_smul₀ hc.ne'] at e
  refine ⟨hc, ?_, sub_lt_self _ (div_pos hl hc)⟩
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _
    (sub_nonneg.mpr ((div_le_one hc).mpr (by linarith))) (sub_nonneg.mpr h₁),
    Algebra.algebraMap_eq_smul_one, sub_smul, one_smul, div_eq_inv_mul, ← smul_smul]
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left lo (inv_nonneg.mpr hc.le)) _

theorem invSqrt_spec (hl : 0 < l) (lo : l • (1 : M) ≤ x)
    (hi : x ≤ U • (1 : M)) :
    let S := invSqrt (2*U) x
    star S = S ∧ S*x = x*S ∧ S*S*x = 1 ∧ x*S*S = 1 ∧
      DifferentiableAt ℝ (invSqrt (2*U)) x := by
  rcases subsingleton_or_nontrivial M with ht | ht
  ·
    have k : invSqrt (2*U) = (fun _ : M => (0 : M)) := funext fun _ => Subsingleton.elim _ _
    rw [k]
    exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _, Subsingleton.elim _ _,
      Subsingleton.elim _ _, differentiableAt_const _⟩
  obtain ⟨hc,h,h'⟩ := spectral_disk hl lo hi
  have hx : IsSelfAdjoint x := .of_nonneg ((smul_nonneg hl.le zero_le_one).trans lo)
  have e := scaled hc (h.trans_lt h')
  exact ⟨invSqrt_star _ hx, (invSqrt_commute _ (Commute.refl x)).symm.eq, e.1, e.2,
    (invSqrt_bounds hc ((norm_nonneg _).trans h) h').diff x h⟩

theorem positive_inverse (hl : 0 < l) (lo : l • (1 : M) ≤ x) :
    IsUnit x ∧ ‖Ring.inverse x‖ ≤ l⁻¹ := by
  let u : Mˣ := ⟨l • 1, l⁻¹ • 1, by rw [smul_mul_assoc, one_mul, smul_inv_smul₀ hl.ne'],
    by rw [smul_mul_assoc, one_mul, inv_smul_smul₀ hl.ne']⟩
  have hu : (0 : M) ≤ u := smul_nonneg hl.le zero_le_one
  have hx := CStarAlgebra.isUnit_of_le u.isUnit hu lo
  refine ⟨hx, ?_⟩
  obtain ⟨v, rfl⟩ := hx
  rw [Ring.inverse_unit, CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity)
    (CFC.inv_nonneg_of_nonneg v (hu.trans lo)), Algebra.algebraMap_eq_smul_one]
  exact CStarAlgebra.inv_le_inv (a := u) (b := v) hu lo

/-- 级数给出的确是正分支。与连续谱演算的值相同。 -/
theorem invSqrt_cfc (hl : 0 < l) (lo : l • (1 : M) ≤ x) (hi : x ≤ U • (1 : M)) :
    0 ≤ invSqrt (2*U) x ∧ invSqrt (2*U) x = CFC.sqrt (Ring.inverse x) := by
  rcases subsingleton_or_nontrivial M with ht | ht
  · exact ⟨(Subsingleton.elim _ _).le, Subsingleton.elim _ _⟩
  have hc := (spectral_disk hl lo hi).1
  have hv : 0 ≤ 1-(2*U)⁻¹ • x := by
    have k := smul_le_smul_of_nonneg_left
      (hi.trans (smul_le_smul_of_nonneg_right (show U ≤ 2*U by linarith) zero_le_one))
      (inv_nonneg.mpr hc.le)
    rw [inv_smul_smul₀ hc.ne'] at k
    exact sub_nonneg.mpr k
  have hs : 0 ≤ invSqrt (2*U) x :=
    smul_nonneg (by positivity : 0 ≤ (Real.sqrt (2*U))⁻¹)
      (tsum_nonneg (fun n => smul_nonneg (show 0 ≤ coeff n by unfold coeff; positivity)
        (CStarAlgebra.pow_nonneg hv n)))
  have e := left_inv_eq_right_inv (invSqrt_spec hl lo hi).2.2.1
    (Ring.mul_inverse_cancel _ (positive_inverse hl lo).1)
  exact ⟨hs, (CFC.sqrt_unique e hs).symm⟩

theorem Bounds.mono {t : Set M} (hf : Bounds f s a b d) (ht : t ⊆ s) : Bounds f t a b d :=
  ⟨fun z hz => hf.diff z (ht hz), fun z hz => hf.val z (ht hz), fun z hz => hf.der z (ht hz),
    fun z hz w hw => hf.lip z (ht hz) w (ht hw), fun z hz w hw => hf.lipD z (ht hz) w (ht hw)⟩

/-- 显式闭球。中心余量的一半用来控制变化，另一半留给收敛半径。 -/
theorem invSqrt_ball (hc : 0 < c) (h : ‖1-c⁻¹ • x‖ < 1) :
    let r := c*(1-‖1-c⁻¹ • x‖)/2
    let ρ := (1+‖1-c⁻¹ • x‖)/2
    0 < r ∧ ρ < 1 ∧ Bounds (invSqrt c) (closedBall x r)
      ((Real.sqrt c)⁻¹*(1-ρ)⁻¹) ((Real.sqrt c)⁻¹*((1/(1-ρ)^2)*c⁻¹))
      ((Real.sqrt c)⁻¹*(2/(1-ρ)^3*c⁻¹*c⁻¹)) := by
  dsimp only
  have hp := sub_pos.mpr h
  refine ⟨by positivity, by linarith, (invSqrt_bounds hc (by positivity) (by linarith)).mono ?_⟩
  intro z hz
  rw [mem_closedBall, dist_eq_norm] at hz
  exact invSqrt_neighborhood hc (by field_simp; ring_nf; exact le_rfl) hz

/- 矩形公式在同一个 C* 代数中计算。 -/
def rectRightInv (W : M) := star W * Ring.inverse (W*star W)
def kerProj (W : M) := 1 - rectRightInv W * W
def polarIso (c : ℝ) (V : M) := V * invSqrt c (star V * V)

theorem kerProj_spec {W : M} (h : IsUnit (W*star W)) :
    W * rectRightInv W = 1 ∧ Projection (kerProj W) ∧ W * kerProj W = 0 ∧
      ∀ z, W*z = 0 → kerProj W*z = z := by
  have hr : W * rectRightInv W = 1 := by
    rw [rectRightInv, ← mul_assoc, Ring.mul_inverse_cancel _ h]
  have hk : W * kerProj W = 0 := by
    rw [kerProj, mul_sub, mul_one, ← mul_assoc, hr, one_mul, sub_self]
  have hz (z : M) (h : W*z = 0) : kerProj W*z = z := by
    rw [kerProj, sub_mul, one_mul, mul_assoc, h, mul_zero, sub_zero]
  refine ⟨hr, ⟨hz _ hk, ?_⟩, hk, hz⟩
  have hi : star (Ring.inverse (W*star W)) = Ring.inverse (W*star W) := by
    apply left_inv_eq_right_inv _ (Ring.mul_inverse_cancel _ h)
    simpa only [star_mul, star_star, star_one] using congrArg star (Ring.mul_inverse_cancel _ h)
  rw [kerProj, rectRightInv, star_sub, star_one, star_mul, star_mul, star_star, hi, mul_assoc]

theorem kerProj_positive {W : M} (hl : 0 < l) (lo : l • (1 : M) ≤ W*star W) :
    W * rectRightInv W = 1 ∧ Projection (kerProj W) ∧ W * kerProj W = 0 ∧
      ∀ z, W*z = 0 → kerProj W*z = z :=
  kerProj_spec (positive_inverse hl lo).1

theorem gram_sub_le (x y : M) :
    ‖x*star x - y*star y‖ ≤ (‖x‖+‖y‖)*‖x-y‖ := by
  have h : ‖star x - star y‖ ≤ ‖x-y‖ := by rw [← star_sub, norm_star]
  exact (prod_sub (le_refl ‖x‖) (norm_star y).le (le_refl ‖x-y‖) h).trans_eq (by ring)

theorem gram_stable (lo : l • (1 : M) ≤ x*star x)
    (h : (‖y‖+‖x‖)*‖y-x‖ ≤ l/2) : (l/2) • (1 : M) ≤ y*star y := by
  have hs := ((IsSelfAdjoint.mul_star_self x).sub
    (IsSelfAdjoint.mul_star_self y)).le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one, norm_sub_rev] at hs
  have e := hs.trans (smul_le_smul_of_nonneg_right ((gram_sub_le y x).trans h) zero_le_one)
  apply le_trans _ (sub_le_comm.mp e)
  rw [le_sub_iff_add_le, ← add_smul, add_halves]
  exact lo

private theorem one_sub_bounds (hf : Bounds f s a b d) :
    Bounds (fun z => 1-f z) s (1+a) b d := by
  have eqn (z) (hz : z ∈ s) := ((hf.diff z hz).hasFDerivAt.const_sub (1 : M)).fderiv
  refine ⟨fun z hz => ((hf.diff z hz).hasFDerivAt.const_sub (1 : M)).differentiableAt,
    fun z hz => (norm_sub_le _ _).trans (add_le_add one_bound (hf.val z hz)), ?_, ?_, ?_⟩
  · intro z hz
    rw [eqn z hz, norm_neg]
    exact hf.der z hz
  · intro z hz w hw
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact hf.lip z hz w hw
  · intro z hz w hw
    rw [eqn z hz, eqn w hw, neg_sub_neg, norm_sub_rev]
    exact hf.lipD z hz w hw

/-- 下界 l 和输入范数上界 R 足以统一控制核投影及一阶导数的变化。 -/
theorem kerProj_bounds (hl : 0 < l) (lo : ∀ z ∈ s, l • (1 : M) ≤ z*star z)
    (hr : ∀ z ∈ s, ‖z‖ ≤ R) :
    Bounds kerProj s (1+l⁻¹*R^2) (2*l⁻¹*R+2*(l⁻¹)^2*R^3)
      (2*l⁻¹+10*(l⁻¹)^2*R^2+8*(l⁻¹)^3*R^4) := by
  have hi : Bounds (fun z : M => z) s R 1 0 :=
    linear_bounds (ContinuousLinearMap.id ℝ M) hr (fun _ => le_rfl)
  have hs : Bounds (star : M → M) s R 1 0 :=
    linear_bounds (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap hr (fun z => (norm_star z).le)
  have hg := hi.mul hs
  have hu := inverse_bounds (s := {z : M | l • (1 : M) ≤ z})
    (fun _ hz => positive_inverse hl hz)
  have k := hu.comp hg (fun z hz => lo z hz) (by positivity)
  convert one_sub_bounds ((hs.mul k).mul hi) using 1 <;> ring

/-- 闭球半径 r 只需满足一个标量二次不等式。 -/
theorem kerProj_neighborhood {r : ℝ} (hl : 0 < l) (lo : l • (1 : M) ≤ x*star x)
    (h : (2*‖x‖+r)*r ≤ l/2) :
    let q := (l/2)⁻¹
    let N := ‖x‖+r
    (∀ y ∈ closedBall x r, (l/2) • (1 : M) ≤ y*star y) ∧
    Bounds kerProj (closedBall x r) (1+q*N^2) (2*q*N+2*q^2*N^3)
      (2*q+10*q^2*N^2+8*q^3*N^4) := by
  have b (z) (hz : z ∈ closedBall x r) : ‖z‖ ≤ ‖x‖+r := by
    rw [mem_closedBall, dist_eq_norm] at hz
    linarith only [norm_sub_norm_le z x, hz]
  have k (z) (hz : z ∈ closedBall x r) : (l/2) • (1 : M) ≤ z*star z := by
    have e := b z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    apply gram_stable lo
    refine le_trans ?_ h
    exact mul_le_mul (by linarith only [e]) hz (norm_nonneg _)
      (by linarith only [norm_nonneg z, norm_nonneg x, e])
  exact ⟨k, kerProj_bounds (half_pos hl) k b⟩

theorem polarIso_spec {V : M} (hl : 0 < l)
    (lo : l • (1 : M) ≤ star V * V) (hi : star V * V ≤ U • (1 : M)) :
    let Y := polarIso (2*U) V
    star Y * Y = 1 ∧ Y * star Y = V * Ring.inverse (star V * V) * star V := by
  obtain ⟨hs,hm,he,_,_⟩ := invSqrt_spec hl lo hi
  have eqn := left_inv_eq_right_inv he (Ring.mul_inverse_cancel _ (positive_inverse hl lo).1)
  dsimp only [polarIso]
  rw [star_mul, hs]
  constructor
  · rw [mul_assoc, ← mul_assoc (star V), ← hm, ← mul_assoc, he]
  · rw [← mul_assoc, mul_assoc V, eqn]

theorem polarIso_positive {V : M} (hl : 0 < l)
    (lo : l • (1 : M) ≤ star V * V) :
    let Y := polarIso (2*‖V‖^2) V
    star Y * Y = 1 ∧ Y * star Y = V * Ring.inverse (star V * V) * star V :=
  polarIso_spec hl lo (by rw [← Algebra.algebraMap_eq_smul_one]; exact CStarAlgebra.star_mul_le_algebraMap_norm_sq)

theorem kerProj_radius (x : M) (hl : 0 < l) :
    let r := min 1 (l/(2*(2*‖x‖+1)))
    0 < r ∧ (2*‖x‖+r)*r ≤ l/2 := by
  let r := min 1 (l/(2*(2*‖x‖+1)))
  have hp : 0 < r := by unfold r; positivity
  refine ⟨hp, le_trans (mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (show r ≤ 1 from min_le_left _ _)) hp.le) ?_⟩
  have he := (le_div_iff₀ (by positivity : 0 < 2*(2*‖x‖+1))).mp
    (show r ≤ l/(2*(2*‖x‖+1)) from min_le_right _ _)
  change (2*‖x‖+1)*r ≤ _
  linarith only [he]

section Banach
variable {E : Type u} {G : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  {L L' : E →L[ℝ] G} {S : G →L[ℝ] E}

/-- 只需 G 完备。这里及下式的范数都是真实的算子范数。 -/
theorem rightInv_perturb_bound (h : L.comp S = ContinuousLinearMap.id ℝ G)
    (he : ‖(L'-L).comp S‖ ≤ R) (hr : R < 1) :
    IsUnit (L'.comp S) ∧
      let S' := S.comp (Ring.inverse (L'.comp S))
      L'.comp S' = ContinuousLinearMap.id ℝ G ∧ ‖S'‖ ≤ (1-R)⁻¹*‖S‖ := by
  rw [ContinuousLinearMap.sub_comp, h, norm_sub_rev] at he
  obtain ⟨hu,hb⟩ := geo_bound (T := L'.comp S) ContinuousLinearMap.norm_id_le he hr
  refine ⟨hu, Ring.mul_inverse_cancel _ hu, ?_⟩
  exact (S.opNorm_comp_le _).trans (by rw [mul_comm]; gcongr)

theorem rightInv_perturb_lt (h : L.comp S = ContinuousLinearMap.id ℝ G)
    (he : ‖(L'-L).comp S‖ < 1) :
    IsUnit (L'.comp S) ∧
      let S' := S.comp (Ring.inverse (L'.comp S))
      L'.comp S' = ContinuousLinearMap.id ℝ G ∧ ‖S'‖ ≤ (1-‖(L'-L).comp S‖)⁻¹*‖S‖ :=
  rightInv_perturb_bound h le_rfl he

theorem rightInv_perturb (h : L.comp S = ContinuousLinearMap.id ℝ G)
    (he : ‖(L'-L).comp S‖ ≤ 1/2) :
    IsUnit (L'.comp S) ∧
      let S' := S.comp (Ring.inverse (L'.comp S))
      L'.comp S' = ContinuousLinearMap.id ℝ G ∧ ‖S'‖ ≤ 2*‖S‖ := by
  simpa only [show (1-1/2 : ℝ)⁻¹ = 2 by norm_num] using rightInv_perturb_bound h he (by norm_num)

end Banach

/- §5.6. Q 是固定基点，P 是移动变量。开球条件用 C* 范数。 -/
variable {Q P : M}

def linkOp (Q P : M) := P*Q + (1-P)*(1-Q)
def transport (Q P : M) := linkOp Q P * invSqrtOneSub ((P-Q)^2)

private theorem link_sides (hq : Projection Q) (hp : Projection P) :
    linkOp Q P * Q = P*Q ∧ P * linkOp Q P = P*Q := by
  unfold linkOp
  constructor
  · rw [add_mul, mul_assoc, hq.sq, mul_assoc, sub_mul (1 : M) Q Q, one_mul, hq.sq, sub_self, mul_zero, add_zero]
  · rw [mul_add, ← mul_assoc, hp.sq, ← mul_assoc, mul_sub P 1 P, mul_one, hp.sq, sub_self, zero_mul, add_zero]

private theorem link_star (hq : Projection Q) (hp : Projection P) :
    star (linkOp Q P) = linkOp P Q := by
  simp only [linkOp, star_add, star_mul, star_sub, star_one, hp.sa, hq.sa]

private theorem link_prod (hq : Projection Q) (hp : Projection P) :
    linkOp P Q * linkOp Q P = 1-(P-Q)^2 := by
  have e := (link_sides hq hp).2
  have u : (1-P)*linkOp Q P = (1-P)*(1-Q) := by
    rw [sub_mul, one_mul, e, linkOp, add_sub_cancel_left]
  change (Q*P+(1-Q)*(1-P))*linkOp Q P = _
  rw [add_mul, mul_assoc, e, mul_assoc (1-Q), u]
  simp only [sq, sub_mul, mul_sub, one_mul, mul_one, hp.sq, hq.sq]
  noncomm_ring

theorem link_spec (hq : Projection Q) (hp : Projection P) :
    let L := linkOp Q P
    L*Q = P*L ∧ star L*L = 1-(P-Q)^2 ∧ L*star L = 1-(P-Q)^2 ∧
      star L*L*Q = Q*(star L*L) := by
  have e := (link_sides hq hp).1.trans (link_sides hq hp).2.symm
  have f := (link_sides hp hq).1.trans (link_sides hp hq).2.symm
  dsimp only
  rw [link_star hq hp]
  refine ⟨e, link_prod hq hp, ?_, ?_⟩
  · rw [link_prod hp hq, ← neg_sub P Q, neg_sq]
  · rw [mul_assoc, e, ← mul_assoc, f, mul_assoc]

theorem gap_sq (h : ‖P-Q‖ < 1) : ‖(P-Q)^2‖ ≤ ‖P-Q‖^2 ∧ ‖P-Q‖^2 < 1 :=
  ⟨by rw [sq, sq]; exact norm_mul_le _ _, pow_lt_one₀ (norm_nonneg _) h (by decide)⟩

theorem link_lower (hq : Projection Q) (hp : Projection P) (h : ‖P-Q‖ < 1) :
    0 < 1-‖P-Q‖^2 ∧ (1-‖P-Q‖^2) • (1 : M) ≤ star (linkOp Q P)*linkOp Q P := by
  have hs : IsSelfAdjoint ((P-Q)^2) := by simp [IsSelfAdjoint, star_pow, hp.sa, hq.sa]
  have e := hs.le_algebraMap_norm_self
  rw [Algebra.algebraMap_eq_smul_one] at e
  rw [(link_spec hq hp).2.1, sub_smul, one_smul]
  exact ⟨sub_pos.mpr (gap_sq h).2, sub_le_sub_left
    (e.trans (smul_le_smul_of_nonneg_right (gap_sq h).1 zero_le_one)) _⟩

theorem transport_spec (hq : Projection Q) (hp : Projection P) (h : ‖P-Q‖ < 1) :
    let W := transport Q P
    star W * W = 1 ∧ W * star W = 1 ∧ W*Q*star W = P := by
  let L := linkOp Q P
  let V := (P-Q)^2
  let S := invSqrtOneSub V
  obtain ⟨he,ha,hb,hq'⟩ := link_spec hq hp
  have hv : ‖V‖ < 1 := (gap_sq h).1.trans_lt (gap_sq h).2
  have hs : star S = S := invSqrtOneSub_star (by simp [V, star_pow, hp.sa, hq.sa])
  have hc : Commute L (1-V) := by
    change L * (1-(P-Q)^2) = (1-(P-Q)^2)*L
    rw [← ha, ← mul_assoc, hb, ha]
  have hqv : Commute Q (1-V) := by
    change Q * (1-(P-Q)^2) = (1-(P-Q)^2)*Q
    rw [← ha, hq']
  have conv (z : M) (hz : Commute z (1-V)) : Commute z S := by
    apply invSqrtOneSub_commute
    simpa only [sub_sub_cancel] using (Commute.one_right z).sub_right hz
  have hi : (1-V)* (S*S) = 1 := by
    rw [show S*S = Ring.inverse (1-V) from invSqrtOneSub_sq hv]
    exact Ring.mul_inverse_cancel _ (geometric_inverse hv).1
  have hSS : Commute S (1-V) :=
    ((Commute.one_right V).sub_right (Commute.refl V) |>.symm |>
      invSqrtOneSub_commute).symm
  have hw : L*S*star (L*S) = 1 := by
    have hst : S * star L = star L * S := by
      simpa only [star_mul, hs] using congrArg star (conv L hc).eq
    rw [star_mul, hs, hst, (conv L hc).eq, mul_assoc, ← mul_assoc L, hb]
    change S * ((1-V)*S) = 1
    rw [← mul_assoc, hSS.eq, mul_assoc, hi]
  change star (L*S)*(L*S) = 1 ∧ L*S*star (L*S) = 1 ∧ L*S*Q*star (L*S) = P
  refine ⟨?_, hw, ?_⟩
  · rw [star_mul, hs, mul_assoc, ← mul_assoc (star L), ha]
    change S * ((1-V)*S) = 1
    rw [← mul_assoc, hSS.eq, mul_assoc, hi]
  · rw [mul_assoc L S Q, ← (conv Q hqv).eq, ← mul_assoc, he, mul_assoc P, mul_assoc P, hw, mul_one]

theorem transport_self (hq : Projection Q) : transport Q Q = 1 := by
  have e : invSqrtOneSub (0 : M) = 1 := by
    rw [invSqrtOneSub, tsum_eq_single 0]
    · simp [coeff, Nat.centralBinom_zero]
    · intro n hn
      rw [zero_pow hn, smul_zero]
  rw [transport, sub_self, zero_pow (by decide : 2 ≠ 0), e, mul_one,
    linkOp, hq.sq, sub_mul, one_mul, mul_sub, mul_one, hq.sq, sub_self, sub_zero, add_sub_cancel]

theorem transport_comp (hq : Projection Q) (hp : Projection P) (h : ‖P-Q‖ < 1) (X : M) :
    comp P X = 0 ↔ comp Q (star (transport Q P)*X*transport Q P) = 0 := by
  let W := transport Q P
  obtain ⟨hu,hv,he⟩ := transport_spec hq hp h
  have eqn : comp P X = W * comp Q (star W*X*W) * star W := by
    unfold comp
    rw [← he]
    simp only [W, mul_assoc]
  rw [eqn]
  constructor
  · intro k
    have e := congrArg (fun z => star W*z*W) k
    dsimp only at e
    change star W*(W * comp Q (star W*X*W) * star W)*W = _ at e
    rw [← mul_assoc, ← mul_assoc, show star W * W = 1 from hu, one_mul, mul_assoc,
      show star W * W = 1 from hu, mul_one, mul_zero, zero_mul] at e
    exact e
  · intro k
    change comp Q (star W*X*W) = 0 at k
    rw [k, mul_zero, zero_mul]

theorem differentiableAt_transport (h : ‖P-Q‖ < 1) :
    DifferentiableAt ℝ (transport Q) P := by
  have i := differentiableAt_id (𝕜 := ℝ) (x := P)
  have l : DifferentiableAt ℝ (linkOp Q) P :=
    (i.mul (differentiableAt_const Q)).add ((i.const_sub 1).mul (differentiableAt_const (1-Q)))
  have e := differentiableAt_invSqrtOneSub ((gap_sq h).1.trans_lt (gap_sq h).2)
  have k : DifferentiableAt ℝ (fun z => invSqrtOneSub ((z-Q)^2)) P :=
    e.comp (f := fun z => (z-Q)^2) P ((i.sub_const Q).pow 2)
  exact l.mul k

theorem transport_ball (Q : M) (hr : R < 1) :
    ∀ P ∈ closedBall Q R, DifferentiableAt ℝ (transport Q) P := by
  intro P h
  rw [mem_closedBall, dist_eq_norm] at h
  exact differentiableAt_transport (h.trans_lt hr)

/-- 仅消去外侧坐标的导数，B 内部的移动项全部保留。 -/
theorem hasFDerivAt_zero_basepoint {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U B V : E → M} {U' B' V' : E →L[ℝ] M} {z : E}
    (hu : HasFDerivAt U U' z) (hb : HasFDerivAt B B' z) (hv : HasFDerivAt V V' z)
    (hz : B z = 0) :
    HasFDerivAt (fun t => star (U t)*B t*V t)
      ((ContinuousLinearMap.mulLeftRight ℝ M (star (U z)) (V z)).comp B') z := by
  have k := (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap.hasFDerivAt.comp z hu
  convert (k.mul' hb).mul' hv using 1
  ext h
  change star (U z)*B' h*V z = star (U z)*B z*V' h +
    (star (U z)*B' h+star (U' h)*B z)*V z
  simp [hz]

/-- U15 的全部公开证明，四组命题独立量化，可逐项调用。 -/
theorem result :
    ((type_of% (@Bounds.mul.{u})) ∧
     (type_of% (@pow_bounds.{u})) ∧
     (type_of% (@powD_apply.{u})) ∧
     (type_of% (@hasFDerivAt_pow.{u})) ∧
     (type_of% (@expOp_unitary.{u})) ∧
     (type_of% (@expOp_bounds.{u})) ∧
     (type_of% (@differentiable_expOp.{u})) ∧
     (type_of% (@hasFDerivAt_conjExp_zero.{u})) ∧
     (type_of% (@Bounds.comp.{u})) ∧
     (type_of% (@conjExp_bounds.{u}))) ∧
    ((type_of% (@geometric_inverse.{u})) ∧
     (type_of% (@hasFDerivAt_inverse.{u})) ∧
     (type_of% (@inverse_apply.{u})) ∧
     (type_of% (@inverse_bounds.{u})) ∧
     (type_of% (@inverse_ball_bounds.{u})) ∧
     (type_of% (@coeff_convolution)) ∧
     (type_of% (@invSqrtOneSub_sq.{u})) ∧
     (type_of% (@invSqrtOneSub_star.{u})) ∧
     (type_of% (@invSqrtOneSub_commute.{u})) ∧
     (type_of% (@invSqrt_commute.{u})) ∧
     (type_of% (@invSqrt_star.{u})) ∧
     (type_of% (@invSqrtOneSub_bounds.{u})) ∧
     (type_of% (@invSqrt_bounds.{u})) ∧
     (type_of% (@differentiableAt_invSqrtOneSub.{u})) ∧
     (type_of% (@invSqrt_neighborhood.{u})) ∧
     (type_of% (@spectral_disk.{u})) ∧
     (type_of% (@invSqrt_spec.{u})) ∧
     (type_of% (@positive_inverse.{u})) ∧
     (type_of% (@invSqrt_cfc.{u})) ∧
     (type_of% (@Bounds.mono.{u})) ∧
     (type_of% (@invSqrt_ball.{u}))) ∧
    ((type_of% (@kerProj_spec.{u})) ∧
     (type_of% (@kerProj_positive.{u})) ∧
     (type_of% (@gram_sub_le.{u})) ∧
     (type_of% (@gram_stable.{u})) ∧
     (type_of% (@kerProj_bounds.{u})) ∧
     (type_of% (@kerProj_neighborhood.{u})) ∧
     (type_of% (@polarIso_spec.{u})) ∧
     (type_of% (@polarIso_positive.{u})) ∧
     (type_of% (@kerProj_radius.{u})) ∧
     (type_of% (@rightInv_perturb_bound.{u,v})) ∧
     (type_of% (@rightInv_perturb_lt.{u,v})) ∧
     (type_of% (@rightInv_perturb.{u,v}))) ∧
    ((type_of% (@link_spec.{u})) ∧
     (type_of% (@gap_sq.{u})) ∧
     (type_of% (@link_lower.{u})) ∧
     (type_of% (@transport_spec.{u})) ∧
     (type_of% (@transport_self.{u})) ∧
     (type_of% (@transport_comp.{u})) ∧
     (type_of% (@differentiableAt_transport.{u})) ∧
     (type_of% (@transport_ball.{u})) ∧
     (type_of% (@hasFDerivAt_zero_basepoint.{u,v}))) :=
  ⟨⟨@Bounds.mul, @pow_bounds, @powD_apply,
      @hasFDerivAt_pow, @expOp_unitary, @expOp_bounds,
      @differentiable_expOp, @hasFDerivAt_conjExp_zero, @Bounds.comp,
      @conjExp_bounds⟩,
    ⟨@geometric_inverse, @hasFDerivAt_inverse, @inverse_apply,
      @inverse_bounds, @inverse_ball_bounds, @coeff_convolution,
      @invSqrtOneSub_sq, @invSqrtOneSub_star, @invSqrtOneSub_commute,
      @invSqrt_commute, @invSqrt_star, @invSqrtOneSub_bounds,
      @invSqrt_bounds, @differentiableAt_invSqrtOneSub, @invSqrt_neighborhood,
      @spectral_disk, @invSqrt_spec, @positive_inverse,
      @invSqrt_cfc, @Bounds.mono, @invSqrt_ball⟩,
    ⟨@kerProj_spec, @kerProj_positive, @gram_sub_le,
      @gram_stable, @kerProj_bounds, @kerProj_neighborhood,
      @polarIso_spec, @polarIso_positive, @kerProj_radius,
      @rightInv_perturb_bound, @rightInv_perturb_lt, @rightInv_perturb⟩,
    ⟨@link_spec, @gap_sq, @link_lower,
      @transport_spec, @transport_self, @transport_comp,
      @differentiableAt_transport, @transport_ball, @hasFDerivAt_zero_basepoint⟩⟩

end Compression.Work.U15
end
