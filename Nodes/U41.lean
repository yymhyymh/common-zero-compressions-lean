import Approved
import Nodes.U18
import Nodes.U19

/-! U41 · §12.2–12.3. 四格箭头、偏置的连续性与角内函数演算。 -/
open Compression Compression.Library Matrix
namespace Compression.Work.U41
open U18
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

abbrev Vec := Fin 3 → ℝ
abbrev Mat (R : Type*) := Matrix (Fin 4) (Fin 4) R

def xVec (l r : ℝ) : Fin 4 → ℝ := ![-r, -l, l, r]
def aVal (l r : ℝ) : ℝ := Real.sqrt ((l ^ 2 + r ^ 2) / 2)
def yVec (l r : ℝ) : Vec := ![-aVal l r, 0, aVal l r]
def gap (l r : ℝ) : ℝ := min (r - aVal l r) (min (aVal l r - l) l)
def yPert (l r : ℝ) (d : Vec) : Vec := fun j => yVec l r j + d j
def O_pert (l r : ℝ) (d : Vec) : Mat ℝ := arrowOrthogonal (xVec l r) (yPert l r d)
def T_pert (l r : ℝ) (d : Vec) : Mat ℝ :=
  arrowMatrix (yPert l r d) (arrowCoupling (xVec l r) (yPert l r d))
    (arrowLast (xVec l r) (yPert l r d))
def O_star (l r : ℝ) : Mat ℝ := arrowOrthogonal (xVec l r) (yVec l r)
def T_star (l r : ℝ) : Mat ℝ :=
  arrowMatrix (yVec l r) (arrowCoupling (xVec l r) (yVec l r)) (arrowLast (xVec l r) (yVec l r))

variable {l r : ℝ} {d : Vec}

@[simp] theorem yPert_zero (l r : ℝ) : yPert l r 0 = yVec l r := by
  ext i
  simp [yPert]
@[simp] theorem O_pert_zero (l r : ℝ) : O_pert l r 0 = O_star l r := by
  simp [O_pert, O_star]
@[simp] theorem T_pert_zero (l r : ℝ) : T_pert l r 0 = T_star l r := by
  simp [T_pert, T_star]

theorem aVal_sq (l r : ℝ) : aVal l r ^ 2 = (l ^ 2 + r ^ 2) / 2 :=
  Real.sq_sqrt (by positivity)

theorem aVal_bounds (hl : 0 < l) (hr : l < r) : l < aVal l r ∧ aVal l r < r := by
  have h : l ^ 2 < r ^ 2 := by nlinarith
  have ha : 0 ≤ aVal l r := Real.sqrt_nonneg _
  constructor <;> nlinarith [aVal_sq l r]

theorem gap_pos (hl : 0 < l) (hr : l < r) : 0 < gap l r := by
  obtain ⟨h₁,h₂⟩ := aVal_bounds hl hr
  exact lt_min (sub_pos.mpr h₂) (lt_min (sub_pos.mpr h₁) hl)

theorem pert_interlace (hd : ∀ j, |d j| < gap l r) :
    StrictInterlace (xVec l r) (yPert l r d) := by
  intro i
  have h := hd i
  simp only [gap, lt_min_iff, abs_lt] at h
  fin_cases i <;> norm_num [xVec, yPert, yVec, Fin.castSucc, Fin.castAdd, Fin.castLE, Fin.succ] at * <;>
    constructor <;> linarith

theorem strictInterlace (hl : 0 < l) (hr : l < r) :
    StrictInterlace (xVec l r) (yVec l r) := by
  simpa using pert_interlace (l := l) (r := r) (d := 0) (fun _ => by simpa using gap_pos hl hr)

open Polynomial in
theorem derivative_eval (l r t : ℝ) :
    (rootPoly (xVec l r)).derivative.eval t = 4 * t * (t ^ 2 - aVal l r ^ 2) := by
  simp only [rootPoly, Fin.prod_univ_four, derivative_mul, derivative_X_sub_C,
    eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_one, aVal_sq]
  simp [xVec]
  ring

theorem derivative_root (l r : ℝ) (j : Fin 3) :
    (rootPoly (xVec l r)).derivative.eval (yVec l r j) = 0 := by
  rw [derivative_eval]
  fin_cases j <;> simp [yVec]

theorem derivative_zero_iff (hl : 0 < l) (hr : l < r) (t : ℝ) :
    (rootPoly (xVec l r)).derivative.eval t = 0 ↔ ∃ j, t = yVec l r j := by
  rw [derivative_factor (strictInterlace hl hr) (derivative_root l r),
    Polynomial.eval_mul, Polynomial.eval_C, rootPoly_eval]
  norm_num [Finset.prod_eq_zero_iff, sub_eq_zero]

/-- Rolle 给出的每个根都在指定的开间隙，故与显式三元组逐项相同。 -/
theorem equal_weight (hl : 0 < l) (hr : l < r) :
    ArrowSpec (xVec l r) (yVec l r) ∧ EqualWeightSpec (xVec l r) (yVec l r) := by
  have hi := strictInterlace hl hr
  obtain ⟨z,hz,hA,hE⟩ := equal_weight_arrow hi.monoX
  have heq : z = yVec l r := by
    funext i
    have hroot : (rootPoly (xVec l r)).derivative.eval (z i) = 0 := by
      rw [hE.1, Polynomial.eval_mul, rootPoly_eval,
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (z i)), mul_zero]
    obtain ⟨j,hj⟩ := (derivative_zero_iff hl hr _).mp hroot
    rcases lt_trichotomy i j with h | h | h
    · exact False.elim (not_le.mpr (hz i).2 (hj.symm ▸
        ((hi.monoX.monotone (show i.succ ≤ j.castSucc from h)).trans (hi j).1.le)))
    · exact h ▸ hj
    · have ht := (hi j).2.trans_le (hi.monoX.monotone (show j.succ ≤ i.castSucc from h))
      exact False.elim (not_le.mpr (hz i).1 (hj.symm ▸ ht.le))
  exact heq ▸ And.intro hA hE

theorem last_half (hl : 0 < l) (hr : l < r) (i : Fin 4) : O_star l r i 3 = 1 / 2 := by
  have h := (equal_weight hl hr).2.2.2.2.1 i
  rw [show Real.sqrt ((↑(3 : ℕ) : ℝ) + 1) = 2 by
        rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num] at h
  exact h

theorem O_pert_zero_last (hl : 0 < l) (hr : l < r) (i : Fin 4) :
    O_pert l r 0 i 3 = 1 / 2 := by rw [O_pert_zero, last_half hl hr]

theorem xVec_rev (l r : ℝ) (k : Fin 4) : xVec l r k.rev = -xVec l r k := by
  fin_cases k <;> norm_num [Fin.rev, xVec]

def ScalarSpec (x : Fin 4 → ℝ) (y : Vec) (O T : Mat ℝ) : Prop :=
  Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ Oᵀ * diagonal x * O = T ∧
  T.submatrix Fin.castSucc Fin.castSucc = diagonal y ∧ T 3 3 = 0 ∧
  ∀ j : Fin 3, 0 < T j.castSucc 3

theorem pert_spec (hd : ∀ j, |d j| < gap l r) (hs : d 0 + d 1 + d 2 = 0) :
    ScalarSpec (xVec l r) (yPert l r d) (O_pert l r d) (T_pert l r d) := by
  have hi := pert_interlace hd
  refine ⟨arrowOrthogonal_transpose_mul hi, arrowOrthogonal_mul_transpose hi,
    arrowOrthogonal_conj hi, ?_, ?_, ?_⟩
  · ext i j
    exact arrowMatrix_top _ _ _ i j
  · change arrowMatrix _ _ _ (Fin.last 3) (Fin.last 3) = _
    rw [arrowMatrix_end]
    simp [arrowLast, Fin.sum_univ_four, Fin.sum_univ_three, xVec, yPert, yVec]
    linarith
  · intro j
    change 0 < arrowMatrix _ _ _ j.castSucc (Fin.last 3)
    rw [arrowMatrix_col]
    exact arrowCoupling_pos hi j

theorem base_spec (hl : 0 < l) (hr : l < r) :
    ScalarSpec (xVec l r) (yVec l r) (O_star l r) (T_star l r) ∧
    (∀ i, O_star l r i 3 = 1 / 2) ∧ T_star l r 0 3 = T_star l r 2 3 := by
  refine ⟨?_, last_half hl hr, ?_⟩
  · simpa using pert_spec (l := l) (r := r) (d := 0)
      (fun _ => by simpa using gap_pos hl hr) (by simp)
  · have h := ((equal_weight hl hr).2.2.2.2.2 (xVec_rev l r)).2.2.1 0
    have hc (j : Fin 3) : T_star l r j.castSucc 3 = arrowCoupling (xVec l r) (yVec l r) j :=
      arrowMatrix_col _ _ _ _
    exact (hc 0).trans (h.symm.trans (hc 2).symm)


/-! ### 第 86 页的统一标量邻域。连续性无需零和条件。 -/

private theorem contY (l r : ℝ) (i : Fin 3) :
    Continuous (fun d => yPert l r d i) :=
  continuous_const.add (continuous_apply i)

private theorem contG (hd : ∀ j, |d j| < gap l r) (i : Fin 3) :
    ContinuousAt (fun b => arrowCoupling (xVec l r) (yPert l r b) i) d := by
  unfold arrowCoupling arrowCouplingSq
  apply ContinuousAt.sqrt
  apply ContinuousAt.div
  · apply ContinuousAt.neg
    exact (continuous_finset_prod _ fun k _ =>
      (contY l r i).sub (continuous_const (y := xVec l r k))).continuousAt
  · exact (continuous_finset_prod _ fun j _ =>
      (contY l r i).sub (contY l r j)).continuousAt
  · exact Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr ((pert_interlace hd).monoY.injective.ne (Finset.ne_of_mem_erase hj).symm)

private theorem contV (hd : ∀ j, |d j| < gap l r) (i k : Fin 4) :
    ContinuousAt (fun b => arrowVector (xVec l r) (yPert l r b) i k) d := by
  induction k using Fin.lastCases with
  | last => simp only [arrowVector, Fin.lastCases_last]; exact continuousAt_const
  | cast j =>
    simp only [arrowVector, Fin.lastCases_castSucc]
    exact (contG hd j).div (continuousAt_const.sub (contY l r j).continuousAt)
      (sub_ne_zero.mpr ((pert_interlace hd).ne i j))

theorem O_entry_continuousAt (hd : ∀ j, |d j| < gap l r) (i k : Fin 4) :
    ContinuousAt (fun b => O_pert l r b i k) d := by
  simp only [O_pert, arrowOrthogonal, of_apply]
  apply (contV hd i k).div
  · unfold arrowNorm
    apply ContinuousAt.sqrt
    exact tendsto_finset_sum _ fun j _ => ((contV hd i j).pow 2).tendsto
  · apply ne_of_gt
    apply Real.sqrt_pos.mpr
    rw [Fin.sum_univ_castSucc]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (by simp only [arrowVector, Fin.lastCases_last, one_pow, zero_lt_one])

theorem O_continuousAt (hd : ∀ j, |d j| < gap l r) :
    ContinuousAt (O_pert l r) d := by
  change ContinuousAt (fun b i k => O_pert l r b i k) d
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr (O_entry_continuousAt hd i)

theorem T_entry_continuousAt (hd : ∀ j, |d j| < gap l r) (i k : Fin 4) :
    ContinuousAt (fun b => T_pert l r b i k) d := by
  induction i using Fin.lastCases <;> induction k using Fin.lastCases <;> simp only
    [T_pert, arrowMatrix_top, arrowMatrix_col, arrowMatrix_row, arrowMatrix_end]
  · unfold arrowLast
    exact (continuous_const.sub (continuous_finset_sum _ fun j _ => contY l r j)).continuousAt
  · exact contG hd _
  · exact contG hd _
  · rename_i j k
    by_cases h : j = k
    · subst k
      simp only [diagonal_apply_eq]
      exact (contY l r j).continuousAt
    · simp only [diagonal_apply_ne _ h]
      exact continuousAt_const

theorem T_continuousAt (hd : ∀ j, |d j| < gap l r) :
    ContinuousAt (T_pert l r) d := by
  change ContinuousAt (fun b i k => T_pert l r b i k) d
  exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr (T_entry_continuousAt hd i)

def domain (l r : ℝ) : Set Vec :=
  {d | (∀ j, |d j| < gap l r) ∧ d 0 + d 1 + d 2 = 0}

theorem pert_continuous (l r : ℝ) :
    ContinuousOn (O_pert l r) (domain l r) ∧ ContinuousOn (T_pert l r) (domain l r) :=
  ⟨fun _ h => (O_continuousAt h.1).continuousWithinAt,
   fun _ h => (T_continuousAt h.1).continuousWithinAt⟩

/-- 显式采用欧氏空间的算子范数，不引入全局矩阵范数实例。 -/
def asOperator : Mat ℝ ≃ₗ[ℝ] (EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) :=
  Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap

local instance : Norm (Mat ℝ) := ⟨fun A => ‖asOperator A‖⟩

open Filter Topology

private theorem small_matrix {f : Vec → Mat ℝ} (hf : ContinuousAt f 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ d in 𝓝 0, ‖f d - f 0‖ < ε := by
  have hc : ContinuousAt (fun d => ‖asOperator (f d - f 0)‖) 0 :=
    (asOperator.toLinearMap.continuous_of_finiteDimensional.continuousAt.comp
      (hf.sub continuousAt_const)).norm
  exact hc.eventually_lt continuousAt_const (by simpa using hε)

def Near (l r ε : ℝ) (d : Vec) : Prop :=
  ‖O_pert l r d - O_star l r‖ < ε ∧ ‖T_pert l r d - T_star l r‖ < ε ∧
  (∀ i, |(O_pert l r d i 3)^2 - 1/4| < ε) ∧
  (∀ i j, |O_pert l r d i j - O_star l r i j| < ε) ∧
  (∀ i j, |T_pert l r d i j - T_star l r i j| < ε)

theorem uniform_delta (hl : 0 < l) (hr : l < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ gap l r ∧ ∀ d : Vec, (∀ j, |d j| < δ) → Near l r ε d := by
  have hz : ∀ j, |(0 : Vec) j| < gap l r := fun _ => by simpa using gap_pos hl hr
  have h : ∀ᶠ d in 𝓝 0, Near l r ε d := by
    unfold Near
    refine eventually_and.mpr ⟨?_, eventually_and.mpr ⟨?_, eventually_and.mpr ⟨?_,
      eventually_and.mpr ⟨?_, ?_⟩⟩⟩⟩
    · simpa using small_matrix (O_continuousAt hz) hε
    · simpa using small_matrix (T_continuousAt hz) hε
    · refine eventually_all.mpr fun i => ?_
      apply (((O_entry_continuousAt hz i 3).pow 2).sub continuousAt_const).abs.eventually_lt
        continuousAt_const
      norm_num [last_half hl hr, hε]
    · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      apply ((O_entry_continuousAt hz i j).sub continuousAt_const).abs.eventually_lt
        continuousAt_const
      simpa using hε
    · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      apply ((T_entry_continuousAt hz i j).sub continuousAt_const).abs.eventually_lt
        continuousAt_const
      simpa using hε
  obtain ⟨δ,hδ,H⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨min δ (gap l r), lt_min hδ (gap_pos hl hr), min_le_right _ _, fun d hd => H ?_⟩
  rw [dist_zero_right, pi_norm_lt_iff hδ]
  exact fun j => (Real.norm_eq_abs _).trans_lt ((hd j).trans_le (min_le_left _ _))


/-! ### 单个自伴元的角内实函数演算

先在环境代数中作实函数演算，再乘 e。由连续函数归纳法证明 e 与
整个像交换，因此此操作保乘法，常数 1 的像为 e，也适用于零角。 -/

universe u
variable {M : Type u} [CStarAlgebra M] {e D : M} {f g : ℝ → ℝ}

def cornerFC (e D : M) (f : ℝ → ℝ) := cfc f D * e

private theorem commuteFC (hD : InCorner e D) (f : ℝ → ℝ) :
    Commute e (cfc f D) := by
  refine cfc_cases (Commute e) D f (Commute.zero_right _) fun _ ha => ?_
  have H : ∀ g : C(↑(spectrum ℝ D), ℝ), Commute e (cfcHom ha g) := by
    intro g
    induction g using ContinuousMap.induction_on_of_compact with
    | const r =>
      change Commute e (cfcHom ha (algebraMap ℝ _ r))
      rw [AlgHomClass.commutes]
      exact (Algebra.commutes r e).symm
    | id =>
      rw [cfcHom_id]
      exact hD.1.trans hD.2.symm
    | star_id =>
      rw [map_star, cfcHom_id, show star D = D from ha]
      exact hD.1.trans hD.2.symm
    | add a b h₁ h₂ => rw [map_add]; exact h₁.add_right h₂
    | mul a b h₁ h₂ => rw [map_mul]; exact h₁.mul_right h₂
    | frequently g hg =>
      have hc := cfcHom_continuous (R := ℝ) ha
      exact (isClosed_eq (continuous_const.mul hc) (hc.mul continuous_const)).mem_of_frequently_of_tendsto
        hg (tendsto_id (α := C(↑(spectrum ℝ D), ℝ)))
  exact H _

theorem cornerFC_mem (he : Projection e) (hD : InCorner e D) (f : ℝ → ℝ) :
    InCorner e (cornerFC e D f) := by
  unfold cornerFC
  constructor
  · rw [← mul_assoc, (commuteFC hD f).eq, mul_assoc, he.sq]
  · rw [mul_assoc, he.sq]

theorem cornerFC_star (he : Projection e) (hD : InCorner e D) (f : ℝ → ℝ) :
    star (cornerFC e D f) = cornerFC e D f := by
  unfold cornerFC
  have h : star (cfc f D) = cfc f D := _root_.IsSelfAdjoint.cfc
  rw [StarMul.star_mul, he.sa, h, (commuteFC hD f).eq]

theorem cornerFC_mul (he : Projection e) (hD : InCorner e D)
    (hf : ContinuousOn f (spectrum ℝ D)) (hg : ContinuousOn g (spectrum ℝ D)) :
    cornerFC e D f * cornerFC e D g = cornerFC e D (fun t => f t * g t) := by
  unfold cornerFC
  rw [cfc_mul f g D hf hg, mul_assoc, ← mul_assoc e, (commuteFC hD g).eq,
    mul_assoc (cfc g D), he.sq, mul_assoc]

theorem cornerFC_const (e : M) (hs : star D = D) (a : ℝ) :
    cornerFC e D (fun _ => a) = a • e := by
  rw [cornerFC, cfc_const a D (show _root_.IsSelfAdjoint D from hs), Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem cornerFC_affine (hD : InCorner e D) (hs : star D = D) (a b : ℝ) :
    cornerFC e D (fun t => a + b * t) = a • e + b • D := by
  unfold cornerFC
  rw [cfc_add D (fun _ => a) (fun t => b * t), add_mul, cfc_const_mul_id b D (show _root_.IsSelfAdjoint D from hs),
    smul_mul_assoc, hD.2, ← cornerFC_const e hs a]
  rfl

private theorem cornerFC_sum (e : M) (a : Fin 4 → ℝ → ℝ)
    (ha : ∀ i, ContinuousOn (a i) (spectrum ℝ D)) :
    (∑ i, cornerFC e D (a i)) = cornerFC e D (fun t => ∑ i, a i t) := by
  have h : (fun t => ∑ i, a i t) = ∑ i, a i := by ext t; simp [Finset.sum_apply]
  simp only [cornerFC, h, cfc_sum a D _ (fun i _ => ha i), Finset.sum_mul]

def evalMat (e D : M) (A : ℝ → Mat ℝ) : Mat M :=
  Matrix.of fun i j => cornerFC e D (fun t => A t i j)

def OnSpectrum (D : M) (A : ℝ → Mat ℝ) : Prop :=
  ∀ i j, ContinuousOn (fun t => A t i j) (spectrum ℝ D)

variable {A B : ℝ → Mat ℝ}

theorem evalMat_congr (e : M) (h : Set.EqOn A B (spectrum ℝ D)) :
    evalMat e D A = evalMat e D B := by
  ext i j
  exact congrArg (· * e) (cfc_congr (f := fun t => A t i j) (g := fun t => B t i j)
    (fun t ht => congrArg (fun C => C i j) (h ht)))

theorem evalMat_star (he : Projection e) (hD : InCorner e D) (A : ℝ → Mat ℝ) :
    (evalMat e D A)ᴴ = evalMat e D (fun t => (A t)ᵀ) := by
  ext i j
  exact cornerFC_star he hD (fun t => A t j i)

theorem OnSpectrum.mul (hA : OnSpectrum D A) (hB : OnSpectrum D B) :
    OnSpectrum D (fun t => A t * B t) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact continuousOn_finset_sum _ fun k _ => (hA i k).mul (hB k j)

theorem evalMat_mul (he : Projection e) (hD : InCorner e D)
    (hA : OnSpectrum D A) (hB : OnSpectrum D B) :
    evalMat e D A * evalMat e D B = evalMat e D (fun t => A t * B t) := by
  ext i j
  simp only [Matrix.mul_apply, evalMat, of_apply]
  refine Eq.trans (Finset.sum_congr rfl fun k _ => cornerFC_mul he hD (hA i k) (hB k j)) ?_
  exact cornerFC_sum e (fun k t => A t i k * B t k j) (fun k => (hA i k).mul (hB k j))

theorem evalMat_diag (e : M) (hs : star D = D) (x : Fin 4 → ℝ) :
    evalMat e D (fun _ => diagonal x) = diagonal (fun i => x i • e) := by
  ext i j
  by_cases h : i = j
  · subst j
    simp only [evalMat, of_apply, diagonal_apply_eq, cornerFC_const e hs]
  · simp only [evalMat, of_apply, diagonal_apply_ne _ h, cornerFC_const e hs, zero_smul]

theorem evalMat_one (e : M) (hs : star D = D) :
    evalMat e D (fun _ => 1) = diagonal (fun _ => e) := by
  simpa using evalMat_diag e hs (fun _ => 1)


/-! ### 三格偏差为同一个 D 的连续实函数时的精确代入 -/

def OpSpec (e : M) (x : Fin 4 → ℝ) (z : Fin 3 → M) (U : Mat M) : Prop :=
  (∀ i j, InCorner e (U i j)) ∧
  Uᴴ * U = diagonal (fun _ => e) ∧ U * Uᴴ = diagonal (fun _ => e) ∧
  let T := Uᴴ * diagonal (fun i => x i • e) * U
  T.submatrix Fin.castSucc Fin.castSucc = diagonal z ∧ T 3 3 = 0

def U_func (l r : ℝ) (e D : M) (b : ℝ → Vec) : Mat M :=
  evalMat e D (fun t => O_pert l r (b t))

theorem functional_spec (he : Projection e) (hD : InCorner e D) (hs : star D = D)
    {b : ℝ → Vec} (hb : ContinuousOn b (spectrum ℝ D))
    (hd : ∀ t ∈ spectrum ℝ D, b t ∈ domain l r) :
    OpSpec e (xVec l r) (fun j => cornerFC e D (fun t => yPert l r (b t) j))
      (U_func l r e D b) := by
  let A := fun t => O_pert l r (b t)
  let B := fun t => T_pert l r (b t)
  let X : ℝ → Mat ℝ := fun _ => diagonal (xVec l r)
  have hA : OnSpectrum D A := fun i j t ht =>
    (O_entry_continuousAt (hd t ht).1 i j).comp_continuousWithinAt (hb t ht)
  have hAt : OnSpectrum D (fun t => (A t)ᵀ) := fun i j => hA j i
  have hX : OnSpectrum D X := fun _ _ => continuousOn_const
  have H (t : ℝ) (ht : t ∈ spectrum ℝ D) :=
    pert_spec (hd t ht).1 (hd t ht).2
  change OpSpec _ _ _ (evalMat e D A)
  refine ⟨fun i j => cornerFC_mem he hD _, ?_, ?_, ?_⟩
  · rw [evalMat_star he hD, evalMat_mul he hD hAt hA, ← evalMat_one e hs]
    exact evalMat_congr e fun t ht => (H t ht).1
  · rw [evalMat_star he hD, evalMat_mul he hD hA hAt, ← evalMat_one e hs]
    exact evalMat_congr e fun t ht => (H t ht).2.1
  · have hT : (evalMat e D A)ᴴ * diagonal (fun i => xVec l r i • e) * evalMat e D A =
        evalMat e D B := by
      rw [evalMat_star he hD, ← evalMat_diag e hs (xVec l r), evalMat_mul he hD hAt hX,
        evalMat_mul he hD (hAt.mul hX) hA]
      exact evalMat_congr e fun t ht => (H t ht).2.2.1
    dsimp only
    rw [hT]
    constructor
    · ext i j
      have hij : cornerFC e D (fun t => B t i.castSucc j.castSucc) =
          cornerFC e D (fun t => diagonal (yPert l r (b t)) i j) := by
        apply congrArg (· * e)
        apply cfc_congr
        intro t ht
        exact congrArg (fun C => C i j) (H t ht).2.2.2.1
      simp only [submatrix_apply, evalMat, of_apply, hij]
      by_cases h : i = j
      · subst j
        simp only [diagonal_apply_eq]
      · simp only [diagonal_apply_ne _ h, cornerFC_const e hs, zero_smul]
    · change cornerFC e D (fun t => B t 3 3) = 0
      have hz : cfc (fun t => B t 3 3) D = cfc (fun _ : ℝ => (0 : ℝ)) D :=
        cfc_congr fun t ht => (H t ht).2.2.2.2.1
      exact (congrArg (· * e) hz).trans ((cornerFC_const e hs 0).trans (zero_smul ℝ e))

/-- §12.8 的两种取法共享同一半径。 -/
def Weights (c : Vec) : Prop := c 0 + c 1 + c 2 = 0 ∧ ∀ j, |c j| ≤ 1

theorem weights_left : Weights ![1, -1, 0] := by
  constructor
  · norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro i; fin_cases i <;> norm_num

theorem weights_right : Weights ![0, -1, 1] := by
  constructor
  · norm_num [Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]
  · intro i; fin_cases i <;> norm_num

def line (c : Vec) (t : ℝ) : Vec := fun j => c j * t
def U_op (l r : ℝ) (e D : M) (c : Vec) : Mat M := U_func l r e D (line c)

theorem U_op_apply (l r : ℝ) (e D : M) (c : Vec) (i j : Fin 4) :
    U_op l r e D c i j = cfc (fun t => O_pert l r (fun k => c k * t) i j) D * e := rfl

variable {c : Vec}

private theorem line_cont (c : Vec) : Continuous (line c) :=
  continuous_pi fun j => (continuous_const (y := c j)).mul continuous_id

private theorem line_bound (hc : ∀ j, |c j| ≤ 1) {δ : ℝ} (hn : ‖D‖ < δ)
    {t : ℝ} (ht : t ∈ spectrum ℝ D) (j : Fin 3) : |line c t j| < δ := by
  have ht' : |t| ≤ ‖D‖ := by
    rcases subsingleton_or_nontrivial M with h | h
    · simp [spectrum.of_subsingleton] at ht
    · simpa only [Real.norm_eq_abs] using spectrum.norm_le_norm_of_mem ht
  rw [line, abs_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t) (hc j)) (ht'.trans_lt hn)

theorem U_op_spec (he : Projection e) (hD : InCorner e D) (hs : star D = D)
    (hn : ‖D‖ < gap l r) (hc : Weights c) :
    OpSpec e (xVec l r) (fun j => yVec l r j • e + c j • D) (U_op l r e D c) := by
  have hd (t : ℝ) (ht : t ∈ spectrum ℝ D) : line c t ∈ domain l r := by
    refine ⟨line_bound hc.2 hn ht, ?_⟩
    simp only [line, ← add_mul, hc.1, zero_mul]
  have h := functional_spec he hD hs (line_cont c).continuousOn hd
  simpa only [U_op, yPert, line, cornerFC_affine hD hs] using h


/-! ### 末列估计。先选实数半径，之后才量化代数、角、算子及权重。 -/

def LastBound (e : M) (U : Mat M) (ε : ℝ) : Prop :=
  ∀ i, ‖star (U i 3) * U i 3 - (1/4 : ℝ) • e‖ < ε

private theorem cornerFC_sq_bound (he : Projection e) (hD : InCorner e D)
    (hs : star D = D) (hf : ContinuousOn f (spectrum ℝ D)) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ spectrum ℝ D, |f t ^ 2 - 1/4| < ε/2) :
    ‖star (cornerFC e D f) * cornerFC e D f - (1/4 : ℝ) • e‖ < ε := by
  have he' : ‖e‖ ≤ 1 := by
    have hn : ‖star e * e‖ = ‖e‖ * ‖e‖ := CStarRing.norm_star_mul_self
    rw [he.sa, he.sq] at hn
    nlinarith
  rw [cornerFC_star he hD, cornerFC_mul he hD hf hf, ← cornerFC_const e hs (1/4)]
  unfold cornerFC
  rw [← sub_mul, ← cfc_sub (fun t => f t * f t) (fun _ => 1/4) D (hf.mul hf) continuousOn_const]
  refine lt_of_le_of_lt (norm_mul_le _ _) ?_
  refine lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) he') ?_
  refine lt_of_le_of_lt (norm_cfc_le (half_pos hε).le ?_) (half_lt_self hε)
  intro t ht
  simpa only [Real.norm_eq_abs, sq] using (h t ht).le

theorem functional_last_bound (hl : 0 < l) (hr : l < r) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, δ ≤ gap l r ∧
    ∀ {M : Type u} [CStarAlgebra M] {e D : M}, Projection e → InCorner e D → star D = D →
    ∀ b : ℝ → Vec, ContinuousOn b (spectrum ℝ D) →
      (∀ t ∈ spectrum ℝ D, ∀ j, |b t j| < δ) → LastBound e (U_func l r e D b) ε := by
  obtain ⟨δ,hδ,hg,H⟩ := uniform_delta hl hr (half_pos hε)
  refine ⟨δ,hδ,hg,?_⟩
  intro M _ e D he hD hs b hb hd i
  apply cornerFC_sq_bound (f := fun t => O_pert l r (b t) i 3) he hD hs _ hε
  · exact fun t ht => (H _ (hd t ht)).2.2.1 i
  · intro t ht
    exact (O_entry_continuousAt (l := l) (r := r) (d := b t)
      (fun j => (hd t ht j).trans_le hg) i 3).comp_continuousWithinAt (hb t ht)

def UniformOp (l r ε : ℝ) : Prop :=
  ∃ δ > 0, δ ≤ gap l r ∧
    ∀ {M : Type u} [CStarAlgebra M] {e D : M}, Projection e → InCorner e D → star D = D →
    ‖D‖ < δ → ∀ c : Vec, Weights c →
      OpSpec e (xVec l r) (fun j => yVec l r j • e + c j • D) (U_op l r e D c) ∧
      LastBound e (U_op l r e D c) ε

theorem U_op_uniform (hl : 0 < l) (hr : l < r) {ε : ℝ} (hε : 0 < ε) :
    UniformOp.{u} l r ε := by
  obtain ⟨δ,hδ,hg,H⟩ := functional_last_bound.{u} hl hr hε
  refine ⟨δ,hδ,hg,?_⟩
  intro M _ e D he hD hs hn c hc
  exact ⟨U_op_spec he hD hs (hn.trans_le hg) hc,
    H he hD hs _ (line_cont c).continuousOn fun _ ht => line_bound hc.2 hn ht⟩

/-- 第 84 页的小整数例，直接核对 (6.2) 的三个平方值。 -/
theorem example_1_7 :
    aVal 1 7 = 5 ∧ gap 1 7 = 1 ∧
    (T_star 1 7 0 3)^2 = 288/25 ∧ (T_star 1 7 1 3)^2 = 49/25 ∧
    (T_star 1 7 2 3)^2 = 288/25 := by
  have ha : aVal 1 7 = 5 := by
    unfold aVal
    rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
  have hg (j : Fin 3) :
      (T_star 1 7 j.castSucc 3)^2 = arrowCouplingSq (xVec 1 7) (yVec 1 7) j := by
    have hc : T_star 1 7 j.castSucc 3 = arrowCoupling (xVec 1 7) (yVec 1 7) j :=
      arrowMatrix_col _ _ _ _
    rw [hc, arrowCoupling, Real.sq_sqrt (arrowCouplingSq_pos
      (strictInterlace (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 7)) j).le]
  have h₀ : (Finset.univ : Finset (Fin 3)).erase 0 = {1,2} := by decide
  have h₁ : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  have he := (base_spec (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 7)).2.2
  refine ⟨ha, by norm_num [gap, ha], ?_⟩
  rw [← he]
  change (T_star 1 7 (Fin.castSucc (0 : Fin 3)) 3)^2 = _ ∧
    (T_star 1 7 (Fin.castSucc (1 : Fin 3)) 3)^2 = _ ∧
    (T_star 1 7 (Fin.castSucc (0 : Fin 3)) 3)^2 = _
  rw [hg, hg]
  simp only [arrowCouplingSq, Fin.prod_univ_succ, h₀, h₁,
    Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_insert (by decide : (0 : Fin 3) ∉ ({2} : Finset (Fin 3))),
    Finset.prod_singleton]
  norm_num [xVec, yVec, ha, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]


/-! ### U42 在各公共小片上的提升与固定基点的方式乙 -/

theorem lift_pert (hd : ∀ j, |d j| < gap l r) {v : Fin 4 → M} (hv : U07.ColFrame e v) :
    let L := liftReal (e := e) v
    let U := L (O_pert l r d)
    InCorner (U07.frameProj v) U ∧ star U * U = U07.frameProj v ∧
      U * star U = U07.frameProj v ∧
      star U * L (diagonal (xVec l r)) * U = L (T_pert l r d) :=
  liftReal_arrow (pert_interlace hd) hv

theorem modeB (hl : 0 < l) (hr : l < r) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ i : Fin 3,
      U19.ModeB.{u} false (xVec l r) (yVec l r) i δ C ∧
      U19.ModeB.{u} true (xVec l r) (yVec l r) i δ C := by
  obtain ⟨δ,C,hδ,hC,_,_,h⟩ := U19.result.{u} (strictInterlace hl hr)
  exact ⟨δ,C,hδ,hC,h⟩

/-- 四格模型的证明汇总。所有字段均由下方 result 构造。 -/
structure FourArrow (l r : ℝ) : Prop where
  bounds : l < aVal l r ∧ aVal l r < r
  positive : 0 < gap l r
  interlace : StrictInterlace (xVec l r) (yVec l r)
  derivative : ∀ t, (rootPoly (xVec l r)).derivative.eval t = 4 * t * (t ^ 2 - aVal l r ^ 2)
  roots : ∀ t, (rootPoly (xVec l r)).derivative.eval t = 0 ↔ ∃ j, t = yVec l r j
  base : ScalarSpec (xVec l r) (yVec l r) (O_star l r) (T_star l r) ∧
    (∀ i, O_star l r i 3 = 1 / 2) ∧ T_star l r 0 3 = T_star l r 2 3
  perturbed : ∀ d ∈ domain l r, StrictInterlace (xVec l r) (yPert l r d) ∧
    ScalarSpec (xVec l r) (yPert l r d) (O_pert l r d) (T_pert l r d)
  continuous : ContinuousOn (O_pert l r) (domain l r) ∧ ContinuousOn (T_pert l r) (domain l r)
  small : ∀ ε > 0, ∃ δ > 0, δ ≤ gap l r ∧ ∀ d : Vec, (∀ j, |d j| < δ) → Near l r ε d
  functional : ∀ {M : Type u} [CStarAlgebra M] {e D : M}, Projection e → InCorner e D →
    star D = D → ∀ b : ℝ → Vec, ContinuousOn b (spectrum ℝ D) →
    (∀ t ∈ spectrum ℝ D, b t ∈ domain l r) →
    OpSpec e (xVec l r) (fun j => cornerFC e D (fun t => yPert l r (b t) j)) (U_func l r e D b)
  operator : ∀ {M : Type u} [CStarAlgebra M] {e D : M}, Projection e → InCorner e D →
    star D = D → ‖D‖ < gap l r → ∀ c : Vec, Weights c →
    OpSpec e (xVec l r) (fun j => yVec l r j • e + c j • D) (U_op l r e D c)
  uniform : ∀ ε > 0, UniformOp.{u} l r ε

theorem result (hl : 0 < l) (hr : l < r) : FourArrow.{u} l r where
  bounds := aVal_bounds hl hr
  positive := gap_pos hl hr
  interlace := strictInterlace hl hr
  derivative := derivative_eval l r
  roots := derivative_zero_iff hl hr
  base := base_spec hl hr
  perturbed _ hd := ⟨pert_interlace hd.1, pert_spec hd.1 hd.2⟩
  continuous := pert_continuous l r
  small _ hε := uniform_delta hl hr hε
  functional he hD hs _ hb hd := functional_spec he hD hs hb hd
  operator he hD hs hn _ hc := U_op_spec he hD hs hn hc
  uniform _ hε := U_op_uniform hl hr hε

end
end Compression.Work.U41
