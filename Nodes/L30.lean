import Approved
import Nodes.L12
import Nodes.L14
import Nodes.U40

open Compression Compression.Book Compression.Library
open scoped Matrix ComplexOrder
namespace Compression.Work.L30
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! §8.1–8.2. 所有列均为普通列。右列在前、左列在后，跨侧指标独立。
实际层上的一致存在性由 L34 处理。 -/

variable {M : Type*} [CStarAlgebra M] {n s₀ : ℕ}

/-- 第五列用侧内 T，角多项式的零次幂为 R。 -/
def B_u (R T S : M) (P : Fin 5 → Polynomial ℝ) (i : Fin 5) : M :=
  if i.val < 4 then L12.evalCorner R S (P i) else T * L12.evalCorner R S (P i)

theorem B_upper (R T S : M) (P : Fin 5 → Polynomial ℝ) (i : Fin 5) (hi : i.val < 4) :
    B_u R T S P i = L12.evalCorner R S (P i) := if_pos hi

@[simp] theorem B_fifth (R T S : M) (P : Fin 5 → Polynomial ℝ) :
    B_u R T S P 4 = T * L12.evalCorner R S (P 4) := if_neg (by decide)

theorem B_source {R S : M} (hR : Projection R) (hS : InCorner R S)
    (T : M) (P : Fin 5 → Polynomial ℝ) (i : Fin 5) :
    B_u R T S P i * R = B_u R T S P i := by
  have hp (j : ℕ) : L12.spow R S j * R = L12.spow R S j := by
    cases j with
    | zero => simpa [L12.spow] using hR.sq
    | succ j => rw [L12.spow, U35.rowPow_succ hS, pow_succ, mul_assoc, hS.2]
  have he : L12.evalCorner R S (P i) * R = L12.evalCorner R S (P i) := by
    simp only [L12.evalCorner, Finset.sum_mul, smul_mul_assoc, hp]
  unfold B_u
  split
  · exact he
  · rw [mul_assoc, he]

def coeffPoly (x : Fin n → ℝ) : Polynomial ℝ :=
  ∑ j, Polynomial.monomial j.val (x j)

theorem coeffPoly_eval (x : Fin n → ℝ) (t : ℝ) :
    (coeffPoly x).eval t = ∑ j, x j * t ^ j.val := by
  simp [coeffPoly, Polynomial.eval_finset_sum, Polynomial.eval_monomial]

variable {a : U37.MomentData n}

/-- 上排依次为 f', h₂, h₃, h₄，下排为 g'。系数只取决于标量模型和标架。 -/
def framePolys (sMod : U37.ScalarModel a)
    (fr : L14.RealFrame (L14.DiagModel.ofScalarModel sMod)) (i : Fin 5) : Polynomial ℝ :=
  if hi : i.val < 4 then coeffPoly (sMod.C_R *ᵥ fun r => fr.V r ⟨i.val, hi⟩)
  else coeffPoly (sMod.C_L *ᵥ fr.g')

private theorem eval_coeffPoly {R T : M} (hR : Projection R) (ht : T * R = T)
    (x : Fin n → ℝ) :
    L12.evalCorner R (star T * T) (coeffPoly x) =
      ∑ j, x j • U37.spow R (star T * T) j.val := by
  have hr : R * star T = star T := by
    simpa only [star_mul, hR.sa] using congrArg star ht
  have hp (j : ℕ) : L12.spow R (star T * T) j = U37.spow R (star T * T) j := by
    induction j with
    | zero => simp [L12.spow, U37.spow]
    | succ j ih =>
      rw [U37.spow, ← ih, L12.spow, L12.spow, U35.rowPow, U35.rowPow, pow_succ',
        ← mul_assoc R, ← mul_assoc R, hr, ← mul_assoc _ R, mul_assoc (star T) T R, ht]
  let f : ℕ → ℝ →ₗ[ℝ] M := fun j =>
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (L12.spow R (star T * T) j)
  change Polynomial.lsum f (coeffPoly x) = _
  rw [coeffPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index (x j) (fun k t => f k t) (map_zero (f j.val))]
  change x j • L12.spow R (star T * T) j.val = _
  rw [hp]

theorem frame_upper (sMod : U37.ScalarModel a) {R L T e z : M}
    (hz : U37.Input a R L T e z) (v : Fin n → ℝ) :
    L12.evalCorner R (star T * T) (coeffPoly (sMod.C_R *ᵥ v)) * z =
      U37.combine (sMod.upperCols R T z) v := by
  rw [eval_coeffPoly hz.projR hz.source, U37.ScalarModel.upperCols, U37.combine_transform]
  simp only [Finset.sum_mul, smul_mul_assoc, U37.combine, U37.upperPower]

theorem frame_lower (sMod : U37.ScalarModel a) {R L T e z : M}
    (hz : U37.Input a R L T e z) (v : Fin n → ℝ) :
    T * L12.evalCorner R (star T * T) (coeffPoly (sMod.C_L *ᵥ v)) * z =
      U37.combine (sMod.lowerCols R T z) v := by
  rw [eval_coeffPoly hz.projR hz.source, U37.ScalarModel.lowerCols, U37.combine_transform]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    U37.combine, U37.lowerPower]

theorem framePolys_mul (sMod : U37.ScalarModel a)
    (fr : L14.RealFrame (L14.DiagModel.ofScalarModel sMod)) {R L T e z : M}
    (hz : U37.Input a R L T e z) (i : Fin 5) :
    B_u R T (star T * T) (framePolys sMod fr) i * z =
      if hi : i.val < 4 then
        U37.combine (sMod.upperCols R T z) (fun r => fr.V r ⟨i.val, hi⟩)
      else U37.combine (sMod.lowerCols R T z) fr.g' := by
  by_cases hi : i.val < 4
  · simp only [B_u, framePolys, if_pos hi, dif_pos hi, frame_upper sMod hz]
  · simp only [B_u, framePolys, if_neg hi, dif_neg hi, frame_lower sMod hz]

/-- (a,i,j) 分别指 V₁ 基方向、右列、左列。 -/
abbrev TripleIdx (s₀ : ℕ) := Fin s₀ × Fin 5 × Fin 5

def flattenEquiv (s₀ : ℕ) : TripleIdx s₀ ≃ Fin (25 * s₀) :=
  ((Equiv.prodCongr (Equiv.refl (Fin s₀)) finProdFinEquiv).trans finProdFinEquiv).trans
    (finCongr (Nat.mul_comm s₀ 25))

theorem card_triple (s₀ : ℕ) : Fintype.card (TripleIdx s₀) = 25 * s₀ :=
  (Fintype.card_congr (flattenEquiv s₀)).trans (Fintype.card_fin _)

theorem size_le (hs : s₀ ≤ 3) : 25 * s₀ ≤ 75 := by omega

def U_rect (Tcr : Fin s₀ → M) (B_L B_R : Fin 5 → M) (l : TripleIdx s₀) : M :=
  star (B_R l.2.1) * Tcr l.1 * B_L l.2.2

theorem U_rect_support (Tcr : Fin s₀ → M) {R_ℓ R_r : M} {B_L B_R : Fin 5 → M}
    (hr : Projection R_r) (hlB : ∀ j, B_L j * R_ℓ = B_L j)
    (hrB : ∀ i, B_R i * R_r = B_R i) (l : TripleIdx s₀) :
    R_r * U_rect Tcr B_L B_R l * R_ℓ = U_rect Tcr B_L B_R l := by
  have h : R_r * star (B_R l.2.1) = star (B_R l.2.1) := by
    simpa only [star_mul, hr.sa] using congrArg star (hrB l.2.1)
  rw [U_rect, ← mul_assoc R_r, ← mul_assoc R_r, h, mul_assoc _ (B_L _), hlB]

/-! ### 半角复迹与式 (8.1) -/

variable [WStarAlgebra M] (F : II1 M) (U : TripleIdx s₀ → M)

def gramMatrix : Matrix (TripleIdx s₀) (TripleIdx s₀) ℂ :=
  Matrix.of fun l l' => 2 * F.tau (star (U l) * U l')

def gramFlat : Matrix (Fin (25 * s₀)) (Fin (25 * s₀)) ℂ :=
  Matrix.reindex (flattenEquiv s₀) (flattenEquiv s₀) (gramMatrix F U)

@[simp] theorem gramFlat_apply (l l' : TripleIdx s₀) :
    gramFlat F U (flattenEquiv s₀ l) (flattenEquiv s₀ l') =
      2 * F.tau (star (U l) * U l') := by
  simp [gramFlat, Matrix.reindex, gramMatrix]

theorem gram_hermitian : (gramMatrix F U).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, gramMatrix, Matrix.of_apply, star_mul, star_ofNat,
    ← F.star_eq, star_star, mul_comm _ (2 : ℂ)]

private theorem tau_square (x : M) : F.tau (star x * x) = (F.n2sq x : ℂ) := by
  have h := F.star_eq (star x * x)
  rw [star_mul, star_star] at h
  exact (Complex.conj_eq_iff_re.mp h.symm).symm

theorem gram_quad (γ : TripleIdx s₀ → ℂ) :
    dotProduct (star γ) (gramMatrix F U *ᵥ γ) =
      ((2 * F.n2sq (∑ l, γ l • U l) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← tau_square]
  simp only [Matrix.mulVec, dotProduct, Pi.star_apply, gramMatrix, Matrix.of_apply,
    star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
    mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem gram_quad_re (γ : TripleIdx s₀ → ℂ) :
    2 * F.n2sq (∑ l, γ l • U l) = (dotProduct (star γ) (gramMatrix F U *ᵥ γ)).re := by
  rw [gram_quad, Complex.ofReal_re]

theorem gram_quad_im (γ : TripleIdx s₀ → ℂ) :
    (dotProduct (star γ) (gramMatrix F U *ᵥ γ)).im = 0 := by
  rw [gram_quad, Complex.ofReal_im]

theorem gram_posSemidef : (gramMatrix F U).PosSemidef := by
  refine ⟨gram_hermitian F U, fun γ => ?_⟩
  rw [gram_quad, Complex.nonneg_iff]
  exact ⟨mul_nonneg (by norm_num) (F.n2sq_nonneg _), rfl⟩

theorem gramFlat_posSemidef : (gramFlat F U).PosSemidef :=
  (gram_posSemidef F U).submatrix (flattenEquiv s₀).symm

theorem gram_lower_iff (c : ℝ) :
    (∀ γ : TripleIdx s₀ → ℂ, c * (∑ l, ‖γ l‖ ^ 2) ≤ 2 * F.n2sq (∑ l, γ l • U l)) ↔
    (gramMatrix F U - (c : ℂ) • 1).PosSemidef := by
  have hh : (gramMatrix F U - (c : ℂ) • 1).IsHermitian := by
    apply (gram_hermitian F U).sub
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  have test (γ : TripleIdx s₀ → ℂ) :
      0 ≤ dotProduct (star γ) ((gramMatrix F U - (c : ℂ) • 1) *ᵥ γ) ↔
        c * (∑ l, ‖γ l‖ ^ 2) ≤ 2 * F.n2sq (∑ l, γ l • U l) := by
    have self : dotProduct (star γ) γ = ((∑ l, ‖γ l‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
        Complex.ofReal_sum, Complex.ofReal_pow]
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
      gram_quad, dotProduct_smul, self, smul_eq_mul, ← Complex.ofReal_mul,
      ← Complex.ofReal_sub, Complex.nonneg_iff]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true, sub_nonneg]
  exact ⟨fun h => ⟨hh, fun γ => (test γ).mpr (h γ)⟩,
    fun h γ => (test γ).mp (h.2 γ)⟩

def SamplingGood (c K₁ : ℝ) : Prop :=
  0 < c ∧ 0 < K₁ ∧ (∀ l, ‖U l‖ ≤ K₁) ∧
    ∀ γ : TripleIdx s₀ → ℂ, c * (∑ l, ‖γ l‖ ^ 2) ≤ 2 * F.n2sq (∑ l, γ l • U l)

theorem samplingGood_iff (c K₁ : ℝ) :
    SamplingGood F U c K₁ ↔ 0 < c ∧ 0 < K₁ ∧ (∀ l, ‖U l‖ ≤ K₁) ∧
      (gramMatrix F U - (c : ℂ) • 1).PosSemidef := by
  unfold SamplingGood
  rw [gram_lower_iff]

/-! ### 逐项算子范数扰动。只需控制 Gram 展开中的两个混合项。 -/

private theorem mixed_le (x y : M) : F.tr (star x * y) ≤ ‖x‖ * ‖y‖ := by
  have bound (z : M) : F.n2sq z ≤ ‖z‖ ^ 2 := by
    simpa only [mul_one, II1.n2sq, star_one, F.traceFacts.one] using U08.n2sq_mul_left F z 1
  have h := (F.traceCS x y).trans
    (mul_le_mul (bound x) (bound y) (F.n2sq_nonneg _) (sq_nonneg _))
  rw [← mul_pow] at h
  exact (Complex.re_le_norm _).trans (le_of_sq_le_sq h (by positivity))

private theorem square_loss (x d : M) :
    2 * F.n2sq x - 4 * (‖x‖ * ‖d‖) ≤ 2 * F.n2sq (x - d) := by
  have h := mixed_le F d x
  rw [mul_comm ‖d‖] at h
  rw [II1.n2sq, II1.n2sq, star_sub, sub_mul, mul_sub, mul_sub, map_sub, map_sub, map_sub]
  have hd : 0 ≤ F.tr (star d * d) := F.n2sq_nonneg d
  linarith [mixed_le F x d]

omit [WStarAlgebra M] in
private theorem norm_combination {K : ℝ} (h : ∀ l, ‖U l‖ ≤ K) (γ : TripleIdx s₀ → ℂ) :
    ‖∑ l, γ l • U l‖ ≤ (∑ l, ‖γ l‖) * K := by
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (h i) (norm_nonneg _)

theorem coeff_sum_sq (γ : TripleIdx s₀ → ℂ) :
    (∑ l, ‖γ l‖) ^ 2 ≤ (25 * s₀ : ℝ) * ∑ l, ‖γ l‖ ^ 2 := by
  simpa [mul_comm (25 : ℝ)] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : TripleIdx s₀ => (1 : ℝ)) (fun i => ‖γ i‖)

/-- 单边 Gram 误差界。扰动自身的 Gram 项非负，无需把它计入损失。 -/
theorem gram_loss {K₁ δ : ℝ} (hK : 0 ≤ K₁) (hδ : 0 ≤ δ)
    (hu : ∀ l, ‖U l‖ ≤ K₁) {U' : TripleIdx s₀ → M} (hd : ∀ l, ‖U' l - U l‖ ≤ δ)
    (γ : TripleIdx s₀ → ℂ) :
    2 * F.n2sq (∑ l, γ l • U l) - 4 * K₁ * δ * (25 * s₀) * (∑ l, ‖γ l‖ ^ 2) ≤
      2 * F.n2sq (∑ l, γ l • U' l) := by
  let x := ∑ l, γ l • U l
  let d := ∑ l, γ l • (U l - U' l)
  have hd' : ∀ l, ‖U l - U' l‖ ≤ δ := fun l => (norm_sub_rev _ _).le.trans (hd l)
  have step := square_loss F x d
  have eq : x - d = ∑ l, γ l • U' l := by
    simp only [x, d, smul_sub, Finset.sum_sub_distrib, sub_sub_cancel]
  rw [eq] at step
  refine le_trans (sub_le_sub_left ?_ _) step
  calc
    4 * (‖x‖ * ‖d‖) ≤ 4 * (((∑ l, ‖γ l‖) * K₁) * ((∑ l, ‖γ l‖) * δ)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul (norm_combination U hu γ)
        (norm_combination _ hd' γ) (norm_nonneg _) (by positivity)) (by norm_num)
    _ = 4 * K₁ * δ * (∑ l, ‖γ l‖) ^ 2 := by ring
    _ ≤ _ := by
      rw [mul_assoc (4 * K₁ * δ)]
      exact mul_le_mul_of_nonneg_left (coeff_sum_sq γ) (by positivity)

variable {F U} {c K₁ δ : ℝ} {U' : TripleIdx s₀ → M}

/-- 充分小的显式条件也适用于空指标族。 -/
theorem SamplingGood.of_perturb (h : SamplingGood F U c K₁)
    (hδ : 0 ≤ δ) (small : 4 * K₁ * δ * (25 * s₀) ≤ c / 2)
    (hd : ∀ l, ‖U' l - U l‖ ≤ δ) : SamplingGood F U' (c / 2) (K₁ + δ) := by
  obtain ⟨hc, hK, hu, lower⟩ := h
  refine ⟨half_pos hc, add_pos_of_pos_of_nonneg hK hδ, fun l => ?_, fun γ => ?_⟩
  · calc
      ‖U' l‖ = ‖U l + (U' l - U l)‖ := by rw [add_sub_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (hu l) (hd l))
  · refine le_trans ?_ (gram_loss F U hK.le hδ hu hd γ)
    have cost := mul_le_mul_of_nonneg_right small
      (show 0 ≤ ∑ l, ‖γ l‖ ^ 2 from Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith [lower γ]


/-! ### L34 的输出规格
一条实际层序列由调用者给出，可使用 L31 已固定的共同子列。
先选两侧标量数据、内外窗、取向及统一常数，再取充分大的层。 -/

structure SidePlan (n : ℕ) where
  data : U37.MomentData n
  model : U37.ScalarModel data
  frame : L14.RealFrame (L14.DiagModel.ofScalarModel model)
  η : ℝ
  outer : Fin (2 * n) → Set ℝ
  inner : Fin (2 * n) → Set ℝ
  sign : Fin (2 * n) → Bool

namespace SidePlan

variable (b : SidePlan n)

structure Valid (ν : (ℝ → ℝ) → ℝ) (W : Finset ℝ) : Prop where
  nodes : U35.Interior ν W b.data.d
  positive : U37.IsAllPos b.data.w
  good : L14.FrameGood b.frame
  radius : 0 < b.η
  narrow : U40.windowError n (2 * b.η) < U40.tolEps b.data
  outerFixed : U35.Fixed W b.data.d b.η b.outer
  innerFixed : U35.Fixed W b.data.d b.η b.inner
  nested : ∀ i, closure (b.inner i) ⊆ b.outer i

open scoped Classical in
/-- 两侧都按同一格中点判窗。仅在被指定为负向的外窗内翻转。 -/
def ori (k : ℕ) (i : Fin (2^k)) : Bool :=
  if ∃ t, U35.cellLabel k i ∈ b.outer t ∧ b.sign t = false then false else true

theorem ori_on {ν : (ℝ → ℝ) → ℝ} {W : Finset ℝ} (h : b.Valid ν W)
    {k : ℕ} {i : Fin (2^k)} {t : Fin (2*n)} (hi : i ∈ U35.winCells k (b.outer t)) :
    b.ori k i = b.sign t := by
  have ht := U35.mem_win.mp hi
  unfold ori
  split
  · rename_i hex
    obtain ⟨j, hj, hs⟩ := hex
    have he : t = j := by
      by_contra ne
      exact Set.disjoint_left.mp (h.outerFixed.disjoint ne) ht hj
    exact (he ▸ hs.symm : false = b.sign t)
  · rename_i hn
    cases he : b.sign t with
    | false => exact (hn ⟨t, ht, he⟩).elim
    | true => rfl

end SidePlan

/-- 实际层的原始读数，不含任何取样假设。对 L11 的 m 和 L10 的镜像 w，
依次传 U34.Yv、L10.Tcr、U35.Qj 及 (m.graph (fun _ => ε)).Rj、Lj。
因 L12 两种取向共用格识别，按格读取与 (m.graph ori) 的定义相同。 -/
structure LayerData (M : Type*) (s₀ k : ℕ) where
  Y : M
  Tcr : Fin s₀ → M
  Qj : Fin (2^k) → M
  Rj : Bool → Fin (2^k) → M
  Lj : Bool → Fin (2^k) → M

namespace LayerData

variable {k : ℕ} (D : LayerData M s₀ k) (b : SidePlan n)

def R := ∑ i, D.Rj (b.ori k i) i
def L := ∑ i, D.Lj (b.ori k i) i
def T := U35.T (D.R b) (D.L b) D.Y
def S := U35.S (D.R b) (D.L b) D.Y
def B := B_u (D.R b) (D.T b) (D.S b) (framePolys b.model b.frame)

def rectangles (left right : SidePlan n) : TripleIdx s₀ → M :=
  U_rect D.Tcr (D.B left) (D.B right)

omit [WStarAlgebra M] in
theorem rectangles_support (left right : SidePlan n) (hl : Projection (D.R left))
    (hr : Projection (D.R right)) (l : TripleIdx s₀) :
    D.R right * D.rectangles left right l * D.R left = D.rectangles left right l := by
  have src (a : SidePlan n) (ha : Projection (D.R a)) : ∀ i, D.B a i * D.R a = D.B a i := by
    have ht : D.T a * D.R a = D.T a := by rw [T, U35.T, mul_assoc, ha.sq]
    have ht' : D.R a * star (D.T a) = star (D.T a) := by
      simpa only [star_mul, ha.sa] using congrArg star ht
    have hs : InCorner (D.R a) (D.S a) := by
      change InCorner _ (star (D.T a) * D.T a)
      exact ⟨by rw [← mul_assoc, ht'], by rw [mul_assoc, ht]⟩
    exact B_source ha hs _ _
  exact U_rect_support D.Tcr hr (src left hl) (src right hr) l

def Rwin (O : Set ℝ) := ∑ i ∈ U35.winCells k O, D.Rj (b.ori k i) i

/-- 含后 n 个辅助节点。外窗误差直接与 U40 的补矩容差比较。 -/
structure Windows (F : II1 M) (aStar : ℝ) : Prop where
  mass : ∀ t, aStar < 2 * F.tr (D.Rwin b (b.outer t))
  innerMass : ∀ t, aStar < 2 * F.tr (D.Rwin b (b.inner t))
  orth : Pairwise fun i j => D.Rwin b (b.outer i) * D.Rwin b (b.outer j) = 0
  window : ∀ t, U35.Window F D.Y (∑ i, D.Qj i) (D.R b) (D.L b)
    (∑ i ∈ U35.winCells k (b.outer t), D.Qj i) (D.Rwin b (b.outer t))
  estimate : ∀ t, ‖(D.S b - b.data.d t ^ 2 • D.R b) * D.Rwin b (b.outer t)‖ ≤
    2 * U35.width k + U35.width k ^ 2 + 2 * b.η
  tolerance : U40.windowError n (2 * U35.width k + U35.width k ^ 2 + 2 * b.η) ≤
    U40.tolEps b.data

/-- 异向部分按整格 Qj 计量，不能只计 Rj。 -/
def diffProjection (left right : SidePlan n) :=
  ∑ i ∈ L12.diffCells (left.ori k) (right.ori k), D.Qj i

structure OnLayer (F : II1 M) (left right : SidePlan n) (aStar c K₁ : ℝ) : Prop where
  leftWindows : D.Windows left F aStar
  rightWindows : D.Windows right F aStar
  diffMass : 2 * F.tr (D.diffProjection left right) < 1 / 100
  sampling : SamplingGood F (D.rectangles left right) c K₁

theorem OnLayer.fullTrace {left right : SidePlan n} {aStar : ℝ}
    (h : D.OnLayer F left right aStar c K₁) :
    F.tr (D.diffProjection left right) < 1 / 200 := by
  linarith only [h.diffMass]

end LayerData

/-- §8.1 取样目标。n 可取 75，level 可取恒等映射或共同子列。
存在量词全部在命题内部，实际层读数是独立输入。 -/
def SamplingTarget (F : II1 M) (ν : (ℝ → ℝ) → ℝ) (W : Finset ℝ) (n : ℕ)
    (level : ℕ → ℕ) (layers : ∀ t, LayerData M s₀ (level t)) : Prop :=
  0 < s₀ ∧ s₀ ≤ 3 ∧ StrictMono level ∧
  ∃ (left right : SidePlan n) (aStar c K₁ : ℝ),
    left.Valid ν W ∧ right.Valid ν W ∧ 0 < aStar ∧ 0 < c ∧ 0 < K₁ ∧
    ∀ᶠ t in Filter.atTop, (layers t).OnLayer F left right aStar c K₁

/-- 规格的代数与迹结论。仅支撑项使用 B 的源投影条件。
取样下界与扰动结论对每个给定的参考族成立，不断言存在取样方案。 -/
theorem result (F : II1 M) (hs : s₀ ≤ 3) (Tcr : Fin s₀ → M)
    (B_L B_R : Fin 5 → M) (R_ℓ R_r : M) (hr : Projection R_r)
    (hlB : ∀ j, B_L j * R_ℓ = B_L j) (hrB : ∀ i, B_R i * R_r = B_R i) :
    let V := U_rect Tcr B_L B_R
    Function.Bijective (flattenEquiv s₀) ∧
    Fintype.card (TripleIdx s₀) = 25 * s₀ ∧ 25 * s₀ ≤ 75 ∧
    (∀ l, R_r * V l * R_ℓ = V l) ∧
    (gramMatrix F V).PosSemidef ∧ (gramFlat F V).PosSemidef ∧
    (∀ γ : TripleIdx s₀ → ℂ, dotProduct (star γ) (gramMatrix F V *ᵥ γ) =
      ((2 * F.n2sq (∑ l, γ l • V l) : ℝ) : ℂ)) ∧
    (∀ c K₁ : ℝ, SamplingGood F V c K₁ ↔ 0 < c ∧ 0 < K₁ ∧ (∀ l, ‖V l‖ ≤ K₁) ∧
      (gramMatrix F V - (c : ℂ) • 1).PosSemidef) ∧
    (∀ (c K₁ δ : ℝ) (V' : TripleIdx s₀ → M), SamplingGood F V c K₁ →
      0 ≤ δ → 4 * K₁ * δ * (25 * s₀) ≤ c / 2 → (∀ l, ‖V' l - V l‖ ≤ δ) →
      SamplingGood F V' (c / 2) (K₁ + δ)) :=
  ⟨(flattenEquiv s₀).bijective, card_triple s₀, size_le hs,
    U_rect_support Tcr hr hlB hrB, gram_posSemidef F _, gramFlat_posSemidef F _,
    gram_quad F _, samplingGood_iff F _, fun _ _ _ _ h => h.of_perturb⟩

end
end Compression.Work.L30
