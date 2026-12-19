import Approved
import Nodes.L38
import Nodes.U40
import Nodes.L10
import Nodes.L13

/-! 下册 §§9.10–9.11。先逐幂避让，再对实际列取伴随。
所有行质量使用半角迹，秩与 U40 的损失使用全迹。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L39
noncomputable section
open U37 (spow)
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] {n s₀ : ℕ}
  {R S T L e P z z_c Q : M} {K₂ κ c₀ r δ : ℝ}

section Kernel
variable {ι : Type*} (d : L38.CrossData n s₀ R S T e)

/-- 两类幂各自避让，零次幂按 R 解释。 -/
def Avoids (v : ι → M) : Prop :=
  ∀ k a j (t : Fin n),
    star (d.D j) * star (d.Tcr a) * spow R S t.val * v k = 0 ∧
    star (d.D j) * star (d.Tcr a) * T * spow R S t.val * v k = 0

theorem kernel_lift_linCol [Fintype ι] (v b : ι → M) (h : Avoids d v)
    (a : Fin s₀) (i j : Fin 5) :
    star (d.D j) * star (d.Tcr a) * d.right.linCol i (∑ k, v k * b k) = 0 := by
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro k _
  let B := star (d.D j) * star (d.Tcr a)
  have h₁ := lift_sum B (fun t : Fin n => spow R S t.val) (fun _ => v k)
    (fun _ => b k) (fun t => d.right.c t i) (fun t => (h k a j t).1)
  rw [L38.AffineCols.linCol_apply, Finset.sum_add_distrib, mul_add, h₁, zero_add,
    Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc _ T]
  exact lift_coeff (h k a j t).2

theorem kernel_lift_A [Fintype ι] (v b : ι → M) (h : Avoids d v) :
    d.A_map (∑ k, v k * b k) = 0 := by
  apply Subtype.ext
  apply CStarMatrix.ext
  intro l u
  obtain ⟨⟨a,i,j⟩,rfl⟩ := (L30.flattenEquiv s₀).surjective l
  rw [Subsingleton.elim u 0, d.A_apply]
  exact kernel_lift_linCol d v b h a i j

def D_r (z : M) (i : Fin 5) := d.right.fullCol i z
def d₀ := U07.frameProj d.D
def d₀' (z : M) := U07.frameProj (D_r d z)

theorem preserve_eq95 [Fintype ι] (v b : ι → M) (h : Avoids d v)
    (hc : ∀ a i j, star (d.D j) * star (d.Tcr a) * d.right.fullCol i z_c = 0)
    (hz : z = z_c + ∑ k, v k * b k) (a : Fin s₀) (i j : Fin 5) :
    star (d.D j) * star (d.Tcr a) * d.right.fullCol i z = 0 := by
  rw [hz, L38.AffineCols.fullCol, map_add, ← add_assoc, mul_add,
    kernel_lift_linCol d v b h, add_zero]
  exact hc a i j

theorem columns_adjoint
    (h : ∀ a i j, star (d.D j) * star (d.Tcr a) * d.right.fullCol i z = 0)
    (a : Fin s₀) (i j : Fin 5) : star (D_r d z i) * d.Tcr a * d.D j = 0 := by
  simpa only [D_r, star_mul, star_star, star_zero, mul_assoc] using congrArg star (h a i j)

theorem cross_V₁ (h : ∀ a i j, star (D_r d z i) * d.Tcr a * d.D j = 0)
    (a : Fin s₀) :
    d₀' d z * d.Tcr a * d₀ d = 0 ∧ d₀ d * star (d.Tcr a) * d₀' d z = 0 := by
  refine ⟨columns_cross _ _ (h a), columns_cross d.D (D_r d z) ?_⟩
  intro j i
  simpa only [star_mul, star_star, star_zero, mul_assoc] using congrArg star (h a i j)

end Kernel

theorem five_projection {C : Fin 5 → M} (he : Projection e)
    (h : ∀ i j, star (C i) * C j = if i = j then e else 0) :
    Projection (∑ i, C i * star (C i)) :=
  (U07.ColFrame.of_gram he h).projection

theorem five_trace [WStarAlgebra M] (F : II1 M) {C : Fin 5 → M} (he : Projection e)
    (h : ∀ i j, star (C i) * C j = if i = j then e else 0) (hr : 2 * F.tr e = r) :
    2 * F.tr (∑ i, C i * star (C i)) = 5 * r := by
  change 2 * F.tr (U07.frameProj C) = _
  rw [(U07.ColFrame.of_gram he h).tr_frameProj F, ← hr]
  push_cast
  ring

section Span

def T_lin (T_phys : Fin 3 → M) : (Fin 3 → ℂ) →ₗ[ℂ] M where
  toFun x := ∑ i, x i • T_phys i
  map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intros
    simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem vanish_all_three {d₀ d₀' : M} (hl : Piece d₀ Q) (hr : Piece d₀' Q)
    (T_phys : Fin 3 → M) (V₀ : Submodule ℂ (Fin 3 → ℂ)) (v : Fin s₀ → Fin 3 → ℂ)
    (h₀ : ∀ x ∈ V₀, Q * T_lin T_phys x * Q = 0)
    (h₁ : ∀ a, d₀' * T_lin T_phys (v a) * d₀ = 0)
    (span : ∀ i : Fin 3, ∃ x ∈ V₀, ∃ c : Fin s₀ → ℂ,
      Pi.single i (1 : ℂ) = x + ∑ a, c a • v a) (i : Fin 3) :
    d₀' * T_phys i * d₀ = 0 ∧ d₀ * star (T_phys i) * d₀' = 0 := by
  obtain ⟨x,hx,c,hs⟩ := span i
  have hi : T_lin T_phys (Pi.single i 1) = T_phys i := by
    simp [T_lin, Pi.single_apply, ite_smul]
  have hz : d₀' * T_phys i * d₀ = 0 := by
    rw [← hi, hs, map_add, map_sum, mul_add, add_mul, L08.subrect hr hl (h₀ x hx),
      zero_add, Finset.mul_sum, Finset.sum_mul]
    simp only [map_smul, mul_smul_comm, smul_mul_assoc, h₁, smul_zero, Finset.sum_const_zero]
  exact ⟨hz, by simpa only [star_mul, hl.proj.sa, hr.proj.sa, star_zero, mul_assoc]
    using congrArg star hz⟩

end Span

section Windows
variable (d : L38.CrossData n s₀ R S T e)

/-- 标记、幂次、左列、方向。i 只出现在右系数中，无需重复避让。 -/
def powerIndex (n s₀ : ℕ) :
    ((Fin 2 × Fin n) × Fin 5) × Fin s₀ ≃ Fin (2 * n * 5 * s₀) :=
  (Equiv.prodCongr ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans
    finProdFinEquiv) (Equiv.refl _)).trans finProdFinEquiv

def obstacle (u : Fin 2) (t : Fin n) (j : Fin 5) (a : Fin s₀) :=
  let B := star (d.D j) * star (d.Tcr a)
  (if u = 0 then B else B * T) * spow R S t.val

def A_ext (P : M) : Fin (2 * n * 5 * s₀ + 1) → M :=
  Fin.cons (R - P) fun i =>
    let x := (powerIndex n s₀).symm i
    obstacle d x.1.1.1 x.1.1.2 x.1.2 x.2

theorem A_ext_power (P : M) (u : Fin 2) (t : Fin n) (j : Fin 5) (a : Fin s₀) :
    A_ext d P (powerIndex n s₀ (((u,t),j),a)).succ = obstacle d u t j a := by
  simp only [A_ext, Fin.cons_succ, Equiv.symm_apply_apply]

theorem avoids_of_ext {ι : Type*} {v : ι → M} (h : ∀ i k, A_ext d P i * v k = 0) :
    Avoids d v := by
  intro k a j t
  have hp (u : Fin 2) := h (powerIndex n s₀ (((u,t),j),a)).succ k
  simp only [A_ext_power, obstacle] at hp
  exact ⟨by simpa using hp 0, by simpa using hp 1⟩

variable [WStarAlgebra M] (F : II1 M)

theorem rank_obstacle (u : Fin 2) (t : Fin n) (j : Fin 5) (a : Fin s₀) :
    F.rk (obstacle d u t j a) ≤ F.rk (star (d.D j)) ∧ F.rk (star (d.D j)) ≤ F.tr e := by
  have hb := F.rk_mul_left (star (d.D j)) (star (d.Tcr a))
  constructor
  · unfold obstacle
    refine (F.rk_mul_left _ _).trans ?_
    split
    · exact hb
    · exact (F.rk_mul_left _ _).trans hb
  · have h := F.rk_mul_right (d.D j) e
    rw [d.D_src, F.rk_proj d.proj] at h
    rwa [F.rk_star]

theorem window_budget (z_c : M) (hR : Projection R) (hP : Piece P R)
    (hloss : 2 * F.tr (R - P) ≤ 2 * n * r) (heq : 2 * F.tr e = r) :
    2 * (U40.extraLoss F n e z_c + U40.lossExt F (A_ext d P) + F.tr e) ≤
      (4 * (n : ℝ) + 10 * n * s₀ + 1) * r := by
  have hi (i : Fin (2*n*5*s₀)) : F.rk (A_ext d P i.succ) ≤ F.tr e := by
    obtain ⟨⟨⟨⟨u,t⟩,j⟩,a⟩,rfl⟩ := (powerIndex n s₀).surjective i
    rw [A_ext_power]
    exact le_trans (rank_obstacle d F u t j a).1 (rank_obstacle d F u t j a).2
  have hsum : (∑ i : Fin (2*n*5*s₀), F.rk (A_ext d P i.succ)) ≤
      2 * (n : ℝ) * 5 * s₀ * F.tr e := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)
  have hz := U40.extraLoss_le (n := n) (zc := z_c) F d.proj
  rw [U40.lossExt, Fin.sum_univ_succ, show A_ext d P 0 = R - P from rfl,
    F.rk_proj (hP.compl hR).proj]
  rw [← heq] at hloss ⊢
  linarith only [hsum, hz, hloss]

theorem window_budget_book (z_c : M) (hR : Projection R) (hP : Piece P R)
    (hloss : 2 * F.tr (R - P) ≤ 2 * n * r) (heq : 2 * F.tr e = r) :
    2 * (U40.extraLoss F n e z_c + U40.lossExt F (A_ext d P) + F.tr e) ≤
      (4 * (n : ℝ) + 2 * n * (25 * (s₀ : ℝ)) + 1) * r := by
  refine (window_budget d F z_c hR hP hloss heq).trans ?_
  have hr : 0 ≤ r := heq ▸ mul_nonneg (by norm_num) (F.traceFacts.nonneg d.proj)
  linarith only [show 0 ≤ (n : ℝ) * s₀ * r by positivity]

end Windows

section Completion

/-- 保留每个窗、每条补列及右系数的证据，供下游直接读取。 -/
structure RightCompleted (d : L38.CrossData n s₀ R (star T * T) T e)
    (a_r : U37.MomentData n) (L P z_c : M) (win : U40.Idx n → M) (δ : ℝ) where
  z_r : M
  v : U40.Idx n → M
  b : U40.Idx n → M
  assembled : z_r = z_c + ∑ k, v k * b k
  windows : U40.WindowSolution a_r R L T e z_c win (A_ext d P) δ v b
  input : U37.Input a_r R L T e z_r
  isometry : star z_r * z_r = e
  region : P * z_r = z_r
  avoid : Avoids d v
  kernel : d.A_map (∑ k, v k * b k) = 0
  equation : ∀ a i j, star (d.D j) * star (d.Tcr a) * d.right.fullCol i z_r = 0
  adjoint : ∀ a i j, star (D_r d z_r i) * d.Tcr a * d.D j = 0
  cross : ∀ a, d₀' d z_r * d.Tcr a * d₀ d = 0
  reverse : ∀ a, d₀ d * star (d.Tcr a) * d₀' d z_r = 0

namespace RightCompleted
variable {d : L38.CrossData n s₀ R (star T * T) T e} {a_r : U37.MomentData n}
    {win : U40.Idx n → M} (c : RightCompleted d a_r L P z_c win δ)

abbrev D_r := L39.D_r d c.z_r
abbrev d₀' := L39.d₀' d c.z_r
abbrev d₀ (_ : RightCompleted d a_r L P z_c win δ) := L39.d₀ d

theorem v_region (k : U40.Idx n) : P * c.v k = c.v k := by
  have h : (R - P) * c.v k = 0 := c.windows.annihilate 0 k
  rw [sub_mul, (c.windows.columns k).1, sub_eq_zero] at h
  exact h.symm

theorem source (i : Fin 5) : c.D_r i * e = c.D_r i := d.right.full_src i c.z_r

end RightCompleted

variable [WStarAlgebra M] (F : II1 M) (a_r : U37.MomentData n)

/-- §9.10。窗的下界只用较紧的预算，故也可用于正文的宽松预算。 -/
theorem result {d : L38.CrossData n s₀ R (star T * T) T e}
    (hp : U37.IsAllPos a_r.w) (p : L38.SmallParticular d P K₂ κ c₀)
    (hsmall : ‖p.z_c‖ ≤ U40.tolZc a_r)
    (hR : Projection R) (hL : Projection L) (hRL : R * L = 0)
    (hLT : L * T = T) (hTR : T * R = T)
    (hP : Piece P R) (hloss : 2 * F.tr (R - P) ≤ 2 * n * r) (heq : 2 * F.tr e = r)
    (win : U40.Idx n → M) (hw : ∀ i, Piece (win i) R)
    (hcomm : ∀ i, win i * (star T * T) = (star T * T) * win i)
    (ho : Pairwise fun i j => win i * win j = 0)
    (hd : ∀ i, ‖(star T * T - a_r.d i ^ 2 • R) * win i‖ ≤ δ)
    (hδ : U40.windowError n δ ≤ U40.tolEps a_r)
    (mass : ∀ i, (4 * (n : ℝ) + 10 * n * s₀ + 1) * r ≤ 2 * F.tr (win i)) :
    Nonempty (RightCompleted d a_r L P p.z_c win δ) := by
  have hc : R * p.z_c = p.z_c := by
    calc
      _ = R * (P * p.z_c) := by rw [p.rect.1]
      _ = p.z_c := by rw [← mul_assoc, hP.left, p.rect.1]
  have cost := window_budget d F p.z_c hR hP hloss heq
  obtain ⟨z,hz,_,hA,v,b,he,hwin⟩ := U40.result a_r F hp hR hL hRL hLT hTR d.proj
    d.right.S_norm hc p.rect.2 hsmall win hw hcomm ho hd hδ (A_ext d P)
    (fun i => by linarith only [cost, mass i])
  have reg : P * z = z := by
    have h : (R - P) * z = (R - P) * p.z_c := hA 0
    rw [sub_mul, sub_mul, hz.rz, hc, p.rect.1, sub_self, sub_eq_zero] at h
    exact h.symm
  have avoid := avoids_of_ext d hwin.annihilate
  have eq := preserve_eq95 d v b avoid (z_c := p.z_c) p.equation he
  have adj := columns_adjoint d eq
  exact ⟨z,v,b,he,hwin,hz,hz.isometry,reg,avoid,kernel_lift_A d v b avoid,eq,adj,
    fun a => (cross_V₁ d adj a).1, fun a => (cross_V₁ d adj a).2⟩

theorem of_rows {Y : M} {w loss mass : ℝ} {B win : U40.Idx n → M}
    {d : L38.CrossData n s₀ R (U35.S R L Y) (U35.T R L Y) e}
    (hp : U37.IsAllPos a_r.w) (p : L38.SmallParticular d P K₂ κ c₀)
    (hsmall : ‖p.z_c‖ ≤ U40.tolZc a_r)
    (rows : U35.Rows F Y Q R L w loss)
    (hP : Piece P R) (hloss : 2 * F.tr (R - P) ≤ 2 * n * r) (heq : 2 * F.tr e = r)
    (hw : ∀ i, U35.Window F Y Q R L (B i) (win i))
    (ho : Pairwise fun i j => win i * win j = 0)
    (hd : ∀ i, ‖(U35.S R L Y - a_r.d i ^ 2 • R) * win i‖ ≤ δ)
    (hδ : U40.windowError n δ ≤ U40.tolEps a_r)
    (massW : ∀ i, mass < 2 * F.tr (win i))
    (hm : (4 * (n : ℝ) + 2 * n * (25 * (s₀ : ℝ)) + 1) * r ≤ mass) :
    Nonempty (RightCompleted d a_r L P p.z_c win δ) := by
  have hr : 0 ≤ r := heq ▸ mul_nonneg (by norm_num) (F.traceFacts.nonneg d.proj)
  apply result F a_r hp p hsmall rows.projR rows.projL rows.orth rows.rangeT rows.sourceT
    hP hloss heq win (fun i => (hw i).pieceR) (fun i => (hw i).commS) ho hd hδ
  intro i
  refine le_trans ?_ (hm.trans (massW i).le)
  linarith only [show 0 ≤ (n : ℝ) * s₀ * r by positivity]

end Completion

section Model
open scoped Matrix
variable {a : U37.MomentData n} {Y : M}

/-- 将 (7.8) 的两组幂系数写回 L13 的两排坐标。这一矩阵与 z 无关。 -/
def modelCols (m : U37.ScalarModel a) (f : L38.AffineCols n R S T e) : L14.Cols n 5 M :=
  Matrix.of fun x i => Sum.elim
    (Fin.cons (f.u i) (fun j => ∑ t : Fin n, m.upperVec t.val j • f.c t i))
    (Fin.cons (f.v i) (fun j => ∑ t : Fin n, m.lowerVec t.val j • f.a t i)) x

private theorem change_rows (V : Fin n → M) (A : Fin n → Fin n → ℝ) (b : Fin n → M) :
    (∑ j, V j * ∑ t, A t j • b t) = ∑ t, U37.combine V (A t) * b t := by
  simp only [Finset.mul_sum, U37.combine, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  exact Finset.sum_comm

variable (m : U37.ScalarModel a)
    (f : L38.AffineCols n R (U35.S R L Y) (U35.T R L Y) e)

theorem fullCol_eq_lift (z : M) (i : Fin 5) :
    f.fullCol i z = L13.liftCols (L13.frame m R L Y f.p f.q z) (modelCols m f) i := by
  rw [L13.liftCols, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [L13.frame_p, L13.frame_q, L13.frame_upper, L13.frame_lower, modelCols,
    Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ]
  rw [change_rows _ (fun t : Fin n => m.upperVec t.val) (fun t => f.c t i),
    change_rows _ (fun t : Fin n => m.lowerVec t.val) (fun t => f.a t i)]
  simp only [← m.expand_upper, ← m.expand_lower, U37.upperPower, U37.lowerPower,
    L38.AffineCols.fullCol, L38.AffineCols.constCol, L38.AffineCols.linCol_apply,
    Finset.sum_add_distrib, U35.S]
  abel

/-- 只检查预先确定的有限矩阵的 Gram 等式。实际列由完成矩后的主组给出。 -/
theorem realized_frame [WStarAlgebra M] {F : II1 M}
    (main : L13.MainInterface F m Q R L Y e f.p f.q z)
    {A : L14.Block n M} (color : L14.ColorRows (L13.model m main.colFrame.proj)
      (modelCols m f) A) :
    U07.ColFrame e (fun i => f.fullCol i z) ∧
      Piece (U07.frameProj fun i => f.fullCol i z) Q := by
  let V := L13.frame m R L Y f.p f.q z
  let B := modelCols m f
  have row (x : L14.Idx n) (i : Fin 5) : star (V x) * f.fullCol i z = B x i := by
    rw [fullCol_eq_lift m f, L13.liftCols, Finset.mul_sum, Fintype.sum_eq_single x]
    · rw [← mul_assoc, show star (V x) * V x = e by simpa using main.gram x x]
      exact (color.corner x i).1
    · intro y hy
      rw [← mul_assoc, show star (V x) * V y = 0 by
        simpa only [if_neg (Ne.symm hy)] using main.gram x y, zero_mul]
  have frame : U07.ColFrame e (fun i => f.fullCol i z) := by
    apply U07.ColFrame.of_gram main.colFrame.proj
    intro i j
    change star (f.fullCol i z) * f.fullCol j z = _
    rw [fullCol_eq_lift m f z i, L13.liftCols, star_sum, Finset.sum_mul]
    have eq : (Bᴴ * B) i j = (if i = j then e else 0) := by
      rw [show Bᴴ * B = Matrix.diagonal (fun _ => e) from color.gram,
        Matrix.diagonal_apply]
    rw [← eq, Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro x _
    rw [star_mul, mul_assoc, Matrix.conjTranspose_apply]
    exact congrArg (star (B x i) * ·) (row x j)
  refine ⟨frame, Piece.trans (U37.frame_piece frame main.piece.proj ?_) main.piece⟩
  intro i
  have fix (x : L14.Idx n) : L13.P_main m R L Y f.p f.q z * V x = V x := by
    simpa only [L13.flat, Function.comp_apply, Equiv.apply_symm_apply] using
      main.colFrame.fix ((L13.orderIdx n).symm x)
  change _ * f.fullCol i z = f.fullCol i z
  rw [fullCol_eq_lift m f, L13.liftCols, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [← mul_assoc, fix]

end Model

section Mirror
variable [WStarAlgebra M] {F : II1 M} {X : Fin 3 → M} {J₀ p U u w G : M}
    {cols : Fin 2 → M} {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
    {lim : L06.JointLimit F X p u cols} {W : Finset ℝ} {v : L06.Test}
    {a_r : U37.MomentData n} {win : U40.Idx n → M}

/-- (9.7) 的标准基、原始矩形和全空间形式。 -/
structure ThreeDirections (w a : M) (X : Fin 3 → M) (left right : M) : Prop where
  corner : ∀ i : Fin 3, right * L08.Tcorner w a X (Pi.single i 1) * left = 0
  physical : ∀ i, right * crossOp w a X i * left = 0
  raw : ∀ i, right * (w * ((1 - a) * X i * a)) * left = 0
  adjoint : ∀ i, left * star (crossOp w a X i) * right = 0
  forward : ∀ i, (star w * right * w) * X i * left = 0
  backward : ∀ i, left * X i * (star w * right * w) = 0

local notation "a₀" => U11.half F p u cols v
local notation "Q₀" => L08.Qcorner F X a₀ W

/-- L10.recover_all_cross 在 L07.basis₁ 上用 L08.small_blocks 与 V₀ ⊔ V₁ = ⊤。
不要求 s₀ 非零，也不需要分别选择三个镜像。 -/
theorem cross_all_three (H : L07.ExceptionalData lim W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) (hv : U11.SignFun v)
    (C : U12.MirrorChart F X a₀ (U11.J F p u cols v) w G)
    {left right : M} (hl : Piece left Q₀) (hr : Piece right Q₀)
    (ht : ∀ α, right * L10.Tcr lim w a₀ X α * left = 0) :
    ThreeDirections w a₀ X left right := by
  have eq := L10.recover_all_cross H hX h hv C hl hr ht
  refine ⟨fun i => ?_, fun i => (eq i).1, fun i => ?_, fun i => ?_,
    fun i => (eq i).2, fun i => ?_⟩
  · rw [L10.Tcorner_single]
    exact (eq i).1
  · have hraw := (eq i).1
    rw [C.raw i] at hraw
    exact hraw
  · simpa only [star_mul, hl.proj.sa, hr.proj.sa, star_zero, mul_assoc] using
      congrArg star (eq i).1
  · simpa only [star_mul, star_star, hl.proj.sa, hr.proj.sa, (hX i).1,
      star_zero, mul_assoc] using congrArg star (eq i).2

theorem RightCompleted.cross_all_three
    {d : L38.CrossData n (L07.s₀ lim) R (star T * T) T e}
    (c : RightCompleted d a_r L P z_c win δ)
    (H : L07.ExceptionalData lim W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) (hv : U11.SignFun v)
    (C : U12.MirrorChart F X a₀ (U11.J F p u cols v) w G)
    (ht : d.Tcr = L10.Tcr lim w a₀ X)
    (hl : Piece c.d₀ Q₀) (hr : Piece c.d₀' Q₀) :
    ThreeDirections w a₀ X c.d₀ c.d₀' := by
  apply L39.cross_all_three H hX h hv C hl hr
  rw [← ht]
  exact c.cross

/-- §§9.10–9.11。左列已固定。右侧仅用活动对、可用区和预定的第三色
坐标矩阵。先取矩列，再证明真实五列的 Gram 等式与两个像投影的支撑。 -/
theorem result_all_three (H : L07.ExceptionalData lim W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) (hv : U11.SignFun v)
    (C : U12.MirrorChart F X a₀ (U11.J F p u cols v) w G)
    {Y : M} {width loss mass : ℝ} {B : U40.Idx n → M}
    {d : L38.CrossData n (L07.s₀ lim) R (U35.S R L Y) (U35.T R L Y) e}
    (ht : d.Tcr = L10.Tcr lim w a₀ X)
    (left : U07.ColFrame e d.D) (hl : ∀ j, Q₀ * d.D j = d.D j)
    (hp : U37.IsAllPos a_r.w) (part : L38.SmallParticular d P K₂ κ c₀)
    (hsmall : ‖part.z_c‖ ≤ U40.tolZc a_r)
    (rows : U35.Rows F Y Q R L width loss) (hQ : Piece Q Q₀)
    (pair : U36.ActivePair F R L Y e d.right.p d.right.q)
    (reg : L13.Available F n R L Y e d.right.p d.right.q P)
    (m : U37.ScalarModel a_r) {A : L14.Block n M}
    (color : L14.ColorRows (L13.model m d.proj) (modelCols m d.right) A)
    (heq : 2 * F.tr e = r)
    (hw : ∀ i, U35.Window F Y Q R L (B i) (win i))
    (ho : Pairwise fun i j => win i * win j = 0)
    (hd : ∀ i, ‖(U35.S R L Y - a_r.d i ^ 2 • R) * win i‖ ≤ δ)
    (hδ : U40.windowError n δ ≤ U40.tolEps a_r)
    (massW : ∀ i, mass < 2 * F.tr (win i))
    (hm : (4 * (n : ℝ) + 2 * n * (25 * (L07.s₀ lim : ℝ)) + 1) * r ≤ mass) :
    ∃ c : RightCompleted d a_r L P part.z_c win δ,
      U07.ColFrame e c.D_r ∧ Piece c.d₀ Q₀ ∧ Piece c.d₀' Q₀ ∧
      2 * F.tr c.d₀ = 5 * r ∧ 2 * F.tr c.d₀' = 5 * r ∧
      ThreeDirections w a₀ X c.d₀ c.d₀' := by
  have budget : 2 * F.tr (R - P) ≤ 2 * n * r := by
    rw [map_sub, ← heq, mul_sub]
    exact reg.lossHalf
  obtain ⟨c⟩ := of_rows F a_r hp part hsmall rows reg.piece budget heq hw ho hd hδ massW hm
  have main := L13.main_interface rows pair m c.input (reg.avoid _ c.region)
  obtain ⟨fr,pr⟩ := realized_frame m d.right main color
  have hleft : Piece c.d₀ Q₀ :=
    U37.frame_piece left (L08.corner_identities H.zero_mem C).piece.proj hl
  have hright : Piece c.d₀' Q₀ := pr.trans hQ
  exact ⟨c,fr,hleft,hright,five_trace F d.proj left.gram heq,five_trace F d.proj fr.gram heq,
    c.cross_all_three H hX h hv C ht hleft hright⟩

end Mirror
end
end Compression.Work.L39
