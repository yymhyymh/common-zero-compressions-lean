import Approved
import Nodes.L28
import Nodes.L38
import Nodes.L39
import Nodes.L30
import Nodes.L13
import Nodes.L17
import Nodes.U37

/-! 下册 §§7.15–7.16。五列的换基、误差与移动都在抽象角内完成。
实际取样列只在最后的实现定理中出现。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
namespace Compression.Work.L29
open L14 L17 L18 L19 L20 L21 L27
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
universe u

variable {n : ℕ} {a : U37.MomentData n} {M : Type u} [CStarAlgebra M]
  {R S T e p q : M}

/-- (7.8) 的固定算子所需的界与右支撑。 -/
structure Bounds (R S T e p q : M) : Prop where
  p_norm : ‖p‖ ≤ 1
  q_norm : ‖q‖ ≤ 1
  pe : p * e = p
  qe : q * e = q
  R_norm : ‖R‖ ≤ 1
  S_norm : ‖S‖ ≤ 1
  T_norm : ‖T‖ ≤ 1
  SR : S * R = S

private lemma cornerSum (w : Fin n → ℝ) (b : Fin n → M)
    (hb : ∀ j, InCorner e (b j)) : InCorner e (∑ j, w j • b j) := by
  constructor
  · simp only [Finset.mul_sum, mul_smul_comm, (hb _).1]
  · simp only [Finset.sum_mul, smul_mul_assoc, (hb _).2]

section Change
variable (d : U37.ScalarModel a) (fr : RealFrame (DiagModel.ofScalarModel d))
    (b : Bounds R S T e p q) (N : Cols n 5 M) (hN : ∀ x i, InCorner e (N x i))

/-- 把普通两排变为幂基的右系数。参考系数只取自标量模型与实标架。 -/
def affineOfCols : L38.AffineCols n R S T e where
  p := p
  q := q
  p_norm := b.p_norm
  q_norm := b.q_norm
  pe := b.pe
  qe := b.qe
  R_norm := b.R_norm
  S_norm := b.S_norm
  T_norm := b.T_norm
  SR := b.SR
  u i := N (.inl 0) i
  v i := N (.inr 0) i
  c t i := ∑ j : Fin n, d.C_R t j • N (.inl j.succ) i
  a t i := ∑ j : Fin n, d.C_L t j • N (.inr j.succ) i
  u_mem i := hN _ i
  v_mem i := hN _ i
  c_mem t i := cornerSum (d.C_R t) (fun j => N (.inl j.succ) i) (fun _ => hN _ i)
  a_mem t i := cornerSum (d.C_L t) (fun j => N (.inr j.succ) i) (fun _ => hN _ i)
  c0 t i := if hi : i.val < 4 then (d.C_R *ᵥ fun r => fr.V r ⟨i.val, hi⟩) t else 0
  a0 t i := if i.val < 4 then 0 else (d.C_L *ᵥ fr.g') t

private lemma undo_change (D : Matrix (Fin n) (Fin n) ℝ) (V : Fin n → Fin n → ℝ)
    (right : ∀ j, D *ᵥ V j = Pi.single j 1) (w : Fin n → M) (i : Fin n) :
    ∑ t, V t i • (∑ j, D t j • w j) = w i := by
  let B := Matrix.of fun i j => V j i
  have inv : D * B = 1 := by
    ext i j
    rw [Matrix.one_apply, ← Pi.single_apply]
    exact congrFun (right j) i
  calc
    _ = ∑ j, (B * D) i j • w j := by
      simp only [Matrix.mul_apply, Finset.smul_sum, smul_smul, Finset.sum_smul,
        B, Matrix.of_apply]
      exact Finset.sum_comm
    _ = w i := by simp [Matrix.mul_eq_one_comm.mp inv, Matrix.one_apply, ite_smul]

theorem modelCols_affineOfCols :
    L39.modelCols d (affineOfCols d fr b N hN) = N := by
  ext x i
  cases x with
  | inl j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact undo_change d.C_R (fun t => d.upperVec t.val)
        d.upper_identity (fun r => N (.inl r.succ) i) j
  | inr j =>
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      exact undo_change d.C_L (fun t => d.lowerVec t.val)
        d.lower_identity (fun r => N (.inr r.succ) i) j

/-- 角内求值的零次项为 R。这里允许任意双边支撑在 R 上的 S。 -/
lemma eval_coeffPoly (hS : InCorner R S) (x : Fin n → ℝ) :
    L12.evalCorner R S (L30.coeffPoly x) = ∑ j, x j • U37.spow R S j.val := by
  have hp (j : ℕ) : L12.spow R S j = U37.spow R S j := by
    induction j with
    | zero => simp [L12.spow, U35.rowPow, U37.spow]
    | succ j ih =>
      rw [U37.spow, ← ih, L12.spow, L12.spow, U35.rowPow, U35.rowPow,
        pow_succ', ← mul_assoc, hS.1, ← mul_assoc, hS.2]
  let f : ℕ → ℝ →ₗ[ℝ] M := fun j =>
    (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (L12.spow R S j)
  change Polynomial.lsum f (L30.coeffPoly x) = _
  rw [L30.coeffPoly, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.lsum_apply, Polynomial.sum_monomial_index (x j)
    (fun k t => f k t) (map_zero (f j.val))]
  exact congrArg (fun y => x j • y) (hp j.val)

theorem refOp_affineOfCols (hR : Projection R) (ht : T * R = T) (hs : S = star T * T)
    (i : Fin 5) :
    (affineOfCols d fr b N hN).refOp i = L30.B_u R T S (L30.framePolys d fr) i := by
  have hr : R * star T = star T := by
    simpa only [star_mul, hR.sa] using congrArg star ht
  have hS : InCorner R S := ⟨by rw [hs, ← mul_assoc, hr], b.SR⟩
  by_cases hi : i.val < 4
  · simp only [L38.AffineCols.refOp, affineOfCols, L30.B_u, L30.framePolys,
      if_pos hi, dif_pos hi, zero_smul, add_zero, eval_coeffPoly hS]
  · simp only [L38.AffineCols.refOp, affineOfCols, L30.B_u, L30.framePolys,
      if_neg hi, dif_neg hi, zero_smul, zero_add, eval_coeffPoly hS,
      Finset.mul_sum, mul_smul_comm]

/-- 两个有限行和函数的上确界范数，另加 1 以覆盖活动行。 -/
def changeBound : ℝ :=
  1 + max ‖fun t => ∑ j, |d.C_R t j|‖ ‖fun t => ∑ j, |d.C_L t j|‖

lemma one_le_changeBound : 1 ≤ changeBound d :=
  le_add_of_nonneg_right ((norm_nonneg _).trans (le_max_left _ _))

lemma changeBound_pos : 0 < changeBound d := zero_lt_one.trans_le (one_le_changeBound d)

private lemma row_le (D : Matrix (Fin n) (Fin n) ℝ) (t : Fin n) :
    ∑ j, |D t j| ≤ ‖fun r => ∑ j, |D r j|‖ :=
  (le_abs_self _).trans (norm_le_pi_norm (fun r => ∑ j, |D r j|) t)

private lemma change_error {ε B : ℝ} (hε : 0 ≤ ε) (w : Fin n → ℝ)
    (hw : ∑ j, |w j| ≤ B) (x y : Fin n → M) (h : ∀ j, ‖x j - y j‖ ≤ ε) :
    ‖(∑ j, w j • x j) - ∑ j, w j • y j‖ ≤ B * ε := by
  rw [← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hw hε)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h j) (abs_nonneg _)

variable (he : Projection e)

private lemma upper_ref (t : Fin n) (i : Fin 5) :
    (affineOfCols d fr b N hN).c0 t i • e =
      ∑ j : Fin n, d.C_R t j • (L13.model d he).embedThird fr (.inl j.succ) i := by
  cases i using Fin.lastCases <;>
    simp only [affineOfCols, LocalModel.embedThird, LocalModel.upper, L13.model,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_succ, Fin.lastCases_last,
      Fin.lastCases_castSucc, Fin.val_last, Fin.coe_castSucc, lt_self_iff_false, ↓reduceDIte,
      ↓reduceIte, zero_smul, smul_zero, Finset.sum_const_zero, Fin.eta,
      Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul, Fin.isLt]

private lemma lower_ref (t : Fin n) (i : Fin 5) :
    (affineOfCols d fr b N hN).a0 t i • e =
      ∑ j : Fin n, d.C_L t j • (L13.model d he).embedThird fr (.inr j.succ) i := by
  cases i using Fin.lastCases <;>
    simp only [affineOfCols, LocalModel.embedThird, LocalModel.lower, L13.model,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.cons_succ, Fin.lastCases_last,
      Fin.lastCases_castSucc, Fin.val_last, Fin.coe_castSucc, lt_self_iff_false, ↓reduceDIte,
      ↓reduceIte, zero_smul, smul_zero, Finset.sum_const_zero, Fin.eta,
      Matrix.mulVec, dotProduct, Finset.sum_smul, smul_smul, Fin.isLt]

theorem close_affineOfCols {ε : ℝ} (hε : 0 ≤ ε)
    (h : opNorm (N - (L13.model d he).embedThird fr) ≤ ε) :
    (affineOfCols d fr b N hN).Close (changeBound d * ε) := by
  have entry (x : Idx n) (i : Fin 5) :
      ‖N x i - (L13.model d he).embedThird fr x i‖ ≤ ε :=
    (norm_entry _ x i).trans h
  have le : ε ≤ changeBound d * ε := le_mul_of_one_le_left hε (one_le_changeBound d)
  have scale : max ‖fun t => ∑ j, |d.C_R t j|‖ ‖fun t => ∑ j, |d.C_L t j|‖ ≤
      changeBound d := le_add_of_nonneg_left zero_le_one
  refine ⟨hε.trans le, fun i => ?_, fun i => ?_, fun t i => ?_, fun t i => ?_⟩
  · simpa [affineOfCols, LocalModel.embedThird] using (entry (.inl 0) i).trans le
  · simpa [affineOfCols, LocalModel.embedThird] using (entry (.inr 0) i).trans le
  · rw [upper_ref d fr b N hN he]
    exact change_error hε (d.C_R t) ((row_le _ t).trans ((le_max_left _ _).trans scale))
      (fun j => N (.inl j.succ) i)
      (fun j => (L13.model d he).embedThird fr (.inl j.succ) i)
      (fun _ => entry _ i)
  · rw [lower_ref d fr b N hN he]
    exact change_error hε (d.C_L t) ((row_le _ t).trans ((le_max_right _ _).trans scale))
      (fun j => N (.inr j.succ) i)
      (fun j => (L13.model d he).embedThird fr (.inr j.succ) i)
      (fun _ => entry _ i)

end Change

section Movement
variable {m : DiagModel n} {fr : RealFrame m} {K : LocalModel m M}
    {α β c₀ C₀ C_W C_inv C_R r₀ C ε : ℝ} {v : M}
    {base : MovingBase fr K α β v c₀ C₀ C_W C_inv C_R}
    {h : CornerSA K} {x : SkewBlock K}

/-- 以基点为中间项。第三色基点列的矩形算子范数至多为 1。 -/
theorem moved_gap (sol : L28.Restored base h r₀ C x)
    (h₀ : opNorm (N₀ fr K α β v - K.embedThird fr) < ε)
    (hc : 0 < C) (hh : ‖h‖ < ε / (Real.exp 1 * C)) :
    opNorm (Nmov fr K α β v (raw x) - K.embedThird fr) < ε + ε := by
  have rot : opNorm (U (raw x) - 1) < ε := by
    apply sol.rotation.trans_lt
    rw [mul_comm]
    exact (lt_div_iff₀ (by positivity : 0 < Real.exp 1 * C)).mp hh
  have t := mul_bound (le_refl (opNorm (U (raw x) - 1))) (row_norm base.third)
  rw [Matrix.sub_mul, Matrix.one_mul, mul_one, ← Nmov] at t
  rw [← sub_add_sub_cancel (Nmov fr K α β v (raw x)) (N₀ fr K α β v) (K.embedThird fr)]
  exact (op_add _ _).trans_lt (add_lt_add (t.trans_lt rot) h₀)

end Movement

lemma close_mono {f : L38.AffineCols n R S T e} {ε κ : ℝ}
    (c : f.Close ε) (h : ε ≤ κ) : f.Close κ :=
  ⟨c.nonneg.trans h, fun i => (c.u_le i).trans h, fun i => (c.v_le i).trans h,
    fun t i => (c.c_le t i).trans h, fun t i => (c.a_le t i).trans h⟩


/-- §7.15。先同时满足基点容差和 L28 的小参数条件。固定右逆界后
才缩小输入半径。至此代数、角、活动列及实际取样列均未选定。 -/
theorem result (d : U37.ScalarModel a) (fr : RealFrame (DiagModel.ofScalarModel d))
    (good : FrameGood fr) (κ δ_Z : ℝ) (hκ : 0 < κ) (hz : 0 < δ_Z) :
    ∃ α β c₀ C₀ C_W C_inv C_R r₀ c_h C : ℝ,
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ L24.Small fr α β ∧ L26.WLower fr α β ∧
      ScalarBase fr α β c₀ C₀ ∧ 0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧
      modelBound (DiagModel.ofScalarModel d) ≤ C_W ∧ 0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧
      0 < c_h ∧ c_h < radiusH C_W C_R ∧ 0 < C ∧
      ∀ {A : Type u} [CStarAlgebra A] (R S T e p q v y : A) (he : Projection e),
        Bounds R S T e p q →
        let K := L13.model d he
        K.Input v y →
        ∃ base : MovingBase fr K α β v c₀ C₀ C_W C_inv C_R, CornerTrace K →
          ∀ h : CornerSA K, ‖h‖ < c_h →
          ∃ (x : SkewBlock K) (f : L38.AffineCols n R S T e),
            L28.Restored base h r₀ C x ∧
            (let Z := Zmov fr K α β v (raw x) h.val
             opNorm (Z * K.Xmat v h.val * Z) < δ_Z) ∧
            f.p = p ∧ f.q = q ∧ f.Close κ ∧ (∃ η < κ, f.Close η) ∧
            L39.modelCols d f = Nmov fr K α β v (raw x) ∧
            (Projection R → T * R = T → S = star T * T →
              ∀ i, f.refOp i = L30.B_u R T S (L30.framePolys d fr) i) := by
  have hB := changeBound_pos d
  let ε := κ / changeBound d / 2
  have heps : 0 < ε := half_pos (div_pos hκ hB)
  obtain ⟨δ₁,h₁,_,H₁⟩ := L17.uniform_close.{u} fr heps
  obtain ⟨δ₂,h₂,h₂',H₂⟩ := L28.result.{u} fr good δ_Z hz
  let t := min δ₁ δ₂ / 2
  have ht : 0 < t := half_pos (lt_min h₁ h₂)
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp (half_lt_self (lt_min h₁ h₂))
  have ht' : t < 1 := ht₂.trans_le h₂'
  obtain ⟨hs,hl,l,b,w,i,j,r,c_inv,C,c,hbase,h₃,h₄,hw,hi,hj,hm,hr,hr',_,hci,hC,
    _,hc,ce,G⟩ := H₂ t t ht ht₂ ht ht₂
  have hc' : c < radiusH w j := ce.le.trans_lt ((min_le_left ..).trans_lt hci)
  have hd : 0 < ε / (Real.exp 1 * C) := div_pos heps (mul_pos (Real.exp_pos _) hC)
  refine ⟨t,t,l,b,w,i,j,r,min c (ε / (Real.exp 1 * C)),C,ht,ht',ht,ht',hs,hl,
    hbase,h₃,h₄,hw,hi,hj,hm,hr,hr',lt_min hc hd,(min_le_left ..).trans_lt hc',hC,?_⟩
  intro A inst R S T e p q v y he bounds K hy
  obtain ⟨base,solve⟩ := G K v y hy
  refine ⟨base,?_⟩
  intro tr h hh
  obtain ⟨hc₁,hc₂⟩ := lt_min_iff.mp hh
  obtain ⟨x,sol,small⟩ := solve tr h hc₁
  have gap := moved_gap sol (H₁ t t ht ht₁ ht ht₁ K v y hy) hC hc₂
  rw [show ε + ε = κ / changeBound d from add_halves _] at gap
  have strict := (lt_div_iff₀ hB).mp gap
  rw [mul_comm] at strict
  let N := Nmov fr K t t v (raw x)
  have mem : ∀ a i, InCorner e (N a i) := sol.data.rows.third.corner
  have close := close_affineOfCols d fr bounds N mem he (op_nonneg _) (le_refl _)
  exact ⟨x,affineOfCols d fr bounds N mem,sol,small,rfl,rfl,close_mono close strict.le,
    ⟨_,strict,close⟩,modelCols_affineOfCols d fr bounds N mem,
    refOp_affineOfCols d fr bounds N mem⟩


/-- 只有角迹的构造使用 T01。 -/
theorem result_II1 (d : U37.ScalarModel a) (fr : RealFrame (DiagModel.ofScalarModel d))
    (good : FrameGood fr) (κ δ_Z : ℝ) (hκ : 0 < κ) (hz : 0 < δ_Z) :
    ∃ α β c₀ C₀ C_W C_inv C_R r₀ c_h C : ℝ,
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ L24.Small fr α β ∧ L26.WLower fr α β ∧
      ScalarBase fr α β c₀ C₀ ∧ 0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧
      modelBound (DiagModel.ofScalarModel d) ≤ C_W ∧ 0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧
      0 < c_h ∧ c_h < radiusH C_W C_R ∧ 0 < C ∧
      ∀ {A : Type u} [CStarAlgebra A] [WStarAlgebra A] (R S T e p q v y : A) (he : Projection e),
        Bounds R S T e p q →
        let K := L13.model d he
        K.Input v y →
        ∃ base : MovingBase fr K α β v c₀ C₀ C_W C_inv C_R,
          ∀ factor : II1 A, 0 < factor.tr e →
          ∀ h : CornerSA K, ‖h‖ < c_h →
          ∃ (x : SkewBlock K) (f : L38.AffineCols n R S T e),
            L28.Restored base h r₀ C x ∧
            (let Z := Zmov fr K α β v (raw x) h.val
             opNorm (Z * K.Xmat v h.val * Z) < δ_Z) ∧
            f.p = p ∧ f.q = q ∧ f.Close κ ∧ (∃ η < κ, f.Close η) ∧
            L39.modelCols d f = Nmov fr K α β v (raw x) ∧
            (Projection R → T * R = T → S = star T * T →
              ∀ i, f.refOp i = L30.B_u R T S (L30.framePolys d fr) i) := by
  obtain ⟨α,β,l,b,w,i,j,r,c,C,ha,ha',hb,hb',hs,hl,hbase,h₃,h₄,hw,hi,hj,hm,hr,hr',
    hc,hc',hC,G⟩ := result.{u} d fr good κ δ_Z hκ hz
  refine ⟨α,β,l,b,w,i,j,r,c,C,ha,ha',hb,hb',hs,hl,hbase,h₃,h₄,hw,hi,hj,hm,hr,hr',
    hc,hc',hC,?_⟩
  intro A inst instW R S T e p q v y he bounds K hy
  obtain ⟨base,solve⟩ := G R S T e p q v y he bounds hy
  exact ⟨base,fun factor hpos => solve (CornerTrace.ofII1 factor hpos)⟩

/-- 任意坐标列组的像矩阵提升后等于实际列组的像和。 -/
theorem frameProj_liftCols {k : ℕ} (V : Idx n → M) (N : Cols n k M) :
    U07.frameProj (L13.liftCols V N) = L13.lift V (N * Nᴴ) := by
  rw [L28.lift_sum, U07.frameProj]
  simp only [L13.liftCols, Matrix.mul_apply, Matrix.conjTranspose_apply, star_sum,
    star_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

section Realize
variable {d : U37.ScalarModel a} {L Y : M}
    {f : L38.AffineCols n R (U35.S R L Y) (U35.T R L Y) e}
    {N : Cols n 5 M} {P : Block n M}

/-- 即使没有矩条件，反演等式也同时决定所有后续取样的列与像和。 -/
theorem fullCol_of_model (hp : f.p = p) (hq : f.q = q)
    (eq : L39.modelCols d f = N) (ran : N * Nᴴ = P) (z : M) :
    (∀ i, f.fullCol i z = L13.liftCols (L13.frame d R L Y p q z) N i) ∧
    U07.frameProj (fun i => f.fullCol i z) = L13.lift (L13.frame d R L Y p q z) P := by
  have cols (i : Fin 5) :
      f.fullCol i z = L13.liftCols (L13.frame d R L Y p q z) N i := by
    rw [L39.fullCol_eq_lift d f, hp, hq, eq]
  refine ⟨cols,?_⟩
  rw [funext cols, frameProj_liftCols, ran]

end Realize

/-- 已有主组接口时，把固定的五列接到 L39 的实际列组。 -/
theorem of_main [WStarAlgebra M] {F : II1 M} {d : U37.ScalarModel a}
    {Q L Y z : M} {f : L38.AffineCols n R (U35.S R L Y) (U35.T R L Y) e}
    {N : Cols n 5 M} {P : Block n M}
    (mi : L13.MainInterface F d Q R L Y e p q z)
    (hp : f.p = p) (hq : f.q = q) (eq : L39.modelCols d f = N)
    (color : ColorRows (L13.model d mi.colFrame.proj) N P) :
    (∀ i, f.fullCol i z = L13.liftCols (L13.frame d R L Y p q z) N i) ∧
    U07.frameProj (fun i => f.fullCol i z) = L13.lift (L13.frame d R L Y p q z) P ∧
    U07.ColFrame e (fun i => f.fullCol i z) ∧ Piece (U07.frameProj fun i => f.fullCol i z) Q := by
  obtain ⟨cols,proj⟩ := fullCol_of_model hp hq eq color.range_eq z
  have main : L13.MainInterface F d Q R L Y e f.p f.q z := by rw [hp,hq]; exact mi
  exact ⟨cols,proj,L39.realized_frame d f main (eq.symm ▸ color : ColorRows _ _ P)⟩

/-- §7.15 的因子接口。Rows 提供两排算子的界及边界，Prepared 提供
活动对与正角迹。先输出 L38、L39 所需的参数，最后才接收矩列和避让证明。 -/
theorem of_prepared (d : U37.ScalarModel a) (fr : RealFrame (DiagModel.ofScalarModel d))
    (good : FrameGood fr) (κ δ_Z : ℝ) (hκ : 0 < κ) (hz : 0 < δ_Z) :
    ∃ α β c₀ C₀ C_W C_inv C_R r₀ c_h C : ℝ,
      0 < α ∧ α < 1 ∧ 0 < β ∧ β < 1 ∧ L24.Small fr α β ∧ L26.WLower fr α β ∧
      ScalarBase fr α β c₀ C₀ ∧ 0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧
      modelBound (DiagModel.ofScalarModel d) ≤ C_W ∧ 0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧
      0 < c_h ∧ c_h < radiusH C_W C_R ∧ 0 < C ∧
      ∀ {A : Type u} [CStarAlgebra A] [WStarAlgebra A] {F : II1 A}
        {Q R L Y e p q ok : A} {width loss w : ℝ},
        U35.Rows F Y Q R L width loss →
        ∀ prep : L13.Prepared F n R L Y e p q ok w, ‖L13.h R Y p‖ < c_h →
        let K := L13.model d prep.active.frame.proj
        let v := L13.s F R L Y p
        let y := L13.h R Y p
        let h : CornerSA K := ⟨y,prep.active.hCorner,prep.active.hSa⟩
        ∃ (base : MovingBase fr K α β v c₀ C₀ C_W C_inv C_R) (x : SkewBlock K)
          (f : L38.AffineCols n R (U35.S R L Y) (U35.T R L Y) e),
          let N := Nmov fr K α β v (raw x)
          let P₃ := Pi3mov fr K α β v (raw x)
          let Z := Zmov fr K α β v (raw x) y
          let B := opNorm (Z * K.Xmat v y * Z)
          L28.Restored base h r₀ C x ∧ B < δ_Z ∧
          f.p = p ∧ f.q = q ∧ f.Close κ ∧ (∃ η < κ, f.Close η) ∧
          f.refOp = L30.B_u R (U35.T R L Y) (U35.S R L Y) (L30.framePolys d fr) ∧
          L39.modelCols d f = N ∧ ColorRows K (L39.modelCols d f) P₃ ∧
          ∀ z : A, U37.Input a R L (U35.T R L Y) e z → L13.Avoid n R L Y p q z →
            let V := L13.frame d R L Y p q z
            let P₁ := L13.lift V (Pi1mov fr K α (raw x))
            let P₂ := L13.lift V (Pi2mov fr K α β v (raw x))
            let d₀ := L13.lift V P₃
            let Z' := L13.lift V Z
            L13.MainInterface F d Q R L Y e p q z ∧
            (∀ i, f.fullCol i z = L13.liftCols V N i) ∧
            U07.frameProj (fun i => f.fullCol i z) = d₀ ∧
            U07.ColFrame e (fun i => f.fullCol i z) ∧ Piece d₀ Q ∧
            L28.Lifted F.tr Q Y e y (L13.P_main d R L Y p q z) P₁ P₂ d₀ Z' n B ∧
            F.tr (comp Z' Y) = 0 ∧ ‖comp Z' Y‖ < δ_Z := by
  obtain ⟨α,β,l,b,w,i,j,r,c,C,ha,ha',hb,hb',hs,hl,hbase,h₃,h₄,hw,hi,hj,hm,hr,hr',
    hc,hc',hC,G⟩ := result_II1.{u} d fr good κ δ_Z hκ hz
  refine ⟨α,β,l,b,w,i,j,r,c,C,ha,ha',hb,hb',hs,hl,hbase,h₃,h₄,hw,hi,hj,hm,hr,hr',
    hc,hc',hC,?_⟩
  intro A inst instW F Q R L Y e p q ok width loss w' rows prep hh K v y h
  have act := prep.active
  have he := act.frame.proj
  have nt : ‖U35.T R L Y‖ ≤ 1 := by
    have ns := rows.normS
    rw [U35.S, CStarRing.norm_star_mul_self] at ns
    nlinarith
  have bounds : Bounds R (U35.S R L Y) (U35.T R L Y) e p q :=
    ⟨L38.isometry_norm he act.pIso,L38.isometry_norm he act.qIso,act.pSrc,act.qSrc,
      L19.proj_norm rows.projR,rows.normS,nt,rows.cornerS.2⟩
  have input : K.Input v y :=
    ⟨act.sCorner,act.hCorner,act.sSa,act.hSa,prep.nonneg,prep.contract⟩
  obtain ⟨base,solve⟩ := G R _ _ e p q v y he bounds input
  obtain ⟨x,f,sol,small,hp,hq,close,strict,eq,ref⟩ := solve F prep.rowPos h hh
  refine ⟨base,x,f,sol,small,hp,hq,close,strict,funext (ref rows.projR rows.sourceT rfl),
    eq,?_,?_⟩
  · rw [eq]
    exact sol.data.rows.third
  intro z iz az
  have mi := L13.main_interface rows act d iz az
  obtain ⟨cols,proj,cf,piece⟩ := of_main mi hp hq eq sol.data.rows.third
  obtain ⟨lifted,centered⟩ := L28.lifted_main mi sol
  rw [proj] at piece
  exact ⟨mi,cols,proj,cf,piece,lifted,centered,lifted.norm.trans_lt small⟩

/-- §7.16。第二色扣除保留的一行后再单独把它计入总数。 -/
theorem row_counts (n : ℕ) (hn : 4 ≤ n) :
    (n - 3) + (n - 1) + 1 + 5 = 2 * (n + 1) := by omega

theorem row_counts_75 :
    (75 - 3 : ℕ) = 72 ∧ (75 - 1 : ℕ) = 74 ∧ (72 + 74 + 1 + 5 : ℕ) = 152 ∧
      2 * (75 + 1 : ℕ) = 152 := by decide

end
end Compression.Work.L29
