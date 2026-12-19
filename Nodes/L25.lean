import Approved
import Nodes.L24

/-! L25 · §§7.10–7.11. 全域复原、迹伴随与原坐标中的右逆。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
open CStarMatrix (ofMatrix)
namespace Compression.Work.L25
open L14 L17 L18 L19 L20 L21 L24
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
universe u

variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
variable {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s : M}
variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-! ### 最后一次投影
L21 的前两个投影已包含取自伴部。嵌入只遗忘目标约束，保留角支撑。 -/

def projTarget : RawOut L →L[ℝ] LTarget fr L α β s :=
  ((projA base).comp (rowIn L)).prodMap
    (((projB base).comp (rowIn L)).prodMap
      ((projW base).prodMap (ContinuousLinearMap.id ℝ (CornerElem L))))

def inclTarget (_base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    LTarget fr L α β s →L[ℝ] RawOut L :=
  LinearMap.mkContinuous
    { toFun := rawOfTarget
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun y => by rw [one_mul]; exact le_rfl)

theorem inclTarget_apply (y : LTarget fr L α β s) :
    inclTarget base y = rawOfTarget y := rfl

theorem projTarget_inclTarget (y : LTarget fr L α β s) :
    projTarget base (inclTarget base y) = y :=
  Prod.ext (projA_fixed base y.1) (Prod.ext (projB_fixed base y.2.1)
    (Prod.ext (projW_fixed base y.2.2.1) rfl))

theorem projTarget_adjoint (t : CornerTrace L) :
    IsAdjoint (rawPair t) (targetPair t) (projTarget base) (inclTarget base) := by
  intro x y
  rw [← rawPair_target]
  have a := (projA_adjoint t base).symm (subPair_isPairing t).symm
    (opPair_isPairing t).symm x.1.val y.1
  have b := (projB_adjoint t base).symm (subPair_isPairing t).symm
    (opPair_isPairing t).symm x.2.1.val y.2.1
  have w := (projW_adjoint t base).symm (subPair_isPairing t).symm
    (subPair_isPairing t).symm x.2.2.1 y.2.2.1
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) a b) w)
    (rfl : cornerPair t y.2.2.2 x.2.2.2 = _)

theorem inclTarget_bound : ‖inclTarget base‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro y
  rw [one_mul]
  exact le_rfl

private lemma box_sa_bound {P X : L20.Sq n M} (hp : Projection P)
    {r : ℝ} (hx : opNorm X ≤ r) : opNorm (box P (saPart X)) ≤ r := by
  have h : opNorm (saPart X) ≤ r := by
    rw [saPart, op_smul]
    have e := op_add X Xᴴ
    rw [op_star] at e
    norm_num
    linarith
  simpa only [one_mul, mul_one] using mul_bound (mul_bound (op_proj hp) h) (op_proj hp)

/-- 取直积的最大范数。两个对角投影各至多用到两项压缩。 -/
theorem projTarget_bound : ‖projTarget base‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  have a : opNorm (mat x.1.val) ≤ ‖x‖ := le_max_left _ _
  have h : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have b : opNorm (mat x.2.1.val) ≤ ‖x‖ := (le_max_left _ _).trans h
  have k : ‖x.2.2‖ ≤ ‖x‖ := (le_max_right _ _).trans h
  have w : opNorm (mat x.2.2.1.val) ≤ ‖x‖ := (le_max_left _ _).trans k
  have d : ‖x.2.2.2‖ ≤ ‖x‖ := (le_max_right _ _).trans k
  rw [two_mul]
  have e := le_add_of_nonneg_right (a := ‖x‖) (norm_nonneg x)
  refine max_le ?_ (max_le ?_ (max_le ?_ (d.trans e)))
  · exact add_bound (box_sa_bound (topFrame base).proj a)
      (box_sa_bound (firstFrame base).proj a)
  · change opNorm (PL fr L α β s (saPart (mat x.2.1.val))) ≤ _
    unfold PL
    exact (norm_sub_le (ofMatrix _) (ofMatrix _)).trans (add_le_add
      (box_sa_bound (secondFrame base).proj b) (box_sa_bound (zFrame base).proj b))
  · change opNorm (mat (projW base x.2.2.1).val) ≤ _
    rw [projW_apply]
    exact (mul_bound (op_proj (firstFrame base).proj) w).trans ((one_mul _).le.trans e)

/-! ### 全域复原与反向复原 -/

def Jmap : RowMat L →L[ℝ] LTarget fr L α β s :=
  (projTarget base).comp (rawRecover base)

def Jdag : LTarget fr L α β s →L[ℝ] RowMat L :=
  (rawRecoverDag base).comp (inclTarget base)

def R_Lmap : LTarget fr L α β s →L[ℝ] RowMat L := (1 / 2 : ℝ) • Jdag base

theorem Jmap_Rmap (hA : CondA fr) (hs : Small fr α β) (y : LTarget fr L α β s) :
    Jmap base (Rmap base y) = y := by
  rw [Jmap, ContinuousLinearMap.comp_apply, rawRecover_Rmap base hA hs]
  exact projTarget_inclTarget base y

theorem Jmap_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (targetPair t) (Jmap base) (Jdag base) :=
  (rawRecover_adjoint base t).comp (projTarget_adjoint base t)

theorem Lmap_right_inverse (hA : CondA fr) (hs : Small fr α β) (t : CornerTrace L) :
    ∀ y, Lmap base (R_Lmap base y) = y :=
  right_inverse_of_left_inverse base t (Jmap base) (Jdag base)
    (Jmap_adjoint base t) (Jmap_Rmap base hA hs)

theorem uniform_bounds (fr : RealFrame m) (α β : ℝ) (hs : Small fr α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖Jmap p‖ ≤ C ∧ ‖Jdag p‖ ≤ C ∧ ‖R_Lmap p‖ ≤ C := by
  obtain ⟨B, hB, h⟩ := L24.uniform_bounds.{u} fr α β hs
  refine ⟨B * 2, by positivity, ?_⟩
  intro N inst K v c d w i r p
  obtain ⟨hf, hg⟩ := h K p
  have hd : ‖Jdag p‖ ≤ B := (L24.comp_le (inclTarget_bound p) hg).trans (one_mul B).le
  have hr : ‖R_Lmap p‖ ≤ B := (L24.scale_le (1/2) hd).trans
    (mul_le_of_le_one_left hB.le (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]; norm_num))
  have hb : B ≤ B * 2 := by linarith
  exact ⟨L24.comp_le hf (projTarget_bound p), hd.trans hb, hr.trans hb⟩

/-! ### 回到原坐标
L20 的 fromReduced 同时处理两处缩放和标架变换。反自伴非对角方向
在第三色交叉块的导数为零，故 L26 可以直接叠加上排旋转。 -/

def R_four : ReducedTarget fr L →L[ℝ] SkewBlock L :=
  (Ω_offCLM L).comp ((R_Lmap base).comp (fromReduced base))

theorem R_four_right_inverse (hA : CondA fr) (hs : Small fr α β) (t : CornerTrace L)
    (y : ReducedTarget fr L) :
    splitTarget fr L (fderiv ℝ (realEquations fr L α β s 0) 0 (R_four base y)) = (y, 0) := by
  -- 仅放大 L20 求导时所用的范数上界，实际基点及坐标不变。
  have p : MovingBase fr L α β s c₀ C₀ C_W C_inv (max 1 C_R) :=
    { base with normR := base.normR.trans (le_max_right _ _) }
  have hp : 0 < max 1 C_R := zero_lt_one.trans_le (le_max_left _ _)
  rw [(fderiv_eqMap_zero p hp).2, R_four, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, off_coordinates, ← toReduced_Lmap base,
    Lmap_right_inverse base hA hs t, (equiv_reduced base).1]

private lemma op_fromCols (A B : L20.Sq n M) :
    opNorm (Matrix.fromCols A B) ≤ opNorm A + opNorm B := by
  rw [← op_star, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
  exact (op_fromRows _ _).trans (by rw [op_star, op_star])

theorem Ω_offCLM_bound (L : LocalModel m M) : ‖Ω_offCLM L‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro V
  let X := mat V.val
  change opNorm (Ω_off X) ≤ 2 * opNorm X
  rw [Ω_off, ← Matrix.fromRows_fromCols_eq_fromBlocks, two_mul]
  have hz : opNorm (0 : L20.Sq n M) = 0 :=
    (norm_zero : ‖(0 : CStarMatrix (Row n) (Row n) M)‖ = 0)
  have hn : opNorm (-X) = opNorm X := norm_neg (ofMatrix X)
  exact (op_fromRows _ _).trans ((add_le_add (op_fromCols _ _) (op_fromCols _ _)).trans
    (by rw [hz, hn, op_star, zero_add, add_zero]))

set_option synthInstance.maxHeartbeats 80000 in
theorem R_four_bound {B : ℝ} (hb : ‖R_Lmap base‖ ≤ B) :
    ‖R_four base‖ ≤ coordBound n * B * 2 :=
  L24.comp_le (L24.comp_le (fromReduced_bound base) hb) (Ω_offCLM_bound L)

theorem uniform_all_bounds (fr : RealFrame m) (α β : ℝ) (hs : Small fr α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖Jmap p‖ ≤ C ∧ ‖Jdag p‖ ≤ C ∧ ‖R_Lmap p‖ ≤ C ∧ ‖R_four p‖ ≤ C := by
  obtain ⟨B, hB, h⟩ := uniform_bounds.{u} fr α β hs
  let C := max B (coordBound n * B * 2)
  have hb : B ≤ C := le_max_left _ _
  refine ⟨C, hB.trans_le hb, ?_⟩
  intro N inst K v c d w i r p
  obtain ⟨a, b, g⟩ := h K p
  exact ⟨a.trans hb, b.trans hb, g.trans hb, (R_four_bound p g).trans (le_max_right _ _)⟩

/-- §7.10. 迹用于验证伴随和右逆。算子范数的共同上界在选取代数和基点之前确定。 -/
theorem result (hA : CondA fr) (hs : Small fr α β) (t : CornerTrace L) :
    (∀ y, Jmap base (Rmap base y) = y) ∧
    IsAdjoint (rowPair t) (targetPair t) (Jmap base) (Jdag base) ∧
    (∀ y, Lmap base (R_Lmap base y) = y) ∧
    (∀ y, splitTarget fr L (fderiv ℝ (realEquations fr L α β s 0) 0 (R_four base y)) = (y, 0)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖Jmap p‖ ≤ C ∧ ‖Jdag p‖ ≤ C ∧ ‖R_Lmap p‖ ≤ C ∧ ‖R_four p‖ ≤ C :=
  ⟨Jmap_Rmap base hA hs, Jmap_adjoint base t, Lmap_right_inverse base hA hs t,
    R_four_right_inverse base hA hs t, uniform_all_bounds fr α β hs⟩

/-- 非零角的归一迹由 L21 构造，其有界性使用 T01。 -/
theorem result_II1 [WStarAlgebra M] (hA : CondA fr) (hs : Small fr α β)
    (F : II1 M) (he : 0 < F.tr L.e) :
    let t := CornerTrace.ofII1 F he
    (∀ y, Jmap base (Rmap base y) = y) ∧
    IsAdjoint (rowPair t) (targetPair t) (Jmap base) (Jdag base) ∧
    (∀ y, Lmap base (R_Lmap base y) = y) ∧
    (∀ y, splitTarget fr L (fderiv ℝ (realEquations fr L α β s 0) 0 (R_four base y)) = (y, 0)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖Jmap p‖ ≤ C ∧ ‖Jdag p‖ ≤ C ∧ ‖R_Lmap p‖ ≤ C ∧ ‖R_four p‖ ≤ C :=
  result base hA hs (CornerTrace.ofII1 F he)

end
end Compression.Work.L25
