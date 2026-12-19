import Approved

/-! U14 · 上册 §5.1–5.3。压缩迭代只要求值域 G 完备。
半径和门槛先于空间、右逆和方程选取。 -/

noncomputable section

namespace Compression.Work.U14
open Metric Compression.Library

set_option autoImplicit false
universe u v t

section Residual
variable {E : Type u} {G : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

omit [NormedSpace ℝ G] in
/-- 闭球上压缩常数为 1/2 时的不动点和位移估计。 -/
theorem half_contract {a : ℝ} (ha : 0 ≤ a) (f : G → G)
    (first : ‖f 0‖ ≤ a / 2)
    (lip : ∀ x ∈ closedBall (0 : G) a, ∀ y ∈ closedBall (0 : G) a,
      ‖f x - f y‖ ≤ 1 / 2 * ‖x - y‖) :
    ∃ w ∈ closedBall (0 : G) a, f w = w ∧ ‖w‖ ≤ 2 * ‖f 0‖ :=
  Compression.Library.half_contract ha f first lip

/-- §5.2。在 w 的闭球上验证导数，保留参数 w 与解 R w 的两个估计。 -/
theorem small_residual (Φ : E → G) (R : G →L[ℝ] E) (D : G → E →L[ℝ] G)
    {a : ℝ} (ha : 0 ≤ a) (h0 : ‖Φ 0‖ ≤ a / 2)
    (hd : ∀ w ∈ closedBall (0 : G) a, HasFDerivAt Φ (D w) (R w))
    (hbd : ∀ w ∈ closedBall (0 : G) a,
      ‖ContinuousLinearMap.id ℝ G - (D w).comp R‖ ≤ 1 / 2) :
    ∃ w ∈ closedBall (0 : G) a, Φ (R w) = 0 ∧
      ‖w‖ ≤ 2 * ‖Φ 0‖ ∧ ‖R w‖ ≤ 2 * ‖R‖ * ‖Φ 0‖ :=
  Compression.Library.small_residual Φ R D ha h0 hd hbd

/-- 显式给出解 x 及其原像。 -/
theorem small_residual_root (Φ : E → G) (R : G →L[ℝ] E) (D : G → E →L[ℝ] G)
    {a : ℝ} (ha : 0 ≤ a) (h0 : ‖Φ 0‖ ≤ a / 2)
    (hd : ∀ w ∈ closedBall (0 : G) a, HasFDerivAt Φ (D w) (R w))
    (hbd : ∀ w ∈ closedBall (0 : G) a,
      ‖ContinuousLinearMap.id ℝ G - (D w).comp R‖ ≤ 1 / 2) :
    ∃ w ∈ closedBall (0 : G) a, ∃ x, x = R w ∧ Φ x = 0 ∧
      ‖w‖ ≤ 2 * ‖Φ 0‖ ∧ ‖x‖ ≤ 2 * ‖R‖ * ‖Φ 0‖ := by
  obtain ⟨w, hw, hz, hw', hx⟩ := small_residual Φ R D ha h0 hd hbd
  exact ⟨w, hw, R w, rfl, hz, hw', hx⟩

/-- 移项不改变导数。 -/
theorem small_residual_target (Ψ : E → G) (b : G) (R : G →L[ℝ] E) (D : G → E →L[ℝ] G)
    {a : ℝ} (ha : 0 ≤ a) (h0 : ‖Ψ 0 - b‖ ≤ a / 2)
    (hd : ∀ w ∈ closedBall (0 : G) a, HasFDerivAt Ψ (D w) (R w))
    (hbd : ∀ w ∈ closedBall (0 : G) a,
      ‖ContinuousLinearMap.id ℝ G - (D w).comp R‖ ≤ 1 / 2) :
    ∃ w ∈ closedBall (0 : G) a, ∃ x, x = R w ∧ Ψ x = b ∧
      ‖w‖ ≤ 2 * ‖Ψ 0 - b‖ ∧ ‖x‖ ≤ 2 * ‖R‖ * ‖Ψ 0 - b‖ := by
  obtain ⟨w, hw, x, he, hz, hw', hx⟩ := small_residual_root (fun x => Ψ x - b) R D
    ha h0 (fun w hw => (hd w hw).sub_const b) hbd
  exact ⟨w, hw, x, he, sub_eq_zero.mp hz, hw', hx⟩

end Residual

/-! §5.3。两个四分之一分别控制基点误差和球内变化。 -/

def uniformRadius (B C r₀ : ℝ) : ℝ := min (r₀ / C) (1 / (4 * B * C ^ 2))

def uniformDelta (B C r₀ : ℝ) : ℝ :=
  min (1 / (4 * B * C)) (uniformRadius B C r₀ / (2 * B))

def uniformEta (B C r₀ : ℝ) : ℝ :=
  min (1 / (4 * C)) (uniformRadius B C r₀ / 2)

section Uniform
variable {B C r₀ : ℝ}

theorem uniformRadius_pos (hB : 1 ≤ B) (hC : 1 ≤ C) (hr : 0 < r₀) :
    0 < uniformRadius B C r₀ := by
  unfold uniformRadius
  positivity

theorem uniformDelta_pos (hB : 1 ≤ B) (hC : 1 ≤ C) (hr : 0 < r₀) :
    0 < uniformDelta B C r₀ := by
  have ha := uniformRadius_pos hB hC hr
  unfold uniformDelta
  positivity

theorem uniformEta_pos (hB : 1 ≤ B) (hC : 1 ≤ C) (hr : 0 < r₀) :
    0 < uniformEta B C r₀ := by
  have ha := uniformRadius_pos hB hC hr
  unfold uniformEta
  positivity

theorem uniformRadius_bounds (hB : 1 ≤ B) (hC : 1 ≤ C) :
    C * uniformRadius B C r₀ ≤ r₀ ∧ B * C ^ 2 * uniformRadius B C r₀ ≤ 1 / 4 := by
  have h₁ : uniformRadius B C r₀ ≤ r₀ / C := min_le_left _ _
  have h₂ : uniformRadius B C r₀ ≤ 1 / (4 * B * C ^ 2) := min_le_right _ _
  constructor
  · rw [mul_comm]
    exact (le_div_iff₀ (by positivity : 0 < C)).mp h₁
  · linarith only [(le_div_iff₀ (by positivity : 0 < 4 * B * C ^ 2)).mp h₂]

theorem uniformDelta_le_eta (hB : 1 ≤ B) (hC : 1 ≤ C) {δ : ℝ}
    (hd : δ ≤ uniformDelta B C r₀) : B * δ ≤ uniformEta B C r₀ := by
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp hd
  apply le_min
  · apply (le_div_iff₀ (by positivity : 0 < 4 * C)).mpr
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * B * C)).mp h₁]
  · linarith only [(le_div_iff₀ (by positivity : 0 < 2 * B)).mp h₂]

variable {E : Type u} {G : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- η 可取任意统一趋零模量在给定参数处的值。 -/
theorem small_residual_modulus (hB : 1 ≤ B) (hC : 1 ≤ C) (hr : 0 < r₀)
    {η : ℝ} (hη : 0 ≤ η) (hsmall : η ≤ uniformEta B C r₀)
    (Φ : E → G) (L : E →L[ℝ] G) (R : G →L[ℝ] E) (D : E → E →L[ℝ] G)
    (hLR : L.comp R = ContinuousLinearMap.id ℝ G) (hR : ‖R‖ ≤ C)
    (h0 : ‖Φ 0‖ ≤ η)
    (hd : ∀ x ∈ closedBall (0 : E) r₀, HasFDerivAt Φ (D x) x)
    (hbd : ∀ x ∈ closedBall (0 : E) r₀, ‖D x - L‖ ≤ η + B * ‖x‖) :
    ∃ w ∈ closedBall (0 : G) (uniformRadius B C r₀), ∃ x, x = R w ∧ Φ x = 0 ∧
      ‖w‖ ≤ 2 * ‖Φ 0‖ ∧ ‖x‖ ≤ 2 * C * ‖Φ 0‖ ∧ 2 * C * ‖Φ 0‖ ≤ 2 * C * η := by
  let a := uniformRadius B C r₀
  have ha : 0 < a := uniformRadius_pos hB hC hr
  have hB' : 0 ≤ B := by positivity
  have hC' : 0 ≤ C := by positivity
  obtain ⟨hCa, hquad⟩ := uniformRadius_bounds (r₀ := r₀) hB hC
  obtain ⟨hlin, hfirst⟩ := le_min_iff.mp hsmall
  have hhalf : (η + B * (C * a)) * C ≤ 1 / 2 := by
    dsimp [a]
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * C)).mp hlin, hquad]
  have bound (w : G) (hw : w ∈ closedBall (0 : G) a) : ‖R w‖ ≤ C * a := by
    rw [mem_closedBall, dist_zero_right] at hw
    exact (R.le_opNorm w).trans (mul_le_mul hR hw (norm_nonneg _) hC')
  have inside (w : G) (hw : w ∈ closedBall (0 : G) a) : R w ∈ closedBall (0 : E) r₀ := by
    rw [mem_closedBall, dist_zero_right]
    exact (bound w hw).trans hCa
  have defect (w : G) (hw : w ∈ closedBall (0 : G) a) :
      ‖ContinuousLinearMap.id ℝ G - (D (R w)).comp R‖ ≤ 1 / 2 := by
    rw [← hLR, ← ContinuousLinearMap.sub_comp]
    calc
      ‖(L - D (R w)).comp R‖ ≤ ‖L - D (R w)‖ * ‖R‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (η + B * (C * a)) * C := by
        rw [norm_sub_rev]
        exact mul_le_mul ((hbd _ (inside w hw)).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bound w hw) hB')))
          hR (norm_nonneg _) (by positivity)
      _ ≤ 1 / 2 := hhalf
  obtain ⟨w, hw, hz, hw', hx⟩ := small_residual Φ R (fun w => D (R w)) ha.le
    (h0.trans hfirst) (fun w hw => hd _ (inside w hw)) defect
  exact ⟨w, hw, R w, rfl, hz, hw', hx.trans (by gcongr), by gcongr⟩

/-- 一致小残差判据。B、C、r₀ 之外的数据均可逐次改变。 -/
theorem small_residual_uniform (hB : 1 ≤ B) (hC : 1 ≤ C) (hr : 0 < r₀)
    {δ : ℝ} (hδ : 0 ≤ δ) (hsmall : δ ≤ uniformDelta B C r₀)
    (Φ : E → G) (L : E →L[ℝ] G) (R : G →L[ℝ] E) (D : E → E →L[ℝ] G)
    (hLR : L.comp R = ContinuousLinearMap.id ℝ G) (hR : ‖R‖ ≤ C)
    (h0 : ‖Φ 0‖ ≤ B * δ)
    (hd : ∀ x ∈ closedBall (0 : E) r₀, HasFDerivAt Φ (D x) x)
    (hbd : ∀ x ∈ closedBall (0 : E) r₀, ‖D x - L‖ ≤ B * (δ + ‖x‖)) :
    ∃ w ∈ closedBall (0 : G) (uniformRadius B C r₀), ∃ x, x = R w ∧ Φ x = 0 ∧
      ‖w‖ ≤ 2 * ‖Φ 0‖ ∧ ‖x‖ ≤ 2 * C * ‖Φ 0‖ ∧ 2 * C * ‖Φ 0‖ ≤ 2 * B * C * δ := by
  obtain ⟨w, hw, x, he, hz, hw', hx, hfinal⟩ :=
    small_residual_modulus hB hC hr (mul_nonneg (by positivity : 0 ≤ B) hδ)
      (uniformDelta_le_eta hB hC hsmall) Φ L R D hLR hR h0 hd
      (fun x hx => by simpa only [mul_add] using hbd x hx)
  exact ⟨w, hw, x, he, hz, hw', hx, hfinal.trans_eq (by ring)⟩

end Uniform

/-- 参数域任意，同一对界适用于所有纤维。可同时选取解与闭球中的原像。 -/
theorem small_residual_family {ι : Type t} {E : ι → Type u} {G : ι → Type v}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, NormedAddCommGroup (G i)] [∀ i, NormedSpace ℝ (G i)] [∀ i, CompleteSpace (G i)]
    {B C r₀ : ℝ} (hB : 1 ≤ B) (hC : 1 ≤ C) (hr : 0 < r₀)
    (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i) (hsmall : ∀ i, δ i ≤ uniformDelta B C r₀)
    (Φ : ∀ i, E i → G i) (L : ∀ i, E i →L[ℝ] G i) (R : ∀ i, G i →L[ℝ] E i)
    (D : ∀ i, E i → E i →L[ℝ] G i)
    (hLR : ∀ i, (L i).comp (R i) = ContinuousLinearMap.id ℝ (G i)) (hR : ∀ i, ‖R i‖ ≤ C)
    (h0 : ∀ i, ‖Φ i 0‖ ≤ B * δ i)
    (hd : ∀ i, ∀ x ∈ closedBall (0 : E i) r₀, HasFDerivAt (Φ i) (D i x) x)
    (hbd : ∀ i, ∀ x ∈ closedBall (0 : E i) r₀, ‖D i x - L i‖ ≤ B * (δ i + ‖x‖)) :
    ∃ (w : ∀ i, G i) (x : ∀ i, E i), ∀ i,
      w i ∈ closedBall (0 : G i) (uniformRadius B C r₀) ∧ x i = R i (w i) ∧ Φ i (x i) = 0 ∧
      ‖w i‖ ≤ 2 * ‖Φ i 0‖ ∧ ‖x i‖ ≤ 2 * C * ‖Φ i 0‖ ∧ 2 * C * ‖Φ i 0‖ ≤ 2 * B * C * δ i := by
  have solve (i : ι) := small_residual_uniform hB hC hr (hδ i) (hsmall i)
    (Φ i) (L i) (R i) (D i) (hLR i) (hR i) (h0 i) (hd i) (hbd i)
  choose w hw hx using solve
  choose x hx' using hx
  exact ⟨w, x, fun i => ⟨hw i, hx' i⟩⟩

/-! §5.1、§5.3。有限个分量使用 Pi 的最大范数，允许空指标。 -/

section Products
variable {E : Type u} [NormedAddCommGroup E]

theorem complete_subspace [NormedSpace ℝ E] [CompleteSpace E]
    (S : Submodule ℝ E) (hS : IsClosed (S : Set E)) : CompleteSpace S :=
  hS.completeSpace_coe

theorem complete_fin [CompleteSpace E] (n : ℕ) : CompleteSpace (Fin n → E) :=
  inferInstance

theorem fin_norm_le_iff {n : ℕ} (x : Fin n → E) {r : ℝ} (hr : 0 ≤ r) :
    ‖x‖ ≤ r ↔ ∀ i, ‖x i‖ ≤ r :=
  pi_norm_le_iff_of_nonneg hr

theorem complete_blocks [CompleteSpace E] (m n : ℕ) : CompleteSpace (Fin m → Fin n → E) :=
  inferInstance

theorem block_norm_le_iff {m n : ℕ} (X : Fin m → Fin n → E) {r : ℝ} (hr : 0 ≤ r) :
    ‖X‖ ≤ r ↔ ∀ i j, ‖X i j‖ ≤ r := by
  simp only [pi_norm_le_iff_of_nonneg hr]

end Products

section Operators
variable {M : Type u} [CStarAlgebra M]

/-- 非交换乘法的两个一阶项。 -/
def sqDeriv (x : M) : M →L[ℝ] M :=
  ContinuousLinearMap.mul ℝ M x + (ContinuousLinearMap.mul ℝ M).flip x

@[simp] theorem sqDeriv_apply (x h : M) : sqDeriv x h = x * h + h * x := rfl

theorem hasFDerivAt_sq (x : M) : HasFDerivAt (fun y : M => y * y) (sqDeriv x) x :=
  (hasFDerivAt_id (𝕜 := ℝ) x).mul' (hasFDerivAt_id (𝕜 := ℝ) x)

theorem isometry_star : Isometry (star : M → M) := star_isometry

theorem hasFDerivAt_star (x : M) :
    HasFDerivAt star (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap x :=
  (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap.hasFDerivAt

theorem isClosed_selfAdjoint : IsClosed (selfAdjoint M : Set M) :=
  isClosed_eq (continuous_star : Continuous (star : M → M)) continuous_id

theorem isClosed_skewAdjoint : IsClosed (skewAdjoint M : Set M) :=
  isClosed_eq (continuous_star : Continuous (star : M → M)) continuous_id.neg

/- 下游可用 `open scoped Compression.Work.U14` 激活以下四个实例。 -/
scoped instance normed_selfAdjoint : NormedSpace ℝ (selfAdjoint M) where
  norm_smul_le r x := norm_smul_le r (x : M)

scoped instance normed_skewAdjoint : NormedSpace ℝ (skewAdjoint M) where
  norm_smul_le r x := norm_smul_le r (x : M)

scoped instance complete_selfAdjoint : CompleteSpace (selfAdjoint M) :=
  (isClosed_selfAdjoint (M := M)).completeSpace_coe

scoped instance complete_skewAdjoint : CompleteSpace (skewAdjoint M) :=
  (isClosed_skewAdjoint (M := M)).completeSpace_coe

/-- 固定矩形角，闭性与实线性本身不要求 p、q 为投影。 -/
def rectCorner (p q : M) : Submodule ℝ M where
  carrier := {x | p * x = x ∧ x * q = x}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(mul_add p x y).trans (congrArg₂ (· + ·) hx.1 hy.1),
      (add_mul x y q).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩
  smul_mem' := by
    intro r x hx
    exact ⟨(mul_smul_comm r p x).trans (congrArg (r • ·) hx.1),
      (smul_mul_assoc r x q).trans (congrArg (r • ·) hx.2)⟩

theorem mem_rectCorner {p q x : M} :
    x ∈ rectCorner p q ↔ p * x = x ∧ x * q = x := Iff.rfl

theorem isClosed_rectCorner (p q : M) : IsClosed (rectCorner p q : Set M) :=
  (isClosed_eq (continuous_const.mul continuous_id : Continuous (fun x : M => p * x))
    continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const : Continuous (fun x : M => x * q))
      continuous_id)

instance complete_rectCorner (p q : M) : CompleteSpace (rectCorner p q) :=
  complete_subspace _ (isClosed_rectCorner p q)

theorem mem_corner {h x : M} : x ∈ rectCorner h h ↔ InCorner h x := Iff.rfl

theorem isClosed_inCorner (h : M) : IsClosed {x | InCorner h x} :=
  isClosed_rectCorner h h

theorem complete_inCorner (h : M) : CompleteSpace {x : M // InCorner h x} :=
  (isClosed_inCorner h).completeSpace_coe

end Operators

/-- 汇总各公开判据的完整命题。每个分量独立量化其数据，类型随对应定理同步。 -/
theorem result :
    (type_of% (@small_residual.{u,v})) ∧
    (type_of% (@small_residual_target.{u,v})) ∧
    (type_of% (@small_residual_uniform.{u,v})) ∧
    (type_of% (@small_residual_modulus.{u,v})) ∧
    (type_of% (@complete_subspace.{u})) ∧
    (type_of% (@complete_subspace.{v})) ∧
    (type_of% (@uniformRadius_pos)) ∧
    (type_of% (@uniformDelta_pos)) ∧
    (type_of% (@uniformEta_pos)) ∧
    (type_of% (@half_contract.{v})) :=
  ⟨@small_residual, @small_residual_target, @small_residual_uniform, @small_residual_modulus,
    @complete_subspace, @complete_subspace, @uniformRadius_pos, @uniformDelta_pos,
    @uniformEta_pos, @half_contract⟩

end Compression.Work.U14
end
