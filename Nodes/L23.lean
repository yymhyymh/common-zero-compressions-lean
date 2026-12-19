import Approved
import Nodes.L22

/-! L23 · §7.7 从移动前的核列读回共同算子。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix Topology
open CStarMatrix (ofMatrix)
namespace Compression.Work.L23
open L14 L17 L18 L19 L20 L21 L22
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
universe u
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
variable {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s : M}
variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

def zetaOrd (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :
    Matrix (Fin n) (Fin 1) M :=
  Matrix.of fun i j => ζ fr L α β s (.inr i.succ) j

def zStarOrd (fr : RealFrame m) (L : LocalModel m M) : Matrix (Fin n) (Fin 1) M :=
  Matrix.of fun i _ => zStar fr i.succ • L.e

local notation "Z" => zetaOrd fr L α β s
local notation "Zs" => zStarOrd fr L

theorem zStar_zero (fr : RealFrame m) : zStar fr 0 = 0 := (z_orth fr 0 0 0).1

section Columns
include base

theorem zeta_zero : ζ fr L α β s (.inr 0) 0 = 0 := by
  have h := congrArg (fun A => A 0 0) base.zeroQ
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ,
    LocalModel.Qb, L.he.sa, (base.residual.corner (.inr 0) 0).1] at h
  exact h

theorem zetaOrd_supported : Supported L Z := fun i j => base.residual.corner (.inr i.succ) j

theorem zetaOrd_mem (i : Fin n) : Z i 0 ∈ CornerElem L := zetaOrd_supported base i 0

theorem zetaOrd_sa (i : Fin n) : star (Z i 0) = Z i 0 :=
  U41.cornerFC_star L.he base.base.input.s_corner (fun t => zℝ fr α β t i.succ)

theorem zetaOrd_gram : Zᴴ * Z = unitE L (Fin 1) := by
  have h := (zFrame base).gram
  have hz : ζ_row fr L α β s 0 0 = 0 := zeta_zero base
  ext i j
  fin_cases i
  fin_cases j
  have e := congrArg (fun A => A 0 0) h
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, hz,
    star_zero, zero_mul, zero_add] at e
  exact e

/-- 删除零坐标保持 Gram 矩阵，因而保持整列算子范数。 -/
theorem zetaOrd_close : opNorm (Z - Zs) < 1/8 := by
  let D := ζ fr L α β s - zStarCol fr L
  have h : (Z - Zs)ᴴ * (Z - Zs) = Dᴴ * D := by
    have hz : D (.inr 0) 0 = 0 := by
      simp [D, zeta_zero base, zStarCol, col1, zStar_zero]
    ext i j
    obtain rfl := Subsingleton.elim i 0
    obtain rfl := Subsingleton.elim j 0
    rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type]
    have ht (i : Row n) : D (.inl i) 0 = 0 := by simp [D, ζ, zStarCol]
    simp only [Matrix.conjTranspose_apply, ht, star_zero, zero_mul,
      Finset.sum_const_zero, zero_add, Fin.sum_univ_succ, hz]
    rfl
  have b := op_sq (Z - Zs)ᴴ
  rw [op_star, Matrix.conjTranspose_conjTranspose, h] at b
  have a := b.trans (op_mul _ _)
  rw [op_star] at a
  have d : opNorm D < 1/8 := base.close
  nlinarith [op_nonneg D]

/-- 若原点的能量为零，则常列为零。由逼近和单位性，此时角只能是零角。 -/
lemma energy_or_zero : 0 < energy fr 0 0 0 ∨ L.e = 0 := by
  by_cases h : 0 < energy fr 0 0 0
  · exact Or.inl h
  right
  have h0 : zStar fr = 0 := by
    simp [zStar, zℝ, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt h)]
  have hc := zetaOrd_close base
  have e : Zs = 0 := by ext; simp [zStarOrd, h0]
  rw [e, sub_zero] at hc
  have he : ‖L.e‖ ≤ opNorm Z * opNorm Z := by
    have t := (norm_entry (Zᴴ * Z) 0 0).trans (op_mul _ _)
    rw [zetaOrd_gram base, unitE, Matrix.diagonal_apply_eq, op_star] at t
    exact t
  have p := CStarRing.norm_star_mul_self (x := L.e)
  rw [L.he.sa, L.he.sq] at p
  apply norm_eq_zero.mp
  have h1 : ‖L.e‖ < 1 := by nlinarith [op_nonneg Z]
  by_contra hn
  exact (mul_lt_mul_of_pos_left h1 (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))).ne (by rw [← p, mul_one])

theorem zStarOrd_gram : Zsᴴ * Zs = unitE L (Fin 1) := by
  ext i j
  fin_cases i
  fin_cases j
  rcases energy_or_zero base with h|h
  · have u : zStar fr ⬝ᵥ zStar fr = 1 := z_unit fr h
    rw [dotProduct, Fin.sum_univ_succ, zStar_zero, zero_mul, zero_add] at u
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, zStarOrd, Matrix.of_apply,
      star_smul, star_trivial, L.he.sa, smul_mul_assoc, mul_smul_comm, L.he.sq,
      smul_smul, ← Finset.sum_smul, u, one_smul, unitE, Matrix.diagonal_apply_eq]
  · simp [Matrix.mul_apply, zStarOrd, unitE, h]

end Columns

lemma column_bound {Y : Matrix (Fin n) (Fin 1) M} (h : Yᴴ * Y = unitE L (Fin 1)) :
    opNorm Y ≤ 1 := by
  have b := op_sq Yᴴ
  rw [op_star, Matrix.conjTranspose_conjTranspose, h] at b
  nlinarith [op_proj (unit_proj L (Fin 1))]

include base in
theorem zetaOrd_bound : opNorm Z ≤ 1 := column_bound (zetaOrd_gram base)
include base in
theorem zStarOrd_bound : opNorm Zs ≤ 1 := column_bound (zStarOrd_gram base)

/-- 重复对角嵌入是星同态，范数估计不损失维数因子。 -/
def diagHom (k : ℕ) : M →⋆ₙₐ[ℂ] CStarMatrix (Fin k) (Fin k) M where
  toFun x := ofMatrix (Matrix.diagonal fun _ => x)
  map_zero' := congrArg ofMatrix Matrix.diagonal_zero
  map_add' x y := congrArg ofMatrix (Matrix.diagonal_add (fun _ => x) (fun _ => y)).symm
  map_mul' x y := congrArg ofMatrix (Matrix.diagonal_mul_diagonal (fun _ => x) (fun _ => y)).symm
  map_smul' c x := congrArg ofMatrix (Matrix.diagonal_smul c (fun _ => x))
  map_star' x := congrArg ofMatrix (Matrix.diagonal_conjTranspose (fun _ => x)).symm

theorem diagonal_bound (k : ℕ) (x : M) :
    opNorm (Matrix.diagonal fun _ : Fin k => x) ≤ ‖x‖ := by
  change ‖diagHom (M := M) k x‖ ≤ ‖x‖
  exact NonUnitalStarAlgHom.norm_apply_le (diagHom (M := M) k) x

abbrev OrdBlock (L : LocalModel m M) := ↥(supportedSpace L (Fin n) (Fin n))

def repeatDiag (L : LocalModel m M) : CornerElem L →L[ℝ] OrdBlock L :=
  (diagCopy.comp (CornerElem L).subtypeL).codRestrict _ (by
    intro x i j
    change InCorner L.e (Matrix.diagonal (fun _ : Fin n => x.val) i j)
    rw [Matrix.diagonal_apply]
    split
    · exact x.property
    · exact (CornerElem L).zero_mem)

def sumDiag (L : LocalModel m M) : OrdBlock L →L[ℝ] CornerElem L :=
  (diagSum.comp (supportedSpace L (Fin n) (Fin n)).subtypeL).codRestrict _
    (fun X => (CornerElem L).sum_mem fun i _ => X.property i i)

theorem repeatDiag_adjoint (t : CornerTrace L) :
    IsAdjoint (cornerPair t) (subPair t) (repeatDiag L) (sumDiag L) :=
  fun x Y => diagCopy_adjoint t x.val Y.val

def cutOrd : OrdBlock L →L[ℝ] CornerElem L :=
  (entryCL (0 : Fin 1) (0 : Fin 1) |>.comp ((sand Zᴴ Z).comp
    (supportedSpace L (Fin n) (Fin n)).subtypeL)).codRestrict _ (by
      intro X
      have hz := zetaOrd_supported base
      exact ((hz.adj.mul X.property).mul hz) 0 0)

def putOrd : CornerElem L →L[ℝ] OrdBlock L :=
  ((sand Z Zᴴ).comp ((diagCopy (ι := Fin 1)).comp (CornerElem L).subtypeL)).codRestrict _
    (by
      intro x
      have hz := zetaOrd_supported base
      have hd : Supported L (Matrix.diagonal (fun _ : Fin 1 => x.val)) := by
        intro i j
        rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq]
        exact x.property
      exact (hz.mul hd).mul hz.adj)

theorem cutOrd_apply (X : OrdBlock L) :
    (cutOrd base X).val = (Zᴴ * mat X.val * Z) 0 0 := rfl

theorem putOrd_apply (x : CornerElem L) :
    mat (putOrd base x).val = Z * lambdaMat x.val * Zᴴ := by
  have h : Matrix.diagonal (fun _ : Fin 1 => x.val) = lambdaMat x.val := by
    ext i j
    rw [Subsingleton.elim j i, Matrix.diagonal_apply_eq]
    rfl
  rw [← h]
  rfl

theorem cutOrd_adjoint (t : CornerTrace L) :
    IsAdjoint (subPair t) (cornerPair t) (cutOrd base) (putOrd base) := by
  intro X y
  have h := sand_adjoint t Zᴴ Z X.val (ofMatrix (lambdaMat y.val))
  rw [Matrix.conjTranspose_conjTranspose] at h
  change matPair t (lambdaMat y.val) (Zᴴ * mat X.val * Z) =
    matPair t (Z * lambdaMat y.val * Zᴴ) (mat X.val) at h
  change elemPair t y.val (cutOrd base X).val =
    matPair t (mat (putOrd base y).val) (mat X.val)
  rw [cutOrd_apply, putOrd_apply, ← h]
  simp [matPair, elemPair, lambdaMat]

theorem cutOrd_bound : ‖cutOrd base‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  exact (norm_entry (cut Z (mat X.val)) 0 0).trans
    (cut_bound (zetaOrd_bound base) le_rfl)

theorem putOrd_bound : ‖putOrd base‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  change opNorm (put Z (Matrix.diagonal fun _ : Fin 1 => x.val)) ≤ ‖x.val‖
  exact L20.put_bound (zetaOrd_bound base) (diagonal_bound 1 x.val)

def Theta : CornerElem L →L[ℝ] CornerElem L := (cutOrd base).comp (repeatDiag L)

theorem Theta_apply (x : CornerElem L) :
    (Theta base x).val = (Zᴴ * Matrix.diagonal (fun _ : Fin n => x.val) * Z) 0 0 := rfl

theorem Theta_sum (x : CornerElem L) :
    (Theta base x).val = ∑ i, star (Z i 0) * x.val * Z i 0 := by
  rw [Theta_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply]

include base in
theorem zStarOrd_diag (x : CornerElem L) :
    (Zsᴴ * Matrix.diagonal (fun _ : Fin n => x.val) * Zs) 0 0 = x.val := by
  have hx : InCorner L.e x.val := x.property
  have h : Matrix.diagonal (fun _ : Fin n => x.val) * Zs = Zs * lambdaMat x.val := by
    ext i j
    rw [Matrix.diagonal_mul, Matrix.mul_apply, Fin.sum_univ_one]
    simp [zStarOrd, lambdaMat, smul_mul_assoc, mul_smul_comm, hx.1, hx.2]
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, zStarOrd_gram base, unitE,
    Matrix.diagonal_mul]
  exact hx.1

theorem Theta_sub (x : CornerElem L) :
    (Theta base x).val - x.val =
      ((Z - Zs)ᴴ * Matrix.diagonal (fun _ : Fin n => x.val) * Z) 0 0 +
      (Zsᴴ * Matrix.diagonal (fun _ : Fin n => x.val) * (Z - Zs)) 0 0 := by
  rw [Theta_apply, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.sub_apply, Matrix.sub_apply, zStarOrd_diag base]
  abel

theorem Theta_lt : ‖Theta base - ContinuousLinearMap.id ℝ (CornerElem L)‖ < 1/4 := by
  let d := opNorm (Z - Zs)
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (show 0 ≤ 2*d from
    mul_nonneg (by norm_num) (op_nonneg _)) ?_) (by unfold d; linarith [zetaOrd_close base])
  intro x
  change ‖(Theta base x).val - x.val‖ ≤ _
  rw [Theta_sub]
  have a : opNorm (Z - Zs)ᴴ ≤ d := (op_star _).le
  have b : opNorm Zsᴴ ≤ 1 := (op_star _).le.trans (zStarOrd_bound base)
  have e := diagonal_bound n x.val
  have h := mul_bound (mul_bound a e) (zetaOrd_bound base)
  have k := mul_bound (mul_bound b e) (show opNorm (Z - Zs) ≤ d from le_rfl)
  refine (norm_add_le _ _).trans ((add_le_add ((norm_entry _ 0 0).trans h)
    ((norm_entry _ 0 0).trans k)).trans ?_)
  change d * ‖x.val‖ * 1 + 1 * ‖x.val‖ * d ≤ 2*d*‖x.val‖
  exact le_of_eq (by ring)

theorem Theta_bound : ‖Theta base - ContinuousLinearMap.id ℝ (CornerElem L)‖ ≤ 1/4 :=
  (Theta_lt base).le

theorem Theta_adjoint (t : CornerTrace L) :
    IsAdjoint (cornerPair t) (cornerPair t) (Theta base) (Theta base) := by
  have h : (sumDiag L).comp (putOrd base) = Theta base := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    change (∑ i, mat (putOrd base x).val i i) = (Theta base x).val
    rw [putOrd_apply, Theta_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      lambdaMat, Matrix.of_apply, zetaOrd_sa base]
  have e := (repeatDiag_adjoint t).comp (cutOrd_adjoint base t)
  rw [h] at e
  exact e

/- Neumann 级数在有界实线性自映射的算子范数中求和。 -/
local instance cornerComplete : CompleteSpace (CornerElem L) :=
  (corner_closed L).completeSpace_coe

def ThetaInv : CornerElem L →L[ℝ] CornerElem L := ∑' k : ℕ, (1 - Theta base)^k

theorem defect_bound : ‖1 - Theta base‖ ≤ 1/4 := by
  exact (norm_sub_rev (ContinuousLinearMap.id ℝ (CornerElem L)) (Theta base)).le.trans
    (Theta_bound base)

theorem defect_lt : ‖1 - Theta base‖ < 1 :=
  (defect_bound base).trans_lt (by norm_num)

theorem ThetaInv_series : HasSum (fun k : ℕ => (1 - Theta base)^k) (ThetaInv base) :=
  (summable_geometric_of_norm_lt_one (x := 1 - Theta base) (defect_lt base)).hasSum

theorem ThetaInv_tendsto :
    Filter.Tendsto (fun N => ∑ k ∈ Finset.range N, (1 - Theta base)^k)
      Filter.atTop (𝓝 (ThetaInv base)) :=
  (ThetaInv_series base).tendsto_sum_nat

theorem Theta_unit : IsUnit (Theta base) ∧ ThetaInv base = Ring.inverse (Theta base) := by
  have h := U15.geometric_inverse (V := 1 - Theta base) (defect_lt base)
  rw [sub_sub_cancel] at h
  exact ⟨h.1, h.2.symm⟩

theorem ThetaInv_left :
    (ThetaInv base).comp (Theta base) = ContinuousLinearMap.id ℝ (CornerElem L) := by
  rw [(Theta_unit base).2]
  exact Ring.inverse_mul_cancel _ (Theta_unit base).1

theorem ThetaInv_right :
    (Theta base).comp (ThetaInv base) = ContinuousLinearMap.id ℝ (CornerElem L) := by
  rw [(Theta_unit base).2]
  exact Ring.mul_inverse_cancel _ (Theta_unit base).1

theorem Theta_inv_bound : ‖ThetaInv base‖ ≤ 4/3 := by
  refine (tsum_geometric_le_of_norm_lt_one (1 - Theta base) (defect_lt base)).trans ?_
  have ho : ‖(1 : CornerElem L →L[ℝ] CornerElem L)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have h := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1 - 1/4)
    (sub_le_sub_left (defect_bound base) 1)
  rw [one_div, one_div] at h
  linarith

theorem defect_pow_adjoint (t : CornerTrace L) (k : ℕ) :
    IsAdjoint (cornerPair t) (cornerPair t) ((1 - Theta base)^k) ((1 - Theta base)^k) := by
  have p := cornerPair_isPairing t
  have d : IsAdjoint (cornerPair t) (cornerPair t) (1 - Theta base) (1 - Theta base) :=
    (IsAdjoint.id _).sub (Theta_adjoint base t) p p
  induction k with
  | zero => rw [pow_zero]; exact IsAdjoint.id _
  | succ k ih =>
    have e := d.comp ih
    change IsAdjoint _ _ ((1 - Theta base)^k * (1 - Theta base))
      ((1 - Theta base) * (1 - Theta base)^k) at e
    rw [← pow_succ, ← pow_succ'] at e
    exact e

theorem partial_adjoint (t : CornerTrace L) (N : ℕ) :
    IsAdjoint (cornerPair t) (cornerPair t)
      (∑ k ∈ Finset.range N, (1 - Theta base)^k)
      (∑ k ∈ Finset.range N, (1 - Theta base)^k) := by
  have p := cornerPair_isPairing t
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    intro x y
    rw [ContinuousLinearMap.zero_apply, ContinuousLinearMap.zero_apply, p.zero, p.symm, p.zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add (defect_pow_adjoint base t k) p p

theorem ThetaInv_adjoint (t : CornerTrace L) :
    IsAdjoint (cornerPair t) (cornerPair t) (ThetaInv base) (ThetaInv base) :=
  IsAdjoint.tendsto (cornerPair_isPairing t).continuous (cornerPair_isPairing t).continuous
    (ThetaInv_tendsto base) (ThetaInv_tendsto base) (partial_adjoint base t)

/- 式 (7.6)。行列各剥去一次首坐标，同一算子只在普通对角线上重复。 -/
include base in
theorem cut_B_oo (B : SpaceB fr L α β s) : Zᴴ * oo (mat B.val) * Z = 0 := by
  have h : cut (ζ_row fr L α β s) (mat B.val) = 0 := B.property.2.2.2
  have hz : ζ_row fr L α β s 0 0 = 0 := zeta_zero base
  ext i j
  obtain rfl := Subsingleton.elim i 0
  obtain rfl := Subsingleton.elim j 0
  have e := congrArg (fun A => A 0 0) h
  simp only [cut, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply,
    hz, star_zero, zero_mul, mul_zero, zero_add] at e
  exact e

def common (A : SpaceA fr L α) : CornerElem L := ⟨θ A, θ_corner A⟩

theorem equation_76 (y : LTarget fr L α β s) :
    Theta base (common y.1) = -cutOrd base (ordinary y).2.1 := by
  apply Subtype.ext
  change (Zᴴ * Matrix.diagonal (fun _ : Fin n => θ y.1) * Z) 0 0 =
    -((Zᴴ * B_tilde y.1 y.2.1 * Z) 0 0)
  rw [B_tilde, L22.shift, Matrix.mul_sub, Matrix.sub_mul, cut_B_oo base, _root_.zero_sub,
    Matrix.neg_apply, neg_neg]

theorem equation_76_val (y : LTarget fr L α β s) :
    (Theta base ⟨θ y.1, θ_corner y.1⟩).val =
      -((Zᴴ * B_tilde y.1 y.2.1 * Z) 0 0) :=
  congrArg Subtype.val (equation_76 base y)

def blockB (L : LocalModel m M) : OrdOut L →L[ℝ] OrdBlock L :=
  (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)

def insertB (L : LocalModel m M) : OrdBlock L →L[ℝ] OrdOut L :=
  (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inl ℝ _ _)

theorem blockB_adjoint (t : CornerTrace L) :
    IsAdjoint (ordPair t) (subPair t) (blockB L) (insertB L) := by
  intro X Y
  change subPair t Y X.2.1 = subPair t 0 X.1 + subPair t Y X.2.1 + subPair t 0 X.2.2
  rw [(subPair_isPairing t).symm 0 X.1, (subPair_isPairing t).symm 0 X.2.2,
    (subPair_isPairing t).zero, (subPair_isPairing t).zero, zero_add, add_zero]

def recoverTheta : OrdOut L →L[ℝ] CornerElem L :=
  (ThetaInv base).comp ((-cutOrd base).comp (blockB L))

def recoverThetaDag : CornerElem L →L[ℝ] OrdOut L :=
  ((insertB L).comp (-putOrd base)).comp (ThetaInv base)

theorem recoverTheta_apply (X : OrdOut L) :
    recoverTheta base X = ThetaInv base (-cutOrd base X.2.1) := rfl

theorem recoverThetaDag_apply (x : CornerElem L) :
    recoverThetaDag base x = (0, -putOrd base (ThetaInv base x), 0) := rfl

theorem recoverThetaDag_B (x : CornerElem L) :
    mat (recoverThetaDag base x).2.1.val =
      -(Z * lambdaMat (ThetaInv base x).val * Zᴴ) := by
  rw [← putOrd_apply base]
  rfl

theorem recoverTheta_adjoint (t : CornerTrace L) :
    IsAdjoint (ordPair t) (cornerPair t) (recoverTheta base) (recoverThetaDag base) :=
  ((blockB_adjoint t).comp ((cutOrd_adjoint base t).neg (subPair_isPairing t)
    (cornerPair_isPairing t))).comp (ThetaInv_adjoint base t)

theorem recoverTheta_ordinary (y : LTarget fr L α β s) :
    recoverTheta base (ordinary y) = common y.1 := by
  rw [recoverTheta_apply, ← equation_76 base y]
  exact DFunLike.congr_fun (ThetaInv_left base) (common y.1)

theorem recoverTheta_Rmap (hA : CondA fr) (y : LTarget fr L α β s) :
    recoverTheta base (recoverOrd fr L (Rmap base y)) = ⟨θ y.1, θ_corner y.1⟩ := by
  rw [recoverOrd_Rmap base hA, recoverTheta_ordinary]
  rfl

/- 两个普通方块加回同一个对角阵。伴随把两条未归一的对角和相加。 -/
def addDiag (L : LocalModel m M) : CornerElem L →L[ℝ] OrdOut L :=
  (repeatDiag L).prod ((repeatDiag L).prod 0)

def addDiagDag (L : LocalModel m M) : OrdOut L →L[ℝ] CornerElem L :=
  (sumDiag L).comp (ContinuousLinearMap.fst ℝ _ _ + blockB L)

theorem addDiag_adjoint (t : CornerTrace L) :
    IsAdjoint (cornerPair t) (ordPair t) (addDiag L) (addDiagDag L) := by
  intro x Y
  change subPair t Y.1 (repeatDiag L x) + subPair t Y.2.1 (repeatDiag L x) +
    subPair t Y.2.2 0 = cornerPair t (sumDiag L (Y.1 + Y.2.1)) x
  rw [(subPair_isPairing t).zero, add_zero, repeatDiag_adjoint t x Y.1,
    repeatDiag_adjoint t x Y.2.1, map_add, (cornerPair_isPairing t).add_left]

def restore : OrdOut L →L[ℝ] OrdOut L :=
  ContinuousLinearMap.id ℝ _ + (addDiag L).comp (recoverTheta base)

def restoreDag : OrdOut L →L[ℝ] OrdOut L :=
  ContinuousLinearMap.id ℝ _ + (recoverThetaDag base).comp (addDiagDag L)

def recoverFullOrd : RowMat L →L[ℝ] OrdOut L := (restore base).comp (recoverOrd fr L)

def recoverFullOrdDag : OrdOut L →L[ℝ] RowMat L := (recoverOrdDag fr L).comp (restoreDag base)

theorem addDiagDag_apply (X : OrdOut L) :
    (addDiagDag L X).val = (∑ i, mat X.1.val i i) + ∑ i, mat X.2.1.val i i := by
  change (sumDiag L (X.1 + X.2.1)).val = _
  rw [map_add]
  rfl

theorem recoverFullOrdDag_apply (X : OrdOut L) :
    recoverFullOrdDag base X = recoverOrdDag fr L
      (X + (0, -putOrd base (ThetaInv base (addDiagDag L X)), 0)) := rfl

theorem restore_adjoint (t : CornerTrace L) :
    IsAdjoint (ordPair t) (ordPair t) (restore base) (restoreDag base) :=
  (IsAdjoint.id _).add ((recoverTheta_adjoint base t).comp (addDiag_adjoint t))
    (ordPair_isPairing t) (ordPair_isPairing t)

theorem recoverFullOrd_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (ordPair t) (recoverFullOrd base) (recoverFullOrdDag base) :=
  (recoverOrd_adjoint fr t).comp (restore_adjoint base t)

def fullOrd (y : LTarget fr L α β s) : OrdOut L :=
  (⟨ofMatrix (oo (mat y.1.val)), fun i j => y.1.property.1 i.succ j.succ⟩,
   ⟨ofMatrix (oo (mat y.2.1.val)), fun i j => y.2.1.property.1 i.succ j.succ⟩,
   ⟨ofMatrix (u y.2.2.1), fun i _ => y.2.2.1.property.1 i.succ 1⟩)

theorem restore_ordinary (y : LTarget fr L α β s) :
    restore base (ordinary y) = fullOrd y := by
  change ordinary y + addDiag L (recoverTheta base (ordinary y)) = fullOrd y
  rw [recoverTheta_ordinary]
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_)
  · exact congrArg ofMatrix (sub_add_cancel (oo (mat y.1.val))
      (Matrix.diagonal (fun _ : Fin n => θ y.1)))
  · exact congrArg ofMatrix (sub_add_cancel (oo (mat y.2.1.val))
      (Matrix.diagonal (fun _ : Fin n => θ y.1)))
  · exact add_zero (ordinary y).2.2

theorem recoverFullOrd_Rmap (hA : CondA fr) (y : LTarget fr L α β s) :
    recoverFullOrd base (Rmap base y) = fullOrd y := by
  rw [recoverFullOrd, ContinuousLinearMap.comp_apply, recoverOrd_Rmap base hA, restore_ordinary]

/- 一致估计。只有对角和的反向读数需要维数因子。 -/
section Bounds
private lemma comp_bound {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {A : E →L[ℝ] F} {B : F →L[ℝ] G} {a b : ℝ} (hB : ‖B‖ ≤ b) (hA : ‖A‖ ≤ a) :
    ‖B.comp A‖ ≤ b * a :=
  (B.opNorm_comp_le A).trans (mul_le_mul hB hA (norm_nonneg _) ((norm_nonneg _).trans hB))

lemma blockB_bound (L : LocalModel m M) : ‖blockB L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  have h : ‖X.2‖ ≤ ‖X‖ := le_max_right _ _
  exact (le_max_left _ _).trans h

lemma insertB_bound (L : LocalModel m M) : ‖insertB L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  change ‖((0, X, 0) : OrdOut L)‖ ≤ ‖X‖
  simp [Prod.norm_def]

theorem recoverTheta_bound : ‖recoverTheta base‖ ≤ 4/3 := by
  have h : ‖-cutOrd base‖ ≤ 1 := (norm_neg (cutOrd base)).le.trans (cutOrd_bound base)
  simpa only [recoverTheta, mul_one] using
    comp_bound (Theta_inv_bound base) (comp_bound h (blockB_bound L))

theorem recoverThetaDag_bound : ‖recoverThetaDag base‖ ≤ 4/3 := by
  have h : ‖-putOrd base‖ ≤ 1 := (norm_neg (putOrd base)).le.trans (putOrd_bound base)
  simpa only [recoverThetaDag, one_mul] using
    comp_bound (comp_bound (insertB_bound L) h) (Theta_inv_bound base)

lemma addDiag_bound (L : LocalModel m M) : ‖addDiag L‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  have h : ‖repeatDiag L x‖ ≤ ‖x‖ := diagonal_bound n x.val
  change ‖((repeatDiag L x, repeatDiag L x, 0) : OrdOut L)‖ ≤ ‖x‖
  simpa [Prod.norm_def] using h

lemma sumDiag_bound (X : OrdBlock L) : ‖sumDiag L X‖ ≤ n * ‖X‖ := by
  change ‖∑ i, mat X.val i i‖ ≤ _
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum
    (fun i _ => norm_entry (mat X.val) i i)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact le_rfl

lemma addDiagDag_bound (L : LocalModel m M) : ‖addDiagDag L‖ ≤ 2 * n := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro X
  have a : ‖X.1‖ ≤ ‖X‖ := le_max_left _ _
  have b : ‖X.2.1‖ ≤ ‖X‖ := (le_max_left _ _).trans (show ‖X.2‖ ≤ ‖X‖ from le_max_right _ _)
  change ‖sumDiag L (X.1 + X.2.1)‖ ≤ _
  refine (sumDiag_bound _).trans ((mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add a b)) (Nat.cast_nonneg n)).trans ?_)
  exact le_of_eq (by ring)

theorem restore_bound : ‖restore base‖ ≤ 1 + 4/3 := by
  apply (ContinuousLinearMap.opNorm_add_le _ _).trans
  exact add_le_add ContinuousLinearMap.norm_id_le
    ((comp_bound (addDiag_bound L) (recoverTheta_bound base)).trans (one_mul _).le)

theorem restoreDag_bound : ‖restoreDag base‖ ≤ 1 + 4/3 * (2 * n) := by
  apply (ContinuousLinearMap.opNorm_add_le _ _).trans
  exact add_le_add ContinuousLinearMap.norm_id_le
    (comp_bound (recoverThetaDag_bound base) (addDiagDag_bound L))

theorem recoverFullOrd_bound : ‖recoverFullOrd base‖ ≤ (1 + 4/3) * C_ord fr :=
  comp_bound (restore_bound base) (L22.norm_bounds fr L).1

theorem recoverFullOrdDag_bound :
    ‖recoverFullOrdDag base‖ ≤ C_ord fr * (1 + 4/3 * (2 * n)) :=
  comp_bound (L22.norm_bounds fr L).2 (restoreDag_bound base)
end Bounds

def C_full (fr : RealFrame m) : ℝ :=
  max (4/3) (max ((1 + 4/3) * C_ord fr) (C_ord fr * (1 + 4/3 * (2 * n))))

theorem C_full_pos (fr : RealFrame m) : 0 < C_full fr :=
  lt_of_lt_of_le (by norm_num : (0:ℝ) < 4/3) (le_max_left _ _)

theorem norm_bounds :
    ‖ThetaInv base‖ ≤ C_full fr ∧
    ‖recoverTheta base‖ ≤ C_full fr ∧ ‖recoverThetaDag base‖ ≤ C_full fr ∧
    ‖recoverFullOrd base‖ ≤ C_full fr ∧ ‖recoverFullOrdDag base‖ ≤ C_full fr := by
  have h : 4/3 ≤ C_full fr := le_max_left _ _
  exact ⟨(Theta_inv_bound base).trans h, (recoverTheta_bound base).trans h,
    (recoverThetaDag_bound base).trans h,
    (recoverFullOrd_bound base).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (recoverFullOrdDag_bound base).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem uniform_bounds (fr : RealFrame m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {a b : ℝ} {v : N} {c d w i r : ℝ} (p : MovingBase fr K a b v c d w i r),
      ‖ThetaInv p‖ ≤ C ∧ ‖recoverTheta p‖ ≤ C ∧ ‖recoverThetaDag p‖ ≤ C ∧
      ‖recoverFullOrd p‖ ≤ C ∧ ‖recoverFullOrdDag p‖ ≤ C :=
  ⟨C_full fr, C_full_pos fr, fun _ _ _ _ _ _ _ _ _ p => norm_bounds p⟩

/-- §7.7。条件甲仅用于调用 L22 在 Rmap 像上的恢复定理。 -/
theorem result (hA : CondA fr) (y : LTarget fr L α β s) :
    ‖Theta base - ContinuousLinearMap.id ℝ (CornerElem L)‖ ≤ 1/4 ∧
    (ThetaInv base).comp (Theta base) = ContinuousLinearMap.id ℝ (CornerElem L) ∧
    (Theta base).comp (ThetaInv base) = ContinuousLinearMap.id ℝ (CornerElem L) ∧
    ‖ThetaInv base‖ ≤ 4/3 ∧
    Theta base (common y.1) = -cutOrd base (ordinary y).2.1 ∧
    recoverTheta base (recoverOrd fr L (Rmap base y)) = common y.1 ∧
    recoverFullOrd base (Rmap base y) = fullOrd y ∧
    (∀ t : CornerTrace L,
      IsAdjoint (cornerPair t) (cornerPair t) (Theta base) (Theta base) ∧
      IsAdjoint (cornerPair t) (cornerPair t) (ThetaInv base) (ThetaInv base) ∧
      IsAdjoint (ordPair t) (cornerPair t) (recoverTheta base) (recoverThetaDag base) ∧
      IsAdjoint (rowPair t) (ordPair t) (recoverFullOrd base) (recoverFullOrdDag base)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {a b : ℝ} {v : N} {c d w i r : ℝ} (p : MovingBase fr K a b v c d w i r),
      ‖ThetaInv p‖ ≤ C ∧ ‖recoverTheta p‖ ≤ C ∧ ‖recoverThetaDag p‖ ≤ C ∧
      ‖recoverFullOrd p‖ ≤ C ∧ ‖recoverFullOrdDag p‖ ≤ C :=
  ⟨Theta_bound base, ThetaInv_left base, ThetaInv_right base, Theta_inv_bound base,
   equation_76 base y, recoverTheta_Rmap base hA y, recoverFullOrd_Rmap base hA y,
   fun t => ⟨Theta_adjoint base t, ThetaInv_adjoint base t, recoverTheta_adjoint base t,
     recoverFullOrd_adjoint base t⟩, uniform_bounds fr⟩

end
end Compression.Work.L23

