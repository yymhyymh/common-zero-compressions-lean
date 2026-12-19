import Approved
import Nodes.L25

/-! 下册 §7.12. 由普通坐标控制第三色交叉块的校正，并与 L25 的右逆相加。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
open Matrix (fromBlocks)
open CStarMatrix (ofMatrix)
namespace Compression.Work.L26
open L14 L17 L18 L19 L20 L21 U41
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
variable {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s : M}
variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)

private lemma ordinary_nonempty (m : DiagModel n) : (Finset.univ : Finset (Fin n)).Nonempty := by
  by_contra h
  have e := m.unit
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at e
  exact zero_ne_one e

def d_min (m : DiagModel n) := Finset.univ.inf' (ordinary_nonempty m) m.δ

theorem d_min_pos (m : DiagModel n) : 0 < d_min m :=
  (Finset.lt_inf'_iff _).mpr fun i _ => m.pos i

theorem d_min_le (m : DiagModel n) (i : Fin n) : d_min m ≤ m.δ i :=
  Finset.inf'_le _ (Finset.mem_univ i)

def WLower (fr : RealFrame m) (α β : ℝ) : Prop :=
  ∀ x ∈ seg, (1/4 : ℝ) ≤ ∑ i : Fin n, (gℝ fr α β x i.succ)^2

/-- 单位列的首坐标一致趋于零，故普通部分的平方和有统一下界。 -/
theorem wLower_exists (fr : RealFrame m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ → WLower fr α β := by
  obtain ⟨δ, hd, h⟩ := uniform_Nreal fr (show (0:ℝ) < 1/2 by norm_num)
  refine ⟨δ, hd, ?_⟩
  intro a b ha ha' hb hb' x hx
  have t := h a b (by rwa [abs_of_pos ha]) (by rwa [abs_of_pos hb]) x hx
    (Sum.inr 0) (Fin.last 4)
  simp only [Nreal, Matrix.of_apply, Sum.elim_inr, Fin.lastCases_last, g_origin,
    Fin.cons_zero, sub_zero, abs_lt] at t
  have e := g_real_unit fr (α := a) hb x
  rw [dotProduct, Fin.sum_univ_succ] at e
  simp only [sq]
  nlinarith [t.1, t.2]

def wNormSq (fr : RealFrame m) (α β x : ℝ) :=
  (x * gℝ fr α β x 0)^2 + ∑ i : Fin n, (m.δ i * gℝ fr α β x i.succ)^2

theorem wNormSq_lower (hw : WLower fr α β) (x : ℝ) (hx : x ∈ seg) :
    d_min m ^ 2 / 4 ≤ wNormSq fr α β x := by
  calc
    _ = d_min m ^ 2 * (1/4) := by ring
    _ ≤ d_min m ^ 2 * ∑ i : Fin n, (gℝ fr α β x i.succ)^2 :=
      mul_le_mul_of_nonneg_left (hw x hx) (sq_nonneg _)
    _ ≤ _ := by
      rw [Finset.mul_sum, wNormSq]
      refine le_add_of_nonneg_of_le (sq_nonneg _) (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (d_min_pos m).le (d_min_le m i) _) (sq_nonneg _)

def w₀ (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :=
  L.D_s s * gOp fr L α β s

def wInv (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :=
  cornerFC L.e s (fun x => (wNormSq fr α β x)⁻¹)

local notation "F" => Fstar fr L α
local notation "W" => w₀ fr L α β s
local notation "Iᵥ" => wInv fr L α β s

include base in
theorem w₀_orth : Fᴴ * W = 0 := by
  rw [w₀, ← Matrix.mul_assoc, base.base.cancelG]

private def coord (fr : RealFrame m) (α β : ℝ) (i : Row n) (x : ℝ) :=
  (Fin.cons x m.δ : Row n → ℝ) i * gℝ fr α β x i

private lemma coord_cont (hb : 0 < β) (i : Row n) :
    Continuous (coord fr α β i) := by
  refine Continuous.mul ?_ (continuous_g fr hb i)
  cases i using Fin.cases <;> simp <;> fun_prop

private lemma norm_sum (fr : RealFrame m) (α β : ℝ) :
    wNormSq fr α β = fun x => ∑ i, coord fr α β i x * coord fr α β i x := by
  funext x
  rw [Fin.sum_univ_succ]
  simp [wNormSq, coord, sq]

theorem wNormSq_cont (fr : RealFrame m) (α : ℝ) (hb : 0 < β) :
    Continuous (wNormSq fr α β) := by
  rw [norm_sum]
  exact continuous_finset_sum _ fun i _ => (coord_cont hb i).mul (coord_cont hb i)

section Gram
include base

private lemma w₀_entry (i : Row n) : W i 0 = cornerFC L.e s (coord fr α β i) := by
  have ht := base.base.input
  have hd : Continuous (fun x => (Fin.cons x m.δ : Row n → ℝ) i) := by
    cases i using Fin.cases <;> simp <;> fun_prop
  have he : (Fin.cons s (fun r => m.δ r • L.e) : Row n → M) i =
      cornerFC L.e s (fun x => (Fin.cons x m.δ : Row n → ℝ) i) := by
    cases i using Fin.cases
    · simpa using (cornerFC_affine ht.s_corner ht.s_sa 0 1).symm
    · simp [cornerFC_const _ ht.s_sa]
  rw [w₀, LocalModel.D_s, Matrix.diagonal_mul, he, base.base.lowerFC,
    cornerFC_mul L.he ht.s_corner hd.continuousOn (base.base.scalar.continuous i).continuousOn]
  rfl

theorem w₀_gram : (Wᴴ * W) 0 0 = cornerFC L.e s (wNormSq fr α β) := by
  let b := fun i x => coord fr α β i x * coord fr α β i x
  have hb (i) : Continuous (coord fr α β i) := coord_cont base.base.params.2.2 i
  have e : wNormSq fr α β = ∑ i, b i := by
    rw [norm_sum]
    ext x
    simp [Finset.sum_apply, b]
  rw [Matrix.mul_apply, e, cornerFC, cfc_sum b s _ (fun i _ => ((hb i).mul (hb i)).continuousOn),
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.conjTranspose_apply, w₀_entry base, cornerFC_star L.he base.base.input.s_corner,
    cornerFC_mul L.he base.base.input.s_corner (hb i).continuousOn (hb i).continuousOn]
  rfl


theorem w₀_lower (hw : WLower fr α β) :
    (d_min m ^ 2 / 4) • L.e ≤ (Wᴴ * W) 0 0 := by
  have ht := base.base.input
  have h : cfc (fun _ : ℝ => d_min m ^ 2 / 4) s ≤ cfc (wNormSq fr α β) s :=
    cfc_mono (fun x hx => wNormSq_lower hw x (spectrum_unit ht hx))
      continuousOn_const (wNormSq_cont fr α base.base.params.2.2).continuousOn
  have he (f : ℝ → ℝ) : L.e * cfc f s * L.e = cornerFC L.e s f := by
    rw [mul_assoc]
    exact (cornerFC_mem L.he ht.s_corner f).1
  rw [w₀_gram base]
  simpa only [L.he.sa, he, cornerFC_const _ ht.s_sa] using conjugate_le_conjugate h L.e

theorem wInv_spec (hw : WLower fr α β) :
    InCorner L.e Iᵥ ∧ star Iᵥ = Iᵥ ∧ (Wᴴ * W) 0 0 * Iᵥ = L.e ∧
    Iᵥ * (Wᴴ * W) 0 0 = L.e ∧ ‖Iᵥ‖ ≤ 4 / d_min m ^ 2 := by
  have ht := base.base.input
  have hc := (wNormSq_cont fr α base.base.params.2.2).continuousOn (s := spectrum ℝ s)
  have hd := d_min_pos m
  have hp (x : ℝ) (hx : x ∈ spectrum ℝ s) : 0 < wNormSq fr α β x :=
    lt_of_lt_of_le (by positivity) (wNormSq_lower hw x (spectrum_unit ht hx))
  have hi : ContinuousOn (fun x => (wNormSq fr α β x)⁻¹) (spectrum ℝ s) :=
    hc.inv₀ fun x hx => (hp x hx).ne'
  have hstar : star Iᵥ = Iᵥ := cornerFC_star L.he ht.s_corner _
  rw [w₀_gram base]
  have h : cornerFC L.e s (wNormSq fr α β) * Iᵥ = L.e := by
    rw [wInv, cornerFC_mul L.he ht.s_corner hc hi]
    have e : (spectrum ℝ s).EqOn
        (fun x => wNormSq fr α β x * (wNormSq fr α β x)⁻¹) (fun _ => 1) :=
      fun x hx => mul_inv_cancel₀ (hp x hx).ne'
    unfold cornerFC
    rw [cfc_congr e]
    exact (cornerFC_const L.e ht.s_sa 1).trans (one_smul _ _)
  refine ⟨cornerFC_mem L.he ht.s_corner _, hstar, h, ?_, ?_⟩
  · simpa only [star_mul, hstar, cornerFC_star L.he ht.s_corner, L.he.sa] using congrArg star h
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (L24.norm_e L)).trans
      (norm_cfc_le (by positivity) fun x hx => ?_))
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hp x hx).le), ← inv_div]
    simpa only [one_div] using one_div_le_one_div_of_le (by positivity) (wNormSq_lower hw x (spectrum_unit ht hx))

end Gram

abbrev Cross (L : LocalModel m M) := ThirdCross → CornerElem L
def column (y : Cross L) : Matrix (Fin 4) (Fin 1) M := Matrix.of fun i _ => (y i).val

lemma column_sup (y : Cross L) : Supported L (column y) := fun i _ => (y i).property

def B (_base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (y : Cross L) :=
  W * lambdaMat Iᵥ * (column y)ᴴ

def Ω_top (y : Cross L) : L20.Sq n M := B base y * Fᴴ - F * (B base y)ᴴ

lemma B_sup (y : Cross L) : Supported L (B base y) := by
  have h : Supported L (lambdaMat Iᵥ) := fun _ _ =>
    cornerFC_mem L.he base.base.input.s_corner _
  exact (((D_supported base).mul (gFrame base).sup).mul h).mul (column_sup y).adj

theorem B_orth (y : Cross L) : Fᴴ * B base y = 0 := by
  rw [B, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w₀_orth base, Matrix.zero_mul, Matrix.zero_mul]

theorem Ω_top_skew (y : Cross L) : (Ω_top base y)ᴴ = -Ω_top base y := by
  simp [Ω_top, neg_sub]

theorem Ω_top_Fstar (y : Cross L) : Ω_top base y * F = B base y := by
  have e : (B base y)ᴴ * F = 0 := by
    simpa using congrArg Matrix.conjTranspose (B_orth base y)
  rw [Ω_top, Matrix.sub_mul, Matrix.mul_assoc, (topFrame base).gram, (B_sup base y).right,
    Matrix.mul_assoc, e, Matrix.mul_zero, sub_zero]

theorem Ω_top_cross (hw : WLower fr α β) (y : Cross L) :
    (Ω_top base y * F)ᴴ * W = column y := by
  obtain ⟨_, hsa, _, hi, _⟩ := wInv_spec base hw
  have h : (lambdaMat Iᵥ)ᴴ * (Wᴴ * W) = unitE L (Fin 1) := by
    ext i j
    have ei : i = 0 := Subsingleton.elim _ _
    have ej : j = 0 := Subsingleton.elim _ _
    simp [ei, ej, Matrix.mul_apply, Fin.sum_univ_one, lambdaMat, hsa, unitE] at hi ⊢
    exact hi
  rw [Ω_top_Fstar base, B, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, h, (column_sup y).right]


private def topBlock (A : L20.Sq n M) : Block n M := fromBlocks A 0 0 0

lemma top_mem (y : Cross L) : ofMatrix (topBlock (Ω_top base y)) ∈ SkewBlock L := by
  rw [mem_skew]
  constructor
  · rintro (i|i) (j|j)
    · have b := B_sup base y
      have f := (topFrame base).sup
      exact sup_sub (b.mul f.adj) (f.mul b.adj) i j
    all_goals exact (CornerElem L).zero_mem
  · simp [topBlock, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg, Ω_top_skew]

def R_third : Cross L →L[ℝ] SkewBlock L where
  toFun y := ⟨ofMatrix (topBlock (Ω_top base y)), top_mem base y⟩
  map_add' y z := by
    apply Subtype.ext
    change topBlock (Ω_top base (y+z)) = topBlock (Ω_top base y) + topBlock (Ω_top base z)
    have h : column (y+z) = column y + column z := rfl
    simp only [topBlock, Ω_top, B, h, Matrix.conjTranspose_add, Matrix.mul_add,
      Matrix.add_mul, Matrix.fromBlocks_add, add_zero, add_sub_add_comm]
  map_smul' t y := by
    apply Subtype.ext
    change topBlock (Ω_top base (t • y)) = t • topBlock (Ω_top base y)
    have h : column (t • y) = t • column y := rfl
    have e : Ω_top base (t • y) = t • Ω_top base y := by
      simp [Ω_top, B, h, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    rw [e]
    ext (i|i) (j|j) <;> simp [topBlock]
  cont := by
    have hc : Continuous (column : Cross L → _) := by
      exact continuous_matrix fun i _ => continuous_subtype_val.comp (continuous_apply i)
    have hb : Continuous (B base) := continuous_const.matrix_mul hc.matrix_conjTranspose
    have ho : Continuous (Ω_top base) :=
      (hb.matrix_mul continuous_const).sub (continuous_const.matrix_mul hb.matrix_conjTranspose)
    apply Continuous.subtype_mk
    apply ci.comp
    apply continuous_matrix
    rintro (i|i) (j|j)
    · exact ho.matrix_elem i j
    all_goals exact continuous_const

private lemma bracket_top (A : L20.Sq n M) :
    bracket (L.Xmat s 0) (topBlock A) =
      fromBlocks 0 (-(A * L.D_s s)) (L.D_s s * A) 0 := by
  simp [bracket, topBlock, X_zero, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add]

/-- 纯上排方向的四类读数均为零。L20 的 moving_jet 已处理核坐标的变化。 -/
private lemma reduced_top (x : SkewBlock L) (A : L20.Sq n M) (hx : raw x = topBlock A) :
    (splitTarget fr L (dΦ₀ fr L α β s x)).1 = 0 := by
  let C := bracket (L.Xmat s 0) (raw x)
  have h₁ : -(L₀ fr L α)ᴴ * raw x * L.Qb = 0 := by
    rw [hx, qb_eq, Matrix.mul_assoc]
    simp [topBlock, Matrix.fromBlocks_mul_fromRows]
  have h₂ : bracket (raw x) (Pi2 fr L α β s) = 0 := by
    rw [hx]
    simp [bracket, topBlock, Pi2, Matrix.fromBlocks_multiply]
  have hL : compX (L₀ fr L α) C = 0 := by
    rw [show C = _ from congrArg (bracket (L.Xmat s 0)) hx, bracket_top]
    simp [compX, L₀, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  have hM : compX (M₀ fr L α β s) C = 0 := by
    rw [show C = _ from congrArg (bracket (L.Xmat s 0)) hx, bracket_top]
    simp [compX, M₀, Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows]
  have hN (i j : Fin 4) : compX (N₀ fr L α β s) C i.castSucc j.castSucc = 0 := by
    rw [show C = _ from congrArg (bracket (L.Xmat s 0)) hx, bracket_top]
    simp [compX, N₀, Matrix.mul_apply, Fintype.sum_sum_type]
  have rc : readC L 0 = 0 := Subtype.ext (by simp [readC])
  have rd : readD L 0 = 0 := Subtype.ext (by simp [readD, readC])
  dsimp only [dΦ₀]
  unfold C at hL hM hN
  rw [h₁, h₂, Matrix.mul_zero, Matrix.zero_mul, hL, hM]
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_)
    (Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ ?_))))
  · exact funext fun _ => rc
  · exact rc
  · exact funext fun _ => rc
  · exact funext fun _ => rd
  · exact funext fun _ => rc
  · exact funext fun _ => rd
  · exact funext fun p => (congrArg (readC L) (hN p.val.1 p.val.2)).trans rc
  · exact funext fun i => (congrArg (readD L) (hN i i)).trans rd

theorem R_third_deriv (hw : WLower fr α β) (y : Cross L) :
    splitTarget fr L (fderiv ℝ (realEquations fr L α β s 0) 0 (R_third base y)) = (0, y) := by
  have p : MovingBase fr L α β s c₀ C₀ C_W C_inv (max 1 C_R) :=
    { base with normR := base.normR.trans (le_max_right _ _) }
  have hp : 0 < max 1 C_R := zero_lt_one.trans_le (le_max_left _ _)
  rw [(fderiv_eqMap_zero p hp).2]
  have hx : raw (R_third base y) = topBlock (Ω_top base y) := rfl
  refine Prod.ext (reduced_top _ _ hx) (funext fun i => ?_)
  rw [third_cross_formula, hx, bracket_top]
  have e : Fᴴ * (-(Ω_top base y * L.D_s s)) * gOp fr L α β s = column y := by
    rw [← Ω_top_cross base hw y, Matrix.conjTranspose_mul, Ω_top_skew, w₀]
    simp only [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
  change readC L ((Fᴴ * (-(Ω_top base y * L.D_s s)) * gOp fr L α β s) i 0) = y i
  rw [e]
  exact Subtype.ext (readC_eq (y i).property)


/-! 一致常数只涉及普通对角和固定维数。 -/
def dBound (m : DiagModel n) : ℝ := 1 + ∑ i, m.δ i
def thirdBound (m : DiagModel n) : ℝ := 8 * (dBound m * (4 / d_min m ^ 2))

theorem thirdBound_pos (m : DiagModel n) : 0 < thirdBound m := by
  have hd := d_min_pos m
  have h : 0 ≤ ∑ i, m.δ i := Finset.sum_nonneg fun i _ => (m.pos i).le
  unfold thirdBound dBound
  positivity

include base in
lemma w₀_bound : opNorm W ≤ dBound m := by
  have hD : opNorm (L.D_s s) ≤ dBound m := by
    refine (opNorm_le_sum _).trans ?_
    simp [LocalModel.D_s, Matrix.diagonal_apply, apply_ite norm]
    rw [Fin.sum_univ_succ, dBound, Fin.cons_zero]
    refine add_le_add (L24.norm_s base) (Finset.sum_le_sum fun i _ => ?_)
    rw [Fin.cons_succ, norm_smul, Real.norm_of_nonneg (m.pos i).le]
    exact mul_le_of_le_one_right (m.pos i).le (L24.norm_e L)
  simpa only [mul_one] using mul_bound hD (gFrame base).bound

private lemma column_bound (y : Cross L) : opNorm (column y) ≤ 4 * ‖y‖ := by
  refine (opNorm_le_sum _).trans ?_
  rw [Fin.sum_univ_one]
  have h (i : Fin 4) : ‖column y i 0‖ ≤ ‖y‖ := norm_le_pi_norm y i
  exact (Finset.sum_le_sum fun i _ => h i).trans (by simp)

private lemma topBlock_bound (A : L20.Sq n M) : opNorm (topBlock A) ≤ opNorm A := by
  have hz : opNorm (0 : L20.Sq n M) = 0 :=
    (norm_zero : ‖(0 : CStarMatrix (Row n) (Row n) M)‖ = 0)
  have h (X : L20.Sq n M) : opNorm (Matrix.fromCols X (0 : L20.Sq n M)) ≤ opNorm X := by
    rw [← op_star, Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
    exact (op_fromRows _ _).trans (by rw [op_star, op_star, hz, add_zero])
  rw [topBlock, ← Matrix.fromRows_fromCols_eq_fromBlocks]
  exact (op_fromRows _ _).trans ((add_le_add (h A) (h 0)).trans (by rw [hz, add_zero]))

theorem R_third_bound (hw : WLower fr α β) : ‖R_third base‖ ≤ thirdBound m := by
  apply ContinuousLinearMap.opNorm_le_bound _ (thirdBound_pos m).le
  intro y
  have hi : opNorm (lambdaMat Iᵥ) ≤ 4 / d_min m ^ 2 := by
    refine (opNorm_le_sum _).trans ?_
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    exact (wInv_spec base hw).2.2.2.2
  have hb : opNorm (B base y) ≤ dBound m * (4 / d_min m ^ 2) * (4 * ‖y‖) :=
    mul_bound (mul_bound (w₀_bound base) hi) ((op_star _).le.trans (column_bound y))
  have hf := (topFrame base).bound
  change opNorm (topBlock (Ω_top base y)) ≤ _
  refine (topBlock_bound _).trans ?_
  have hs : opNorm (Ω_top base y) ≤ opNorm (B base y * Fᴴ) + opNorm (F * (B base y)ᴴ) :=
    norm_sub_le (ofMatrix _) (ofMatrix _)
  refine hs.trans ((add_le_add (mul_bound hb ((op_star _).le.trans hf))
    (mul_bound hf ((op_star _).le.trans hb))).trans ?_)
  unfold thirdBound
  exact le_of_eq (by ring)

/-- 两个方向在分拆后的目标中分别给出 (y,0) 和 (0,Y₀)。 -/
def R_full : RealTarget fr L →L[ℝ] SkewBlock L :=
  ((L25.R_four base).coprod (R_third base)).comp (splitTarget fr L).toContinuousLinearMap

theorem R_full_apply (z : RealTarget fr L) :
    R_full base z = L25.R_four base (splitTarget fr L z).1 + R_third base (splitTarget fr L z).2 :=
  rfl

theorem R_full_right_inverse (hA : CondA fr) (hs : L24.Small fr α β)
    (hw : WLower fr α β) (t : CornerTrace L) (z : RealTarget fr L) :
    fderiv ℝ (realEquations fr L α β s 0) 0 (R_full base z) = z := by
  apply (splitTarget fr L).injective
  rw [R_full_apply, map_add, map_add, L25.R_four_right_inverse base hA hs t,
    R_third_deriv base hw]
  exact Prod.ext (add_zero _) (zero_add _)

theorem R_full_comp (hA : CondA fr) (hs : L24.Small fr α β)
    (hw : WLower fr α β) (t : CornerTrace L) :
    (fderiv ℝ (realEquations fr L α β s 0) 0).comp (R_full base) =
      ContinuousLinearMap.id ℝ (RealTarget fr L) :=
  ContinuousLinearMap.ext (R_full_right_inverse base hA hs hw t)


/-- 分拆只选取、重排已有的坐标，乘积范数和函数范数都是最大值。 -/
theorem splitTarget_bound (z : RealTarget fr L) : ‖splitTarget fr L z‖ ≤ ‖z‖ := by
  have h : ‖z.1‖ ≤ ‖z‖ ∧ ‖z.2.1‖ ≤ ‖z‖ ∧ ‖z.2.2.1‖ ≤ ‖z‖ ∧
      ‖z.2.2.2.1‖ ≤ ‖z‖ ∧ ‖z.2.2.2.2.1‖ ≤ ‖z‖ ∧ ‖z.2.2.2.2.2‖ ≤ ‖z‖ :=
    (max_le_iff.mp (le_refl ‖z‖)).imp_right fun a => (max_le_iff.mp a).imp_right fun b =>
      (max_le_iff.mp b).imp_right fun c => (max_le_iff.mp c).imp_right max_le_iff.mp
  obtain ⟨a,b,c,d,e,f⟩ := h
  refine max_le (max_le a (max_le b (max_le c (max_le d (max_le ?_ ?_))))) ?_
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun p =>
      (norm_le_pi_norm _ (topIdx p)).trans e
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i =>
      (norm_le_pi_norm _ (diagIdx i)).trans f
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr fun i =>
      (norm_le_pi_norm _ (crossIdx i)).trans e

theorem R_full_bound {C : ℝ} (h : ‖L25.R_four base‖ ≤ C) (hw : WLower fr α β) :
    ‖R_full base‖ ≤ C + thirdBound m := by
  have hc := (norm_nonneg (L25.R_four base)).trans h
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hc (thirdBound_pos m).le)
  intro z
  have hz : ‖(splitTarget fr L z).1‖ ≤ ‖z‖ ∧ ‖(splitTarget fr L z).2‖ ≤ ‖z‖ :=
    max_le_iff.mp (splitTarget_bound z)
  rw [R_full_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (((L25.R_four base).le_opNorm _).trans (mul_le_mul h hz.1 (norm_nonneg _) hc))
    (((R_third base).le_opNorm _).trans (mul_le_mul (R_third_bound base hw) hz.2
      (norm_nonneg _) (thirdBound_pos m).le)))

theorem uniform_bounds (fr : RealFrame m) (α β : ℝ) (hs : L24.Small fr α β)
    (hw : WLower fr α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖R_third p‖ ≤ C ∧ ‖R_full p‖ ≤ C := by
  obtain ⟨D,hD,h⟩ := L25.uniform_all_bounds.{u} fr α β hs
  refine ⟨D + thirdBound m, add_pos hD (thirdBound_pos m), ?_⟩
  intro N inst K v c d w i r p
  exact ⟨(R_third_bound p hw).trans (le_add_of_nonneg_left hD.le),
    R_full_bound p (h K p).2.2.2 hw⟩

/-- 同一阈值下保留 L18 的全部基点常数，便于下游直接选取统一的邻域。 -/
theorem small_params_exists (fr : RealFrame m) (hB : CondB fr) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ →
      L24.Small fr α β ∧ WLower fr α β ∧
      ∃ c₀ C₀ C_W C_inv C_R : ℝ, ScalarBase fr α β c₀ C₀ ∧
        0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧
        ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (v h : A), K.Input v h →
          MovingBase fr K α β v c₀ C₀ C_W C_inv C_R := by
  obtain ⟨d, hd, hd', H⟩ := (L18.result.{u} fr hB).2
  obtain ⟨e, he, E⟩ := L24.small_param_exists fr
  obtain ⟨f, hf, G⟩ := wLower_exists fr
  refine ⟨min d (min e f), lt_min hd (lt_min he hf), (min_le_left _ _).trans hd', ?_⟩
  intro a b ha ha' hb hb'
  simp only [lt_min_iff] at ha' hb'
  exact ⟨(E a b ha ha'.2.1 hb hb'.2.1).le, G a b ha ha'.2.2 hb hb'.2.2,
    H a b ha ha'.1 hb hb'.1⟩


/-- §7.12. 在 L19 列出的整个实目标空间上给出导数右逆。 -/
theorem result (hA : CondA fr) (hs : L24.Small fr α β) (hw : WLower fr α β)
    (t : CornerTrace L) :
    (∀ y, splitTarget fr L (fderiv ℝ (realEquations fr L α β s 0) 0 (R_third base y)) = (0, y)) ∧
    (∀ z, fderiv ℝ (realEquations fr L α β s 0) 0 (R_full base z) = z) ∧
    (fderiv ℝ (realEquations fr L α β s 0) 0).comp (R_full base) =
      ContinuousLinearMap.id ℝ (RealTarget fr L) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖R_third p‖ ≤ C ∧ ‖R_full p‖ ≤ C :=
  ⟨R_third_deriv base hw, R_full_right_inverse base hA hs hw t, R_full_comp base hA hs hw t,
    uniform_bounds fr α β hs hw⟩

/-- 在正迹角中由 L21 构造归一迹。 -/
theorem result_II1 [WStarAlgebra M] (hA : CondA fr) (hs : L24.Small fr α β)
    (hw : WLower fr α β) (factor : II1 M) (he : 0 < factor.tr L.e) :
    (∀ y, splitTarget fr L (fderiv ℝ (realEquations fr L α β s 0) 0 (R_third base y)) = (0, y)) ∧
    (∀ z, fderiv ℝ (realEquations fr L α β s 0) 0 (R_full base z) = z) ∧
    (fderiv ℝ (realEquations fr L α β s 0) 0).comp (R_full base) =
      ContinuousLinearMap.id ℝ (RealTarget fr L) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖R_third p‖ ≤ C ∧ ‖R_full p‖ ≤ C :=
  result base hA hs hw (CornerTrace.ofII1 factor he)

end
end Compression.Work.L26

