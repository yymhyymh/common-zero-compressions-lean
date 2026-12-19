import Approved
import Nodes.U07
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

/-! U18　实交错箭头与等权末列（上册 §6.5、§6.7）。 -/
open Compression Compression.Library
open Matrix Polynomial Finset
namespace Compression.Work.U18
noncomputable section
set_option autoImplicit false

variable {m n : ℕ} {x : Fin (m + 1) → ℝ} {y : Fin m → ℝ}

def StrictInterlace (x : Fin (m + 1) → ℝ) (y : Fin m → ℝ) : Prop :=
  ∀ i, x i.castSucc < y i ∧ y i < x i.succ

theorem StrictInterlace.monoX (h : StrictInterlace x y) : StrictMono x :=
  Fin.strictMono_iff_lt_succ.mpr fun i => (h i).1.trans (h i).2

theorem StrictInterlace.monoY (h : StrictInterlace x y) : StrictMono y := by
  intro i j hij
  exact (h i).2.trans_le ((h.monoX.monotone (show i.succ ≤ j.castSucc from hij)).trans
    (h j).1.le)

theorem StrictInterlace.ne (h : StrictInterlace x y) (k : Fin (m+1)) (i : Fin m) :
    x k ≠ y i := by
  by_cases hk : k ≤ i.castSucc
  · exact ((h.monoX.monotone hk).trans_lt (h i).1).ne
  · exact ((h i).2.trans_le (h.monoX.monotone (show i.succ ≤ k from lt_of_not_ge hk))).ne'

def arrowLast (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) : ℝ := (∑ k, x k) - ∑ i, y i

def arrowCouplingSq (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  -(∏ k, (y i - x k)) / ∏ j ∈ univ.erase i, (y i - y j)

def arrowCoupling (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (i : Fin m) : ℝ :=
  Real.sqrt (arrowCouplingSq x y i)

/-- 将分母第 j 项与分子中下标为 j.castSucc 的项配对。 -/
theorem arrowCouplingSq_pos (h : StrictInterlace x y) (i : Fin m) :
    0 < arrowCouplingSq x y i := by
  have ht : y i < x (Fin.last m) := (h i).2.trans_le (h.monoX.monotone (Fin.le_last _))
  have hp : 0 < ∏ j ∈ univ.erase i, (y i - x j.castSucc) / (y i - y j) := by
    apply Finset.prod_pos
    intro j hj
    rcases lt_or_gt_of_ne (ne_of_mem_erase hj) with hj' | hj'
    · exact div_pos (sub_pos.mpr ((h j).1.trans (h.monoY hj')))
        (sub_pos.mpr (h.monoY hj'))
    · exact div_pos_of_neg_of_neg
        (sub_neg.mpr ((h i).2.trans_le (h.monoX.monotone (show i.succ ≤ j.castSucc from hj'))))
        (sub_neg.mpr (h.monoY hj'))
  rw [prod_div_distrib] at hp
  rw [arrowCouplingSq, Fin.prod_univ_castSucc,
    ← prod_erase_mul univ (fun j : Fin m => y i - x j.castSucc) (mem_univ i)]
  convert mul_pos (mul_pos hp (sub_pos.mpr (h i).1)) (sub_pos.mpr ht) using 1
  ring

theorem arrowCoupling_pos (h : StrictInterlace x y) (i : Fin m) :
    0 < arrowCoupling x y i := Real.sqrt_pos.2 (arrowCouplingSq_pos h i)

def arrowMatrix (y g : Fin m → ℝ) (a : ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of (Fin.lastCases (Fin.lastCases a g)
    (fun i => Fin.lastCases (g i) (diagonal y i)))

@[simp] theorem arrowMatrix_top (y g : Fin m → ℝ) (a : ℝ) (i j : Fin m) :
    arrowMatrix y g a i.castSucc j.castSucc = diagonal y i j := by simp [arrowMatrix]
@[simp] theorem arrowMatrix_col (y g : Fin m → ℝ) (a : ℝ) (i : Fin m) :
    arrowMatrix y g a i.castSucc (Fin.last m) = g i := by simp [arrowMatrix]
@[simp] theorem arrowMatrix_row (y g : Fin m → ℝ) (a : ℝ) (i : Fin m) :
    arrowMatrix y g a (Fin.last m) i.castSucc = g i := by simp [arrowMatrix]
@[simp] theorem arrowMatrix_end (y g : Fin m → ℝ) (a : ℝ) :
    arrowMatrix y g a (Fin.last m) (Fin.last m) = a := by simp [arrowMatrix]

theorem arrowMatrix_transpose (y g : Fin m → ℝ) (a : ℝ) :
    (arrowMatrix y g a)ᵀ = arrowMatrix y g a := by
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp [diagonal_apply, eq_comm]
  split <;> simp_all

def rootPoly (z : Fin n → ℝ) : ℝ[X] := ∏ i, (X - C (z i))

private def omitPoly (z : Fin n → ℝ) (i : Fin n) : ℝ[X] :=
  ∏ j ∈ univ.erase i, (X - C (z j))

private theorem factor (z : Fin n → ℝ) (i : Fin n) :
    (X - C (z i)) * omitPoly z i = rootPoly z :=
  mul_prod_erase _ (fun j => X - C (z j)) (mem_univ i)

@[simp] theorem rootPoly_eval (z : Fin n → ℝ) (t : ℝ) :
    (rootPoly z).eval t = ∏ i, (t - z i) := by simp [rootPoly, eval_prod]

private theorem eval_root (z : Fin n → ℝ) (i : Fin n) :
    (rootPoly z).eval (z i) = 0 := by
  rw [rootPoly_eval]
  exact prod_eq_zero (mem_univ i) (sub_self _)

private theorem omit_ne (z : Fin n → ℝ) (hz : StrictMono z) (i : Fin n) :
    (omitPoly z i).eval (z i) ≠ 0 := by
  simp only [omitPoly, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr
    (hz.injective.ne (ne_of_mem_erase hj).symm)

private theorem omit_other (z : Fin n → ℝ) {i j : Fin n} (h : i ≠ j) :
    (omitPoly z j).eval (z i) = 0 := by
  simp only [omitPoly, eval_prod, eval_sub, eval_X, eval_C]
  exact prod_eq_zero (mem_erase.mpr ⟨h, mem_univ _⟩) (sub_self _)

private theorem root_deg (z : Fin n → ℝ) : (rootPoly z).natDegree = n := by
  simp [rootPoly]

private theorem root_coeff (z : Fin n → ℝ) : (rootPoly z).coeff n = 1 := by
  exact (congrArg (rootPoly z).coeff (root_deg z).symm).trans
    (monic_prod_X_sub_C z univ).coeff_natDegree

/-- 插值时直接控制所有高阶系数，也覆盖空插值集。 -/
private theorem interpolate {p q : ℝ[X]} (hy : StrictMono y)
    (hc : ∀ d ≥ m, p.coeff d = q.coeff d)
    (he : ∀ i, p.eval (y i) = q.eval (y i)) : p = q := by
  apply sub_eq_zero.mp
  by_contra hn
  have hd : (p - q).natDegree < m := by
    by_contra! h
    exact (leadingCoeff_ne_zero.mpr hn) (by
      rw [leadingCoeff, coeff_sub, hc _ h, sub_self])
  exact hn (eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hy.injective
    (fun i => by rw [eval_sub, he, sub_self]) (by simpa using hd))

/-! ### 末列余子式与特征多项式 -/

private theorem adj_last (y g : Fin m → ℝ) (a : ℝ) :
    (arrowMatrix y g a).charmatrix.adjugate (Fin.last m) (Fin.last m) = rootPoly y := by
  have ht : (arrowMatrix y g a).charmatrix.submatrix Fin.castSucc Fin.castSucc =
      diagonal (fun i => X - C (y i)) := by
    ext i j : 1
    by_cases hij : i = j
    · subst j
      simp
    · simp [charmatrix_apply, diagonal_apply, hij]
  rw [adjugate_fin_succ_eq_det_submatrix, Fin.succAbove_last, ht, det_diagonal,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rfl

private theorem adj_top (y g : Fin m → ℝ) (a : ℝ) (i : Fin m) :
    (arrowMatrix y g a).charmatrix.adjugate i.castSucc (Fin.last m) =
      C (g i) * omitPoly y i := by
  let B := (arrowMatrix y g a).charmatrix
  have h := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ[X] =>
    A i.castSucc (Fin.last m)) (mul_adjugate B)
  dsimp only at h
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc, Fintype.sum_eq_single i] at h
  · simp only [B, charmatrix_apply_eq, charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last i).ne,
      arrowMatrix_top, diagonal_apply_eq, arrowMatrix_col, adj_last,
      Matrix.smul_apply, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne,
      smul_zero, neg_mul, ← sub_eq_add_neg, sub_eq_zero] at h
    apply mul_left_cancel₀ (X_sub_C_ne_zero (y i))
    rw [h, mul_left_comm, factor]
  · intro j hj
    simp [B, charmatrix_apply, diagonal_apply, hj.symm]

theorem arrowMatrix_expansion (y g : Fin m → ℝ) (a : ℝ) :
    (arrowMatrix y g a).charpoly = (X - C a) * rootPoly y -
      ∑ i, C (g i ^ 2) * (∏ j ∈ univ.erase i, (X - C (y j))) := by
  have h := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ[X] =>
    A (Fin.last m) (Fin.last m)) (mul_adjugate (arrowMatrix y g a).charmatrix)
  dsimp only at h
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc] at h
  simp only [charmatrix_apply_eq, arrowMatrix_end, adj_last, Matrix.smul_apply,
    Matrix.one_apply_eq, smul_eq_mul, mul_one, adj_top] at h
  rw [charpoly, ← h, sub_eq_neg_add _ (∑ i, C (g i ^ 2) *
    (∏ j ∈ univ.erase i, (X - C (y j)))), ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [charmatrix_apply_ne _ _ _ (Fin.castSucc_lt_last i).ne', arrowMatrix_row, map_pow,
    omitPoly]
  ring

private theorem char_at_gap (h : StrictInterlace x y) (i : Fin m) :
    (arrowMatrix y (arrowCoupling x y) (arrowLast x y)).charpoly.eval (y i) =
      (rootPoly x).eval (y i) := by
  rw [arrowMatrix_expansion, eval_sub, eval_mul, eval_root, mul_zero,
    eval_finset_sum, Fintype.sum_eq_single i]
  · rw [eval_mul, eval_C, arrowCoupling, Real.sq_sqrt (arrowCouplingSq_pos h i).le]
    have hn := omit_ne y h.monoY i
    simp only [omitPoly, eval_prod, eval_sub, eval_X, eval_C] at hn
    simp only [arrowCouplingSq, eval_prod, eval_sub, eval_X, eval_C, rootPoly_eval,
      div_mul_cancel₀ _ hn, zero_sub, neg_neg]
  · intro j hj
    rw [eval_mul, show (eval (y i) (∏ k ∈ univ.erase j, (X - C (y k)))) = 0 from
      omit_other y hj.symm, mul_zero]

theorem arrowMatrix_charpoly (h : StrictInterlace x y) :
    (arrowMatrix y (arrowCoupling x y) (arrowLast x y)).charpoly = ∏ k, (X - C (x k)) := by
  let T := arrowMatrix y (arrowCoupling x y) (arrowLast x y)
  change T.charpoly = rootPoly x
  apply interpolate h.monoY _ (char_at_gap h)
  intro d hd
  have hdeg : T.charpoly.natDegree = m+1 := by simp
  rcases eq_or_lt_of_le hd with rfl | hd'
  · have ht := T.trace_eq_neg_charpoly_coeff
    have hc := prod_X_sub_C_coeff_card_pred univ x (by simp)
    simp only [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at ht hc
    have tr : T.trace = ∑ k, x k := by
      rw [Matrix.trace, Fin.sum_univ_castSucc]
      simp [T, arrowLast]
    rw [tr] at ht
    rw [rootPoly, hc, ht, neg_neg]
  rcases eq_or_lt_of_le (show m+1 ≤ d from hd') with rfl | hd''
  · rw [root_coeff]
    exact (congrArg T.charpoly.coeff hdeg.symm).trans T.charpoly_monic.coeff_natDegree
  rw [coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hd''),
    coeff_eq_zero_of_natDegree_lt ((root_deg x).trans_lt hd'')]

/-! ### 显式实特征行及归一化 -/

private theorem omit_div (z : Fin n → ℝ) (t : ℝ) (i : Fin n) (ht : t ≠ z i) :
    (omitPoly z i).eval t = (rootPoly z).eval t / (t - z i) := by
  rw [← factor z i, eval_mul, eval_sub, eval_X, eval_C,
    mul_div_cancel_left₀ _ (sub_ne_zero.mpr ht)]

private theorem secular (h : StrictInterlace x y) (k : Fin (m+1)) :
    (∑ i, arrowCoupling x y i / (x k - y i) * arrowCoupling x y i) + arrowLast x y = x k := by
  have hq : (rootPoly y).eval (x k) ≠ 0 := by
    rw [rootPoly_eval]
    exact prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (h.ne k i)
  have hp : (arrowMatrix y (arrowCoupling x y) (arrowLast x y)).charpoly.eval (x k) = 0 := by
    rw [arrowMatrix_charpoly h]
    exact eval_root x k
  rw [arrowMatrix_expansion, eval_sub, eval_mul, eval_sub, eval_X, eval_C,
    eval_finset_sum, sub_eq_zero] at hp
  apply mul_right_cancel₀ hq
  rw [add_mul, ← eq_sub_iff_add_eq, ← sub_mul, hp, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, show (eval (x k) (∏ j ∈ univ.erase i, (X - C (y j)))) =
    _ from omit_div y (x k) i (h.ne k i)]
  ring

def arrowVector (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (k : Fin (m+1)) : Fin (m+1) → ℝ :=
  Fin.lastCases 1 (fun i => arrowCoupling x y i / (x k - y i))

def arrowNorm (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (k : Fin (m+1)) : ℝ :=
  Real.sqrt (∑ j, (arrowVector x y k j)^2)

def arrowOrthogonal (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) : Matrix (Fin (m+1)) (Fin (m+1)) ℝ :=
  Matrix.of fun k j => arrowVector x y k j / arrowNorm x y k

private theorem norm_pos (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (k : Fin (m+1)) :
    0 < arrowNorm x y k := by
  apply Real.sqrt_pos.mpr
  rw [Fin.sum_univ_castSucc]
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => sq_nonneg _)
    (by simp [arrowVector])

theorem arrowOrthogonal_last_pos (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (k : Fin (m+1)) :
    0 < arrowOrthogonal x y k (Fin.last m) := by
  simpa only [arrowOrthogonal, of_apply, arrowVector, Fin.lastCases_last] using
    one_div_pos.mpr (norm_pos x y k)

theorem arrowOrthogonal_mul (h : StrictInterlace x y) :
    arrowOrthogonal x y * arrowMatrix y (arrowCoupling x y) (arrowLast x y) =
      diagonal x * arrowOrthogonal x y := by
  ext k j
  rw [Matrix.mul_apply, diagonal_mul]
  simp only [arrowOrthogonal, of_apply,
    div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc]
  congr 1
  rw [Fin.sum_univ_castSucc]
  cases j using Fin.lastCases with
  | last => simpa [arrowVector] using secular h k
  | cast j =>
    rw [Fintype.sum_eq_single j]
    · simp only [arrowVector, Fin.lastCases_castSucc, Fin.lastCases_last, arrowMatrix_top,
        arrowMatrix_row, diagonal_apply_eq, one_mul]
      field_simp [sub_ne_zero.mpr (h.ne k j)]
      ring
    · intro i hi
      rw [arrowMatrix_top, diagonal_apply_ne _ hi, mul_zero]

private theorem row_sq (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (k : Fin (m+1)) :
    ∑ j, (arrowOrthogonal x y k j)^2 = 1 := by
  simp only [arrowOrthogonal, of_apply, div_pow, ← Finset.sum_div]
  have hs : (arrowNorm x y k)^2 = ∑ j, (arrowVector x y k j)^2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  rw [← hs, div_self (pow_ne_zero _ (norm_pos x y k).ne')]

theorem arrowOrthogonal_mul_transpose (h : StrictInterlace x y) :
    arrowOrthogonal x y * (arrowOrthogonal x y)ᵀ = 1 := by
  let O := arrowOrthogonal x y
  have he := arrowOrthogonal_mul h
  have ht := congrArg Matrix.transpose he
  rw [transpose_mul, arrowMatrix_transpose, transpose_mul, diagonal_transpose] at ht
  have hc : diagonal x * (O * Oᵀ) = O * Oᵀ * diagonal x := by
    unfold O
    rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ht, Matrix.mul_assoc]
  ext k j
  by_cases hj : k = j
  · subst j
    rw [Matrix.one_apply_eq, Matrix.mul_apply]
    simpa only [transpose_apply, sq] using row_sq x y k
  rw [Matrix.one_apply_ne hj]
  have hij := congrArg (fun A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ => A k j) hc
  dsimp only at hij
  rw [diagonal_mul, mul_diagonal, mul_comm _ (x j)] at hij
  exact (mul_eq_zero.mp (show (x k - x j) * (O * Oᵀ) k j = 0 by
    rw [sub_mul, hij, sub_self])).resolve_left (sub_ne_zero.mpr (h.monoX.injective.ne hj))

theorem arrowOrthogonal_transpose_mul (h : StrictInterlace x y) :
    (arrowOrthogonal x y)ᵀ * arrowOrthogonal x y = 1 :=
  Matrix.mul_eq_one_comm.mp (arrowOrthogonal_mul_transpose h)

theorem arrowOrthogonal_conj (h : StrictInterlace x y) :
    (arrowOrthogonal x y)ᵀ * diagonal x * arrowOrthogonal x y =
      arrowMatrix y (arrowCoupling x y) (arrowLast x y) := by
  rw [Matrix.mul_assoc, ← arrowOrthogonal_mul h, ← Matrix.mul_assoc,
    arrowOrthogonal_transpose_mul h, Matrix.one_mul]

/-! ### Rolle 定理及导多项式 -/

private theorem derivative_sum (z : Fin n → ℝ) :
    (rootPoly z).derivative = ∑ i, omitPoly z i := by
  simp only [rootPoly, omitPoly, Finset.prod, Finset.sum, erase_val,
    derivative_prod, derivative_X_sub_C, mul_one]

theorem derivative_factor (h : StrictInterlace x y)
    (hr : ∀ i, (rootPoly x).derivative.eval (y i) = 0) :
    (rootPoly x).derivative = C ((m : ℝ) + 1) * rootPoly y := by
  apply interpolate h.monoY
  · intro d hd
    rw [coeff_derivative, coeff_C_mul]
    rcases eq_or_lt_of_le hd with rfl | hd'
    · rw [root_coeff, root_coeff, one_mul, mul_one]
    rw [coeff_eq_zero_of_natDegree_lt ((root_deg x).trans_lt (Nat.succ_lt_succ hd')),
      coeff_eq_zero_of_natDegree_lt ((root_deg y).trans_lt hd'), mul_zero, zero_mul]
  · intro i
    rw [hr, eval_mul, eval_root, mul_zero]

theorem exists_derivative_interlace (hx : StrictMono x) :
    ∃ y : Fin m → ℝ, StrictInterlace x y ∧
      (rootPoly x).derivative = C ((m : ℝ) + 1) * rootPoly y := by
  have gap (i : Fin m) : ∃ t ∈ Set.Ioo (x i.castSucc) (x i.succ),
      (rootPoly x).derivative.eval t = 0 := by
    obtain ⟨t, ht, hz⟩ := exists_deriv_eq_zero (Fin.strictMono_iff_lt_succ.mp hx i)
      (rootPoly x).continuousOn ((eval_root x _).trans (eval_root x _).symm)
    exact ⟨t, ht, by rwa [Polynomial.deriv] at hz⟩
  choose y hy hr using gap
  exact ⟨y, hy, derivative_factor hy hr⟩

/-! ### 预解式。先在多项式环中消去每个一次因子，保留谱点上的恒等式。 -/

private theorem intertwine {O T : Matrix (Fin n) (Fin n) ℝ} {z : Fin n → ℝ}
    (he : O * T = diagonal z * O) :
    C.mapMatrix O * T.charmatrix = diagonal (fun i => X - C (z i)) * C.mapMatrix O := by
  rw [charmatrix, Matrix.mul_sub, ← map_mul, he, map_mul,
    ← (Matrix.scalar_commute (X : ℝ[X]) (Commute.all _) (C.mapMatrix O)).eq, ← Matrix.sub_mul]
  congr 1
  ext i j : 1
  by_cases hij : i = j <;> simp [scalar_apply, diagonal_apply, hij]

private theorem adj_row (h : StrictInterlace x y) (k : Fin (m+1)) :
    (C.mapMatrix (arrowOrthogonal x y) *
      (arrowMatrix y (arrowCoupling x y) (arrowLast x y)).charmatrix.adjugate) k (Fin.last m) =
      C (arrowOrthogonal x y k (Fin.last m)) * omitPoly x k := by
  let T := arrowMatrix y (arrowCoupling x y) (arrowLast x y)
  let O := arrowOrthogonal x y
  have he : O * T = diagonal x * O := arrowOrthogonal_mul h
  have hp : T.charmatrix.det = rootPoly x := arrowMatrix_charpoly h
  apply mul_left_cancel₀ (X_sub_C_ne_zero (x k))
  rw [← diagonal_mul (fun i => X - C (x i)), ← Matrix.mul_assoc, ← intertwine he,
    Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_apply,
    smul_eq_mul, hp, mul_left_comm (X - C (x k)), factor, mul_comm]
  rfl

theorem arrow_residues (h : StrictInterlace x y) :
    rootPoly y = ∑ k, C ((arrowOrthogonal x y k (Fin.last m))^2) *
      (∏ j ∈ univ.erase k, (X - C (x j))) := by
  let O := arrowOrthogonal x y
  let T := arrowMatrix y (arrowCoupling x y) (arrowLast x y)
  have ho : C.mapMatrix Oᵀ * C.mapMatrix O = 1 := by
    rw [← map_mul, show Oᵀ * O = 1 from arrowOrthogonal_transpose_mul h, map_one]
  have hh : T.charmatrix.adjugate =
      C.mapMatrix Oᵀ * (C.mapMatrix O * T.charmatrix.adjugate) := by
    rw [← Matrix.mul_assoc, ho, Matrix.one_mul]
  rw [← adj_last y (arrowCoupling x y) (arrowLast x y), hh, Matrix.mul_apply]
  apply sum_congr rfl
  intro k _
  unfold T O
  rw [adj_row h, RingHom.mapMatrix_apply, Matrix.map_apply, transpose_apply,
    map_pow, sq, mul_assoc]
  rfl

private theorem eval_charmatrix (T : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    (evalRingHom t).mapMatrix T.charmatrix = t • (1 : Matrix (Fin n) (Fin n) ℝ) - T := by
  ext i j
  change (T.charmatrix i j).eval t = _
  by_cases hij : i = j <;>
    simp [charmatrix_apply, diagonal_apply, hij, Matrix.smul_apply, Matrix.one_apply]

theorem arrow_resolvent (h : StrictInterlace x y) (t : ℝ) (ht : ∀ k, t ≠ x k) :
    let T := arrowMatrix y (arrowCoupling x y) (arrowLast x y)
    let r := (t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) - T)⁻¹ (Fin.last m) (Fin.last m)
    r = (∑ k, (arrowOrthogonal x y k (Fin.last m))^2 / (t - x k)) ∧
    r = (∏ i, (t - y i)) / (rootPoly x).eval t := by
  let T := arrowMatrix y (arrowCoupling x y) (arrowLast x y)
  have hp : (rootPoly x).eval t ≠ 0 := by
    rw [rootPoly_eval]
    exact prod_ne_zero_iff.mpr fun k _ => sub_ne_zero.mpr (ht k)
  have hr : (t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) - T)⁻¹ (Fin.last m) (Fin.last m) =
      (rootPoly y).eval t / (rootPoly x).eval t := by
    rw [← eval_charmatrix, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate,
      Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply]
    change (T.charpoly.eval t)⁻¹ * (T.charmatrix.adjugate (Fin.last m) (Fin.last m)).eval t = _
    unfold T
    rw [arrowMatrix_charpoly h, adj_last, div_eq_mul_inv, mul_comm]
    rfl
  refine ⟨hr.trans ?_, hr.trans (by rw [rootPoly_eval])⟩
  rw [arrow_residues h, eval_finset_sum, Finset.sum_div]
  apply sum_congr rfl
  intro i _
  rw [eval_mul, eval_C, show (eval t (∏ j ∈ univ.erase i, (X - C (x j)))) =
    _ from omit_div x t i (ht i), ← mul_div_assoc, div_right_comm, mul_div_cancel_right₀ _ hp]

theorem arrowOrthogonal_last_sq (h : StrictInterlace x y)
    (hd : (rootPoly x).derivative = C ((m : ℝ) + 1) * rootPoly y) (k : Fin (m+1)) :
    (arrowOrthogonal x y k (Fin.last m))^2 = 1 / ((m : ℝ) + 1) := by
  have hd' := congrArg (Polynomial.eval (x k)) hd
  rw [derivative_sum, eval_finset_sum, Fintype.sum_eq_single k, eval_mul, eval_C,
    arrow_residues h, eval_finset_sum, Fintype.sum_eq_single k] at hd'
  · rw [eval_mul, eval_C] at hd'
    apply (eq_div_iff (by positivity : (m : ℝ) + 1 ≠ 0)).2
    apply mul_right_cancel₀ (omit_ne x h.monoX k)
    rw [one_mul, mul_comm _ ((m : ℝ) + 1), mul_assoc]
    exact hd'.symm
  · intro j hj
    rw [eval_mul, show eval (x k) (∏ a ∈ univ.erase j, (X - C (x a))) = 0 from
      omit_other x hj.symm, mul_zero]
  · intro j hj
    exact omit_other x hj.symm

theorem arrowOrthogonal_last (h : StrictInterlace x y)
    (hd : (rootPoly x).derivative = C ((m : ℝ) + 1) * rootPoly y) (k : Fin (m+1)) :
    arrowOrthogonal x y k (Fin.last m) = 1 / Real.sqrt ((m : ℝ) + 1) := by
  rw [← Real.sqrt_sq (arrowOrthogonal_last_pos x y k).le,
    arrowOrthogonal_last_sq h hd, Real.sqrt_div zero_le_one, Real.sqrt_one]

theorem derivative_resolvent (h : StrictInterlace x y)
    (hd : (rootPoly x).derivative = C ((m : ℝ) + 1) * rootPoly y)
    (t : ℝ) (ht : ∀ k, t ≠ x k) :
    let T := arrowMatrix y (arrowCoupling x y) (arrowLast x y)
    let r := (t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) - T)⁻¹ (Fin.last m) (Fin.last m)
    r = (∑ k, (arrowOrthogonal x y k (Fin.last m))^2 / (t - x k)) ∧
    r = (∏ i, (t - y i)) / (rootPoly x).eval t ∧
    r = 1 / ((m : ℝ) + 1) * ∑ k, 1 / (t - x k) := by
  obtain ⟨ha, hb⟩ := arrow_resolvent h t ht
  refine ⟨ha, hb, ha.trans ?_⟩
  rw [Finset.mul_sum]
  simp only [arrowOrthogonal_last_sq h hd, ← mul_div_assoc, mul_one]

/-! ### 关于零的反序对称性 -/

private theorem omit_rev {z : Fin n → ℝ} (hs : ∀ i, z i.rev = -z i)
    (t : ℝ) (i : Fin n) :
    (omitPoly z i.rev).eval (-t) = (-1 : ℝ)^(n-1) * (omitPoly z i).eval t := by
  simp only [omitPoly, eval_prod, eval_sub, eval_X, eval_C]
  calc
    _ = ∏ j ∈ univ.erase i, -(t - z j) := by
      symm
      apply Finset.prod_equiv Fin.revPerm
      · intro j
        simp [Fin.rev_inj]
      · intro j _
        rw [Fin.revPerm_apply, hs]
        ring
    _ = _ := by rw [prod_neg, card_erase_of_mem (mem_univ i), card_univ, Fintype.card_fin]

private theorem derivative_rev (hs : ∀ k, x k.rev = -x k) (t : ℝ) :
    (rootPoly x).derivative.eval (-t) = (-1 : ℝ)^m * (rootPoly x).derivative.eval t := by
  rw [derivative_sum, eval_finset_sum, eval_finset_sum, Finset.mul_sum,
    ← Equiv.sum_comp Fin.revPerm (fun i => eval (-t) (omitPoly x i))]
  exact sum_congr rfl fun i _ => omit_rev hs t i

private theorem gap_unique (h : StrictInterlace x y) {i j : Fin m}
    (ha : x i.castSucc < y j) (hb : y j < x i.succ) : j = i := by
  rcases lt_trichotomy j i with hj | hj | hj
  · exact False.elim ((ha.trans (h j).2).not_le (h.monoX.monotone
      (show j.succ ≤ i.castSucc from hj)))
  · exact hj
  · exact False.elim (((h j).1.trans hb).not_le (h.monoX.monotone
      (show i.succ ≤ j.castSucc from hj)))

theorem derivative_interlace_rev (h : StrictInterlace x y)
    (hd : (rootPoly x).derivative = C ((m : ℝ) + 1) * rootPoly y)
    (hs : ∀ k, x k.rev = -x k) (i : Fin m) : y i.rev = -y i := by
  have hz := derivative_rev hs (y i)
  rw [hd, eval_mul, eval_C, eval_mul, eval_root, mul_zero, mul_zero] at hz
  have hy := (mul_eq_zero.mp hz).resolve_left (by positivity)
  rw [rootPoly_eval, prod_eq_zero_iff] at hy
  obtain ⟨j, _, hj⟩ := hy
  have he := (sub_eq_zero.mp hj).symm
  have hji : j = i.rev := gap_unique h (by
    rw [he, ← Fin.rev_succ, hs]
    exact neg_lt_neg (h i).2) (by
    rw [he, ← Fin.rev_castSucc, hs]
    exact neg_lt_neg (h i).1)
  exact hji ▸ he

private theorem sum_rev_zero {z : Fin n → ℝ} (hs : ∀ i, z i.rev = -z i) :
    ∑ i, z i = 0 := by
  have he := Equiv.sum_comp Fin.revPerm z
  simp only [Fin.revPerm_apply, hs, sum_neg_distrib] at he
  linarith

theorem arrowLast_zero (hx : ∀ k, x k.rev = -x k) (hy : ∀ i, y i.rev = -y i) :
    arrowLast x y = 0 := by
  rw [arrowLast, sum_rev_zero hx, sum_rev_zero hy, sub_zero]

theorem arrowCoupling_rev (hx : ∀ k, x k.rev = -x k) (hy : ∀ i, y i.rev = -y i)
    (i : Fin m) : arrowCoupling x y i.rev = arrowCoupling x y i := by
  have hp : (rootPoly x).eval (-y i) =
      (-1 : ℝ)^(m-1) * (rootPoly x).eval (y i) := by
    rw [rootPoly_eval, rootPoly_eval, ← Equiv.prod_comp Fin.revPerm (fun k => -y i - x k)]
    have he : (-1 : ℝ)^(m+1) = (-1 : ℝ)^(m-1) := by
      have hi := i.isLt
      rw [show m + 1 = m - 1 + 2 by omega, pow_add, neg_one_sq, mul_one]
    simp only [Fin.revPerm_apply, hx, show ∀ b : ℝ, -y i - -b = -(y i - b) by
      intro b
      ring, prod_neg, card_univ, Fintype.card_fin, he]
  have form (j : Fin m) : arrowCouplingSq x y j =
      -(rootPoly x).eval (y j) / (omitPoly y j).eval (y j) := by
    simp [arrowCouplingSq, omitPoly, eval_prod]
  rw [arrowCoupling, arrowCoupling, form, form, hy, hp, omit_rev hy, ← mul_neg,
    mul_div_mul_left _ _ (by positivity : (-1 : ℝ)^(m-1) ≠ 0)]

theorem center_zero (hy : StrictMono y) (hs : ∀ i, y i.rev = -y i)
    (he : Even (m+1)) : ∃ i : Fin m, i.val = m / 2 ∧ y i = 0 ∧ ∀ j, y j = 0 → j = i := by
  rw [Nat.even_iff] at he
  let i : Fin m := ⟨m / 2, by omega⟩
  have hi : i.rev = i := by
    apply Fin.ext
    rw [Fin.val_rev]
    dsimp [i]
    omega
  have hz : y i = 0 := by
    have h := hs i
    rw [hi] at h
    linarith
  exact ⟨i, rfl, hz, fun j hj => hy.injective (hj.trans hz.symm)⟩

theorem derivative_symmetry (h : StrictInterlace x y)
    (hd : (rootPoly x).derivative = C ((m : ℝ) + 1) * rootPoly y)
    (hs : ∀ k, x k.rev = -x k) :
    (∀ i, y i.rev = -y i) ∧ arrowLast x y = 0 ∧
    (∀ i, arrowCoupling x y i.rev = arrowCoupling x y i) ∧
    (Even (m+1) → ∃ i : Fin m, i.val = m / 2 ∧ y i = 0 ∧ ∀ j, y j = 0 → j = i) := by
  have hy := derivative_interlace_rev h hd hs
  exact ⟨hy, arrowLast_zero hs hy, arrowCoupling_rev hs hy, center_zero h.monoY hy⟩

/-! ### U07 行坐标中的实标量矩阵 -/

section Lift
variable {M : Type*} [CStarAlgebra M] {e : M} {v : Fin n → M}

/-- 源投影用命名参数 `(e := e)` 指定。 -/
def liftReal {e : M} (v : Fin n → M) (A : Matrix (Fin n) (Fin n) ℝ) : M :=
  U07.assemble v v (Matrix.of fun i j => A i j • e)

theorem liftReal_mul (hv : U07.ColFrame e v) (A B : Matrix (Fin n) (Fin n) ℝ) :
    liftReal (e := e) v A * liftReal (e := e) v B = liftReal (e := e) v (A * B) := by
  unfold liftReal
  rw [U07.assemble_mul v v hv]
  · congr 1
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply, Finset.sum_smul, smul_mul_assoc,
      mul_smul_comm, hv.proj.sq, smul_smul, mul_comm (B _ _)]
  · intro i j
    constructor <;> simp only [of_apply, mul_smul_comm, smul_mul_assoc, hv.proj.sq]

theorem liftReal_star (he : Projection e) (v : Fin n → M) (A : Matrix (Fin n) (Fin n) ℝ) :
    star (liftReal (e := e) v A) = liftReal (e := e) v Aᵀ := by
  rw [liftReal, U07.star_assemble, liftReal]
  congr 1
  ext i j
  simp [star_smul, he.sa]

theorem liftReal_one (hv : U07.ColFrame e v) :
    liftReal (e := e) v 1 = U07.frameProj v := by
  rw [liftReal, ← U07.assemble_diagonal hv]
  congr 1
  ext i j
  by_cases hij : i = j <;> simp [diagonal_apply, Matrix.one_apply, hij]

theorem liftReal_unitary (hv : U07.ColFrame e v) {O : Matrix (Fin n) (Fin n) ℝ}
    (ho : O * Oᵀ = 1) :
    let U := liftReal (e := e) v O
    InCorner (U07.frameProj v) U ∧ star U * U = U07.frameProj v ∧
      U * star U = U07.frameProj v := by
  refine ⟨U07.assemble_support hv hv _, ?_, ?_⟩
  · rw [liftReal_star hv.proj, liftReal_mul hv, Matrix.mul_eq_one_comm.mp ho, liftReal_one hv]
  · rw [liftReal_star hv.proj, liftReal_mul hv, ho, liftReal_one hv]

theorem liftReal_arrow (h : StrictInterlace x y) {v : Fin (m+1) → M} (hv : U07.ColFrame e v) :
    let L := liftReal (e := e) v
    let U := L (arrowOrthogonal x y)
    InCorner (U07.frameProj v) U ∧ star U * U = U07.frameProj v ∧
      U * star U = U07.frameProj v ∧
      star U * L (diagonal x) * U = L (arrowMatrix y (arrowCoupling x y) (arrowLast x y)) := by
  obtain ⟨hc, hl, hr⟩ := liftReal_unitary hv (arrowOrthogonal_mul_transpose h)
  refine ⟨hc, hl, hr, ?_⟩
  rw [liftReal_star hv.proj, liftReal_mul hv, liftReal_mul hv, arrowOrthogonal_conj h]

end Lift

/-! ### 供 U19、U41 使用的汇总接口 -/

/-- 第 39 页的显式矩阵及见证。 -/
def ArrowSpec (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) : Prop :=
  let g := arrowCoupling x y
  let T := arrowMatrix y g (arrowLast x y)
  let O := arrowOrthogonal x y
  (∀ i, 0 < arrowCouplingSq x y i) ∧ (∀ i, 0 < g i) ∧
  Tᵀ = T ∧ T.charpoly = rootPoly x ∧
  O * Oᵀ = 1 ∧ Oᵀ * O = 1 ∧ Oᵀ * diagonal x * O = T ∧
  (∀ k, 0 < O k (Fin.last m))

theorem interlacing_arrow (h : StrictInterlace x y) : ArrowSpec x y :=
  ⟨arrowCouplingSq_pos h, arrowCoupling_pos h, arrowMatrix_transpose _ _ _,
    arrowMatrix_charpoly h, arrowOrthogonal_mul_transpose h, arrowOrthogonal_transpose_mul h,
    arrowOrthogonal_conj h, arrowOrthogonal_last_pos x y⟩

/-- 第 41 页的导数分解、谱外预解式、末列和对称输入推论。 -/
def EqualWeightSpec (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) : Prop :=
  let g := arrowCoupling x y
  let T := arrowMatrix y g (arrowLast x y)
  let O := arrowOrthogonal x y
  let l := (m : ℝ) + 1
  let b := Fin.last m
  (rootPoly x).derivative = C l * rootPoly y ∧
  (∀ t : ℝ, (∀ k, t ≠ x k) →
    let r := (t • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) - T)⁻¹ b b
    r = (∑ k, (O k b)^2 / (t - x k)) ∧
    r = (∏ i, (t - y i)) / (rootPoly x).eval t ∧
    r = 1 / l * ∑ k, 1 / (t - x k)) ∧
  (∀ k, (O k b)^2 = 1 / l) ∧ (∀ k, O k b = 1 / Real.sqrt l) ∧
  ((∀ k, x k.rev = -x k) →
    (∀ i, y i.rev = -y i) ∧ arrowLast x y = 0 ∧ (∀ i, g i.rev = g i) ∧
    (Even (m+1) → ∃ i : Fin m, i.val = m / 2 ∧ y i = 0 ∧ ∀ j, y j = 0 → j = i))

theorem equal_weight_arrow (hx : StrictMono x) :
    ∃ y : Fin m → ℝ, StrictInterlace x y ∧ ArrowSpec x y ∧ EqualWeightSpec x y := by
  obtain ⟨y, h, hd⟩ := exists_derivative_interlace hx
  exact ⟨y, h, interlacing_arrow h, hd, derivative_resolvent h hd, arrowOrthogonal_last_sq h hd,
    arrowOrthogonal_last h hd, derivative_symmetry h hd⟩

/-- U18。任给严格交错数据或由严格递增谱选取导数根，均可用同一个换基做角内提升。 -/
theorem result (x : Fin (m+1) → ℝ) :
    (∀ y : Fin m → ℝ, StrictInterlace x y → ArrowSpec x y) ∧
    (StrictMono x → ∃ y : Fin m → ℝ, StrictInterlace x y ∧ ArrowSpec x y ∧ EqualWeightSpec x y) ∧
    (∀ {y : Fin m → ℝ}, StrictInterlace x y →
      ∀ {M : Type*} [CStarAlgebra M] {e : M} {v : Fin (m+1) → M}, U07.ColFrame e v →
        let L := liftReal (e := e) v
        let U := L (arrowOrthogonal x y)
        InCorner (U07.frameProj v) U ∧ star U * U = U07.frameProj v ∧
          U * star U = U07.frameProj v ∧
          star U * L (diagonal x) * U = L (arrowMatrix y (arrowCoupling x y) (arrowLast x y))) :=
  ⟨fun _ h => interlacing_arrow h, equal_weight_arrow, fun h _ _ _ _ hv => liftReal_arrow h hv⟩

end
end Compression.Work.U18
