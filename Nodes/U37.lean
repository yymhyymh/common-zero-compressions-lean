import Approved
import Nodes.U07
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Vandermonde

/-! U37 （上册 73–75 页）。先在实矩阵中固定两组系数和边界向量，
再把它们作用于任意满足角矩等式的列。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
open Matrix (diagonal mulVec_mulVec mulVec_single_one one_mulVec transpose_apply
  transpose_mul mulVec_diagonal of_apply mul_eq_one_comm)
namespace Compression.Work.U37
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000


variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- 2*n 与 n+n 的指标换算。 -/
def front (i : Fin n) : Fin (2*n) := Fin.cast (two_mul n).symm (Fin.castAdd n i)
def back (i : Fin n) : Fin (2*n) := Fin.cast (two_mul n).symm (Fin.natAdd n i)

def IsZeroTail (w : Fin (2*n) → ℝ) := ∀ i : Fin n, w (back i) = 0
def IsAllPos (w : Fin (2*n) → ℝ) := ∀ i, 0 < w i

structure MomentData (n : ℕ) where
  hn : 2 ≤ n
  d : Fin (2*n) → ℝ
  w : Fin (2*n) → ℝ
  inj : Function.Injective d
  bounds : ∀ i, 0 < d i ∧ d i < 1
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  positive : ∀ i : Fin n, 0 < w (front i)

def moment (d w : Fin (2*n) → ℝ) (j : ℕ) : ℝ := ∑ i, w i * d i ^ (2*j)
def G0 (d w : Fin (2*n) → ℝ) : Mat n := Matrix.of fun i j => moment d w (i.val + j.val)
def G1 (d w : Fin (2*n) → ℝ) : Mat n := Matrix.of fun i j => moment d w (i.val + j.val + 1)

variable (a : MomentData n)

theorem moment_zero : moment a.d a.w 0 = 1 := by simp [moment, a.total]

theorem sq_injective : Function.Injective (fun i => a.d i ^ 2) := by
  intro i j hij
  apply a.inj
  exact (sq_eq_sq₀ (a.bounds i).1.le (a.bounds j).1.le).mp hij

private theorem weighted_pos (u : Fin (2*n) → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hp : ∀ i : Fin n, 0 < u (front i)) : (G0 a.d u).PosDef := by
  let V : Matrix (Fin (2*n)) (Fin n) ℝ := Matrix.of fun i j => (a.d i ^ 2) ^ j.val
  have eq : G0 a.d u = Vᵀ * (diagonal u * V) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [G0, of_apply, moment, transpose_apply, Matrix.diagonal_mul,
      V, pow_mul, pow_add]
    apply Finset.sum_congr rfl
    intros
    ring
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, G0, of_apply, add_comm j.val i.val]
  intro x hx
  have hex : ∃ i : Fin n, (V *ᵥ x) (front i) ≠ 0 := by
    classical
    by_contra! h
    apply hx
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero
      (f := fun i : Fin n => a.d (front i) ^ 2) _ h
    exact (sq_injective a).comp (fun _ _ he => Fin.ext (congrArg (@Fin.val (2*n)) he))
  obtain ⟨i, hi⟩ := hex
  rw [eq, star_trivial, ← mulVec_mulVec, ← mulVec_mulVec, Matrix.dotProduct_mulVec,
    Matrix.vecMul_transpose]
  unfold dotProduct
  simp only [mulVec_diagonal, mul_left_comm _ (u _) _, ← sq]
  exact Finset.sum_pos' (fun k _ => mul_nonneg (hu k) (sq_nonneg _))
    ⟨front i, Finset.mem_univ _, mul_pos (hp i) (sq_pos_of_ne_zero hi)⟩

theorem G0_posDef : (G0 a.d a.w).PosDef := weighted_pos a _ a.nonneg a.positive

private theorem G1_shift :
    G1 a.d a.w = G0 a.d (fun i => a.w i * a.d i ^ 2) := by
  ext i j
  simp only [G1, G0, of_apply, moment, mul_add 2 (i.val + j.val) 1, mul_one, pow_add]
  apply Finset.sum_congr rfl
  intros
  ring

theorem G1_posDef : (G1 a.d a.w).PosDef := by
  rw [G1_shift]
  exact weighted_pos a _ (fun i => mul_nonneg (a.nonneg i) (sq_nonneg _))
    (fun i => mul_pos (a.positive i) (pow_pos (a.bounds _).1 _))

theorem G0_sub_G1_posDef : (G0 a.d a.w - G1 a.d a.w).PosDef := by
  have lt (i) : 0 < 1 - a.d i ^ 2 := by nlinarith [(a.bounds i).1, (a.bounds i).2]
  convert weighted_pos a (fun i => a.w i * (1 - a.d i ^ 2))
    (fun i => mul_nonneg (a.nonneg i) (lt i).le) (fun i => mul_pos (a.positive i) (lt _)) using 1
  rw [G1_shift]
  ext i j
  simp only [Matrix.sub_apply, G0, of_apply, moment, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem diag_pos {A : Mat n} (h : A.PosDef) (i : Fin n) : 0 < A i i := by
  have hi : (Pi.single i (1 : ℝ) : Fin n → ℝ) ≠ 0 := by
    intro he
    simpa using congrFun he i
  simpa only [star_trivial, single_dotProduct, one_mul, mulVec_single_one, transpose_apply]
    using h.2 _ hi

private theorem root_unit {A : Mat n} (h : A.PosDef) : IsUnit h.posSemidef.sqrt := by
  apply Matrix.isUnit_of_left_inverse (B := A⁻¹ * h.posSemidef.sqrt)
  rw [mul_assoc, h.posSemidef.sqrt_mul_self, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)]

def G0_sqrt := (G0_posDef a).posSemidef.sqrt
def G1_sqrt := (G1_posDef a).posSemidef.sqrt
def G0_invSqrt := (G0_sqrt a)⁻¹
def G1_invSqrt := (G1_sqrt a)⁻¹

theorem G0_sq : G0_sqrt a * G0_sqrt a = G0 a.d a.w := (G0_posDef a).posSemidef.sqrt_mul_self
theorem G1_sq : G1_sqrt a * G1_sqrt a = G1 a.d a.w := (G1_posDef a).posSemidef.sqrt_mul_self
theorem G0_cancel : G0_sqrt a * G0_invSqrt a = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (root_unit (G0_posDef a)))
theorem G1_cancel : G1_sqrt a * G1_invSqrt a = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (root_unit (G1_posDef a)))
theorem G0_symm : (G0_sqrt a)ᵀ = G0_sqrt a := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (G0_posDef a).posSemidef.posSemidef_sqrt.1
theorem G1_symm : (G1_sqrt a)ᵀ = G1_sqrt a := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact (G1_posDef a).posSemidef.posSemidef_sqrt.1
theorem G0_invSymm : (G0_invSqrt a)ᵀ = G0_invSqrt a := by
  rw [G0_invSqrt, Matrix.transpose_nonsing_inv, G0_symm]
theorem G1_invSymm : (G1_invSqrt a)ᵀ = G1_invSqrt a := by
  rw [G1_invSqrt, Matrix.transpose_nonsing_inv, G1_symm]

def K := G1_sqrt a * G0_invSqrt a
theorem K_square : (K a)ᵀ * K a = G0_invSqrt a * G1 a.d a.w * G0_invSqrt a := by
  rw [K, transpose_mul, G0_invSymm, G1_symm, ← mul_assoc, mul_assoc (G0_invSqrt a) (G1_sqrt a) (G1_sqrt a), G1_sq]

private theorem congr_pos {A B : Mat n} (h : A.PosDef) (hB : IsUnit B) :
    (Bᵀ * A * B).PosDef := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact h.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hB)

theorem K_pos : ((K a)ᵀ * K a).PosDef := by
  rw [K_square]
  simpa only [G0_invSymm] using congr_pos (G1_posDef a)
    (Matrix.isUnit_of_left_inverse (G0_cancel a))

/-- 可由下游重新编号或选取列符号。默认选择见 model。 -/
structure ScalarModel (a : MomentData n) where
  O_R : Mat n
  δ : Fin n → ℝ
  orth : O_Rᵀ * O_R = 1
  pos : ∀ r, 0 < δ r
  spectral : O_Rᵀ * ((K a)ᵀ * K a) * O_R = diagonal fun r => δ r ^ 2

def model : ScalarModel a where
  O_R := (K_pos a).1.eigenvectorUnitary
  δ r := Real.sqrt ((K_pos a).1.eigenvalues r)
  orth := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact unitary.coe_star_mul_self _
  pos r := Real.sqrt_pos.2 ((K_pos a).eigenvalues_pos r)
  spectral := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose,
      (K_pos a).1.star_mul_self_mul_eq_diagonal]
    apply congrArg diagonal
    funext r
    exact (Real.sq_sqrt ((K_pos a).eigenvalues_pos r).le).symm


def firstIdx : Fin n := ⟨0, by have := a.hn; omega⟩
def lastIdx : Fin n := ⟨n-1, by have := a.hn; omega⟩

namespace ScalarModel
variable {a} (s : ScalarModel a)

def D := diagonal s.δ
def S_f := diagonal fun r => s.δ r ^ 2
def Dinv := diagonal fun r => (s.δ r)⁻¹
def O_L := K a * s.O_R * s.Dinv
def C_R := G0_invSqrt a * s.O_R
def C_L := G1_invSqrt a * s.O_L

theorem D_sq : s.D * s.D = s.S_f := by
  simp only [D, S_f, Matrix.diagonal_mul_diagonal, sq]

theorem D_cancel : s.Dinv * s.D = 1 := by
  ext i j
  rw [Dinv, D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
    inv_mul_cancel₀ (s.pos i).ne']

theorem right_gram : s.C_Rᵀ * G0 a.d a.w * s.C_R = 1 := by
  have h : G0_sqrt a * s.C_R = s.O_R := by rw [C_R, ← mul_assoc, G0_cancel, one_mul]
  rw [← G0_sq, mul_assoc, mul_assoc, h, ← mul_assoc, ← G0_symm a,
    ← transpose_mul, h, s.orth]

theorem square_gram : s.C_Rᵀ * G1 a.d a.w * s.C_R = s.S_f := by
  rw [C_R, transpose_mul, G0_invSymm]
  have h := s.spectral
  rw [K_square] at h
  simpa only [mul_assoc, S_f] using h

theorem left_coeff : s.C_L = s.C_R * s.Dinv := by
  rw [C_L, O_L, K, C_R, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    mul_eq_one_comm.mp (G1_cancel a), one_mul]

theorem coeff_link : s.C_L * s.D = s.C_R := by
  rw [s.left_coeff, mul_assoc, s.D_cancel, mul_one]

theorem cross_gram : s.C_Lᵀ * G1 a.d a.w * s.C_R = s.D := by
  rw [s.left_coeff, transpose_mul, Dinv, Matrix.diagonal_transpose,
    mul_assoc, mul_assoc, ← mul_assoc s.C_Rᵀ, s.square_gram, ← s.D_sq,
    ← mul_assoc, show diagonal (fun r => (s.δ r)⁻¹) = s.Dinv from rfl,
    s.D_cancel, one_mul]

theorem left_gram : s.C_Lᵀ * G1 a.d a.w * s.C_L = 1 := by
  conv_lhs => rhs; rw [s.left_coeff]
  rw [← mul_assoc, s.cross_gram, mul_eq_one_comm.mp s.D_cancel]

theorem left_orth : s.O_Lᵀ * s.O_L = 1 := by
  have h : G1_sqrt a * s.C_L = s.O_L := by rw [C_L, ← mul_assoc, G1_cancel, one_mul]
  rw [← h, transpose_mul, G1_symm, ← mul_assoc,
    mul_assoc s.C_Lᵀ (G1_sqrt a), G1_sq, s.left_gram]

theorem svd : K a = s.O_L * s.D * s.O_Rᵀ := by
  rw [O_L, mul_assoc _ s.Dinv, s.D_cancel, mul_one, mul_assoc,
    mul_eq_one_comm.mp s.orth, mul_one]

theorem δ_bounds (r : Fin n) : 0 < s.δ r ∧ s.δ r < 1 := by
  have h := diag_pos (congr_pos (G0_sub_G1_posDef a)
    (Matrix.isUnit_of_left_inverse s.right_gram)) r
  rw [mul_sub, sub_mul, s.right_gram, s.square_gram, S_f, Matrix.sub_apply,
    Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at h
  exact ⟨s.pos r, by nlinarith⟩

def z_f := s.C_Rᵀ *ᵥ (G0 a.d a.w *ᵥ Pi.single (firstIdx a) 1)
def upperVec (j : ℕ) := fun r => s.δ r ^ (2*j) * s.z_f r
def lowerVec (j : ℕ) := fun r => s.δ r ^ (2*j+1) * s.z_f r

theorem z_f_eq : s.C_R *ᵥ s.z_f = Pi.single (firstIdx a) 1 := by
  rw [z_f, mulVec_mulVec _ s.C_Rᵀ, mulVec_mulVec, mul_eq_one_comm.mp s.right_gram, one_mulVec]

private theorem shift (j : ℕ) (hj : j+1 < n) :
    G1 a.d a.w *ᵥ Pi.single (⟨j, by omega⟩ : Fin n) 1 =
    G0 a.d a.w *ᵥ Pi.single (⟨j+1,hj⟩ : Fin n) 1 := by
  funext i
  simp only [mulVec_single_one, transpose_apply, G0, G1, of_apply, add_assoc]

theorem upper_identity (j : Fin n) : s.C_R *ᵥ s.upperVec j.val = Pi.single j 1 := by
  rcases j with ⟨j,hj⟩
  induction j with
  | zero =>
    change s.C_R *ᵥ s.upperVec 0 = _
    unfold upperVec
    simp only [mul_zero, pow_zero, one_mul]
    exact s.z_f_eq
  | succ j ih =>
    have hu : s.upperVec (j+1) = s.S_f *ᵥ s.upperVec j := by
      funext r
      rw [upperVec, S_f, mulVec_diagonal, upperVec, Nat.mul_succ, pow_add]
      ring
    change s.C_R *ᵥ s.upperVec (j+1) = _
    rw [hu, ← s.square_gram, ← mulVec_mulVec, ih (by omega), ← mulVec_mulVec, shift j hj,
      mulVec_mulVec _ s.C_Rᵀ, mulVec_mulVec, mul_eq_one_comm.mp s.right_gram, one_mulVec]

theorem lowerVec_eq (j : ℕ) : s.lowerVec j = s.D *ᵥ s.upperVec j := by
  funext i
  rw [lowerVec, D, mulVec_diagonal, upperVec, pow_succ]
  ring

theorem lower_identity (j : Fin n) : s.C_L *ᵥ s.lowerVec j.val = Pi.single j 1 := by
  rw [s.lowerVec_eq, mulVec_mulVec, s.coeff_link, s.upper_identity]

def krylov : Mat n := Matrix.of fun r j => s.upperVec j.val r

theorem krylov_right : s.C_R * s.krylov = 1 := by
  ext i j
  rw [Matrix.one_apply, ← Pi.single_apply]
  exact congrFun (s.upper_identity j) i

theorem krylov_inv : s.krylov = s.C_R⁻¹ := (Matrix.inv_eq_right_inv s.krylov_right).symm

theorem krylov_unit : IsUnit s.krylov := Matrix.isUnit_of_left_inverse s.krylov_right

private theorem row_eval (r t : Fin n) :
    s.z_f r * (∑ j : Fin n, s.δ r ^ (2*j.val) * s.C_R j t) = if r = t then 1 else 0 := by
  rw [← Matrix.one_apply (α := ℝ), ← mul_eq_one_comm.mp s.krylov_right,
    Matrix.mul_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [krylov, of_apply, upperVec]
  ring

theorem z_f_ne (r : Fin n) : s.z_f r ≠ 0 := by
  intro h
  simpa [h] using s.row_eval r r

theorem δ_injective : Function.Injective s.δ := by
  intro r t he
  by_contra h
  have hz := s.row_eval r t
  rw [if_neg h, he] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left (s.z_f_ne r)
  simpa [h0] using s.row_eval t t


theorem left_inverse_gram : s.C_L * s.C_Lᵀ = (G1 a.d a.w)⁻¹ := by
  apply Eq.symm
  apply Matrix.inv_eq_left_inv
  rw [mul_assoc, mul_eq_one_comm.mp s.left_gram]

end ScalarModel

def α : ℝ := (G1 a.d a.w)⁻¹ (lastIdx a) (lastIdx a)
theorem α_pos : 0 < α a := diag_pos (G1_posDef a).inv _

namespace ScalarModel
variable {a} (s : ScalarModel a)

/-- 末行归一化。其与末次幂列的内积为 1/√α，原始系数的末项为 √α。 -/
def b_coord : Fin n → ℝ :=
  (Real.sqrt (α a))⁻¹ • (s.C_Lᵀ *ᵥ Pi.single (lastIdx a) 1)
def b_raw := s.C_L *ᵥ s.b_coord
def kb_raw := (Real.sqrt (α a))⁻¹ • s.b_raw

theorem b_raw_eq : s.b_raw = (Real.sqrt (α a))⁻¹ •
    ((G1 a.d a.w)⁻¹ *ᵥ Pi.single (lastIdx a) 1) := by
  rw [b_raw, b_coord, Matrix.mulVec_smul, mulVec_mulVec, s.left_inverse_gram]

theorem b_raw_last : s.b_raw (lastIdx a) = Real.sqrt (α a) := by
  rw [s.b_raw_eq, Pi.smul_apply, smul_eq_mul, mulVec_single_one, transpose_apply]
  change (Real.sqrt (α a))⁻¹ * α a = _
  conv_lhs => rhs; rw [← Real.sq_sqrt (α_pos a).le, sq]
  rw [← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.2 (α_pos a)).ne', one_mul]

theorem kb_last : s.kb_raw (lastIdx a) = 1 := by
  rw [kb_raw, Pi.smul_apply, smul_eq_mul, s.b_raw_last,
    inv_mul_cancel₀ (Real.sqrt_pos.2 (α_pos a)).ne']

theorem b_pair (v : Fin n → ℝ) :
    s.b_coord ⬝ᵥ v = (Real.sqrt (α a))⁻¹ * (s.C_L *ᵥ v) (lastIdx a) := by
  simp only [b_coord, mulVec_single_one, Matrix.transpose_transpose, smul_dotProduct,
    smul_eq_mul, Matrix.mulVec]

theorem b_unit : ∑ r, s.b_coord r ^ 2 = 1 := by
  simp only [sq]
  change s.b_coord ⬝ᵥ s.b_coord = 1
  rw [s.b_pair, ← b_raw, s.b_raw_last, inv_mul_cancel₀ (Real.sqrt_pos.2 (α_pos a)).ne']

theorem b_lower (j : Fin n) : s.b_coord ⬝ᵥ s.lowerVec j.val =
    if j = lastIdx a then (Real.sqrt (α a))⁻¹ else 0 := by
  rw [s.b_pair, s.lower_identity, Pi.single_apply]
  by_cases h : j = lastIdx a <;> simp [h, Ne.symm]

theorem boundary_sum (j : ℕ) :
    (∑ r, s.b_coord r * s.δ r * (s.δ r ^ 2) ^ j * s.z_f r) =
    s.b_coord ⬝ᵥ s.lowerVec j := by
  unfold dotProduct
  apply Finset.sum_congr rfl
  intro r _
  rw [lowerVec, pow_succ _ (2*j), pow_mul]
  ring

theorem boundary_zero (j : ℕ) (hj : j+1 < n) :
    ∑ r, s.b_coord r * s.δ r * (s.δ r ^ 2) ^ j * s.z_f r = 0 := by
  rw [s.boundary_sum, s.b_lower ⟨j, by omega⟩, if_neg]
  intro h
  have hh : j = n-1 := congrArg Fin.val h
  omega

theorem boundary_last :
    (∑ r, s.b_coord r * s.δ r * (s.δ r ^ 2) ^ (n-1) * s.z_f r) =
      (Real.sqrt (α a))⁻¹ := by
  rw [s.boundary_sum]
  exact (s.b_lower (lastIdx a)).trans (if_pos rfl)

theorem boundary_pos : 0 < (∑ r, s.b_coord r * s.δ r * (s.δ r ^ 2) ^ (n-1) * s.z_f r) := by
  rw [s.boundary_last]
  exact inv_pos.mpr (Real.sqrt_pos.2 (α_pos a))

end ScalarModel


/-- 归一化的末内积严格小于一，故不可改写成 √α。 -/
theorem one_lt_α : 1 < α a := by
  let i := lastIdx a
  let G := G1 a.d a.w
  let v : Fin n → ℝ := Pi.single i 1
  let x := G⁻¹ *ᵥ v
  have hg : G.PosDef := G1_posDef a
  have hx : G *ᵥ x = v := by
    rw [show x = G⁻¹ *ᵥ v from rfl, mulVec_mulVec, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hg.isUnit), one_mulVec]
  have hlt : G i i < 1 := by
    have h := diag_pos (G0_sub_G1_posDef a) i
    rw [Matrix.sub_apply] at h
    apply lt_of_lt_of_le (sub_pos.mp h)
    rw [G0, of_apply, moment, ← a.total]
    apply Finset.sum_le_sum
    intro k _
    exact mul_le_of_le_one_right (a.nonneg k)
      (pow_le_one₀ (a.bounds k).1.le (a.bounds k).2.le)
  have h := hg.posSemidef.2 (v-x)
  rw [star_trivial, Matrix.mulVec_sub, hx, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, Matrix.dotProduct_mulVec x, ← Matrix.mulVec_transpose,
    show Gᵀ = G by rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hg.1, hx] at h
  have hv : x ⬝ᵥ v = α a := by
    simp only [x, v, dotProduct_single, mul_one, mulVec_single_one, transpose_apply]
    rfl
  rw [hv] at h
  simp only [v, single_dotProduct, one_mul, Pi.single_eq_same, mulVec_single_one,
    transpose_apply] at h
  linarith

/-! ## 算子实现 -/

variable {M : Type*} [CStarAlgebra M]

def spow (R S : M) : ℕ → M
  | 0 => R
  | j+1 => S * spow R S j

def HasMoments (R T e z : M) : Prop :=
  ∀ j : Fin (2*n), star z * spow R (star T * T) j.val * z = moment a.d a.w j.val • e

structure Input (R L T e z : M) : Prop where
  projR : Projection R
  projL : Projection L
  sep : R * L = 0
  target : L * T = T
  source : T * R = T
  proj : Projection e
  rz : R * z = z
  ze : z * e = z
  moments : HasMoments a R T e z

def upperPower (R T z : M) (j : ℕ) := spow R (star T * T) j * z
def lowerPower (R T z : M) (j : ℕ) := T * spow R (star T * T) j * z

theorem lowerPower_eq (R T z : M) (j : ℕ) :
    lowerPower R T z j = T * upperPower R T z j := mul_assoc _ _ _

theorem return_power (R T z : M) (j : ℕ) :
    star T * lowerPower R T z j = upperPower R T z (j+1) := by
  simp only [lowerPower, upperPower, spow, mul_assoc]

variable {a} {R L T e z : M}

private theorem spow_fix (hr : Projection R) (ht : T * R = T) (j : ℕ) :
    R * spow R (star T * T) j = spow R (star T * T) j := by
  have h : R * star T = star T := by simpa only [star_mul, hr.sa] using congrArg star ht
  cases j with
  | zero => exact hr.sq
  | succ j => rw [spow, ← mul_assoc, ← mul_assoc, h]

theorem spow_mul (hr : Projection R) (ht : T * R = T) (i j : ℕ) :
    star (spow R (star T * T) i) * spow R (star T * T) j =
      spow R (star T * T) (i+j) := by
  induction i generalizing j with
  | zero => rw [spow, hr.sa, spow_fix hr ht, zero_add]
  | succ i ih =>
    rw [spow, star_mul, star_mul, star_star, mul_assoc, ← spow.eq_2 R (star T * T) j,
      ih, Nat.succ_add, Nat.add_succ]

namespace Input
variable (h : Input a R L T e z)
include h

theorem isometry : star z * z = e := by
  have hm := h.moments ⟨0, by have := a.hn; omega⟩
  change star z * R * z = moment a.d a.w 0 • e at hm
  rwa [mul_assoc, h.rz, moment_zero, one_smul] at hm

theorem gram (i j : ℕ) (hij : i+j < 2*n) :
    star (upperPower R T z i) * upperPower R T z j = moment a.d a.w (i+j) • e := by
  rw [upperPower, upperPower, star_mul, ← mul_assoc, mul_assoc (star z),
    spow_mul h.projR h.source]
  exact h.moments ⟨i+j,hij⟩

theorem lower_gram (i j : Fin n) :
    star (lowerPower R T z i.val) * lowerPower R T z j.val = G1 a.d a.w i j • e := by
  rw [lowerPower_eq, star_mul, mul_assoc, return_power, h.gram _ _ (by omega)]
  simp only [G1, of_apply, add_assoc]

end Input

/-- 实系数列的合成。 -/
def combine (v : Fin n → M) (x : Fin n → ℝ) := ∑ i, x i • v i
def transform (v : Fin n → M) (C : Mat n) (r : Fin n) := combine v (Cᵀ r)

theorem combine_transform (v : Fin n → M) (C : Mat n) (x : Fin n → ℝ) :
    combine (transform v C) x = combine v (C *ᵥ x) := by
  simp only [combine, transform, transpose_apply, Finset.smul_sum, smul_smul,
    Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_comm]

theorem combine_single (v : Fin n → M) (i : Fin n) : combine v (Pi.single i 1) = v i := by
  simp [combine, Pi.single_apply, ite_smul]

theorem mul_combine (X : M) (v : Fin n → M) (x : Fin n → ℝ) :
    X * combine v x = combine (fun i => X * v i) x := by
  simp only [combine, Finset.mul_sum, mul_smul_comm]

theorem transform_frame {v : Fin n → M} {G C : Mat n} (he : Projection e)
    (hg : ∀ i j, star (v i) * v j = G i j • e) (hc : Cᵀ * G * C = 1) :
    U07.ColFrame e (transform v C) := by
  apply U07.ColFrame.of_gram he
  intro i j
  calc
    _ = (Cᵀ * G * C) i j • e := by
      rw [mul_assoc]
      unfold transform combine
      rw [star_sum, Finset.sum_mul]
      simp only [star_smul, star_trivial, Finset.sum_mul,
        Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hg, smul_smul,
        Matrix.mul_apply, Finset.sum_smul, transpose_apply]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro l _
      congr 1
      ring
    _ = _ := by rw [hc, Matrix.one_apply]; split <;> simp

theorem frame_pair {v : Fin n → M} (hv : U07.ColFrame e v) (x y : Fin n → ℝ) :
    star (combine v x) * combine v y = (x ⬝ᵥ y) • e := by
  unfold combine
  rw [star_sum, Finset.sum_mul]
  simp only [star_smul, star_trivial, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, hv.gram, smul_smul, dotProduct, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · rw [if_pos rfl, mul_comm]
  · intro j hj
    simp only [if_neg (Ne.symm hj), smul_zero]


theorem frame_piece {v : Fin n → M} (hv : U07.ColFrame e v) {P : M} (hp : Projection P)
    (h : ∀ i, P * v i = v i) : Piece (U07.frameProj v) P := by
  have hf : P * U07.frameProj v = U07.frameProj v := by
    simp only [U07.frameProj, Finset.mul_sum, ← mul_assoc, h]
  exact ⟨hv.projection, by simpa only [star_mul, hp.sa, hv.projection.sa] using congrArg star hf, hf⟩

theorem frame_tau [WStarAlgebra M] (F : II1 M) {v : Fin n → M} (hv : U07.ColFrame e v) :
    F.tau (U07.frameProj v) = (n : ℂ) * F.tau e := by
  have h (i) : F.tau (v i * star (v i)) = F.tau e := by
    rw [F.cyclic, (hv.equivBy i).initial]
  simp [U07.frameProj, map_sum, h, nsmul_eq_mul]

theorem frame_fix_combine {v : Fin n → M} (hv : U07.ColFrame e v) (x : Fin n → ℝ) :
    U07.frameProj v * combine v x = combine v x := by
  simp only [mul_combine, hv.fix]

theorem mul_frame_zero {v : Fin n → M} {X : M} (h : ∀ i, X * v i = 0) :
    X * U07.frameProj v = 0 := by
  simp only [U07.frameProj, Finset.mul_sum, ← mul_assoc, h, zero_mul, Finset.sum_const_zero]

namespace ScalarModel
variable (s : ScalarModel a)

def upperCols (R T z : M) : Fin n → M :=
  transform (fun j => upperPower R T z j.val) s.C_R
def lowerCols (R T z : M) : Fin n → M :=
  transform (fun j => lowerPower R T z j.val) s.C_L

def R_z (R T z : M) := U07.frameProj (s.upperCols R T z)
def L_z (R T z : M) := U07.frameProj (s.lowerCols R T z)
def b_col (R T z : M) := combine (s.lowerCols R T z) s.b_coord
def L_0 (R T z : M) := s.L_z R T z - s.b_col R T z * star (s.b_col R T z)
def K_b (R L T z : M) := (L - s.L_0 R T z) * lowerPower R T z (n-1)

theorem expand_upper (R T z : M) (j : Fin n) :
    upperPower R T z j.val = combine (s.upperCols R T z) (s.upperVec j.val) := by
  rw [upperCols, combine_transform, s.upper_identity, combine_single]

theorem expand_lower (R T z : M) (j : Fin n) :
    lowerPower R T z j.val = combine (s.lowerCols R T z) (s.lowerVec j.val) := by
  rw [lowerCols, combine_transform, s.lower_identity, combine_single]

theorem b_expansion (R T z : M) :
    s.b_col R T z = combine (fun j : Fin n => lowerPower R T z j.val) s.b_raw := by
  rw [b_col, lowerCols, combine_transform, b_raw]

theorem T_upper (R T z : M) (r : Fin n) :
    T * s.upperCols R T z r = s.δ r • s.lowerCols R T z r := by
  have hc (j) : s.C_R j r = s.C_L j r * s.δ r := by
    rw [← s.coeff_link, D, Matrix.mul_diagonal]
  simp only [upperCols, lowerCols, transform, combine, transpose_apply, hc, lowerPower_eq,
    Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul, mul_comm (s.δ r)]

variable (h : Input a R L T e z)
include h

theorem upper_frame : U07.ColFrame e (s.upperCols R T z) :=
  transform_frame h.proj (fun i j => h.gram i.val j.val (by omega)) s.right_gram

theorem lower_frame : U07.ColFrame e (s.lowerCols R T z) :=
  transform_frame h.proj h.lower_gram s.left_gram

theorem upper_fix (j : Fin n) :
    s.R_z R T z * upperPower R T z j.val = upperPower R T z j.val := by
  rw [s.expand_upper R T z j]
  exact frame_fix_combine (s.upper_frame h) _

theorem lower_fix (j : Fin n) :
    s.L_z R T z * lowerPower R T z j.val = lowerPower R T z j.val := by
  rw [s.expand_lower R T z j]
  exact frame_fix_combine (s.lower_frame h) _

theorem R_piece : Piece (s.R_z R T z) R := by
  apply frame_piece (s.upper_frame h) h.projR
  intro i
  simp only [upperCols, transform, combine, Finset.mul_sum, mul_smul_comm, upperPower,
    ← mul_assoc, spow_fix h.projR h.source]

theorem L_piece : Piece (s.L_z R T z) L := by
  apply frame_piece (s.lower_frame h) h.projL
  intro i
  simp only [lowerCols, transform, combine, Finset.mul_sum, mul_smul_comm, lowerPower,
    ← mul_assoc, h.target]

theorem disjoint : s.R_z R T z * s.L_z R T z = 0 := by
  rw [← (s.R_piece h).right, ← (s.L_piece h).left, mul_assoc, ← mul_assoc R L, h.sep,
    zero_mul, mul_zero]

theorem coords_T :
    U07.coords (s.lowerCols R T z) (s.upperCols R T z) T = diagonal (fun r => s.δ r • e) := by
  ext i j
  rw [U07.coords, of_apply, mul_assoc, s.T_upper, mul_smul_comm, (s.lower_frame h).gram,
    Matrix.diagonal_apply]
  by_cases hij : i = j <;> simp [hij]

theorem coords_star_T :
    U07.coords (s.upperCols R T z) (s.lowerCols R T z) (star T) =
      diagonal (fun r => s.δ r • e) := by
  rw [U07.coords_star, s.coords_T h]
  ext i j
  by_cases hij : i = j <;>
    simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply, hij, Ne.symm, star_smul, h.proj.sa]

theorem no_unused_L : (L - s.L_z R T z) * T * s.R_z R T z = 0 := by
  apply mul_frame_zero
  intro i
  have hl := (s.lower_frame h).fix i
  have he : L * s.lowerCols R T z i = s.lowerCols R T z i := by
    change s.L_z R T z * s.lowerCols R T z i = _ at hl
    rw [← hl, ← mul_assoc, (s.L_piece h).left]
  rw [mul_assoc, s.T_upper, mul_smul_comm, sub_mul, he, L_z, hl, sub_self, smul_zero]

theorem T_range : s.L_z R T z * T * s.R_z R T z = T * s.R_z R T z := by
  have ht := s.no_unused_L h
  rw [sub_mul, sub_mul, h.target, sub_eq_zero] at ht
  exact ht.symm

theorem b_isometry : star (s.b_col R T z) * s.b_col R T z = e := by
  have hb : s.b_coord ⬝ᵥ s.b_coord = 1 := by simpa only [dotProduct, sq] using s.b_unit
  rw [b_col, frame_pair (s.lower_frame h), hb, one_smul]

theorem b_piece : Piece (s.b_col R T z * star (s.b_col R T z)) (s.L_z R T z) := by
  have hv : U07.ColFrame e (fun _ : Fin 1 => s.b_col R T z) := by
    apply U07.ColFrame.of_gram h.proj
    intro i j
    rw [if_pos (Subsingleton.elim i j), s.b_isometry h]
  have hp := frame_piece hv (s.L_piece h).proj
    (fun _ => frame_fix_combine (s.lower_frame h) s.b_coord)
  simpa only [U07.frameProj, Fin.sum_univ_one] using hp

theorem L_0_piece : Piece (s.L_0 R T z) (s.L_z R T z) :=
  (s.b_piece h).compl (s.L_piece h).proj

theorem b_inner (j : Fin n) :
    star (s.b_col R T z) * lowerPower R T z j.val =
      (if j = lastIdx a then (Real.sqrt (α a))⁻¹ else 0) • e := by
  rw [s.expand_lower R T z j, b_col, frame_pair (s.lower_frame h), s.b_lower]

theorem b_orth (j : Fin n) (hj : j.val + 1 < n) :
    star (s.b_col R T z) * lowerPower R T z j.val = 0 := by
  have hn : j ≠ lastIdx a := by
    intro he
    have : j.val = n-1 := congrArg Fin.val he
    omega
  rw [s.b_inner h, if_neg hn, zero_smul]

theorem L_0_fix (j : Fin n) (hj : j.val + 1 < n) :
    s.L_0 R T z * lowerPower R T z j.val = lowerPower R T z j.val := by
  rw [L_0, sub_mul, s.lower_fix h j, mul_assoc, s.b_orth h j hj, mul_zero, sub_zero]

theorem return_inside (j : Fin n) (hj : j.val+1 < n) :
    s.R_z R T z * (star T * lowerPower R T z j.val) = upperPower R T z (j.val+1) := by
  rw [return_power]
  exact s.upper_fix h ⟨_,hj⟩


theorem b_source : s.b_col R T z * e = s.b_col R T z := by
  simp only [b_col, combine, Finset.sum_mul, smul_mul_assoc, (s.lower_frame h).onSrc]

theorem L_0_b : s.L_0 R T z * s.b_col R T z = 0 := by
  have hf : s.L_z R T z * s.b_col R T z = s.b_col R T z :=
    frame_fix_combine (s.lower_frame h) _
  rw [L_0, sub_mul, hf, mul_assoc, s.b_isometry h, s.b_source h, sub_self]

theorem K_b_eq : s.K_b R L T z = (Real.sqrt (α a))⁻¹ • s.b_col R T z := by
  have hl : L * lowerPower R T z (n-1) = lowerPower R T z (n-1) := by
    rw [lowerPower, ← mul_assoc, ← mul_assoc, h.target]
  have hf : s.L_z R T z * lowerPower R T z (n-1) = lowerPower R T z (n-1) :=
    s.lower_fix h (lastIdx a)
  have hb : star (s.b_col R T z) * lowerPower R T z (n-1) = (Real.sqrt (α a))⁻¹ • e := by
    simpa only [if_pos rfl] using s.b_inner h (lastIdx a)
  rw [K_b, L_0, sub_mul, hl, sub_mul, hf, sub_sub_cancel, mul_assoc, hb,
    mul_smul_comm, s.b_source h]

theorem K_b_expansion :
    s.K_b R L T z = combine (fun j : Fin n => lowerPower R T z j.val) s.kb_raw := by
  rw [s.K_b_eq h, s.b_expansion, kb_raw]
  simp only [combine, Finset.smul_sum, Pi.smul_apply, smul_eq_mul, smul_smul]

theorem K_b_gram : star (s.K_b R L T z) * s.K_b R L T z = (α a)⁻¹ • e := by
  rw [s.K_b_eq h, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    s.b_isometry h, smul_smul, ← sq, inv_pow, Real.sq_sqrt (α_pos a).le]

/-- 对任意左乘子刻画前 n−1 个幂列的支撑。 -/
theorem annihilate_L_0 {X : M}
    (hx : ∀ j : Fin n, j.val+1 < n → X * lowerPower R T z j.val = 0) :
    X * s.L_0 R T z = 0 := by
  let Y := X * s.L_0 R T z
  have hy (j : Fin n) (hj : j.val+1 < n) : Y * lowerPower R T z j.val = 0 := by
    dsimp [Y]
    rw [mul_assoc, s.L_0_fix h j hj, hx j hj]
  have hlast : Y * s.K_b R L T z = 0 := by
    dsimp [Y]
    rw [s.K_b_eq h, mul_smul_comm, mul_assoc, s.L_0_b h, mul_zero, smul_zero]
  rw [s.K_b_expansion h, mul_combine, combine, Fintype.sum_eq_single (lastIdx a)] at hlast
  · rw [s.kb_last, one_smul] at hlast
    have hall (j : Fin n) : Y * lowerPower R T z j.val = 0 := by
      by_cases he : j = lastIdx a
      · exact he.symm ▸ hlast
      · apply hy
        have : j.val ≠ n-1 := fun hh => he (Fin.ext hh)
        omega
    have hz : Y * s.L_z R T z = 0 := by
      apply mul_frame_zero
      intro i
      simp only [lowerCols, transform, combine, Finset.mul_sum, mul_smul_comm, hall,
        smul_zero, Finset.sum_const_zero]
    dsimp [Y] at hz
    rwa [mul_assoc, (s.L_0_piece h).right] at hz
  · intro j hj
    have : j.val ≠ n-1 := fun hh => hj (Fin.ext hh)
    rw [hy j (by omega), smul_zero]

theorem exit_zero : (R - s.R_z R T z) * star T * s.L_0 R T z = 0 := by
  apply s.annihilate_L_0 h
  intro j hj
  rw [mul_assoc, sub_mul, s.return_inside h j hj, return_power, upperPower,
    ← mul_assoc, spow_fix h.projR h.source, sub_self]

theorem exit_eq :
    (R - s.R_z R T z) * star T * s.L_z R T z =
    (R - s.R_z R T z) * star T * (s.b_col R T z * star (s.b_col R T z)) := by
  have hz := s.exit_zero h
  rwa [L_0, mul_sub, sub_eq_zero] at hz

end ScalarModel


/-! ## 交付接口 -/

/-- 纯标量结论。参考权和全正权共用同一证明。 -/
structure ScalarFacts (s : ScalarModel a) : Prop where
  pos0 : (G0 a.d a.w).PosDef
  pos1 : (G1 a.d a.w).PosDef
  gap : (G0 a.d a.w - G1 a.d a.w).PosDef
  roots : G0_sqrt a * G0_sqrt a = G0 a.d a.w ∧ G1_sqrt a * G1_sqrt a = G1 a.d a.w ∧
    G0_sqrt a * G0_invSqrt a = 1 ∧ G1_sqrt a * G1_invSqrt a = 1
  symmetric : (G0_sqrt a)ᵀ = G0_sqrt a ∧ (G1_sqrt a)ᵀ = G1_sqrt a ∧
    (G0_invSqrt a)ᵀ = G0_invSqrt a ∧ (G1_invSqrt a)ᵀ = G1_invSqrt a
  square : (K a)ᵀ * K a = G0_invSqrt a * G1 a.d a.w * G0_invSqrt a
  square_pos : ((K a)ᵀ * K a).PosDef
  orthogonal : s.O_Rᵀ * s.O_R = 1 ∧ s.O_Lᵀ * s.O_L = 1
  svd : K a = s.O_L * s.D * s.O_Rᵀ
  gramR : s.C_Rᵀ * G0 a.d a.w * s.C_R = 1
  gramL : s.C_Lᵀ * G1 a.d a.w * s.C_L = 1
  cross : s.C_Lᵀ * G1 a.d a.w * s.C_R = s.D
  squareGram : s.C_Rᵀ * G1 a.d a.w * s.C_R = s.S_f
  link : s.C_L * s.D = s.C_R
  first : s.C_R *ᵥ s.z_f = Pi.single (firstIdx a) 1
  upper : ∀ j : Fin n, s.C_R *ᵥ s.upperVec j.val = Pi.single j 1
  lower : ∀ j : Fin n, s.C_L *ᵥ s.lowerVec j.val = Pi.single j 1
  cyclic : s.krylov = s.C_R⁻¹ ∧ IsUnit s.krylov
  bounds : ∀ r, 0 < s.δ r ∧ s.δ r < 1
  simple : Function.Injective s.δ
  first_ne : ∀ r, s.z_f r ≠ 0
  alpha : 1 < α a
  unit : ∑ r, s.b_coord r ^ 2 = 1
  boundary : ∀ j : ℕ, j+1 < n →
    ∑ r, s.b_coord r * s.δ r * (s.δ r ^ 2) ^ j * s.z_f r = 0
  last : (∑ r, s.b_coord r * s.δ r * (s.δ r ^ 2) ^ (n-1) * s.z_f r) =
    (Real.sqrt (α a))⁻¹
  last_pos : 0 < ∑ r, s.b_coord r * s.δ r * (s.δ r ^ 2) ^ (n-1) * s.z_f r
  raw : s.b_raw = (Real.sqrt (α a))⁻¹ •
    ((G1 a.d a.w)⁻¹ *ᵥ Pi.single (lastIdx a) 1)
  raw_last : s.b_raw (lastIdx a) = Real.sqrt (α a)
  monic : s.kb_raw (lastIdx a) = 1

theorem scalarFacts (s : ScalarModel a) : ScalarFacts s :=
  ⟨G0_posDef a, G1_posDef a, G0_sub_G1_posDef a,
    ⟨G0_sq a, G1_sq a, G0_cancel a, G1_cancel a⟩,
    ⟨G0_symm a, G1_symm a, G0_invSymm a, G1_invSymm a⟩, K_square a, K_pos a,
    ⟨s.orth, s.left_orth⟩, s.svd, s.right_gram, s.left_gram, s.cross_gram, s.square_gram,
    s.coeff_link, s.z_f_eq, s.upper_identity, s.lower_identity, ⟨s.krylov_inv, s.krylov_unit⟩,
    s.δ_bounds, s.δ_injective, s.z_f_ne, one_lt_α a, s.b_unit, s.boundary_zero,
    s.boundary_last, s.boundary_pos, s.b_raw_eq, s.b_raw_last, s.kb_last⟩

/-- 在任一满足矩条件的实现上，两排普通坐标和唯一可能的对外连接。 -/
structure Realization (s : ScalarModel a) (R L T e z : M) : Prop where
  iso : star z * z = e
  upper : U07.ColFrame e (s.upperCols R T z)
  lower : U07.ColFrame e (s.lowerCols R T z)
  pieceR : Piece (s.R_z R T z) R
  pieceL : Piece (s.L_z R T z) L
  orthogonal : s.R_z R T z * s.L_z R T z = 0
  traces : ∀ [WStarAlgebra M] (F : II1 M),
    F.tr (s.R_z R T z) = (n : ℝ) * F.tr e ∧ F.tr (s.L_z R T z) = (n : ℝ) * F.tr e ∧
    F.tau (s.R_z R T z) = (n : ℂ) * F.tau e ∧ F.tau (s.L_z R T z) = (n : ℂ) * F.tau e
  coords : U07.coords (s.lowerCols R T z) (s.upperCols R T z) T = diagonal (fun r => s.δ r • e)
  adjoint : U07.coords (s.upperCols R T z) (s.lowerCols R T z) (star T) =
    diagonal (fun r => s.δ r • e)
  action : ∀ r, T * s.upperCols R T z r = s.δ r • s.lowerCols R T z r
  unused : (L - s.L_z R T z) * T * s.R_z R T z = 0
  range : s.L_z R T z * T * s.R_z R T z = T * s.R_z R T z
  powersR : ∀ j : Fin n, upperPower R T z j.val =
    ∑ r, (s.δ r ^ (2*j.val) * s.z_f r) • s.upperCols R T z r
  powersL : ∀ j : Fin n, lowerPower R T z j.val =
    ∑ r, (s.δ r ^ (2*j.val+1) * s.z_f r) • s.lowerCols R T z r
  fixR : ∀ j : Fin n, s.R_z R T z * upperPower R T z j.val = upperPower R T z j.val
  fixL : ∀ j : Fin n, s.L_z R T z * lowerPower R T z j.val = lowerPower R T z j.val
  boundaryIso : star (s.b_col R T z) * s.b_col R T z = e
  boundaryPiece : Piece (s.b_col R T z * star (s.b_col R T z)) (s.L_z R T z)
  proj0 : Projection (s.L_0 R T z)
  piece0 : Piece (s.L_0 R T z) (s.L_z R T z)
  interior : ∀ j : Fin n, j.val+1 < n →
    star (s.b_col R T z) * lowerPower R T z j.val = 0 ∧
    s.L_0 R T z * lowerPower R T z j.val = lowerPower R T z j.val ∧
    star T * lowerPower R T z j.val = upperPower R T z (j.val+1) ∧
    s.R_z R T z * (star T * lowerPower R T z j.val) = upperPower R T z (j.val+1)
  residual : s.K_b R L T z = (Real.sqrt (α a))⁻¹ • s.b_col R T z
  expansion : s.K_b R L T z = combine (fun j : Fin n => lowerPower R T z j.val) s.kb_raw
  residualGram : star (s.K_b R L T z) * s.K_b R L T z = (α a)⁻¹ • e
  support : ∀ X : M, (∀ j : Fin n, j.val+1 < n → X * lowerPower R T z j.val = 0) →
    X * s.L_0 R T z = 0
  exitZero : (R - s.R_z R T z) * star T * s.L_0 R T z = 0
  exitEq : (R - s.R_z R T z) * star T * s.L_z R T z =
    (R - s.R_z R T z) * star T * (s.b_col R T z * star (s.b_col R T z))

theorem realize (s : ScalarModel a) (h : Input a R L T e z) : Realization s R L T e z :=
  ⟨h.isometry, s.upper_frame h, s.lower_frame h, s.R_piece h, s.L_piece h, s.disjoint h,
    fun F => ⟨(s.upper_frame h).tr_frameProj F, (s.lower_frame h).tr_frameProj F,
      frame_tau F (s.upper_frame h), frame_tau F (s.lower_frame h)⟩,
    s.coords_T h, s.coords_star_T h, s.T_upper R T z, s.no_unused_L h, s.T_range h,
    s.expand_upper R T z, s.expand_lower R T z, s.upper_fix h, s.lower_fix h,
    s.b_isometry h, s.b_piece h, (s.L_0_piece h).proj, s.L_0_piece h,
    fun j hj => ⟨s.b_orth h j hj, s.L_0_fix h j hj, return_power R T z j.val,
      s.return_inside h j hj⟩,
    s.K_b_eq h, s.K_b_expansion h, s.K_b_gram h, fun _ => s.annihilate_L_0 h,
    s.exit_zero h, s.exit_eq h⟩

/-- U37。标量模型固定之后，任一实现均使用同一组实系数。 -/
theorem result (a : MomentData n) :
    ScalarFacts (model a) ∧
    ∀ {M : Type*} [CStarAlgebra M] {R L T e z : M},
      Input a R L T e z → Realization (model a) R L T e z :=
  ⟨scalarFacts _, fun h => realize (model a) h⟩

end
end Compression.Work.U37

