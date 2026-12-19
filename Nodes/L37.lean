import Approved
import Nodes.L36
import Nodes.U40
import Nodes.U07
import Nodes.U15
import Nodes.L19
import Mathlib.LinearAlgebra.Matrix.PosDef

open Compression Compression.Book Compression.Library
open scoped Matrix ComplexOrder
open CStarMatrix (ofMatrix)
namespace Compression.Work.L37
open L35
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
variable {M : Type*} [CStarAlgebra M] {m n : ℕ}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

variable {P_l P_r e R_l R_r : M} {c K₁ r η lam : ℝ} {U : Fin m → M}
  {net : ScalarNet m c K₁}

abbrev Mat (m : ℕ) (M : Type*) := Matrix (Fin m) (Fin m) M

def eDiag (m : ℕ) (e : M) : Mat m M := Matrix.diagonal fun _ => e
def liftMat (e : M) (A : Mat m ℂ) : Mat m M := A.map (· • e)
def rowMat (W : Fin m → M) : Matrix (Fin 1) (Fin m) M := Matrix.of fun _ i => W i
def colMat (y : Fin m → M) : Matrix (Fin m) (Fin 1) M := Matrix.of fun i _ => y i
def gramMat (U : Fin m → M) (P z : M) : Mat m M :=
  Matrix.of fun i j => star z * star (U i) * P * U j * z
def Wcols (U : Fin m → M) (P z : M) (i : Fin m) := P * U i * z
def G (W : Fin m → M) : Mat m M := (rowMat W)ᴴ * rowMat W

theorem G_apply (W : Fin m → M) (i j : Fin m) : G W i j = star (W i) * W j := by
  simp [G, Matrix.mul_apply, rowMat]

theorem gram_eq (hp : Projection P_r) (U : Fin m → M) (z : M) :
    gramMat U P_r z = G (Wcols U P_r z) := by
  ext i j
  rw [G_apply]
  simp only [gramMat, Matrix.of_apply, Wcols, star_mul, hp.sa, ← mul_assoc,
    mul_assoc _ P_r P_r, hp.sq]

theorem gram_nonneg (hp : Projection P_r) (U : Fin m → M) (z : M) :
    0 ≤ ofMatrix (gramMat U P_r z) := by
  rw [gram_eq hp]
  simpa only [Matrix.conjTranspose_conjTranspose] using
    L19.gram_nonneg (rowMat (Wcols U P_r z))ᴴ

theorem diag_proj (m : ℕ) (he : Projection e) : Projection (ofMatrix (eDiag m e)) := by
  apply L19.cs_proj
  constructor
  · simp [eDiag, Matrix.diagonal_mul_diagonal, he.sq]
  · ext i j
    by_cases h : i = j <;> simp [eDiag, Matrix.diagonal_apply, h, Ne.symm, he.sa]

theorem block_corner {A : Mat m M} (h : ∀ i j, InCorner e (A i j)) :
    InCorner (ofMatrix (eDiag m e)) (ofMatrix A) := by
  change eDiag m e * A = A ∧ A * eDiag m e = A
  constructor <;> ext i j
  · rw [eDiag, Matrix.diagonal_mul, (h i j).1]
  · rw [eDiag, Matrix.mul_diagonal, (h i j).2]

theorem G_corner (he : Projection e) {W : Fin m → M} (hw : ∀ i, W i * e = W i)
    (i j : Fin m) : InCorner e (G W i j) := by
  have h : e * star (W i) = star (W i) := by
    simpa only [star_mul, he.sa] using congrArg star (hw i)
  rw [G_apply]
  exact ⟨by rw [← mul_assoc, h], by rw [mul_assoc, hw]⟩

/-- The rectangular norm here and below is the C*-matrix norm. -/
theorem rect_sq (A : Matrix (Fin n) (Fin m) M) :
    ‖ofMatrix A‖ ^ 2 = ‖ofMatrix (Aᴴ * A)‖ := by
  change L14.opNorm A ^ 2 = L14.opNorm (Aᴴ * A)
  apply le_antisymm
  · simpa only [Matrix.conjTranspose_conjTranspose, L19.op_star] using L19.op_sq Aᴴ
  · exact (L19.op_mul _ _).trans_eq (by rw [L19.op_star, sq])

theorem row_sq (W : Fin m → M) : ‖ofMatrix (rowMat W)‖ ^ 2 = ‖ofMatrix (G W)‖ :=
  rect_sq (rowMat W)

theorem row_bound (W : Fin m → M) :
    ‖ofMatrix (rowMat W)‖ ^ 2 ≤ ∑ i, ‖W i‖ ^ 2 := by
  refine (L19.op_sq (rowMat W)).trans ((L17.opNorm_le_sum _).trans ?_)
  simp only [Fin.sum_univ_one, Matrix.mul_apply, Matrix.conjTranspose_apply,
    rowMat, Matrix.of_apply]
  exact (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by
    rw [CStarRing.norm_self_mul_star, sq])

/-- Decompose D*D as the sum of the outer products of the rows. Each row
costs at most m η² in squared norm, so taking the square root costs m η. -/
theorem block_norm_le (D : Mat m M) (h : ∀ i j, ‖D i j‖ ≤ η) :
    ‖ofMatrix D‖ ≤ (m : ℝ) * η := by
  have he : 0 ≤ (m : ℝ) * η := by
    cases m with
    | zero => simp
    | succ k => exact mul_nonneg (by positivity) ((norm_nonneg _).trans (h 0 0))
  have eq : star (ofMatrix D) * ofMatrix D = ∑ i, ofMatrix (G (D i)) := by
    change ofMatrix (Dᴴ * D) = _
    have es : ofMatrix (∑ i, G (D i)) = ∑ i, ofMatrix (G (D i)) :=
      map_sum (CStarMatrix.ofMatrixₗ (R := ℂ)) (fun i => G (D i)) Finset.univ
    rw [← es]
    congr 1
    ext j k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply, G_apply]
  apply le_of_sq_le_sq _ he
  rw [sq, ← CStarRing.norm_star_mul_self, eq]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, η ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← row_sq]
      exact (row_bound _).trans (Finset.sum_le_sum fun j _ =>
        pow_le_pow_left₀ (norm_nonneg _) (h i j) 2)
    _ = _ := by simp; ring

section Corner
variable {B : Type*} [CStarAlgebra B] {E H : B} {b : ℝ}
local instance : PartialOrder B := CStarAlgebra.spectralOrder B
local instance : StarOrderedRing B := CStarAlgebra.spectralOrderedRing B

theorem proj_pos (he : Projection E) : 0 ≤ E := by
  simpa only [he.sa, he.sq] using star_mul_self_nonneg E

theorem corner_upper (he : Projection E) (hc : InCorner E H) (hs : star H = H)
    (hn : ‖H‖ ≤ b) : H ≤ b • E := by
  have h := CStarAlgebra.conjugate_le_norm_smul (a := E) (b := H) hs
  rw [he.sa, hc.1, hc.2, he.sq] at h
  exact h.trans (smul_le_smul_of_nonneg_right hn (proj_pos he))

/-- Extend by the same lower bound on the complementary projection. -/
def invGram (E H : B) (b : ℝ) := E * Ring.inverse (H + b • (1 - E)) * E

structure CornerInverse (E H : B) (b : ℝ) (J : B) : Prop where
  corner : InCorner E J
  sa : star J = J
  pos : 0 ≤ J
  left : J * H = E
  right : H * J = E
  upper : J ≤ b⁻¹ • E
  bound : ‖J‖ ≤ b⁻¹

theorem invGram_spec (he : Projection E) (hc : InCorner E H) (hb : 0 < b)
    (lo : b • E ≤ H) : CornerInverse E H b (invGram E H b) := by
  let X := H + b • (1 - E)
  have low : b • (1 : B) ≤ X := by
    simpa only [X, ← smul_add, sub_add_cancel, add_comm (b • (1 - E)) H] using
      add_le_add_left lo (b • (1 - E))
  obtain ⟨hu, hn⟩ := U15.positive_inverse hb low
  have hx : 0 ≤ X := (smul_nonneg hb.le zero_le_one).trans low
  have hi : 0 ≤ Ring.inverse X := by
    generalize X = x at hu hx ⊢
    obtain ⟨u, rfl⟩ := hu
    rw [Ring.inverse_unit]
    exact CFC.inv_nonneg_of_nonneg u hx
  have hp : 0 ≤ invGram E H b := by
    simpa only [he.sa] using conjugate_nonneg hi E
  have hs := (IsSelfAdjoint.of_nonneg hp).star_eq
  have hE : InCorner E (invGram E H b) := by
    unfold invGram
    exact ⟨by rw [← mul_assoc, ← mul_assoc, he.sq], by rw [mul_assoc, he.sq]⟩
  have hnorm : ‖invGram E H b‖ ≤ b⁻¹ := by
    have h := L19.proj_norm he
    exact (norm_mul_le _ E).trans ((mul_le_of_le_one_right (norm_nonneg _) h).trans
      ((norm_mul_le E _).trans ((mul_le_of_le_one_left (norm_nonneg _) h).trans hn)))
  have ex : E * X = H := by simp [X, mul_add, mul_smul_comm, mul_sub, he.sq, hc.1]
  have xe : X * E = H := by simp [X, add_mul, smul_mul_assoc, sub_mul, he.sq, hc.2]
  refine ⟨hE, hs, hp, ?_, ?_, corner_upper he hE hs hnorm, hnorm⟩
  · change E * Ring.inverse X * E * H = E
    rw [mul_assoc, hc.1, ← xe, ← mul_assoc, mul_assoc E, Ring.inverse_mul_cancel _ hu,
      mul_one, he.sq]
  · change H * (E * Ring.inverse X * E) = E
    rw [← mul_assoc, ← mul_assoc, hc.2, ← ex, mul_assoc E, Ring.mul_inverse_cancel _ hu,
      mul_one, he.sq]
end Corner

section Reference
variable {W : Fin m → M} {b : ℝ}

def WAdj (W : Fin m → M) : M →L[ℂ] (Fin m → M) where
  toFun z i := star (W i) * z
  map_add' := by intros; ext; simp [mul_add]
  map_smul' := by intros; ext; simp [mul_smul_comm]
  cont := by fun_prop

def G_inv (e : M) (W : Fin m → M) (b : ℝ) : Mat m M :=
  ofMatrix.symm (invGram (ofMatrix (eDiag m e)) (ofMatrix (G W)) b)

def refRow (e : M) (W : Fin m → M) (b : ℝ) := rowMat W * G_inv e W b

/-- Complex linear extension to the full product. Only its restriction to the
corner is used as a right inverse. The estimates use the column norm. -/
def R₀ (e : M) (W : Fin m → M) (b : ℝ) : (Fin m → M) →L[ℂ] M where
  toFun y := ∑ j, refRow e W b 0 j * y j
  map_add' := by intros; simp [mul_add, Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul_comm, Finset.smul_sum]
  cont := by fun_prop

theorem R₀_apply (e : M) (W : Fin m → M) (b : ℝ) (y : Fin m → M) :
    R₀ e W b y = ∑ i, W i * ∑ j, G_inv e W b i j * y j := by
  change (rowMat W * G_inv e W b * colMat y) 0 0 = _
  rw [Matrix.mul_assoc]
  rfl

theorem col_bound (y : Fin m → M) :
    ‖ofMatrix (colMat y)‖ ≤ √(∑ j, ‖y j‖ ^ 2) := by
  apply Real.le_sqrt_of_sq_le
  change L14.opNorm (colMat y) ^ 2 ≤ _
  rw [← L19.op_star, show (colMat y)ᴴ = rowMat (star y) from rfl]
  simpa only [Pi.star_apply, norm_star] using row_bound (star y)

theorem R₀_estimate (e : M) (W : Fin m → M) (b : ℝ) (y : Fin m → M) :
    ‖R₀ e W b y‖ ≤ ‖ofMatrix (refRow e W b)‖ * ‖ofMatrix (colMat y)‖ := by
  have h : ‖ofMatrix (refRow e W b * colMat y) 0 0‖ ≤
      ‖ofMatrix (refRow e W b * colMat y)‖ := CStarMatrix.norm_entry_le_norm
  exact h.trans (L19.op_mul _ _)

structure GramInverse (e : M) (W : Fin m → M) (b : ℝ) : Prop where
  inv : CornerInverse (ofMatrix (eDiag m e)) (ofMatrix (G W)) b (ofMatrix (G_inv e W b))
  identity : (refRow e W b)ᴴ * refRow e W b = G_inv e W b
  row_norm_sq : ‖ofMatrix (refRow e W b)‖ ^ 2 = ‖ofMatrix (G_inv e W b)‖
  row_bound : ‖ofMatrix (refRow e W b)‖ ≤ 1 / √b
  right_inv : ∀ y, (∀ j, InCorner e (y j)) → WAdj W (R₀ e W b y) = y
  range : ∀ P, (∀ i, P * W i = W i) → ∀ y, P * R₀ e W b y = R₀ e W b y
  source : ∀ y, (∀ j, InCorner e (y j)) → R₀ e W b y * e = R₀ e W b y
  bound : ∀ y, ‖R₀ e W b y‖ ≤ 1 / √b * ‖ofMatrix (colMat y)‖

theorem gram_invertible (he : Projection e) (hw : ∀ i, W i * e = W i)
    (hb : 0 < b) (lo : b • ofMatrix (eDiag m e) ≤ ofMatrix (G W)) :
    GramInverse e W b := by
  have hJ : CornerInverse (ofMatrix (eDiag m e)) (ofMatrix (G W)) b
      (ofMatrix (G_inv e W b)) :=
    invGram_spec (diag_proj m he) (block_corner (G_corner he hw)) hb lo
  have hs : (G_inv e W b)ᴴ = G_inv e W b := hJ.sa
  have hr : G W * G_inv e W b = eDiag m e := hJ.right
  have hl : G_inv e W b * eDiag m e = G_inv e W b := hJ.corner.2
  have eq : (refRow e W b)ᴴ * refRow e W b = G_inv e W b := by
    rw [refRow, Matrix.conjTranspose_mul, hs, Matrix.mul_assoc,
      ← Matrix.mul_assoc (rowMat W)ᴴ, ← G, hr, hl]
  have hsq : ‖ofMatrix (refRow e W b)‖ ^ 2 = ‖ofMatrix (G_inv e W b)‖ := by
    rw [rect_sq, eq]
  have hnorm : ‖ofMatrix (refRow e W b)‖ ≤ 1 / √b := by
    rw [one_div, ← Real.sqrt_inv]
    exact Real.le_sqrt_of_sq_le (hsq.le.trans hJ.bound)
  refine ⟨hJ, eq, hsq, hnorm, ?_, ?_, ?_, fun y => (R₀_estimate e W b y).trans
    (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))⟩
  · intro y hy
    funext i
    have t : (rowMat W)ᴴ * (refRow e W b * colMat y) = eDiag m e * colMat y := by
      rw [← Matrix.mul_assoc, refRow, ← Matrix.mul_assoc, ← G, hr]
    have h := congrArg (fun A => A i 0) t
    change ((rowMat W)ᴴ * (refRow e W b * colMat y)) i 0 = (eDiag m e * colMat y) i 0 at h
    rw [Matrix.mul_apply, Fin.sum_univ_one, eDiag, Matrix.diagonal_mul] at h
    exact h.trans (hy i).1
  · intro P hp y
    rw [R₀_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc, hp]
  · intro y hy
    change (∑ j, refRow e W b 0 j * y j) * e = ∑ j, refRow e W b 0 j * y j
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc, (hy j).2]
end Reference

/-! §9.6. Keep just the finite tests here. The spectral slices used to
produce them do not occur in the statement or proof of (9.4). -/
def form (A : Fin m → Fin m → ℂ) (x : Fin m → ℂ) :=
  ∑ i, ∑ j, star (x i) * A i j * x j

structure Tests (net : ScalarNet m c K₁) (U : Fin m → M) (P_r e : M) (η : ℝ) where
  v : Fin net.N → M
  A : Fin net.N → Fin m → Fin m → ℂ
  onSrc : ∀ j, v j * e = v j
  right_fix : ∀ j i, P_r * U i * v j = U i * v j
  cross_zero : ∀ i j l k, i ≠ j → star (v i) * star (U l) * U k * v j = 0
  near_scalar : ∀ j i k, ‖star (v j) * (star (U i) * U k) * v j - A j i k • e‖ < η
  herm : ∀ j i k, star (A j k i) = A j i k
  psd : ∀ j x, (form (A j) x).im = 0 ∧ 0 ≤ (form (A j) x).re
  lower : ∀ j x, vecNormSq x = 1 → vecNorm (x - net.pt j) < netRadius m c K₁ →
    c / 4 ≤ (form (A j) x).re

variable (d : Tests net U P_r e η)

def meanV : M := (√(net.N : ℝ))⁻¹ • ∑ j, d.v j
def meanA : Mat m ℂ :=
  Matrix.of fun i k => (((net.N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j, d.A j i k

theorem meanA_herm : (meanA d)ᴴ = meanA d := by
  ext i k
  simp only [meanA, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_sum,
    d.herm, Complex.star_def, Complex.conj_ofReal, mul_comm]

theorem meanA_form (x : Fin m → ℂ) :
    star x ⬝ᵥ (meanA d *ᵥ x) = (((net.N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j, form (d.A j) x := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, meanA, Matrix.of_apply,
    form, Finset.mul_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring

theorem meanA_unit (x : Fin m → ℂ) (hx : vecNormSq x = 1) :
    c / (4 * net.N) ≤ (star x ⬝ᵥ (meanA d *ᵥ x)).re ∧
      (star x ⬝ᵥ (meanA d *ᵥ x)).im = 0 := by
  obtain ⟨j, hj⟩ := net.cover x hx
  have h := (d.lower j x hx hj).trans
    (Finset.single_le_sum (f := fun i => (form (d.A i) x).re)
      (fun i _ => (d.psd i x).2) (Finset.mem_univ j))
  rw [meanA_form]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_sum, Complex.im_sum, zero_mul, sub_zero, add_zero, (d.psd _ x).1,
    Finset.sum_const_zero, mul_zero, and_true]
  exact (show c / (4 * net.N) = (net.N : ℝ)⁻¹ * (c / 4) by ring).le.trans
    (mul_le_mul_of_nonneg_left h (by positivity))

private theorem norm_dot (x : Fin m → ℂ) : star x ⬝ᵥ x = (vecNormSq x : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    Complex.normSq_eq_norm_sq, vecNormSq, Complex.ofReal_sum]

private theorem psd_of_unit {A : Mat m ℂ} (ha : Aᴴ = A)
    (h : ∀ x, vecNormSq x = 1 → 0 ≤ star x ⬝ᵥ (A *ᵥ x)) : A.PosSemidef := by
  refine ⟨ha, fun x => ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  have ht : 0 < vecNormSq x := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact (sq_pos_of_pos (norm_pos_iff.mpr hi)).trans_le
      (Finset.single_le_sum (f := fun j => ‖x j‖ ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  let t := √(vecNormSq x)
  have hp : 0 < t := Real.sqrt_pos.mpr ht
  let y := t⁻¹ • x
  have hy : vecNormSq y = 1 := by
    simp only [vecNormSq, y, Pi.smul_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le),
      mul_pow, ← Finset.mul_sum, inv_pow]
    change (t ^ 2)⁻¹ * vecNormSq x = 1
    rw [show t ^ 2 = vecNormSq x from Real.sq_sqrt ht.le, inv_mul_cancel₀ ht.ne']
  have hxy : x = t • y := (smul_inv_smul₀ hp.ne' x).symm
  rw [hxy, star_smul, star_trivial, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
  exact smul_nonneg hp.le (smul_nonneg hp.le (h y hy))

theorem meanA_psd :
    (meanA d - ((c / (4 * net.N) : ℝ) : ℂ) • (1 : Mat m ℂ)).PosSemidef := by
  apply psd_of_unit
  · simp only [Matrix.conjTranspose_sub, meanA_herm, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
  intro x hx
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec_assoc, Matrix.one_mulVec, dotProduct_sub,
    dotProduct_smul, norm_dot, hx, Complex.ofReal_one, smul_eq_mul, mul_one,
    sub_nonneg, Complex.le_def]
  exact ⟨(meanA_unit d x hx).1, (meanA_unit d x hx).2.symm⟩

theorem lift_pos (he : Projection e) {A : Mat m ℂ} (ha : A.PosSemidef) :
    0 ≤ ofMatrix (liftMat e A) := by
  obtain ⟨B, rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp ha
  have eq : liftMat e (Bᴴ * B) = (liftMat e B)ᴴ * liftMat e B := by
    ext i j
    simp only [liftMat, Matrix.map_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_smul, star_smul, he.sa, smul_mul_assoc, mul_smul_comm, he.sq, smul_smul]
    exact Finset.sum_congr rfl fun k _ => by rw [mul_comm]
  rw [eq]
  exact star_mul_self_nonneg (ofMatrix (liftMat e B))

theorem lift_lower (he : Projection e) :
    (c / (4 * net.N)) • ofMatrix (eDiag m e) ≤ ofMatrix (liftMat e (meanA d)) := by
  apply sub_nonneg.mp
  have eq (b : ℝ) : liftMat e (meanA d - (b : ℂ) • (1 : Mat m ℂ)) =
      liftMat e (meanA d) - b • eDiag m e := by
    ext i j
    by_cases h : i = j <;>
      simp [liftMat, eDiag, Matrix.diagonal_apply, Matrix.one_apply, h, sub_smul, Complex.coe_smul]
  have h := lift_pos he (meanA_psd d)
  rw [eq] at h
  exact h

theorem meanV_src : meanV d * e = meanV d := by
  simp only [meanV, smul_mul_assoc, Finset.sum_mul, d.onSrc]

theorem meanV_fix (i : Fin m) : P_r * U i * meanV d = U i * meanV d := by
  simp only [meanV, mul_smul_comm, Finset.mul_sum, d.right_fix]

theorem meanV_compress (X : M) (h : ∀ i j, i ≠ j → star (d.v i) * X * d.v j = 0) :
    star (meanV d) * X * meanV d = (net.N : ℝ)⁻¹ • ∑ j, star (d.v j) * X * d.v j := by
  simp only [meanV, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← sq, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), star_sum, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Fintype.sum_eq_single i]
  exact fun j hj => h i j hj.symm

theorem meanV_gram (i k : Fin m) :
    gramMat U P_r (meanV d) i k =
      (((net.N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, star (d.v j) * (star (U i) * U k) * d.v j := by
  have h (j l) (hne : j ≠ l) : star (d.v j) * (star (U i) * U k) * d.v l = 0 := by
    rw [← mul_assoc, d.cross_zero j l i k hne]
  rw [Complex.coe_smul, ← meanV_compress d _ h]
  have hf := meanV_fix d k
  rw [mul_assoc] at hf
  simp only [gramMat, Matrix.of_apply, mul_assoc, hf]

def errorMat := gramMat U P_r (meanV d) - liftMat e (meanA d)

theorem error_herm (he : Projection e) (hp : Projection P_r) : (errorMat d)ᴴ = errorMat d := by
  have hl : (liftMat e (meanA d))ᴴ = liftMat e (meanA d) := by
    ext i j
    change star (meanA d j i • e) = meanA d i j • e
    rw [star_smul, show star (meanA d j i) = meanA d i j from
      congrArg (fun A => A i j) (meanA_herm d), he.sa]
  rw [errorMat, Matrix.conjTranspose_sub, hl, gram_eq hp, G, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

theorem error_corner (he : Projection e) (hp : Projection P_r) (i j : Fin m) :
    InCorner e (errorMat d i j) := by
  have h := G_corner he (W := Wcols U P_r (meanV d))
    (fun l => by rw [Wcols, mul_assoc, meanV_src]) i j
  rw [errorMat, Matrix.sub_apply, gram_eq hp]
  simp only [InCorner, mul_sub, sub_mul, h.1, h.2, liftMat, Matrix.map_apply,
    mul_smul_comm, smul_mul_assoc, he.sq, and_self]

theorem error_entry (i k : Fin m) : ‖errorMat d i k‖ < η := by
  let f (j : Fin net.N) := star (d.v j) * (star (U i) * U k) * d.v j - d.A j i k • e
  have hN : 0 < (net.N : ℝ) := by exact_mod_cast net.N_pos
  have ne : (Finset.univ : Finset (Fin net.N)).Nonempty :=
    ⟨⟨0, net.N_pos⟩, Finset.mem_univ _⟩
  have hf : ‖∑ j, f j‖ < net.N * η := by
    refine (norm_sum_le _ _).trans_lt ?_
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_lt_sum_of_nonempty (f := fun j => ‖f j‖) (g := fun _ => η)
        ne (fun j _ => d.near_scalar j i k))
  have eq : errorMat d i k = (net.N : ℝ)⁻¹ • ∑ j, f j := by
    rw [errorMat, Matrix.sub_apply, meanV_gram]
    simp only [liftMat, meanA, Matrix.map_apply, Matrix.of_apply, mul_smul,
      Finset.sum_smul, Complex.coe_smul, f, Finset.sum_sub_distrib, smul_sub]
  rw [eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN.le)]
  exact (inv_mul_lt_iff₀ hN).mpr hf

theorem error_lower (he : Projection e) (hp : Projection P_r) :
    -((m : ℝ) * η) • ofMatrix (eDiag m e) ≤ ofMatrix (errorMat d) := by
  have hc := block_corner (error_corner d he hp)
  have hs : star (ofMatrix (errorMat d)) = ofMatrix (errorMat d) := congrArg ofMatrix (error_herm d he hp)
  have h := corner_upper (diag_proj m he) (H := -ofMatrix (errorMat d))
    ⟨by rw [mul_neg, hc.1], by rw [neg_mul, hc.2]⟩ (by rw [star_neg, hs])
    ((norm_neg _).le.trans (block_norm_le _ fun i j => (error_entry d i j).le))
  rw [neg_smul]
  exact neg_le.mp h

/-- (9.4), in the spectral order of the entire operator matrix. -/
theorem avg_gram_lower (he : Projection e) (hp : Projection P_r)
    (hη : (m : ℝ) * η ≤ c / (8 * net.N)) :
    (c / (8 * net.N)) • ofMatrix (eDiag m e) ≤ ofMatrix (gramMat U P_r (meanV d)) := by
  have h := add_le_add (lift_lower d he) (error_lower d he hp)
  change _ ≤ ofMatrix (liftMat e (meanA d)) +
    (ofMatrix (gramMat U P_r (meanV d)) - ofMatrix (liftMat e (meanA d))) at h
  rw [add_sub_cancel, ← add_smul] at h
  refine (smul_le_smul_of_nonneg_right ?_ (proj_pos (diag_proj m he))).trans h
  rw [show c / (4 * net.N) = 2 * (c / (8 * net.N)) by ring]
  linarith

section FromL36
variable [WStarAlgebra M] {F : II1 M} {S : SpectralNet F R_l R_r U c K₁ net}
  (cols : L36.NearScalarCols S P_l P_r e r η)

def testsOfCols : Tests net U P_r e η where
  v := cols.v
  A := cols.A
  onSrc := cols.onSrc
  right_fix := cols.right_fix
  cross_zero := cols.cross_zero
  near_scalar := cols.near_scalar
  herm := cols.A_herm
  psd := cols.A_psd
  lower := cols.A_lower

def avgCol := meanV (testsOfCols cols)
def A0 := meanA (testsOfCols cols)

theorem A0_trace (i k : Fin m) :
    A0 cols i k = (((net.N : ℝ)⁻¹ : ℝ) : ℂ) * ∑ j, L36.gram F U r (cols.v j) i k := by
  change _ * (∑ j, cols.A j i k) = _
  simp only [cols.A_def, L36.gram]

theorem A0_herm : (A0 cols)ᴴ = A0 cols := meanA_herm (testsOfCols cols)

theorem A0_unit (x : Fin m → ℂ) (hx : vecNormSq x = 1) :
    c / (4 * net.N) ≤ (star x ⬝ᵥ (A0 cols *ᵥ x)).re ∧
      (star x ⬝ᵥ (A0 cols *ᵥ x)).im = 0 := meanA_unit (testsOfCols cols) x hx

theorem A0_psd :
    (A0 cols - ((c / (4 * net.N) : ℝ) : ℂ) • (1 : Mat m ℂ)).PosSemidef :=
  meanA_psd (testsOfCols cols)

theorem A0_lower (he : Projection e) :
    (c / (4 * net.N)) • ofMatrix (eDiag m e) ≤ ofMatrix (liftMat e (A0 cols)) :=
  lift_lower (testsOfCols cols) he

theorem avg_source : star (avgCol cols) * avgCol cols = e := by
  have h := meanV_compress (testsOfCols cols) 1
    (fun i j hij => by rw [mul_one]; exact cols.ortho i j hij)
  change star (avgCol cols) * 1 * avgCol cols =
    (net.N : ℝ)⁻¹ • ∑ j, star (cols.v j) * 1 * cols.v j at h
  have hn : 0 < (net.N : ℝ) := by exact_mod_cast net.N_pos
  simpa only [mul_one, cols.source, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hn.ne'] using h

theorem avg_onSrc : avgCol cols * e = avgCol cols := meanV_src (testsOfCols cols)

theorem avg_left : P_l * avgCol cols = avgCol cols := by
  simp only [avgCol, meanV, testsOfCols, mul_smul_comm, Finset.mul_sum, cols.left_fix]

theorem avg_range : R_l * avgCol cols = avgCol cols := by
  have h (j) : R_l * cols.v j = cols.v j := by
    have t := ((cols.range_piece_slice j).trans (S.slice_piece j)).left
    have u := congrArg (· * cols.v j) t
    simpa only [mul_assoc, cols.source, cols.onSrc] using u
  simp only [avgCol, meanV, testsOfCols, mul_smul_comm, Finset.mul_sum, h]

theorem avg_right (i : Fin m) : P_r * U i * avgCol cols = U i * avgCol cols :=
  meanV_fix (testsOfCols cols) i

theorem avg_norm (he : Projection e) : ‖avgCol cols‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := avgCol cols)
  rw [avg_source] at h
  nlinarith [L19.proj_norm he]

theorem avg_gram_entry (i k : Fin m) :
    gramMat U P_r (avgCol cols) i k =
      (((net.N : ℝ)⁻¹ : ℝ) : ℂ) • ∑ j, star (cols.v j) * (star (U i) * U k) * cols.v j :=
  meanV_gram (testsOfCols cols) i k

theorem avg_rank (he : Projection e) : F.rk (star (avgCol cols)) = F.tr e := by
  rw [F.rk_star]
  have h := F.rk_mul_right (avgCol cols) e
  rw [avg_onSrc, F.rk_proj he] at h
  have k := F.rk_mul_right (star (avgCol cols)) (avgCol cols)
  rw [avg_source, F.rk_proj he] at k
  exact le_antisymm h k

theorem avg_gram_lower_of_cols (he : Projection e) (hp : Projection P_r)
    (hη : (m : ℝ) * η ≤ c / (8 * net.N)) :
    (c / (8 * net.N)) • ofMatrix (eDiag m e) ≤ ofMatrix (gramMat U P_r (avgCol cols)) :=
  avg_gram_lower (testsOfCols cols) he hp hη
end FromL36

/-! §9.7. The tolerance depends only on the moment model. -/
theorem choose_lam (a : U37.MomentData n) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ t ≤ U40.tolZc a :=
  ⟨min (1/2) (U40.tolZc a), lt_min (by norm_num) (U40.tolZc_pos a),
    (min_le_left _ _).trans_lt (by norm_num), min_le_right _ _⟩

def A_ext (R_l P_l P_r v : M) (U : Fin m → M) : Fin (m * m + 1) → M :=
  Fin.cons (R_l - P_l) (fun p =>
    let q : Fin m × Fin m := finProdFinEquiv.symm p
    star v * star (U q.1) * P_r * U q.2)

theorem A_ext_pair (R_l P_l P_r v : M) (U : Fin m → M) (i j : Fin m) :
    A_ext R_l P_l P_r v U (finProdFinEquiv (i,j)).succ =
      star v * star (U i) * P_r * U j := by
  simp only [A_ext, Fin.cons_succ, Equiv.symm_apply_apply]

theorem window_budget [WStarAlgebra M] (F : II1 M) (U : Fin m → M) (P_r : M)
    {v : M} (zc : M) (hR : Projection R_l) (hl : Piece P_l R_l)
    (hloss : 2 * F.tr (R_l - P_l) ≤ 2 * n * r)
    (he : Projection e) (heq : 2 * F.tr e = r) (hv : v * e = v) :
    2 * (U40.extraLoss F n e zc + U40.lossExt F (A_ext R_l P_l P_r v U) + F.tr e) ≤
      (4 * (n : ℝ) + (m : ℝ) ^ 2 + 1) * r := by
  have h0 := F.rk_mul_right v e
  rw [hv, F.rk_proj he] at h0
  have h1 (p : Fin (m*m)) : F.rk (A_ext R_l P_l P_r v U p.succ) ≤ F.tr e := by
    simp only [A_ext, Fin.cons_succ]
    exact (F.rk_mul_left _ _).trans ((F.rk_mul_left _ _).trans
      ((F.rk_mul_left _ _).trans ((F.rk_star v).le.trans h0)))
  have hsum : (∑ p : Fin (m*m), F.rk (A_ext R_l P_l P_r v U p.succ)) ≤
      (m : ℝ) ^ 2 * F.tr e := by
    simpa [sq] using Finset.sum_le_sum (s := Finset.univ) (fun p _ => h1 p)
  have hs := U40.extraLoss_le (n := n) (zc := zc) F he
  rw [U40.lossExt, Fin.sum_univ_succ, show A_ext R_l P_l P_r v U 0 = R_l - P_l from rfl,
    F.rk_proj (hl.compl hR).proj]
  rw [← heq] at hloss ⊢
  linarith only [hs, hloss, hsum]

theorem reverse_cross {v w : M} (hp : Projection P_r)
    (h : ∀ i j, star v * star (U i) * P_r * U j * w = 0) (i j : Fin m) :
    star w * star (U i) * P_r * U j * v = 0 := by
  simpa only [star_mul, star_star, hp.sa, star_zero, mul_assoc] using congrArg star (h j i)

theorem gram_split {v w : M} (hp : Projection P_r) (lam : ℝ)
    (h : ∀ i j, star v * star (U i) * P_r * U j * w = 0) :
    gramMat U P_r ((lam : ℂ) • v + w) =
      lam ^ 2 • gramMat U P_r v + gramMat U P_r w := by
  ext i j
  simp only [gramMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    Complex.coe_smul, star_add, star_smul, star_trivial, add_mul, mul_add,
    smul_mul_assoc, mul_smul_comm, h, reverse_cross hp h, smul_zero, add_zero, zero_add,
    smul_smul, sq]

theorem completed_lower {v w : M} (hp : Projection P_r) (lam : ℝ)
    (lo : (c / (8 * net.N)) • ofMatrix (eDiag m e) ≤ ofMatrix (gramMat U P_r v))
    (h : ∀ i j, star v * star (U i) * P_r * U j * w = 0) :
    (lam ^ 2 * c / (8 * net.N)) • ofMatrix (eDiag m e) ≤
      ofMatrix (gramMat U P_r ((lam : ℂ) • v + w)) := by
  rw [gram_split hp lam h, mul_div_assoc, ← smul_smul]
  exact (smul_le_smul_of_nonneg_left lo (sq_nonneg lam)).trans
    (le_add_of_nonneg_right (gram_nonneg hp U w))

/-- Output for §9.8. The parameter b is the final lower bound c₀. -/
structure LeftMomentGram (a : U37.MomentData n) (R_l L T P_l P_r e : M)
    (U : Fin m → M) (v : M) (lam b : ℝ) where
  z_l : M
  w_0 : M
  decomposition : z_l = (lam : ℂ) • v + w_0
  correction : ∃ u t : U40.Idx n → M, w_0 = ∑ i, u i * t i ∧
    ∀ i, P_l * u i = u i ∧ star (u i) * u i = e ∧ InCorner e (t i) ∧ star (t i) = t i
  input : U37.Input a R_l L T e z_l
  isometry : star z_l * z_l = e
  left_fix : P_l * z_l = z_l
  cross : ∀ i j, star v * star (U i) * P_r * U j * w_0 = 0
  cross_rev : ∀ i j, star w_0 * star (U i) * P_r * U j * v = 0
  split : gramMat U P_r z_l = lam ^ 2 • gramMat U P_r v + gramMat U P_r w_0
  positive : 0 < b
  lower : b • ofMatrix (eDiag m e) ≤ ofMatrix (gramMat U P_r z_l)
  W : Fin m → M
  W_eq : ∀ i, W i = P_r * U i * z_l
  W_src : ∀ i, W i * e = W i
  W_range : ∀ i, P_r * W i = W i
  gram : gramMat U P_r z_l = G W
  W_lower : b • ofMatrix (eDiag m e) ≤ ofMatrix (G W)
  inverse : GramInverse e W b

namespace LeftMomentGram
variable {a : U37.MomentData n} {L T v : M} {b : ℝ}
  (q : LeftMomentGram a R_l L T P_l P_r e U v lam b)

def G_inv := L37.G_inv e q.W b
def R₀ := L37.R₀ e q.W b

theorem inv_spec : CornerInverse (ofMatrix (eDiag m e)) (ofMatrix (gramMat U P_r q.z_l))
    b (ofMatrix q.G_inv) := by
  rw [q.gram]
  exact q.inverse.inv

theorem right_inverse (y : Fin m → M) (hy : ∀ j, InCorner e (y j)) (i : Fin m) :
    star (q.W i) * q.R₀ y = y i := congrFun (q.inverse.right_inv y hy) i

theorem R₀_rect (y : Fin m → M) (hy : ∀ j, InCorner e (y j)) :
    P_r * q.R₀ y = q.R₀ y ∧ q.R₀ y * e = q.R₀ y :=
  ⟨q.inverse.range _ q.W_range y, q.inverse.source y hy⟩

theorem R₀_norm : ‖ofMatrix (rowMat q.W * q.G_inv)‖ ≤ 1 / √b := q.inverse.row_bound

theorem R₀_bound (y : Fin m → M) : ‖q.R₀ y‖ ≤ 1 / √b * ‖ofMatrix (colMat y)‖ :=
  q.inverse.bound y

theorem R₀_l2 (y : Fin m → M) : ‖q.R₀ y‖ ≤ 1 / √b * √(∑ i, ‖y i‖ ^ 2) :=
  (q.R₀_bound y).trans (mul_le_mul_of_nonneg_left (col_bound y) (by positivity))
end LeftMomentGram

section Windows
variable [WStarAlgebra M] {F : II1 M} {S : SpectralNet F R_l R_r U c K₁ net}
    {L T : M} {δ : ℝ}

theorem small_column (a : U37.MomentData n) (cols : L36.NearScalarCols S P_l P_r e r η)
    (he : Projection e) (hlam : 0 < lam) (htol : lam ≤ U40.tolZc a) :
    let zc := (lam : ℂ) • avgCol cols
    R_l * zc = zc ∧ P_l * zc = zc ∧ zc * e = zc ∧ ‖zc‖ ≤ U40.tolZc a := by
  dsimp only
  refine ⟨by rw [mul_smul_comm, avg_range], by rw [mul_smul_comm, avg_left],
    by rw [smul_mul_assoc, avg_onSrc], ?_⟩
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hlam.le]
  exact (mul_le_of_le_one_right hlam.le (avg_norm cols he)).trans htol

/-- (9.1). Fix λ from the model before choosing the layer. The window mass
is measured in the half-corner trace σ = 2 τ. -/
theorem result (a : U37.MomentData n) (hp : U37.IsAllPos a.w)
    (hlam : 0 < lam) (htol : lam ≤ U40.tolZc a)
    (cols : L36.NearScalarCols S P_l P_r e r η)
    (hl : Piece P_l R_l) (hr : Projection P_r)
    (hloss : 2 * F.tr (R_l - P_l) ≤ 2 * n * r)
    (he : Projection e) (heq : 2 * F.tr e = r)
    (hη : (m : ℝ) * η ≤ c / (8 * net.N))
    (hL : Projection L) (hRL : R_l * L = 0) (hLT : L * T = T) (hTR : T * R_l = T)
    (hs : ‖star T * T‖ ≤ 1)
    (win : U40.Idx n → M) (hw : ∀ i, Piece (win i) R_l)
    (hcomm : ∀ i, win i * (star T * T) = (star T * T) * win i)
    (ho : Pairwise fun i j => win i * win j = 0)
    (hd : ∀ i, ‖(star T * T - a.d i ^ 2 • R_l) * win i‖ ≤ δ)
    (hδ : U40.windowError n δ ≤ U40.tolEps a)
    (hm : ∀ i, (4 * (n : ℝ) + (m : ℝ) ^ 2 + 1) * r ≤ 2 * F.tr (win i)) :
    Nonempty (LeftMomentGram a R_l L T P_l P_r e U (avgCol cols) lam
      (lam ^ 2 * c / (8 * net.N))) := by
  let v := avgCol cols
  let zc := (lam : ℂ) • v
  let A := A_ext R_l P_l P_r v U
  obtain ⟨hR, hP, hsrc, hsmall⟩ := small_column a cols he hlam htol
  have cost := window_budget F U P_r zc S.left hl hloss he heq (avg_onSrc cols)
  have mass (i) : U40.extraLoss F n e zc + U40.lossExt F A + F.tr e ≤ F.tr (win i) := by
    exact le_of_mul_le_mul_left (cost.trans (hm i)) (by norm_num)
  obtain ⟨z, hz, hi, hA, u, t, hzt, hu⟩ := U40.result a F hp S.left hL hRL hLT hTR he hs
    hR hsrc hsmall win hw hcomm ho hd hδ A mass
  let w := ∑ i, u i * t i
  have hzw : z = (lam : ℂ) • v + w := hzt
  have hpz : P_l * z = z := by
    have h : (R_l - P_l) * z = (R_l - P_l) * zc := hA 0
    rw [sub_mul, hz.rz, sub_mul, hR, hP, sub_self, sub_eq_zero] at h
    exact h.symm
  have hpu (i) : P_l * u i = u i := by
    have h : (R_l - P_l) * u i = 0 := hu.annihilate 0 i
    rw [sub_mul, (hu.columns i).1, sub_eq_zero] at h
    exact h.symm
  have cross (i j) : star v * star (U i) * P_r * U j * w = 0 := by
    have h := hA (finProdFinEquiv (i,j)).succ
    unfold A at h
    rw [A_ext_pair, hzw, mul_add, add_eq_left] at h
    exact h
  have pos : 0 < lam ^ 2 * c / (8 * net.N) := by
    have := S.sampling.c_pos
    have := net.N_pos
    positivity
  have lo : (lam ^ 2 * c / (8 * net.N)) • ofMatrix (eDiag m e) ≤ ofMatrix (gramMat U P_r z) := by
    rw [hzw]
    exact completed_lower (net := net) hr lam (avg_gram_lower_of_cols cols he hr hη) cross
  have src (i) : Wcols U P_r z i * e = Wcols U P_r z i := by rw [Wcols, mul_assoc, hz.ze]
  have rangeW (i) : P_r * Wcols U P_r z i = Wcols U P_r z i := by
    rw [Wcols, ← mul_assoc, ← mul_assoc, hr.sq]
  have lowW := lo
  rw [gram_eq hr] at lowW
  exact ⟨{
    z_l := z
    w_0 := w
    decomposition := hzw
    correction := ⟨u, t, rfl, fun i => ⟨hpu i, (hu.columns i).2.2, hu.solution.coeff i⟩⟩
    input := hz
    isometry := hi
    left_fix := hpz
    cross := cross
    cross_rev := reverse_cross hr cross
    split := by rw [hzw]; exact gram_split hr lam cross
    positive := pos
    lower := lo
    W := Wcols U P_r z
    W_eq := fun _ => rfl
    W_src := src
    W_range := rangeW
    gram := gram_eq hr U z
    W_lower := lowW
    inverse := gram_invertible he src pos lowW
  }⟩

/-- Starting at the L36 row threshold, with no chosen test columns. -/
theorem result_of_le (a : U37.MomentData n) (hp : U37.IsAllPos a.w)
    (hlam : 0 < lam) (htol : lam ≤ U40.tolZc a)
    (S : SpectralNet F R_l R_r U c K₁ net)
    (hl : Piece P_l R_l) (hr : Piece P_r R_r)
    (hloss : 2 * F.tr (R_l - P_l) ≤ 2 * n * r)
    (hrloss : 2 * F.tr (R_r - P_r) ≤ 2 * n * r)
    (he : Projection e) (hpos : 0 < r) (heq : 2 * F.tr e = r)
    (hηpos : 0 < η) (hη : (m : ℝ) * η ≤ c / (8 * net.N))
    (hbound : r ≤ L36.rBound m n c K₁ net.N η)
    (hL : Projection L) (hRL : R_l * L = 0) (hLT : L * T = T) (hTR : T * R_l = T)
    (hs : ‖star T * T‖ ≤ 1)
    (win : U40.Idx n → M) (hw : ∀ i, Piece (win i) R_l)
    (hcomm : ∀ i, win i * (star T * T) = (star T * T) * win i)
    (ho : Pairwise fun i j => win i * win j = 0)
    (hd : ∀ i, ‖(star T * T - a.d i ^ 2 • R_l) * win i‖ ≤ δ)
    (hδ : U40.windowError n δ ≤ U40.tolEps a)
    (hm : ∀ i, (4 * (n : ℝ) + (m : ℝ) ^ 2 + 1) * r ≤ 2 * F.tr (win i)) :
    ∃ cols : L36.NearScalarCols S P_l P_r e r η,
      Nonempty (LeftMomentGram a R_l L T P_l P_r e U (avgCol cols) lam
        (lam ^ 2 * c / (8 * net.N))) := by
  obtain ⟨cols⟩ := L36.result_of_le S hl hr hloss hrloss he hpos heq hηpos hbound
  exact ⟨cols, result a hp hlam htol cols hl hr.proj hloss he heq hη hL hRL hLT hTR hs
    win hw hcomm ho hd hδ hm⟩

/-- Same window interface as U40.of_rows, retaining the correction witnesses. -/
theorem of_rows (a : U37.MomentData n) (hp : U37.IsAllPos a.w)
    (hlam : 0 < lam) (htol : lam ≤ U40.tolZc a)
    (cols : L36.NearScalarCols S P_l P_r e r η)
    (hl : Piece P_l R_l) (hr : Projection P_r)
    (hloss : 2 * F.tr (R_l - P_l) ≤ 2 * n * r)
    (he : Projection e) (heq : 2 * F.tr e = r)
    (hη : (m : ℝ) * η ≤ c / (8 * net.N))
    {Y Q : M} {w loss mass : ℝ} {P win : U40.Idx n → M}
    (rows : U35.Rows F Y Q R_l L w loss)
    (hw : ∀ i, U35.Window F Y Q R_l L (P i) (win i))
    (ho : Pairwise fun i j => win i * win j = 0)
    (hd : ∀ i, ‖(U35.S R_l L Y - a.d i ^ 2 • R_l) * win i‖ ≤ δ)
    (hδ : U40.windowError n δ ≤ U40.tolEps a)
    (massW : ∀ i, mass < 2 * F.tr (win i))
    (hm : (4 * (n : ℝ) + (m : ℝ) ^ 2 + 1) * r ≤ mass) :
    Nonempty (LeftMomentGram a R_l L (U35.T R_l L Y) P_l P_r e U (avgCol cols) lam
      (lam ^ 2 * c / (8 * net.N))) :=
  result a hp hlam htol cols hl hr hloss he heq hη rows.projL rows.orth rows.rangeT
    rows.sourceT rows.normS win (fun i => (hw i).pieceR) (fun i => (hw i).commS)
    ho hd hδ (fun i => hm.trans (massW i).le)
end Windows
end
end Compression.Work.L37
