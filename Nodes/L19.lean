import Approved
import Nodes.L18

/-! L19. Moving the one-column kernel and reading the five real equations. -/
open Compression Compression.Book Compression.Library
open scoped Matrix InnerProductSpace
open CStarMatrix (ofMatrix toCLM)
open Matrix (fromRows diagonal)
namespace Compression.Work.L19
open L14 L17 L18
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
set_option linter.unusedSectionVars false
universe u
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
variable {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s h : M}
variable {ι κ τ : Type}

section Rect
variable [Fintype ι] [Fintype κ] [Fintype τ]

lemma op_nonneg (A : Matrix ι κ M) : 0 ≤ opNorm A := norm_nonneg (ofMatrix A)
lemma op_add (A B : Matrix ι κ M) : opNorm (A+B) ≤ opNorm A + opNorm B :=
  norm_add_le (ofMatrix A) (ofMatrix B)
lemma op_sub_rev (A B : Matrix ι κ M) : opNorm (A-B) = opNorm (B-A) :=
  norm_sub_rev (ofMatrix A) (ofMatrix B)

private lemma to_comp (A : Matrix ι κ M) (B : Matrix κ τ M) :
    toCLM (ofMatrix (A * B)) = (toCLM (ofMatrix B)).comp (toCLM (ofMatrix A)) := by
  ext
  simp [CStarMatrix.toCLM]
  rfl

lemma op_mul (A : Matrix ι κ M) (B : Matrix κ τ M) :
    opNorm (A*B) ≤ opNorm A * opNorm B := by
  rw [mul_comm]
  change ‖toCLM (ofMatrix (A*B))‖ ≤ _
  rw [to_comp]
  exact ContinuousLinearMap.opNorm_comp_le _ _

open CStarMatrix ContinuousLinearMap CStarModule in
private lemma clm_sq (T : CStarMatrix ι κ M) :
    ‖toCLM T‖ ^ 2 ≤ ‖(toCLM Tᴴ).comp (toCLM T)‖ := by
  rw [← Real.sqrt_le_sqrt_iff (norm_nonneg ((toCLM Tᴴ).comp (toCLM T))), Real.sqrt_sq (norm_nonneg (toCLM T))]
  rw [opNorm_le_iff (Real.sqrt_nonneg _)]
  intro v
  rw [norm_eq_sqrt_norm_inner_self (A := M), ← inner_toCLM_conjTranspose_right]
  have e : ‖v‖ = √(‖v‖ ^ 2) := by simp
  rw [e, ← Real.sqrt_mul (norm_nonneg _)]
  apply Real.sqrt_le_sqrt
  apply (norm_inner_le (WithCStarModule M (ι → M))).trans
  rw [show ∀ a b : ℝ, a * b^2 = b * (a * b) by intros; ring]
  exact mul_le_mul_of_nonneg_left (((toCLM Tᴴ).comp (toCLM T)).le_opNorm v) (norm_nonneg _)

lemma op_sq (A : Matrix ι κ M) : opNorm A ^ 2 ≤ opNorm (A*Aᴴ) := by
  change ‖toCLM (ofMatrix A)‖ ^ 2 ≤ ‖toCLM (ofMatrix (A*Aᴴ))‖
  rw [to_comp]
  exact clm_sq (ofMatrix A)

lemma op_star (A : Matrix ι κ M) : opNorm Aᴴ = opNorm A := by
  have h := (op_sq A).trans (op_mul _ _)
  have g := (op_sq Aᴴ).trans (op_mul _ _)
  rw [Matrix.conjTranspose_conjTranspose] at g
  nlinarith [sq_nonneg (opNorm A - opNorm Aᴴ)]

lemma proj_norm {B : Type*} [CStarAlgebra B] {P : B} (hp : Projection P) : ‖P‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := P)
  rw [hp.sa,hp.sq] at e
  nlinarith

lemma cs_proj [DecidableEq ι] {P : Matrix ι ι M} (hp : Projection P) : Projection (ofMatrix P) :=
  ⟨congrArg ofMatrix hp.sq, congrArg ofMatrix hp.sa⟩

lemma op_proj {P : Matrix ι ι M} [DecidableEq ι] (hp : Projection P) : opNorm P ≤ 1 :=
  proj_norm (cs_proj hp)

lemma gram_nonneg (A : Matrix ι κ M) : 0 ≤ ofMatrix (A*Aᴴ) := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · apply le_of_eq
    ext i
    exact isEmptyElim i
  obtain ⟨i⟩ := hi
  let B (k : κ) : Matrix ι ι M := Matrix.of fun j l => if l = i then A j k else 0
  have e : ofMatrix (A*Aᴴ) = ∑ k, ofMatrix (B k) * star (ofMatrix (B k)) := by
    change ofMatrix (A*Aᴴ) = ∑ k, ofMatrix (B k * (B k)ᴴ)
    have es : ∀ f : κ → Matrix ι ι M, ofMatrix (∑ k, f k) = ∑ k, ofMatrix (f k) := by
      intro f
      exact map_sum (CStarMatrix.ofMatrixₗ (R := ℂ)) f _
    rw [← es]
    apply congrArg ofMatrix
    ext
    simp [Matrix.sum_apply,Matrix.mul_apply,B]
  rw [e]
  exact Finset.sum_nonneg fun k _ => mul_star_self_nonneg _
end Rect

def Supported (L : LocalModel m M) (A : Matrix ι κ M) := ∀ i j, InCorner L.e (A i j)

namespace Supported
variable {A : Matrix ι κ M} {B : Matrix κ τ M}
lemma left [Fintype ι] [DecidableEq ι] (a : Supported L A) : unitE L ι * A = A := by
  ext i j
  rw [unitE,Matrix.diagonal_mul,(a i j).1]
lemma right [Fintype κ] [DecidableEq κ] (a : Supported L A) : A * unitE L κ = A := by
  ext i j
  rw [unitE,Matrix.mul_diagonal,(a i j).2]
lemma adj (a : Supported L A) : Supported L Aᴴ := by
  intro i j
  constructor
  · simpa [star_mul,L.he.sa] using congrArg star (a j i).2
  · simpa [star_mul,L.he.sa] using congrArg star (a j i).1
lemma mul [Fintype κ] (a : Supported L A) (b : Supported L B) : Supported L (A*B) := by
  intro i j
  simp only [InCorner,Matrix.mul_apply,Finset.mul_sum,Finset.sum_mul]
  exact ⟨Finset.sum_congr rfl fun k _ => by rw [← mul_assoc,(a i k).1],
    Finset.sum_congr rfl fun k _ => by rw [mul_assoc,(b k j).2]⟩
lemma of_eq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (a : unitE L ι * A = A) (b : A * unitE L κ = A) : Supported L A := by
  intro i j
  exact ⟨by simpa [unitE] using congrArg (fun X => X i j) a,
    by simpa [unitE] using congrArg (fun X => X i j) b⟩
end Supported

lemma unit_proj (L : LocalModel m M) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Projection (unitE L ι) := by
  constructor
  · simp [unitE,Matrix.diagonal_mul_diagonal,L.he.sq]
  · ext i j
    by_cases e : i = j <;> simp [unitE,Matrix.diagonal_apply,e,Ne.symm,L.he.sa]

lemma unit_sa (L : LocalModel m M) (ι : Type) [Fintype ι] [DecidableEq ι] :
    (unitE L ι)ᴴ = unitE L ι := (unit_proj L ι).sa


/- The corner conditions are kernels of bounded real-linear maps. -/
def SkewBlock (L : LocalModel m M) : Submodule ℝ (CStarMatrix (Idx n) (Idx n) M) where
  carrier := {A | ofMatrix L.I_e * A = A ∧ A * ofMatrix L.I_e = A ∧ star A = -A}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨a,b,c⟩ ⟨d,e,f⟩
    simp [mul_add,add_mul,a,b,c,d,e,f,add_comm]
  smul_mem' := by
    rintro t x ⟨a,b,c⟩
    simp [mul_smul_comm,smul_mul_assoc,a,b,c,star_smul]

theorem skew_complete (L : LocalModel m M) : CompleteSpace (SkewBlock L) := by
  apply IsClosed.completeSpace_coe
  exact (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    ((isClosed_eq (continuous_id.mul continuous_const) continuous_id).inter
      (isClosed_eq continuous_id.star continuous_id.neg))

variable {Ω : Block n M}
theorem mem_skew : ofMatrix Ω ∈ SkewBlock L ↔ Supported L Ω ∧ Ωᴴ = -Ω := by
  change (unitE L (Idx n) * Ω = Ω ∧ Ω * unitE L (Idx n) = Ω ∧ Ωᴴ = -Ω) ↔ _
  exact ⟨fun ⟨a,b,c⟩ => ⟨.of_eq a b,c⟩, fun ⟨a,b⟩ => ⟨a.left,a.right,b⟩⟩

def U (Ω : Block n M) : Block n M := ofMatrix.symm (NormedSpace.exp ℂ (ofMatrix Ω))
@[simp] lemma U_zero : U (0 : Block n M) = 1 := by
  change NormedSpace.exp ℂ (0 : CStarMatrix (Idx n) (Idx n) M) = 1
  simp

structure Rotation (L : LocalModel m M) (A : Block n M) : Prop where
  left : Aᴴ * A = 1
  right : A * Aᴴ = 1
  comm : A * L.I_e = L.I_e * A

theorem U_spec (ho : ofMatrix Ω ∈ SkewBlock L) : Rotation L (U Ω) := by
  have ha : star (ofMatrix Ω) = -ofMatrix Ω := congrArg ofMatrix (mem_skew.mp ho).2
  have hc : Commute (ofMatrix Ω) (ofMatrix L.I_e) :=
    congrArg ofMatrix ((mem_skew.mp ho).1.right.trans (mem_skew.mp ho).1.left.symm)
  have hu := U15.expOp_unitary ha
  unfold U15.expOp at hu
  rw [NormedSpace.exp_eq_exp ℝ ℂ (CStarMatrix (Idx n) (Idx n) M), ← hu.1] at hu
  exact ⟨hu.2.1,hu.2.2,(hc.exp_left ℂ).eq⟩

variable (fr L α β s)
def Lmov (Ω : Block n M) := U Ω * L₀ fr L α
def Mmov (Ω : Block n M) := U Ω * M₀ fr L α β s
def Nmov (Ω : Block n M) := U Ω * N₀ fr L α β s
def Pi1mov (Ω : Block n M) := Lmov fr L α Ω * (Lmov fr L α Ω)ᴴ
def Pi2mov (Ω : Block n M) := Mmov fr L α β s Ω * (Mmov fr L α β s Ω)ᴴ
def Pi3mov (Ω : Block n M) := Nmov fr L α β s Ω * (Nmov fr L α β s Ω)ᴴ
def Wmov (Ω : Block n M) (h : M) : Matrix (Out n) (Fin n) M :=
  fromRows ((Lmov fr L α Ω)ᴴ * L.Xmat s h * Mmov fr L α β s Ω)
    (L.Qbᴴ * Mmov fr L α β s Ω)

@[simp] theorem Lmov_zero : Lmov fr L α 0 = L₀ fr L α := by simp [Lmov]
@[simp] theorem Mmov_zero : Mmov fr L α β s 0 = M₀ fr L α β s := by simp [Mmov]
@[simp] theorem Nmov_zero : Nmov fr L α β s 0 = N₀ fr L α β s := by simp [Nmov]
@[simp] theorem Wmov_zero : Wmov fr L α β s 0 0 = W₀ fr L α β s := by simp [Wmov,W₀]
variable {fr L α β s}

section Rows
variable {d : ℕ} {Y : Cols n d M} {P A : Block n M}

lemma row_sup (c : ColorRows L Y P) : Supported L Y := c.corner
lemma row_left (c : ColorRows L Y P) : P * Y = Y := by
  rw [← c.range_eq,Matrix.mul_assoc,c.gram]
  exact (row_sup c).right
lemma row_right (c : ColorRows L Y P) : Yᴴ * P = Yᴴ := by
  rw [← c.range_eq,← Matrix.mul_assoc,c.gram]
  exact (row_sup c).adj.left
lemma row_norm (c : ColorRows L Y P) : opNorm Y ≤ 1 := by
  have h := op_sq Y
  rw [c.range_eq] at h
  nlinarith [op_proj c.projection]
lemma row_piece (c : ColorRows L Y P) : Piece P L.I_e := by
  have a := (row_sup c).mul (row_sup c).adj
  rw [c.range_eq] at a
  exact ⟨c.projection,a.right,a.left⟩

lemma rotate_rows (a : Rotation L A) (c : ColorRows L Y P) :
    ColorRows L (A*Y) (A*Y*(A*Y)ᴴ) := by
  refine ⟨Supported.of_eq ?_ ?_,?_,rfl⟩
  · change L.I_e * (A * Y) = A * Y
    rw [← Matrix.mul_assoc,← a.comm,Matrix.mul_assoc]
    exact congrArg (fun B : Cols n d M => A * B) (row_sup c).left
  · rw [Matrix.mul_assoc,(row_sup c).right]
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Aᴴ,a.left,
      Matrix.one_mul,c.gram]

lemma rotate_eq (A : Block n M) (c : ColorRows L Y P) :
    A*Y*(A*Y)ᴴ = A*P*Aᴴ := by
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc A Y,c.range_eq]
lemma rotate_orth (a : Rotation L A) {P Q : Block n M} (e : P*Q = 0) :
    A*P*Aᴴ * (A*Q*Aᴴ) = 0 := by
  rw [Matrix.mul_assoc (A*P),← Matrix.mul_assoc Aᴴ,← Matrix.mul_assoc Aᴴ,a.left,
    Matrix.one_mul,← Matrix.mul_assoc,Matrix.mul_assoc A P,e,Matrix.mul_zero,Matrix.zero_mul]
end Rows

structure MovingRows (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (Ω : Block n M) : Prop where
  rot : Rotation L (U Ω)
  first : ColorRows L (Lmov fr L α Ω) (Pi1mov fr L α Ω)
  second : ColorRows L (Mmov fr L α β s Ω) (Pi2mov fr L α β s Ω)
  third : ColorRows L (Nmov fr L α β s Ω) (Pi3mov fr L α β s Ω)
  total : Pi1mov fr L α Ω + Pi2mov fr L α β s Ω + Pi3mov fr L α β s Ω = L.I_e
  orth12 : Pi1mov fr L α Ω * Pi2mov fr L α β s Ω = 0
  orth13 : Pi1mov fr L α Ω * Pi3mov fr L α β s Ω = 0
  orth23 : Pi2mov fr L α β s Ω * Pi3mov fr L α β s Ω = 0

variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
include base in
theorem moving_rows (ho : ofMatrix Ω ∈ SkewBlock L) : MovingRows fr L α β s Ω := by
  have a := U_spec ho
  have c := base.base.colors
  refine ⟨a, rotate_rows a base.first, rotate_rows a base.second, rotate_rows a base.third,?_,?_,?_,?_⟩
  all_goals simp only [Pi1mov,Pi2mov,Pi3mov,Lmov,Mmov,Nmov,
    rotate_eq _ base.first,rotate_eq _ base.second,rotate_eq _ base.third]
  · rw [← Matrix.add_mul,← Matrix.add_mul,← Matrix.mul_add,← Matrix.mul_add,c.total,
      a.comm,Matrix.mul_assoc,a.right,Matrix.mul_one]
  · exact rotate_orth a c.orth12
  · exact rotate_orth a c.orth13
  · exact rotate_orth a c.orth23

include base in
theorem projections_zero : Pi1mov fr L α 0 = Pi1 fr L α ∧
    Pi2mov fr L α β s 0 = Pi2 fr L α β s ∧ Pi3mov fr L α β s 0 = Pi3 fr L α β s := by
  simp only [Pi1mov,Pi2mov,Pi3mov,Lmov_zero,Mmov_zero,Nmov_zero]
  exact ⟨base.first.range_eq,base.second.range_eq,base.third.range_eq⟩


lemma sand_sup [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ]
    {A : Matrix τ ι M} {B : Matrix τ κ M} (a : Supported L A) (b : Supported L B)
    (X : Matrix τ τ M) : Supported L (Aᴴ * X * B) := by
  apply Supported.of_eq
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,a.adj.left]
  · rw [Matrix.mul_assoc,b.right]

lemma Q_sup (L : LocalModel m M) : Supported L L.Qb := by
  intro i j
  cases i with
  | inl i => simp [LocalModel.Qb,InCorner]
  | inr i =>
    cases i using Fin.cases <;> fin_cases j <;>
      simp [LocalModel.Qb,InCorner,L.he.sq,mul_smul_comm,smul_mul_assoc]

theorem Wmov_corner (a : MovingRows fr L α β s Ω) (h : M) :
    Supported L (Wmov fr L α β s Ω h) := by
  rintro (i|i) j
  · exact sand_sup (row_sup a.first) (row_sup a.second) (L.Xmat s h) i j
  · exact (Q_sup L).adj.mul (row_sup a.second) i j

include base in
lemma Wbase_sup : Supported L (W₀ fr L α β s) := by
  rw [← Wmov_zero]
  exact Wmov_corner (moving_rows base ((SkewBlock L).zero_mem)) _

include base in
lemma Rbase_sup : Supported L (R_W fr L α β s) :=
  (Wbase_sup base).adj.mul (B := invG fr L α β s)
    (fun _ _ => U41.cornerFC_mem L.he base.base.input.s_corner _)

/-! Right inverses with the complementary corner filled by the identity. -/
section Inverse
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def pad (L : LocalModel m M) (A : Matrix ι ι M) := A + (1 - unitE L ι)
def reciprocal (A : Matrix ι ι M) := ofMatrix.symm (Ring.inverse (ofMatrix A))
def Rmov (L : LocalModel m M) (W : Matrix ι κ M) (R : Matrix κ ι M) :=
  R * reciprocal (pad L (W * R))
def Ginv (L : LocalModel m M) (W : Matrix ι κ M) :=
  reciprocal (pad L (W*Wᴴ)) - (1 - unitE L ι)
def P_W (L : LocalModel m M) (W : Matrix ι κ M) :=
  unitE L κ - Wᴴ * Ginv L W * W

lemma pad_cancel {A : Matrix ι ι M} (a : Supported L A) (u : IsUnit (ofMatrix (pad L A))) :
    A * reciprocal (pad L A) = unitE L ι ∧
    (1-unitE L ι) * reciprocal (pad L A) = 1-unitE L ι ∧
    reciprocal (pad L A) * (1-unitE L ι) = 1-unitE L ι := by
  have h : pad L A * reciprocal (pad L A) = 1 := Ring.mul_inverse_cancel _ u
  have k : reciprocal (pad L A) * pad L A = 1 := Ring.inverse_mul_cancel _ u
  have b : (1-unitE L ι) * pad L A = 1-unitE L ι := by
    simp [pad, mul_add, sub_mul, a.left, mul_sub,(unit_proj L ι).sq]
  have c : pad L A * (1-unitE L ι) = 1-unitE L ι := by
    simp [pad, add_mul, mul_sub, a.right, sub_mul,(unit_proj L ι).sq]
  have d := congrArg (fun X : Matrix ι ι M => (1-unitE L ι)*X) h
  have e := congrArg (fun X : Matrix ι ι M => X*(1-unitE L ι)) k
  dsimp only at d e
  rw [← mul_assoc,b,mul_one] at d
  rw [mul_assoc,c,one_mul] at e
  refine ⟨?_,d,e⟩
  conv_lhs at h => lhs; unfold pad
  rw [add_mul,d] at h
  exact (eq_sub_of_add_eq h).trans (sub_sub_cancel _ _)

variable {W W' : Matrix ι κ M} {R : Matrix κ ι M}

theorem perturb_bound (hr : W' * R = unitE L ι) (hn : opNorm R ≤ C_R)
    (hc : 0 < C_R) (hd : opNorm (W-W') < (2*C_R)⁻¹) :
    opNorm (W*R - unitE L ι) ≤ opNorm (W-W') * C_R ∧ opNorm (W-W') * C_R < 1/2 := by
  refine ⟨?_,?_⟩
  · rw [← hr,← Matrix.sub_mul]
    exact (op_mul _ _).trans (mul_le_mul_of_nonneg_left hn (op_nonneg _))
  · rw [← one_div,lt_div_iff₀ (by positivity)] at hd
    linarith

theorem right_inverse (a : Supported L W) (b : Supported L R)
    (hd : opNorm (W*R - unitE L ι) < 1/2) (hn : opNorm R ≤ C_R) :
    Supported L (Rmov L W R) ∧ W * Rmov L W R = unitE L ι ∧
      opNorm (Rmov L W R) ≤ 2*C_R := by
  have h : ‖1 - ofMatrix (pad L (W*R))‖ < 1/2 := by
    rw [norm_sub_rev, show ofMatrix (pad L (W*R)) - 1 = ofMatrix (W*R - unitE L ι) from
      congrArg ofMatrix (show pad L (W*R) - 1 = W*R - unitE L ι by unfold pad; abel)]
    exact hd
  have u := (U15.geometric_inverse (h.trans (by norm_num : (1:ℝ)/2 < 1))).1
  rw [sub_sub_cancel] at u
  have k : opNorm (reciprocal (pad L (W*R))) ≤ 2 := by
    have t := (U15.inverse_ball_bounds (by norm_num : (1:ℝ)/2 < 1)).val _ h.le
    norm_num at t
    exact t
  obtain ⟨p,_,q⟩ := pad_cancel (a.mul b) u
  unfold Rmov
  refine ⟨Supported.of_eq ?_ ?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,b.left]
  · rw [Matrix.mul_sub,Matrix.mul_one] at q
    have e := congrArg (fun X : Matrix ι ι M => R*X) q
    dsimp only at e
    rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_one,b.right,sub_self,sub_eq_zero] at e
    rw [Matrix.mul_assoc,← e]
  · rw [← Matrix.mul_assoc,p]
  · exact (op_mul _ _).trans ((mul_le_mul hn k (op_nonneg _) ((op_nonneg _).trans hn)).trans
      (mul_comm _ _).le)

lemma sand_pos (W : Matrix ι κ M) {D : Matrix κ κ M} (hd : 0 ≤ ofMatrix D) :
    0 ≤ ofMatrix (W * D * Wᴴ) := by
  let B := ofMatrix.symm (CFC.sqrt (ofMatrix D))
  have hb : B * Bᴴ = D := by
    have ha : IsSelfAdjoint (CFC.sqrt (ofMatrix D)) := .of_nonneg CFC.sqrt_nonneg
    change CFC.sqrt (ofMatrix D) * star (CFC.sqrt (ofMatrix D)) = ofMatrix D
    rw [ha.star_eq,CFC.sqrt_mul_sqrt_self _ hd]
  have h := gram_nonneg (W * B)
  rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc W B,hb] at h
  exact h

theorem gram_lower (hr : W * R = unitE L ι) (hn : opNorm R ≤ 2*C_R) (hc : 0 < C_R) :
    W*R*Rᴴ*Wᴴ = unitE L ι ∧
    ofMatrix (unitE L ι) ≤ (4*C_R^2) • ofMatrix (W*Wᴴ) ∧
    (4*C_R^2)⁻¹ • ofMatrix (unitE L ι) ≤ ofMatrix (W*Wᴴ) := by
  have e : W*R*Rᴴ*Wᴴ = unitE L ι := by
    rw [Matrix.mul_assoc,← Matrix.conjTranspose_mul,hr,unit_sa,(unit_proj L ι).sq]
  have f : ‖ofMatrix (R*Rᴴ)‖ ≤ 4*C_R^2 := by
    apply (op_mul R Rᴴ).trans
    rw [op_star]
    nlinarith [op_nonneg R]
  have g := (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity : 0 ≤ 4*C_R^2)
    (gram_nonneg R)).mp f
  rw [Algebra.algebraMap_eq_smul_one] at g
  have k := sand_pos W (D := (4*C_R^2) • 1 - R*Rᴴ) (sub_nonneg.mpr g)
  rw [Matrix.mul_sub,Matrix.mul_smul,Matrix.mul_one,Matrix.sub_mul,Matrix.smul_mul,
    ← Matrix.mul_assoc W R,e] at k
  have t : ofMatrix (unitE L ι) ≤ (4*C_R^2) • ofMatrix (W*Wᴴ) := sub_nonneg.mp k
  refine ⟨e,t,?_⟩
  simpa only [inv_smul_smul₀ (by positivity : 4*C_R^2 ≠ 0)] using
    smul_le_smul_of_nonneg_left t (by positivity : 0 ≤ (4*C_R^2)⁻¹)


lemma pad_lower {l : ℝ} (hl : 0 < l)
    (hlo : l • ofMatrix (unitE L ι) ≤ ofMatrix (W*Wᴴ)) :
    IsUnit (ofMatrix (pad L (W*Wᴴ))) ∧
    opNorm (reciprocal (pad L (W*Wᴴ))) ≤ (min l 1)⁻¹ := by
  let E := ofMatrix (unitE L ι)
  have he : Projection E := cs_proj (unit_proj L ι)
  have ep : 0 ≤ E := by simpa only [he.sa,he.sq] using star_mul_self_nonneg E
  have cp : 0 ≤ 1-E := sub_nonneg.mpr
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ ep).mp (proj_norm he))
  have h₁ := (smul_le_smul_of_nonneg_right (min_le_left l 1) ep).trans hlo
  have h₂ := smul_le_smul_of_nonneg_right (min_le_right l 1) cp
  have h := add_le_add h₁ h₂
  rw [← smul_add,add_sub_cancel,one_smul] at h
  exact U15.positive_inverse (by positivity : 0 < min l 1) h

lemma gram_inverse (a : Supported L W) (u : IsUnit (ofMatrix (pad L (W*Wᴴ)))) :
    (Ginv L W)ᴴ = Ginv L W ∧ W*Wᴴ*Ginv L W = unitE L ι ∧
    Ginv L W*(W*Wᴴ) = unitE L ι ∧ Supported L (Ginv L W) := by
  have b := a.mul a.adj
  obtain ⟨t,d,f⟩ := pad_cancel b u
  have h : pad L (W*Wᴴ) * reciprocal (pad L (W*Wᴴ)) = 1 := Ring.mul_inverse_cancel _ u
  have ha : (pad L (W*Wᴴ))ᴴ = pad L (W*Wᴴ) := by simp [pad,unit_sa]
  have hs : (Ginv L W)ᴴ = Ginv L W := by
    have e : (reciprocal (pad L (W*Wᴴ)))ᴴ = reciprocal (pad L (W*Wᴴ)) := by
      apply left_inv_eq_right_inv _ h
      simpa only [Matrix.conjTranspose_mul,ha,Matrix.conjTranspose_one] using
        congrArg Matrix.conjTranspose h
    rw [Ginv,Matrix.conjTranspose_sub,e,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,unit_sa]
  have r : W*Wᴴ*Ginv L W = unitE L ι := by
    rw [Ginv,Matrix.mul_sub,t,Matrix.mul_sub,Matrix.mul_one,b.right,sub_self,sub_zero]
  refine ⟨hs,r,?_,Supported.of_eq ?_ ?_⟩
  · simpa only [Matrix.conjTranspose_mul,hs,Matrix.conjTranspose_conjTranspose,unit_sa]
      using congrArg Matrix.conjTranspose r
  · rw [sub_mul,one_mul] at d
    rw [Ginv,mul_sub,mul_sub,mul_one,(unit_proj L ι).sq,sub_self,sub_zero,← d,sub_sub_cancel]
  · rw [mul_sub,mul_one] at f
    rw [Ginv,sub_mul,sub_mul,one_mul,(unit_proj L ι).sq,sub_self,sub_zero,← f,sub_sub_cancel]

structure Kernel (L : LocalModel m M) (W : Matrix ι κ M) (P : Matrix κ κ M) : Prop where
  piece : Piece P (unitE L κ)
  zero : W*P = 0
  fix : ∀ Y : Matrix κ κ M, unitE L κ * Y = Y → W*Y = 0 → P*Y = Y

lemma kernel_spec (a : Supported L W) (u : IsUnit (ofMatrix (pad L (W*Wᴴ)))) :
    Kernel L W (P_W L W) := by
  obtain ⟨hs,r,_,b⟩ := gram_inverse a u
  have c := (a.adj.mul b).mul a
  have l : unitE L κ * P_W L W = P_W L W := by
    rw [P_W,mul_sub,(unit_proj L κ).sq,c.left]
  have k : W * P_W L W = 0 := by
    rw [P_W,Matrix.mul_sub,a.right,← Matrix.mul_assoc,← Matrix.mul_assoc,r,a.left,sub_self]
  have f (Y : Matrix κ κ M) (hy : unitE L κ * Y = Y) (hz : W*Y = 0) : P_W L W * Y = Y := by
    rw [P_W,Matrix.sub_mul,hy,Matrix.mul_assoc,hz,Matrix.mul_zero,sub_zero]
  refine ⟨⟨⟨f _ l k,?_⟩,?_,l⟩,k,f⟩
  · rw [P_W,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_sub,unit_sa,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hs,
      ← Matrix.mul_assoc]
  · rw [P_W,sub_mul,(unit_proj L κ).sq,c.right]

lemma mul_bound {A : Matrix ι κ M} {B : Matrix κ τ M} [Fintype τ] {x y : ℝ}
    (ha : opNorm A ≤ x) (hb : opNorm B ≤ y) : opNorm (A*B) ≤ x*y :=
  (op_mul _ _).trans (mul_le_mul ha hb (op_nonneg _) ((op_nonneg _).trans ha))

lemma Kernel.gap {P Q : Matrix κ κ M} (p : Kernel L W P) (q : Kernel L W' Q)
    (a : Supported L W) (b : Supported L R) (r : W*R = unitE L ι)
    (hn : opNorm R ≤ C_R) : opNorm (Q-P*Q) ≤ C_R * opNorm (W-W') := by
  have l := p.piece.compl (unit_proj L κ)
  have f := p.fix (Q-R*(W*Q))
    (by rw [mul_sub,q.piece.left,← Matrix.mul_assoc,b.left])
    (by rw [Matrix.mul_sub,← Matrix.mul_assoc,r,← Matrix.mul_assoc,a.left,sub_self])
  have e : Q-P*Q = (unitE L κ-P)*(R*((W-W')*Q)) := by
    rw [Matrix.sub_mul W W',q.zero,sub_zero,Matrix.sub_mul,← Matrix.mul_assoc (unitE L κ),b.left]
    rw [mul_sub] at f
    rw [eq_add_of_sub_eq f]
    abel
  rw [e]
  have g := mul_bound (op_proj l.proj) (mul_bound hn (mul_bound (le_refl (opNorm (W-W')))
    (op_proj q.piece.proj)))
  simpa only [one_mul,mul_one] using g

theorem kernel_close {P Q : Matrix κ κ M} {S : Matrix κ ι M}
    (p : Kernel L W P) (q : Kernel L W' Q)
    (a : Supported L W) (b : Supported L R) (r : W*R = unitE L ι) (hn : opNorm R ≤ 2*C_R)
    (a' : Supported L W') (b' : Supported L S) (r' : W'*S = unitE L ι) (hn' : opNorm S ≤ C_R)
    (hc : 0 < C_R) (hd : opNorm (W-W') < (8*C_R)⁻¹) :
    opNorm (P-Q) < 1/2 := by
  have k := q.gap p a' b' r' hn'
  have j := p.gap q a b r hn
  rw [op_sub_rev W' W] at k
  have e : opNorm (P-P*Q) ≤ C_R * opNorm (W-W') := by
    have hp : Pᴴ = P := p.piece.proj.sa
    have hq : Qᴴ = Q := q.piece.proj.sa
    rw [← op_star,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,hp,hq]
    exact k
  rw [← one_div,lt_div_iff₀ (by positivity)] at hd
  have g := op_add (P-P*Q) (P*Q-Q)
  rw [sub_add_sub_cancel,op_sub_rev (P*Q) Q] at g
  linarith [mul_nonneg hc.le (op_nonneg (W-W'))]
end Inverse


def P₀ (fr : RealFrame m) (L : LocalModel m M) := j_col fr L * (j_col fr L)ᴴ
lemma j_apply (fr : RealFrame m) (L : LocalModel m M) (i : Fin n) (j : Fin 1) :
    j_col fr L i j = if i = lastCol fr then L.e else 0 := by
  by_cases e : i = lastCol fr <;> simp [j_col,jℝ,col1,Pi.single_apply,e]
lemma j_sup (fr : RealFrame m) (L : LocalModel m M) : Supported L (j_col fr L) := by
  intro i j
  rw [j_apply]
  split <;> simp [InCorner,L.he.sq]
lemma j_gram (fr : RealFrame m) (L : LocalModel m M) :
    (j_col fr L)ᴴ * j_col fr L = unitE L (Fin 1) := by
  ext i j
  fin_cases i; fin_cases j
  simp [Matrix.mul_apply,j_apply,unitE,L.he.sa,L.he.sq]
lemma P₀_j (fr : RealFrame m) (L : LocalModel m M) : P₀ fr L * j_col fr L = j_col fr L := by
  rw [P₀,Matrix.mul_assoc,j_gram,(j_sup fr L).right]
lemma P₀_piece (fr : RealFrame m) (L : LocalModel m M) : Piece (P₀ fr L) (unitE L (Fin n)) := by
  have h := (j_sup fr L).mul (j_sup fr L).adj
  refine ⟨⟨?_,?_⟩,h.right,h.left⟩
  · exact (Matrix.mul_assoc _ _ _).symm.trans (congrArg
      (fun A : Matrix (Fin n) (Fin 1) M => A * (j_col fr L)ᴴ) (P₀_j fr L))
  · simp [P₀,Matrix.star_eq_conjTranspose]

include base in
theorem base_kernel : Kernel L (W₀ fr L α β s) (P₀ fr L) := by
  refine ⟨P₀_piece fr L,?_,?_⟩
  · rw [P₀,← Matrix.mul_assoc,base.zero,Matrix.zero_mul]
  · intro Y hy hz
    rw [P₀,← base.kernel,Matrix.sub_mul,hy,Matrix.mul_assoc,hz,Matrix.mul_zero,sub_zero]

def δ_W (C_R : ℝ) := (8*C_R)⁻¹

structure Stable (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (C_R : ℝ) (W : Matrix (Out n) (Fin n) M) : Prop where
  corner : Supported L W
  rightCorner : Supported L (Rmov L W (R_W fr L α β s))
  right : W * Rmov L W (R_W fr L α β s) = unitE L (Out n)
  bound : opNorm (Rmov L W (R_W fr L α β s)) ≤ 2*C_R
  lower : (4*C_R^2)⁻¹ • ofMatrix (unitE L (Out n)) ≤ ofMatrix (W*Wᴴ)
  unit : IsUnit (ofMatrix (pad L (W*Wᴴ)))
  invBound : opNorm (reciprocal (pad L (W*Wᴴ))) ≤ (min (4*C_R^2)⁻¹ 1)⁻¹
  invSA : (Ginv L W)ᴴ = Ginv L W
  invRight : W*Wᴴ*Ginv L W = unitE L (Out n)
  invLeft : Ginv L W*(W*Wᴴ) = unitE L (Out n)
  invCorner : Supported L (Ginv L W)
  ker : Kernel L W (P_W L W)
  gap : opNorm (P_W L W - P₀ fr L) < 1/2

include base in
theorem stable {W : Matrix (Out n) (Fin n) M} (hc : 0 < C_R) (a : Supported L W)
    (hd : opNorm (W-W₀ fr L α β s) < δ_W C_R) : Stable fr L α β s C_R W := by
  have t := one_div_le_one_div_of_le (by positivity : 0 < 2*C_R) (by linarith : 2*C_R ≤ 8*C_R)
  simp only [one_div] at t
  have h := perturb_bound base.right base.normR hc (hd.trans_le t)
  obtain ⟨b,r,k⟩ := right_inverse a (Rbase_sup base) (h.1.trans_lt h.2) base.normR
  have lo := (gram_lower r k hc).2.2
  obtain ⟨u,v⟩ := pad_lower (by positivity) lo
  obtain ⟨i,j,l,z⟩ := gram_inverse a u
  have p := kernel_spec a u
  exact ⟨a,b,r,k,lo,u,v,i,j,l,z,p,kernel_close p (base_kernel base) a b r k
    (Wbase_sup base) (Rbase_sup base) base.right base.normR hc hd⟩

include base in
theorem kernel_zero (hc : 0 < C_R) : P_W L (W₀ fr L α β s) = P₀ fr L := by
  have k := (stable base hc (Wbase_sup base) (by
    rw [sub_self]
    change ‖(0 : CStarMatrix (Out n) (Fin n) M)‖ < (8*C_R)⁻¹
    rw [norm_zero]
    positivity)).ker
  have b := base_kernel base
  have e := k.fix _ b.piece.left b.zero
  have f := b.fix _ k.piece.left k.zero
  have g := congrArg star e
  rw [star_mul,b.piece.proj.sa,k.piece.proj.sa,f] at g
  exact g

def transportV (P Q : Matrix (Fin n) (Fin n) M) :=
  ofMatrix.symm (U15.transport (ofMatrix P) (ofMatrix Q))
def Vmov (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) (Ω : Block n M) (h : M) :=
  transportV (P₀ fr L) (P_W L (Wmov fr L α β s Ω h))

structure Transport (fr : RealFrame m) (L : LocalModel m M)
    (P V : Matrix (Fin n) (Fin n) M) : Prop where
  left : Vᴴ * V = 1
  right : V * Vᴴ = 1
  comm : unitE L (Fin n) * V = V * unitE L (Fin n)
  move : V * P₀ fr L * Vᴴ = P

lemma transport_comm {A : Type*} [CStarAlgebra A] {E P Q : A}
    (p : Commute E P) (q : Commute E Q) : Commute E (U15.transport P Q) := by
  unfold U15.transport U15.linkOp
  exact ((q.mul_right p).add_right (((Commute.one_right E).sub_right q).mul_right
    ((Commute.one_right E).sub_right p))).mul_right
    (U15.invSqrtOneSub_commute ((q.sub_right p).pow_right 2))

lemma transport_spec {P : Matrix (Fin n) (Fin n) M} (p : Piece P (unitE L (Fin n)))
    (e : opNorm (P-P₀ fr L) < 1/2) : Transport fr L P (transportV (P₀ fr L) P) := by
  have q := P₀_piece fr L
  obtain ⟨a,b,c⟩ := U15.transport_spec (cs_proj q.proj) (cs_proj p.proj)
    (e.trans (by norm_num : (1:ℝ)/2 < 1))
  refine ⟨a,b,?_,c⟩
  exact (transport_comm (E := ofMatrix (unitE L (Fin n))) (P := ofMatrix (P₀ fr L))
    (Q := ofMatrix P) (congrArg ofMatrix (q.left.trans q.right.symm))
    (congrArg ofMatrix (p.left.trans p.right.symm))).eq

include base in
theorem Vmov_zero (hc : 0 < C_R) : Vmov fr L α β s 0 0 = 1 := by
  rw [Vmov,Wmov_zero,kernel_zero base hc]
  have e := U15.transport_self (cs_proj (P₀_piece fr L).proj)
  exact e


variable (fr L α β s Ω h)
def Ymov (Ω : Block n M) (h : M) := Mmov fr L α β s Ω * Vmov fr L α β s Ω h
def ζmov (Ω : Block n M) (h : M) := Ymov fr L α β s Ω h * j_col fr L
def Zmov (Ω : Block n M) (h : M) := ζmov fr L α β s Ω h * (ζmov fr L α β s Ω h)ᴴ
variable {fr L α β s Ω h}

section TransportRows
variable {P V : Matrix (Fin n) (Fin n) M} {Y : Cols n n M} {B : Block n M}

lemma transported_rows (c : ColorRows L Y B) (v : Transport fr L P V) :
    ColorRows L (Y*V) B := by
  refine ⟨Supported.of_eq ?_ ?_,?_,?_⟩
  · rw [← Matrix.mul_assoc,(row_sup c).left]
  · rw [Matrix.mul_assoc,← v.comm,← Matrix.mul_assoc,(row_sup c).right]
  · rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ,c.gram]
    change Vᴴ * (unitE L (Fin n) * V) = _
    rw [v.comm,← Matrix.mul_assoc,v.left,Matrix.one_mul]
    rfl
  · rw [Matrix.conjTranspose_mul,← Matrix.mul_assoc,Matrix.mul_assoc Y V,v.right,
      Matrix.mul_one,c.range_eq]

lemma one_row (fr : RealFrame m) (c : ColorRows L Y B) :
    ColorRows L (Y*j_col fr L) (Y*j_col fr L*(Y*j_col fr L)ᴴ) := by
  refine ⟨(row_sup c).mul (j_sup fr L),?_,rfl⟩
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Yᴴ,c.gram]
  change _ * (unitE L (Fin n) * j_col fr L) = _
  rw [(j_sup fr L).left,j_gram]
  rfl

lemma single_piece (fr : RealFrame m) (c : ColorRows L Y B) :
    Piece (Y*j_col fr L*(Y*j_col fr L)ᴴ) B := by
  have l : B * (Y*j_col fr L*(Y*j_col fr L)ᴴ) = Y*j_col fr L*(Y*j_col fr L)ᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,row_left c]
  have q := (one_row fr c).projection
  refine ⟨q,?_,l⟩
  simpa only [star_mul,c.projection.sa,q.sa] using congrArg star l

lemma row_expression (Y : Cols n n M) (v : Transport fr L P V) :
    Y*V*j_col fr L*(Y*V*j_col fr L)ᴴ = Y*P*Yᴴ := by
  rw [← v.move,P₀]
  simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]

lemma transported_kernel {W : Matrix (Out n) (Fin n) M} (v : Transport fr L P V)
    (k : W*P = 0) : W * V * j_col fr L = 0 := by
  have a : P * (V * j_col fr L) = V*j_col fr L := by
    rw [← v.move,Matrix.mul_assoc (V*_),← Matrix.mul_assoc Vᴴ,v.left,Matrix.one_mul,
      Matrix.mul_assoc,P₀_j]
  rw [Matrix.mul_assoc,← a,← Matrix.mul_assoc,k,Matrix.zero_mul]
end TransportRows

theorem row_trace {Y : Cols n 1 M} {P : Block n M} (c : ColorRows L Y P)
    (tr : M →ₗ[ℝ] ℝ) (cyc : ∀ x y, tr (x*y) = tr (y*x)) : blockTrace tr P = tr L.e := by
  rw [blockTrace,← c.range_eq]
  calc
    _ = ∑ i, tr ((Yᴴ * Y) i i) := by
      simp only [Matrix.mul_apply,map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => cyc _ _
    _ = _ := by simp [c.gram]

structure Automatic (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (Ω : Block n M) (h : M) : Prop where
  V : Transport fr L (P_W L (Wmov fr L α β s Ω h)) (Vmov fr L α β s Ω h)
  Y : ColorRows L (Ymov fr L α β s Ω h) (Pi2mov fr L α β s Ω)
  eqZ : Zmov fr L α β s Ω h =
    Mmov fr L α β s Ω * P_W L (Wmov fr L α β s Ω h) * (Mmov fr L α β s Ω)ᴴ
  residual : ColorRows L (ζmov fr L α β s Ω h) (Zmov fr L α β s Ω h)
  trace : ∀ tr : M →ₗ[ℝ] ℝ, (∀ x y, tr (x*y) = tr (y*x)) →
    blockTrace tr (Zmov fr L α β s Ω h) = tr L.e
  sub : Piece (Zmov fr L α β s Ω h) (Pi2mov fr L α β s Ω)
  zero : Wmov fr L α β s Ω h * Vmov fr L α β s Ω h * j_col fr L = 0
  zeroX : (Lmov fr L α Ω)ᴴ * L.Xmat s h * ζmov fr L α β s Ω h = 0
  zeroQ : L.Qbᴴ * ζmov fr L α β s Ω h = 0
  exitX : Pi1mov fr L α Ω * L.Xmat s h * Zmov fr L α β s Ω h = 0
  exitQ : Zmov fr L α β s Ω h * L.Qb = 0

theorem automatic_zero (a : MovingRows fr L α β s Ω)
    (b : Stable fr L α β s C_R (Wmov fr L α β s Ω h)) : Automatic fr L α β s Ω h := by
  have v : Transport fr L (P_W L (Wmov fr L α β s Ω h)) (Vmov fr L α β s Ω h) :=
    transport_spec b.ker.piece b.gap
  have y := transported_rows a.second v
  have z := one_row fr y
  have w := transported_kernel v b.ker.zero
  refine ⟨v,y,row_expression _ v,z,row_trace z,single_piece fr y,w,?_,?_,?_,?_⟩
  all_goals
    rw [Wmov,Matrix.fromRows_mul,Matrix.fromRows_mul,← Matrix.fromRows_zero] at w
    obtain ⟨x,q⟩ := Matrix.fromRows_inj w
    rw [Matrix.mul_assoc _ (Mmov fr L α β s Ω),Matrix.mul_assoc] at x q
  · exact x
  · exact q
  · rw [Pi1mov,Zmov,Matrix.mul_assoc (Lmov fr L α Ω),← Matrix.mul_assoc,
      Matrix.mul_assoc (Lmov fr L α Ω)]
    unfold ζmov Ymov
    rw [x,Matrix.mul_zero,Matrix.zero_mul]
  · have k := congrArg Matrix.conjTranspose q
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at k
    rw [Zmov,Matrix.mul_assoc]
    exact (congrArg (fun X : Matrix (Fin 1) (Fin 2) M => ζmov fr L α β s Ω h * X) k).trans
      (Matrix.mul_zero _)

include base in
theorem residual_zero (hc : 0 < C_R) :
    ζmov fr L α β s 0 0 = ζ fr L α β s ∧ Zmov fr L α β s 0 0 = Z₀ fr L α β s := by
  simp [Zmov,ζmov,Ymov,Vmov_zero base hc,base.last,Z₀]


/-! Fixed real target. The two exceptional coordinates belong to different factors. -/
abbrev StrictUpper (k : ℕ) := {p : Fin k × Fin k // p.1 < p.2}
abbrev SecondUpper (n : ℕ) := StrictUpper n
abbrev SecondKeptDiag (fr : RealFrame m) := {i : Fin n // i ≠ lastCol fr}
abbrev ThirdUpper := StrictUpper 5
abbrev ThirdKeptDiag := {i : Fin 5 // i ≠ Fin.last 4}

theorem upper_card (k : ℕ) : 2 * Fintype.card (StrictUpper k) + k = k^2 := by
  let off := {p : Fin k × Fin k // p.1 ≠ p.2}
  let d : Fin k ≃ {p : Fin k × Fin k // p.1 = p.2} :=
    ⟨fun i => ⟨(i,i),rfl⟩,fun p => p.val.1,fun _ => rfl,fun p =>
      Subtype.ext (Prod.ext rfl p.property)⟩
  let e : StrictUpper k ⊕ StrictUpper k ≃ off :=
    { toFun := Sum.elim (fun p => ⟨p.val,ne_of_lt p.property⟩)
        (fun p => ⟨p.val.swap,ne_of_gt p.property⟩)
      invFun := fun p => if h : p.val.1 < p.val.2 then .inl ⟨p.val,h⟩
        else .inr ⟨p.val.swap,lt_of_le_of_ne (le_of_not_gt h) (Ne.symm p.property)⟩
      left_inv := by
        rintro (p|p)
        · simp [p.property]
        · simp [not_lt_of_ge p.property.le]
      right_inv := by
        intro p
        dsimp only
        split <;> simp }
  have h := Fintype.card_congr (Equiv.sumCompl (fun p : Fin k × Fin k => p.1 = p.2))
  rw [Fintype.card_sum,← Fintype.card_congr d] at h
  change Fintype.card (Fin k) + Fintype.card off = _ at h
  rw [← Fintype.card_congr e,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin] at h
  rw [sq]
  omega

lemma kept_card {k : ℕ} (j : Fin k) : Fintype.card {i : Fin k // i ≠ j} = k-1 := by
  simpa only [Fintype.card_fin,Fintype.card_subtype_eq] using
    Fintype.card_subtype_compl (fun i => i = j)

theorem second_card (fr : RealFrame m) :
    2 * Fintype.card (SecondUpper n) + Fintype.card (SecondKeptDiag fr) = n^2-1 := by
  rw [kept_card]
  have := four_le fr
  have := upper_card n
  unfold SecondUpper
  omega
theorem third_card :
    2 * Fintype.card ThirdUpper + Fintype.card ThirdKeptDiag = 24 := by
  rw [kept_card]
  have := upper_card 5
  unfold ThirdUpper
  omega

theorem dimension (n : ℕ) (hn : 4 ≤ n) :
    4*(n-3) + 2 + (n-3)^2 + (n^2-1) + (25-1) = 2*n^2 - 2*n + 22 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 4+k-3 = k+1 by omega]
  have a : (4+k)^2 = k^2+8*k+16 := by ring
  rw [a,show (k+1)^2 = k^2+2*k+1 by ring]
  omega

theorem coordinate_count (fr : RealFrame m) :
    2 * Fintype.card (Fin (n-3) × Fin 2) + 2 * Fintype.card Unit +
    (2 * Fintype.card (StrictUpper (n-3)) + (n-3)) +
    (2 * Fintype.card (SecondUpper n) + Fintype.card (SecondKeptDiag fr)) +
    (2 * Fintype.card ThirdUpper + Fintype.card ThirdKeptDiag) = 2*n^2 - 2*n + 22 := by
  rw [second_card,third_card,upper_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,
    Fintype.card_unit,show 2*((n-3)*2) = 4*(n-3) by ring]
  exact dimension n (four_le fr)

def CornerElem (L : LocalModel m M) : Submodule ℝ M where
  carrier := {x | InCorner L.e x}
  zero_mem' := by simp [InCorner]
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    simp [InCorner,mul_add,add_mul,a,b,c,d]
  smul_mem' := by
    rintro t x ⟨a,b⟩
    simp [InCorner,mul_smul_comm,smul_mul_assoc,a,b]

def CornerSA (L : LocalModel m M) : Submodule ℝ M where
  carrier := {x | x ∈ CornerElem L ∧ star x = x}
  zero_mem' := ⟨Submodule.zero_mem _,star_zero _⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨Submodule.add_mem _ a c,by rw [star_add,b,d]⟩
  smul_mem' := fun t x => fun ⟨a,b⟩ => ⟨Submodule.smul_mem _ t a,by simp [star_smul,b]⟩

lemma corner_closed (L : LocalModel m M) : IsClosed (CornerElem L : Set M) :=
  (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const) continuous_id)
lemma sa_closed (L : LocalModel m M) : IsClosed (CornerSA L : Set M) :=
  (corner_closed L).inter (isClosed_eq continuous_id.star continuous_id)

abbrev RealTarget (fr : RealFrame m) (L : LocalModel m M) :=
  (Fin (n-3) × Fin 2 → CornerElem L) × CornerElem L ×
  ((StrictUpper (n-3) → CornerElem L) × (Fin (n-3) → CornerSA L)) ×
  ((SecondUpper n → CornerElem L) × (SecondKeptDiag fr → CornerSA L)) ×
  ((ThirdUpper → CornerElem L) × (ThirdKeptDiag → CornerSA L))

theorem target_complete (fr : RealFrame m) (L : LocalModel m M) :
    CompleteSpace (RealTarget fr L) := by
  letI : CompleteSpace (CornerElem L) := (corner_closed L).completeSpace_coe
  letI : CompleteSpace (CornerSA L) := (sa_closed L).completeSpace_coe
  infer_instance

def p_col (L : LocalModel m M) : Cols n 1 M :=
  Matrix.of fun i _ => if i = Sum.inl 0 then L.e else 0
def q_col (L : LocalModel m M) : Cols n 1 M :=
  Matrix.of fun i _ => L.Qb i 0
lemma q_col_eq (L : LocalModel m M) (i : Idx n) (j : Fin 1) :
    q_col L i j = if i = Sum.inr 0 then L.e else 0 := by
  cases i with
  | inl i => simp [q_col,LocalModel.Qb]
  | inr i => cases i using Fin.cases <;> simp [q_col,LocalModel.Qb]
lemma p_sup (L : LocalModel m M) : Supported L (p_col L) := by
  intro i j
  simp only [p_col,Matrix.of_apply]
  split <;> simp [InCorner,L.he.sq]
lemma q_sup (L : LocalModel m M) : Supported L (q_col L) := fun i _ => Q_sup L i 0

/- Real-linear retractions make the equations total, even off the admissible input space. -/
def readC (L : LocalModel m M) (x : M) : CornerElem L :=
  ⟨L.e*x*L.e,by
    change InCorner _ _
    constructor
    · rw [← mul_assoc,← mul_assoc,L.he.sq]
    · rw [mul_assoc _ L.e L.e,L.he.sq]⟩

def readD (L : LocalModel m M) (x : M) : CornerSA L :=
  ⟨readC L ((1/2:ℝ) • (x+star x)), (readC L _).property,by
    simp [readC,star_mul,star_smul,L.he.sa,add_comm,mul_assoc]⟩

def upperRead {k : ℕ} (L : LocalModel m M) (A : Matrix (Fin k) (Fin k) M)
    (p : StrictUpper k) := readC L (A p.val.1 p.val.2)
def keptRead {k : ℕ} (L : LocalModel m M) (j : Fin k) (A : Matrix (Fin k) (Fin k) M)
    (i : {i // i ≠ j}) := readD L (A i.val i.val)

def compX {k : ℕ} (Y : Cols n k M) (X : Block n M) := Yᴴ * X * Y
def eqMap (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) (Ω : Block n M)
    (h : M) : RealTarget fr L :=
  let X := L.Xmat s h
  let A := Lmov fr L α Ω
  let B := compX (Ymov fr L α β s Ω h) X
  let D := compX (Nmov fr L α β s Ω) X
  (fun p => readC L ((Aᴴ * L.Qb) p.1 p.2),
   readC L (((p_col L)ᴴ * Pi2mov fr L α β s Ω * q_col L) 0 0),
   (upperRead L (compX A X), fun i => readD L (compX A X i i)),
   (upperRead L B, keptRead L (lastCol fr) B),
   (upperRead L D, keptRead L (Fin.last 4) D))


section Readings
variable {k : ℕ} {A : Matrix (Fin k) (Fin k) M} {x : M}

lemma readC_eq (hx : InCorner L.e x) : (readC L x : M) = x := by simp [readC,hx.1,hx.2]
lemma readC_zero (hx : InCorner L.e x) : readC L x = 0 ↔ x = 0 := by
  rw [Subtype.ext_iff,readC_eq hx]
  rfl
lemma readD_zero (hx : InCorner L.e x) (hs : star x = x) : readD L x = 0 ↔ x = 0 := by
  rw [Subtype.ext_iff]
  change (readC L ((1/2:ℝ) • (x + star x)) : M) = 0 ↔ _
  rw [hs,← two_smul ℝ x,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,readC_eq hx]

def OnlyAt (j : Fin k) (A : Matrix (Fin k) (Fin k) M) :=
  ∀ i l, i ≠ j ∨ l ≠ j → A i l = 0

lemma off_zero (a : Supported L A) (hs : Aᴴ = A) (h : upperRead L A = 0)
    {i j : Fin k} (ne : i ≠ j) : A i j = 0 := by
  have f (i j : Fin k) (e : i < j) := (readC_zero (a i j)).mp (congrFun h ⟨(i,j),e⟩)
  rcases lt_or_gt_of_ne ne with e|e
  · exact f i j e
  · calc
      _ = star (A j i) := congrArg (fun B => B i j) hs.symm
      _ = 0 := by rw [f j i e,star_zero]

lemma diag_sa (hs : Aᴴ = A) (i : Fin k) : star (A i i) = A i i :=
  congrArg (fun B => B i i) hs

lemma full_read (a : Supported L A) (hs : Aᴴ = A) :
    (upperRead L A = 0 ∧ (fun i => readD L (A i i)) = 0) ↔ A = 0 := by
  constructor
  · rintro ⟨u,d⟩
    ext i j
    by_cases e : i = j
    · subst j
      exact (readD_zero (a i i) (diag_sa hs i)).mp (congrFun d i)
    exact off_zero a hs u e
  · intro e
    exact ⟨funext fun p => (readC_zero (a _ _)).mpr (by rw [e];rfl),
      funext fun i => (readD_zero (a i i) (diag_sa hs i)).mpr (by rw [e];rfl)⟩

lemma kept_read (a : Supported L A) (hs : Aᴴ = A) (j : Fin k) :
    (upperRead L A = 0 ∧ keptRead L j A = 0) ↔ OnlyAt j A := by
  constructor
  · rintro ⟨u,d⟩ i l h
    by_cases e : i = l
    · subst l
      exact (readD_zero (a i i) (diag_sa hs i)).mp (congrFun d ⟨i,or_self_iff.mp h⟩)
    exact off_zero a hs u e
  · intro e
    constructor
    · funext p
      apply (readC_zero (a p.val.1 p.val.2)).mpr
      apply e
      by_contra! h
      exact (ne_of_lt p.property) (h.1.trans h.2.symm)
    · funext i
      exact (readD_zero (a i.val i.val) (diag_sa hs i.val)).mpr (e _ _ (.inl i.property))

lemma rect_read {B : Matrix ι κ M} (a : Supported L B) :
    (fun p : ι × κ => readC L (B p.1 p.2)) = 0 ↔ B = 0 := by
  constructor
  · intro h
    ext i j
    exact (readC_zero (a i j)).mp (congrFun h (i,j))
  · intro e
    funext p
    exact (readC_zero (a p.1 p.2)).mpr (by rw [e];rfl)

lemma single_read {B : Matrix (Fin 1) (Fin 1) M} (a : Supported L B) :
    readC L (B 0 0) = 0 ↔ B = 0 := by
  rw [readC_zero (a 0 0)]
  exact ⟨fun e => Matrix.ext fun i j => by fin_cases i; fin_cases j; exact e,
    fun e => by rw [e]; rfl⟩

lemma P₀_entry (fr : RealFrame m) (L : LocalModel m M) (i j : Fin n) :
    P₀ fr L i j = if i = lastCol fr ∧ j = lastCol fr then L.e else 0 := by
  by_cases hi : i = lastCol fr <;> by_cases hj : j = lastCol fr <;>
    simp [P₀,Matrix.mul_apply,j_apply,hi,hj,L.he.sa,L.he.sq]

lemma only_iff {B : Matrix (Fin n) (Fin n) M} (a : Supported L B) (fr : RealFrame m) :
    OnlyAt (lastCol fr) B ↔ B = P₀ fr L * B * P₀ fr L := by
  have e (i j : Fin n) : (P₀ fr L * B * P₀ fr L) i j =
      if i = lastCol fr ∧ j = lastCol fr then B (lastCol fr) (lastCol fr) else 0 := by
    by_cases hi : i = lastCol fr <;> by_cases hj : j = lastCol fr <;>
      simp [Matrix.mul_apply,P₀_entry,hi,hj,(a _ _).1,(a _ _).2]
  constructor
  · intro h
    ext i j
    rw [e]
    split
    · next t => rw [t.1,t.2]
    · next t => exact h i j (not_and_or.mp t)
  · intro h i j t
    rw [h,e,if_neg (fun r => t.elim (· r.1) (· r.2))]

variable {Y : Cols n k M} {P X : Block n M}
lemma comp_sa (Y : Cols n k M) (hx : Xᴴ = X) : (compX Y X)ᴴ = compX Y X := by
  simp only [compX,Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hx,Matrix.mul_assoc]
lemma comp_sup (c : ColorRows L Y P) (X : Block n M) : Supported L (compX Y X) :=
  sand_sup (row_sup c) (row_sup c) X

lemma comp_zero (c : ColorRows L Y P) : compX Y X = 0 ↔ P * X * P = 0 := by
  unfold compX
  constructor
  · intro h
    rw [← c.range_eq,Matrix.mul_assoc Y,← Matrix.mul_assoc,Matrix.mul_assoc Y,h,
      Matrix.mul_zero,Matrix.zero_mul]
  · intro h
    have e := congrArg (fun B : Block n M => Yᴴ * B * Y) h
    dsimp only at e
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,row_right c,Matrix.mul_assoc _ P,
      row_left c,Matrix.mul_zero,Matrix.zero_mul] at e
    exact e

lemma boundary_zero (c : ColorRows L Y P) : Yᴴ * L.Qb = 0 ↔ P * L.Qb = 0 := by
  constructor
  · intro h
    rw [← c.range_eq,Matrix.mul_assoc,h,Matrix.mul_zero]
  · intro h
    rw [← row_right c,Matrix.mul_assoc,h,Matrix.mul_zero]

lemma second_zero {Y : Cols n n M} (c : ColorRows L Y P) (fr : RealFrame m) :
    OnlyAt (lastCol fr) (compX Y X) ↔
      P * X * P = (Y*j_col fr L*(Y*j_col fr L)ᴴ) * X * (Y*j_col fr L*(Y*j_col fr L)ᴴ) := by
  rw [only_iff (comp_sup c X) fr]
  have z : Y*j_col fr L*(Y*j_col fr L)ᴴ = Y * P₀ fr L * Yᴴ := by
    simp only [P₀,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [z]
  have l : Yᴴ * (Y * P₀ fr L * Yᴴ) = P₀ fr L * Yᴴ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,c.gram]
    exact congrArg (fun B : Matrix (Fin n) (Fin n) M => B * Yᴴ) (P₀_piece fr L).left
  have r : Y * P₀ fr L * Yᴴ * Y = Y * P₀ fr L := by
    rw [Matrix.mul_assoc,c.gram,Matrix.mul_assoc]
    exact congrArg (fun B : Matrix (Fin n) (Fin n) M => Y * B) (P₀_piece fr L).right
  constructor
  · intro h
    have e := congrArg (fun B : Matrix (Fin n) (Fin n) M => Y * B * Yᴴ) h
    rw [← c.range_eq]
    simpa only [compX,Matrix.mul_assoc] using e
  · intro h
    have e := congrArg (fun B : Block n M => Yᴴ * B * Y) h
    dsimp only at e
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,row_right c,Matrix.mul_assoc _ P,row_left c,
      ← Matrix.mul_assoc Yᴴ,← Matrix.mul_assoc Yᴴ,l,Matrix.mul_assoc _ (Y * P₀ fr L * Yᴴ),r] at e
    simpa only [compX,Matrix.mul_assoc] using e
end Readings


theorem eqMap_zero_iff (a : MovingRows fr L α β s Ω) (z : Automatic fr L α β s Ω h)
    (hs : star s = s) (hh : star h = h) :
    eqMap fr L α β s Ω h = 0 ↔
    Pi1mov fr L α Ω * L.Qb = 0 ∧
    (p_col L)ᴴ * Pi2mov fr L α β s Ω * q_col L = 0 ∧
    Pi1mov fr L α Ω * L.Xmat s h * Pi1mov fr L α Ω = 0 ∧
    Pi2mov fr L α β s Ω * L.Xmat s h * Pi2mov fr L α β s Ω =
      Zmov fr L α β s Ω h * L.Xmat s h * Zmov fr L α β s Ω h ∧
    OnlyAt (Fin.last 4) (compX (Nmov fr L α β s Ω) (L.Xmat s h)) := by
  have hx := L.Xmat_sa hs hh
  unfold eqMap
  simp only [Prod.mk_eq_zero]
  rw [rect_read ((row_sup a.first).adj.mul (Q_sup L)),boundary_zero a.first,
    single_read (sand_sup (p_sup L) (q_sup L) _),
    full_read (comp_sup a.first _) (comp_sa _ hx),comp_zero a.first,
    kept_read (comp_sup z.Y _) (comp_sa _ hx),
    kept_read (comp_sup a.third _) (comp_sa _ hx),second_zero z.Y]
  rfl

lemma p_base (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :
    (p_col L)ᴴ * Pi2 fr L α β s = 0 := by
  ext i j
  cases j <;> simp [Matrix.mul_apply,p_col,Pi2,Fintype.sum_sum_type]

include base in
theorem eqMap_zero (hc : 0 < C_R) : eqMap fr L α β s 0 0 = 0 := by
  have a := moving_rows base (Ω := 0) (SkewBlock L).zero_mem
  have b := stable base hc (Wmov_corner a 0) (by
    rw [Wmov_zero,sub_self]
    change ‖(0 : CStarMatrix (Out n) (Fin n) M)‖ < (8*C_R)⁻¹
    rw [norm_zero]
    positivity)
  have z := automatic_zero a b
  have c := base.base.colors
  obtain ⟨p,q,r⟩ := projections_zero base
  have t := (comp_zero a.third (X := L.Xmat s 0)).mpr (by rw [r,c.zero3])
  have g := z.sub
  rw [q] at g
  rw [eqMap_zero_iff a z base.base.input.s_sa (star_zero _),p,q,p_base,Matrix.zero_mul,t]
  refine ⟨c.exit_first,rfl,c.zero1,?_,fun _ _ _ => rfl⟩
  have e := congrArg (fun B : Block n M => Zmov fr L α β s 0 0 * B * Zmov fr L α β s 0 0) c.zero2
  dsimp only at e
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,g.right,Matrix.mul_assoc _ (Pi2 fr L α β s),
    g.left,Matrix.mul_zero,Matrix.zero_mul] at e
  exact c.zero2.trans e.symm

/-! Uniform perturbation estimates. -/
lemma op_fromRows [Fintype ι] [Fintype κ] [Fintype τ] (A : Matrix ι τ M) (B : Matrix κ τ M) :
    opNorm (fromRows A B) ≤ opNorm A + opNorm B := by
  have e : (fromRows A B)ᴴ * fromRows A B = Aᴴ*A + Bᴴ*B := by
    ext i j
    simp [Matrix.mul_apply,Fintype.sum_sum_type]
  have t := op_sq (fromRows A B)ᴴ
  rw [op_star,Matrix.conjTranspose_conjTranspose,e] at t
  have u := t.trans ((op_add _ _).trans (add_le_add (op_mul _ _) (op_mul _ _)))
  rw [op_star,op_star] at u
  nlinarith [op_nonneg A,op_nonneg B,mul_nonneg (op_nonneg A) (op_nonneg B)]

lemma add_bound [Fintype ι] [Fintype κ] {A B : Matrix ι κ M} {x y : ℝ}
    (ha : opNorm A ≤ x) (hb : opNorm B ≤ y) : opNorm (A+B) ≤ x+y :=
  (op_add A B).trans (add_le_add ha hb)

lemma U_bound (ho : opNorm Ω ≤ 1) : opNorm (U Ω - 1) ≤ Real.exp 1 * opNorm Ω := by
  have k := (U15.expOp_bounds (M := CStarMatrix (Idx n) (Idx n) M) 1).lip
    (ofMatrix Ω) ho 0 (by simp [U15.disk])
  unfold U15.expOp at k
  rw [NormedSpace.exp_eq_exp ℝ ℂ (CStarMatrix (Idx n) (Idx n) M),NormedSpace.exp_zero,sub_zero] at k
  exact k

lemma moved_norm {d : ℕ} {Y : Cols n d M} {P : Block n M} (c : ColorRows L Y P)
    (ho : opNorm Ω ≤ 1) : opNorm (U Ω * Y - Y) ≤ Real.exp 1 * opNorm Ω := by
  have t := mul_bound (U_bound ho) (row_norm c)
  rw [Matrix.sub_mul,Matrix.one_mul,mul_one] at t
  exact t

lemma Q_norm (L : LocalModel m M) : opNorm L.Qb ≤ 1 := by
  have t := op_sq L.Qbᴴ
  rw [op_star,Matrix.conjTranspose_conjTranspose,L.Qb_gram] at t
  have h : opNorm (diagonal (fun _ : Fin 2 => L.e)) ≤ 1 := op_proj (unit_proj L (Fin 2))
  nlinarith

def entryBound (m : DiagModel n) := 1 + ∑ i, ‖m.δ i‖
def modelBound (m : DiagModel n) := (Fintype.card (Idx n) : ℝ)^2 * entryBound m
lemma entry_one (m : DiagModel n) : 1 ≤ entryBound m :=
  le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => norm_nonneg _)
lemma op_entries [Fintype ι] (A : Matrix ι ι M) {b : ℝ} (e : ∀ i j, ‖A i j‖ ≤ b) :
    opNorm A ≤ (Fintype.card ι : ℝ)^2 * b := by
  apply (opNorm_le_sum A).trans
  apply (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => e i j).trans
  simp [sq,mul_assoc]

lemma X_bound (hs : L.Input s h) : opNorm (L.Xmat s 0) ≤ modelBound m := by
  have hp : 0 ≤ s := by obtain ⟨z,hz⟩ := hs.nonneg; rw [hz]; exact star_mul_self_nonneg _
  have hc : s ≤ L.e := by
    obtain ⟨z,hz⟩ := hs.contract
    rw [← sub_nonneg,hz]
    exact star_mul_self_nonneg _
  have he := proj_norm L.he
  have ep : 0 ≤ L.e := by simpa only [L.he.sa,L.he.sq] using star_mul_self_nonneg L.e
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr
    (hc.trans ((CStarAlgebra.norm_le_one_iff_of_nonneg _ ep).mp he))
  have nz := zero_le_one.trans (entry_one m)
  have d (i j : Row n) : ‖L.D_s s i j‖ ≤ entryBound m := by
    rw [LocalModel.D_s,Matrix.diagonal_apply]
    split
    · cases i using Fin.cases with
      | zero => simpa using hn.trans (entry_one m)
      | succ i =>
        rw [Fin.cons_succ,norm_smul]
        exact (mul_le_of_le_one_right (norm_nonneg _) he).trans
          ((Finset.single_le_sum (f := fun i => ‖m.δ i‖) (fun _ _ => norm_nonneg _)
            (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))
    · simpa using nz
  have z : (Fin.cons (0 : M) (fun _ : Fin n => 0) : Row n → M) = 0 := by
    funext i
    cases i using Fin.cases <;> simp
  apply op_entries
  rintro (i|i) (j|j) <;> simp [LocalModel.Xmat,z,d,nz,Matrix.diagonal_apply]

lemma X_diff (L : LocalModel m M) (s h : M) :
    opNorm (L.Xmat s h - L.Xmat s 0) ≤ modelBound m * ‖h‖ := by
  unfold modelBound
  rw [mul_assoc]
  apply op_entries
  have t := le_mul_of_one_le_left (norm_nonneg h) (entry_one m)
  have z := (norm_nonneg h).trans t
  rintro (i|i) (j|j) <;> simp [LocalModel.Xmat,Matrix.diagonal_apply,z]
  by_cases e : i = j
  · subst j
    cases i using Fin.cases <;> simp [t,z]
  · simp [e,z]


lemma adj_bound [Fintype ι] [Fintype κ] {A : Matrix ι κ M} {b : ℝ}
    (e : opNorm A ≤ b) : opNorm Aᴴ ≤ b := (op_star _).trans_le e

lemma stack_bound [Fintype ι] [Fintype κ] [Fintype τ]
    {A B : Matrix ι τ M} {C D : Matrix κ τ M} {a b : ℝ}
    (u : opNorm (A-B) ≤ a) (v : opNorm (C-D) ≤ b) :
    opNorm (fromRows A C - fromRows B D) ≤ a+b := by
  have e : fromRows A C - fromRows B D = fromRows (A-B) (C-D) := by
    ext i j
    cases i <;> rfl
  rw [e]
  exact (op_fromRows _ _).trans (add_le_add u v)

lemma triple_diff [Fintype ι] [Fintype κ] [Fintype τ]
    {A B : Matrix τ ι M} {C D : Matrix τ κ M} {X Y : Matrix τ τ M}
    {b t r : ℝ} (ha : opNorm A ≤ 1) (hc : opNorm C ≤ 1) (hb : opNorm B ≤ 1)
    (hx : opNorm Y ≤ b) (dx : opNorm (X-Y) ≤ r)
    (da : opNorm (A-B) ≤ t) (dc : opNorm (C-D) ≤ t) :
    opNorm (Aᴴ*X*C - Bᴴ*Y*D) ≤ r + t*b + b*t := by
  classical
  have e : Aᴴ*X*C - Bᴴ*Y*D = Aᴴ*(X-Y)*C + (A-B)ᴴ*Y*C + Bᴴ*Y*(C-D) := by
    rw [Matrix.conjTranspose_sub,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
      Matrix.sub_mul,Matrix.mul_sub]
    abel
  rw [e]
  simpa only [one_mul,mul_one] using add_bound
    (add_bound (mul_bound (mul_bound (adj_bound ha) dx) hc)
      (mul_bound (mul_bound (adj_bound da) hx) hc))
    (mul_bound (mul_bound (adj_bound hb) hx) dc)

def rate (B : ℝ) := (2*B+1)*Real.exp 1

include base in
theorem W_bound (h : M) (a : MovingRows fr L α β s Ω) (ho : opNorm Ω ≤ 1)
    {B : ℝ} (hb : modelBound m ≤ B) :
    opNorm (Wmov fr L α β s Ω h - W₀ fr L α β s) ≤ rate B * opNorm Ω + B*‖h‖ := by
  have d : opNorm (Mmov fr L α β s Ω - M₀ fr L α β s) ≤ Real.exp 1 * opNorm Ω :=
    moved_norm base.second ho
  have u := triple_diff (row_norm a.first) (row_norm a.second) (row_norm base.first)
    ((X_bound base.base.input).trans hb)
    ((X_diff L s h).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
    (moved_norm base.first ho) d
  have v := mul_bound (adj_bound (Q_norm L)) d
  rw [Matrix.mul_sub,one_mul] at v
  apply (stack_bound u v).trans
  unfold rate
  exact le_of_eq (by ring)

include base in
/-- Enlarging an upper bound preserves all the L18 data. -/
theorem enlarge {B : ℝ} (hb : C_W ≤ B) :
    MovingBase fr L α β s c₀ C₀ B C_inv C_R :=
  {base with normW := base.normW.trans hb}

def radiusΩ (B C_R : ℝ) := min 1 (δ_W C_R / 2 / rate B)
def radiusH (B C_R : ℝ) := δ_W C_R / 2 / B

lemma radii_pos {B : ℝ} (hb : 0 < B) (hc : 0 < C_R) :
    0 < radiusΩ B C_R ∧ 0 < radiusH B C_R := by
  unfold radiusΩ radiusH δ_W rate
  constructor <;> positivity

include base in
lemma W_small {B : ℝ} (hb : 0 < B) (hb' : modelBound m ≤ B)
    (a : MovingRows fr L α β s Ω) (ho : opNorm Ω < radiusΩ B C_R)
    (hh : ‖h‖ < radiusH B C_R) :
    opNorm (Wmov fr L α β s Ω h - W₀ fr L α β s) < δ_W C_R := by
  obtain ⟨ho,hk⟩ := lt_min_iff.mp ho
  have t : 0 < rate B := by unfold rate; positivity
  rw [lt_div_iff₀ t] at hk
  rw [radiusH,lt_div_iff₀ hb] at hh
  exact (W_bound base h a ho.le hb').trans_lt (by linarith)

structure SolutionData (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (C_R : ℝ) (Ω : Block n M) (h : M) : Prop where
  input : L.Input s h
  rows : MovingRows fr L α β s Ω
  small : opNorm (Wmov fr L α β s Ω h - W₀ fr L α β s) < δ_W C_R
  stability : Stable fr L α β s C_R (Wmov fr L α β s Ω h)
  automatic : Automatic fr L α β s Ω h
  Vbase : Vmov fr L α β s 0 0 = 1
  origin : eqMap fr L α β s 0 0 = 0
  equations : eqMap fr L α β s Ω h = 0 ↔
    Pi1mov fr L α Ω * L.Qb = 0 ∧
    (p_col L)ᴴ * Pi2mov fr L α β s Ω * q_col L = 0 ∧
    Pi1mov fr L α Ω * L.Xmat s h * Pi1mov fr L α Ω = 0 ∧
    Pi2mov fr L α β s Ω * L.Xmat s h * Pi2mov fr L α β s Ω =
      Zmov fr L α β s Ω h * L.Xmat s h * Zmov fr L α β s Ω h ∧
    OnlyAt (Fin.last 4) (compX (Nmov fr L α β s Ω) (L.Xmat s h))

include base in
theorem on_ball {B : ℝ} (hb : 0 < B) (hb' : modelBound m ≤ B) (hc : 0 < C_R)
    (ha : ofMatrix Ω ∈ SkewBlock L) (ho : opNorm Ω < radiusΩ B C_R)
    (he : InCorner L.e h) (hs : star h = h) (hh : ‖h‖ < radiusH B C_R) :
    SolutionData fr L α β s C_R Ω h := by
  have a := moving_rows base ha
  have e := W_small base hb hb' a ho hh
  have b := stable base hc (Wmov_corner a h) e
  have z := automatic_zero a b
  have i := base.base.input
  exact ⟨⟨i.s_corner,he,i.s_sa,hs,i.nonneg,i.contract⟩,a,e,b,z,Vmov_zero base hc,
    eqMap_zero base hc,eqMap_zero_iff a z i.s_sa hs⟩

/-- The radii are functions of two scalar bounds. The same pair works in every
algebra, for every model covered by the chosen upper bound. -/
theorem uniform_radii (hw : 0 < C_W) (hc : 0 < C_R) :
    ∃ rΩ rh : ℝ, 0 < rΩ ∧ 0 < rh ∧
    ∀ {k : ℕ} {d : DiagModel k} {f : RealFrame d} {A : Type u} [CStarAlgebra A]
      {K : LocalModel d A} {a b : ℝ} {x : A} {l D I : ℝ},
      modelBound d ≤ C_W → MovingBase f K a b x l D C_W I C_R →
      ∀ (T : Block k A) (y : A), ofMatrix T ∈ SkewBlock K → opNorm T < rΩ →
        InCorner K.e y → star y = y → ‖y‖ < rh → SolutionData f K a b x C_R T y := by
  obtain ⟨p,q⟩ := radii_pos hw hc
  exact ⟨_,_,p,q,fun h b _ _ => on_ball b hw h hc⟩

/-- For arbitrary constants from L18 take the common upper bound before choosing
the radii. No bound on the entries of the diagonal model is implicit in L14. -/
theorem result (m : DiagModel n) (hw : 0 < C_W) (hc : 0 < C_R) :
    ∃ B rΩ rh : ℝ, B = max C_W (modelBound m) ∧
    rΩ = radiusΩ B C_R ∧ rh = radiusH B C_R ∧ 0 < rΩ ∧ 0 < rh ∧
    ∀ {f : RealFrame m} {A : Type u} [CStarAlgebra A] {K : LocalModel m A}
      {a b : ℝ} {x : A} {l D I : ℝ},
      MovingBase f K a b x l D C_W I C_R →
      MovingBase f K a b x l D B I C_R ∧ eqMap f K a b x 0 0 = 0 ∧
      ∀ (T : Block n A) (y : A), ofMatrix T ∈ SkewBlock K → opNorm T < rΩ →
        InCorner K.e y → star y = y → ‖y‖ < rh → SolutionData f K a b x C_R T y := by
  have hp := hw.trans_le (le_max_left C_W (modelBound m))
  obtain ⟨p,q⟩ := radii_pos hp hc
  refine ⟨_,_,_,rfl,rfl,rfl,p,q,?_⟩
  intro f A _ K a b x l D I g
  exact ⟨enlarge g (le_max_left _ _),eqMap_zero g hc,
    fun _ _ => on_ball g hp (le_max_right _ _) hc⟩


/-- Direct link from L18. All constants, including the common bound C_W,
are fixed before introducing the corner algebra and the positive contraction. -/
theorem from_L18 (fr : RealFrame m) (hB : CondB fr) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ a b : ℝ, 0 < a → a < δ → 0 < b → b < δ →
    ∃ l D W I R : ℝ, ScalarBase fr a b l D ∧ 0 < l ∧ l ≤ D ∧
      0 < W ∧ 0 < I ∧ 0 < R ∧ modelBound m ≤ W ∧
      0 < radiusΩ W R ∧ 0 < radiusH W R ∧
      ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (x y : A), K.Input x y →
        MovingBase fr K a b x l D W I R ∧ eqMap fr K a b x 0 0 = 0 ∧
        ∀ T : Block n A, ofMatrix T ∈ SkewBlock K → opNorm T < radiusΩ W R →
          ‖y‖ < radiusH W R → SolutionData fr K a b x R T y := by
  obtain ⟨_,δ,p,q,g⟩ := L18.result.{u} fr hB
  refine ⟨δ,p,q,?_⟩
  intro a b ha ha' hb hb'
  obtain ⟨l,D,W,I,R,t,hl,hd,hw,hi,hr,f⟩ := g a b ha ha' hb hb'
  have hW := hw.trans_le (le_max_left W (modelBound m))
  obtain ⟨p₁,p₂⟩ := radii_pos hW hr
  refine ⟨l,D,_,I,R,t,hl,hd,hW,hi,hr,le_max_right _ _,p₁,p₂,?_⟩
  intro A _ K x y h
  have c := enlarge (f K x y h) (le_max_left _ (modelBound m))
  exact ⟨c,eqMap_zero c hr,fun _ e o =>
    on_ball c hW (le_max_right _ _) hr e o h.h_corner h.h_sa⟩

/-- The fourth block is the transported second compression. -/
theorem second_coordinates (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ)
    (s : M) (Ω : Block n M) (h : M) :
    compX (Ymov fr L α β s Ω h) (L.Xmat s h) =
      (Vmov fr L α β s Ω h)ᴴ * compX (Mmov fr L α β s Ω) (L.Xmat s h) *
        Vmov fr L α β s Ω h := by
  simp only [Ymov,compX,Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Restriction to the real Banach spaces used in the differential problem. -/
def realEquations (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (h : CornerSA L) (T : SkewBlock L) : RealTarget fr L :=
  eqMap fr L α β s (ofMatrix.symm T.val) h.val

theorem real_spaces (fr : RealFrame m) (L : LocalModel m M) :
    Nonempty (NormedSpace ℝ (SkewBlock L)) ∧ CompleteSpace (SkewBlock L) ∧
    Nonempty (NormedSpace ℝ (RealTarget fr L)) ∧ CompleteSpace (RealTarget fr L) ∧
    CompleteSpace (CornerSA L) :=
  ⟨⟨inferInstance⟩,skew_complete L,⟨inferInstance⟩,target_complete fr L,
    (sa_closed L).completeSpace_coe⟩

end
end Compression.Work.L19
