import Approved
import Nodes.L19

open Compression Compression.Book Compression.Library
open scoped Matrix
open Matrix (fromRows fromBlocks fromCols)
open CStarMatrix (ofMatrix)
namespace Compression.Work.L20
open L14 L17 L18 L19
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option linter.unusedSectionVars false
universe u
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
variable {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s : M}
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)

abbrev Sq (n : ℕ) (M : Type u) := Matrix (Row n) (Row n) M
def mat (A : CStarMatrix ι κ M) := ofMatrix.symm A
lemma co : Continuous (mat : CStarMatrix ι κ M → Matrix ι κ M) := continuous_id
lemma ci : Continuous (fun A : Matrix ι κ M => ofMatrix A) := continuous_id

def supportedSpace (L : LocalModel m M) (ι κ : Type) [Fintype ι] [Fintype κ] :
    Submodule ℝ (CStarMatrix ι κ M) where
  carrier := {A | Supported L (mat A)}
  zero_mem' := fun _ _ => (CornerElem L).zero_mem
  add_mem' := fun {_ _} ha hb i j => (CornerElem L).add_mem (ha i j) (hb i j)
  smul_mem' := fun t _ ha i j => (CornerElem L).smul_mem t (ha i j)

lemma supported_closed (L : LocalModel m M) :
    IsClosed (supportedSpace L ι κ : Set (CStarMatrix ι κ M)) := by
  change IsClosed {x : CStarMatrix ι κ M | ∀ i j, mat x i j ∈ CornerElem L}
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    (corner_closed L).preimage (co.matrix_elem i j)

abbrev RowMat (L : LocalModel m M) := ↥(supportedSpace L (Row n) (Row n))
theorem row_complete (L : LocalModel m M) : CompleteSpace (RowMat L) :=
  (supported_closed L).completeSpace_coe

def Ω_off (V : Sq n M) : Block n M := fromBlocks 0 (-V) Vᴴ 0

theorem off_mem {V : Sq n M} (hv : Supported L V) : ofMatrix (Ω_off V) ∈ SkewBlock L := by
  rw [mem_skew]
  constructor
  · rintro (i|i) (j|j)
    · exact (CornerElem L).zero_mem
    · exact (CornerElem L).neg_mem (hv i j)
    · exact hv.adj i j
    · exact (CornerElem L).zero_mem
  · simp [Ω_off, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_neg]

def Ω_offCLM (L : LocalModel m M) : RowMat L →L[ℝ] SkewBlock L where
  toFun V := ⟨ofMatrix (Ω_off (mat V.val)),off_mem V.property⟩
  map_add' x y := by
    apply Subtype.ext
    change Ω_off (mat x.val + mat y.val) = Ω_off (mat x.val) + Ω_off (mat y.val)
    simp [Ω_off,Matrix.fromBlocks_add,neg_add,add_comm]
  map_smul' t x := by
    apply Subtype.ext
    change Ω_off (t • mat x.val) = t • Ω_off (mat x.val)
    ext (i|i) (j|j) <;> simp [Ω_off, star_smul]
  cont := by
    apply Continuous.subtype_mk
    apply ci.comp
    have h : Continuous (fun x : RowMat L => mat x.val) := co.comp continuous_subtype_val
    apply continuous_matrix
    rintro (i|i) (j|j)
    · exact continuous_const
    · exact (h.matrix_elem _ _).neg
    · exact (h.matrix_elem _ _).star
    · exact continuous_const

lemma X_zero (L : LocalModel m M) (s : M) :
    L.Xmat s 0 = fromBlocks 0 (L.D_s s) (L.D_s s) 0 := by
  have e : (Fin.cons (0 : M) (fun _ : Fin n => 0) : Row n → M) = fun _ => 0 := by
    funext i
    cases i using Fin.cases <;> simp
  rw [LocalModel.Xmat,e,Matrix.diagonal_zero]

theorem commutator_offdiag (L : LocalModel m M) (s : M) (V : Sq n M) :
    L.Xmat s 0 * Ω_off V - Ω_off V * L.Xmat s 0 =
      fromBlocks (V * L.D_s s + L.D_s s * Vᴴ) 0 0 (-(L.D_s s * V + Vᴴ * L.D_s s)) := by
  simp [X_zero, Ω_off, Matrix.fromBlocks_multiply, sub_eq_add_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add, add_comm]

variable (fr L α β s)
def L0_up := (L0ℝ fr α).map (· • L.e)
def M0_low := ev L s (M0ℝ fr α β)
def ζ_row := ev L s (fun t => col1 (zℝ fr α β t))
def Zstar := ζ_row fr L α β s * (ζ_row fr L α β s)ᴴ
def Pi := Irow L - Gstar fr L α β s
def Qb_row := Matrix.of fun i j => L.Qb (.inr i) j
def p_row := Matrix.of fun i j => p_col L (.inl i) j
def q_row := Matrix.of fun i j => L19.q_col L (.inr i) j
lemma qb_eq : L.Qb = fromRows 0 (Qb_row L) := by ext (i|i) j <;> rfl
lemma pc_eq : p_col L = fromRows (p_row L) 0 := by ext (i|i) j <;> simp [p_row,p_col]
lemma qc_eq : L19.q_col L = fromRows 0 (q_row L) := by ext (i|i) j <;> rfl

theorem first_rect (V : Sq n M) :
    -(L₀ fr L α)ᴴ * Ω_off V * L.Qb = (L0_up fr L α)ᴴ * V * Qb_row L := by
  rw [qb_eq]
  simp [L₀,L0_up,Ω_off,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows]

theorem second_rect (V : Sq n M) :
    (p_col L)ᴴ * (Ω_off V * Pi2 fr L α β s - Pi2 fr L α β s * Ω_off V) * L19.q_col L =
      -((p_row L)ᴴ * V * Pi fr L α β s * q_row L) := by
  rw [pc_eq,qc_eq]
  simp [Ω_off,Pi2,Pi,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromBlocks_multiply,Matrix.mul_sub,Matrix.sub_mul,Matrix.fromCols_mul_fromBlocks,
    Matrix.fromCols_mul_fromRows,Matrix.mul_assoc, Matrix.fromBlocks_mul_fromRows]
variable {fr L α β s}


def cut (Y : Matrix ι κ M) (D : Matrix ι ι M) := Yᴴ * D * Y
def put (Y : Matrix ι κ M) (A : Matrix κ κ M) := Y * A * Yᴴ
def box (R D : Matrix ι ι M) := R * D * R

lemma cut_sa (Y : Matrix ι κ M) {D : Matrix ι ι M} (h : Dᴴ = D) :
    (cut Y D)ᴴ = cut Y D := by simp [cut,Matrix.mul_assoc,h]
lemma put_sa (Y : Matrix ι κ M) {D : Matrix κ κ M} (h : Dᴴ = D) :
    (put Y D)ᴴ = put Y D := by simp [put,Matrix.mul_assoc,h]
lemma box_sa [DecidableEq ι] {R D : Matrix ι ι M} (r : Projection R) (h : Dᴴ = D) :
    (box R D)ᴴ = box R D := by
  have e : Rᴴ = R := r.sa
  simp [box,Matrix.mul_assoc,e,h]
lemma ends {δ : Type} [Fintype δ] {Y : Matrix ι κ M} {Z : Matrix τ δ M} (y : Supported L Y)
    (z : Supported L Z) (D : Matrix κ τ M) : Supported L (Y * D * Z) := by
  classical
  apply Supported.of_eq
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc,y.left]
  · rw [Matrix.mul_assoc _ Z,z.right]
lemma sup_add {A B : Matrix ι κ M} (a : Supported L A) (b : Supported L B) :
    Supported L (A+B) := fun i j => (CornerElem L).add_mem (a i j) (b i j)
lemma sup_sub {A B : Matrix ι κ M} (a : Supported L A) (b : Supported L B) :
    Supported L (A-B) := fun i j => (CornerElem L).sub_mem (a i j) (b i j)

structure Frame (L : LocalModel m M) {k : ℕ} (Y : Matrix (Row n) (Fin k) M)
    (R : Sq n M) : Prop where
  sup : Supported L Y
  gram : Yᴴ * Y = unitE L (Fin k)
  ran : Y * Yᴴ = R

namespace Frame
variable {k : ℕ} {Y : Matrix (Row n) (Fin k) M} {R : Sq n M} (f : Frame L Y R)
include f
lemma left : R * Y = Y := by rw [← f.ran,Matrix.mul_assoc,f.gram,f.sup.right]
lemma right : Yᴴ * R = Yᴴ := by rw [← f.ran,← Matrix.mul_assoc,f.gram,f.sup.adj.left]
lemma rs : Supported L R := f.ran ▸ f.sup.mul f.sup.adj
lemma proj : Projection R := by
  constructor
  · exact (congrArg (fun B => R * B) f.ran.symm).trans (by rw [← Matrix.mul_assoc,f.left,f.ran])
  · rw [← f.ran,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]
lemma bound : opNorm Y ≤ 1 := by
  have h := op_sq Y
  rw [f.ran] at h
  nlinarith [op_proj f.proj]
lemma push (D : Sq n M) : put Y (cut Y D) = box R D := by
  simp only [put,cut,box,← f.ran,Matrix.mul_assoc]
lemma pull {A : Matrix (Fin k) (Fin k) M} (a : Supported L A) :
    cut Y (put Y A) = A := by
  rw [cut,put,← Matrix.mul_assoc,← Matrix.mul_assoc,f.gram,a.left,
    Matrix.mul_assoc,f.gram,a.right]
lemma invariant (D : Sq n M) : cut Y (box R D) = cut Y D := by
  rw [cut,box,← Matrix.mul_assoc,← Matrix.mul_assoc,f.right,Matrix.mul_assoc,f.left,cut]
lemma kill {T : Sq n M} (rt : R*T = 0) (D : Sq n M) : cut Y (box T D) = 0 := by
  have h : Yᴴ * T = 0 := by rw [← f.right, Matrix.mul_assoc,rt,Matrix.mul_zero]
  rw [cut,box,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
end Frame

local notation "J" => L0_up fr L α
local notation "K" => M0_low fr L α β s
local notation "F" => Fstar fr L α
local notation "g" => gOp fr L α β s
local notation "z" => ζ_row fr L α β s
local notation "Z" => Zstar fr L α β s
local notation "E" => P fr L α
local notation "H" => (Irow L - P fr L α)
local notation "T" => Pi fr L α β s

include base in
lemma firstFrame : Frame L J H := by
  have h := base.first.gram
  have r := base.first.range_eq
  simp only [L₀,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows,Matrix.fromRows_mul_fromCols,Matrix.conjTranspose_zero,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,Pi1,Matrix.fromBlocks_inj] at h r
  exact ⟨fun i j => base.first.corner (.inl i) j,h,r.1⟩

include base in
lemma secondFrame : Frame L K T := by
  have h := base.second.gram
  have r := base.second.range_eq
  simp only [M₀,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows,Matrix.fromRows_mul_fromCols,Matrix.conjTranspose_zero,
    Matrix.mul_zero,Matrix.zero_mul,zero_add,Pi2,Matrix.fromBlocks_inj] at h r
  exact ⟨fun i j => base.second.corner (.inr i) j,h,r.2.2.2⟩

include base in
lemma topFrame : Frame L F E := ⟨Fstar_corner fr L α,base.base.upperGram,rfl⟩
include base in
lemma gFrame : Frame L g (Gstar fr L α β s) :=
  ⟨gOp_corner fr base.base.input α β,base.base.lowerGram,rfl⟩
include base in
lemma zFrame : Frame L z Z := by
  have h := base.residual.gram
  simp only [ζ,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromRows,Matrix.conjTranspose_zero,Matrix.zero_mul,zero_add] at h
  exact ⟨fun i j => base.residual.corner (.inr i) j,h,rfl⟩

include base in
lemma z_last : z = K * j_col fr L := by
  have h := base.last
  rw [ζ,M₀,Matrix.fromRows_mul] at h
  exact (Matrix.fromRows_inj h).2

include base in
lemma Tz : T * z = z := by rw [z_last base,← Matrix.mul_assoc,(secondFrame base).left]
include base in
lemma zT : zᴴ * T = zᴴ := by rw [z_last base,Matrix.conjTranspose_mul,Matrix.mul_assoc,(secondFrame base).right]
include base in
lemma TZ : T * Z = Z := by rw [Zstar,← Matrix.mul_assoc,Tz base]
include base in
lemma ZT : Z * T = Z := by rw [Zstar,Matrix.mul_assoc,zT base]
include base in
lemma EH : E * H = 0 := by rw [Matrix.mul_sub,base.base.upperPiece.right,base.base.upperPiece.proj.sq,sub_self]
include base in
lemma HE : H * E = 0 := by rw [Matrix.sub_mul,base.base.upperPiece.left,base.base.upperPiece.proj.sq,sub_self]

def PU (fr : RealFrame m) (L : LocalModel m M) (α : ℝ) (D : Sq n M) :=
  box (P fr L α) D + box (Irow L - P fr L α) D
def PL (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) (D : Sq n M) :=
  box (Pi fr L α β s) D - box (Zstar fr L α β s) D

local notation "up" => PU fr L α
local notation "lo" => PL fr L α β s
section
include base
lemma PU_sup (D : Sq n M) : Supported L (up D) :=
  sup_add (ends (topFrame base).rs (topFrame base).rs D)
    (ends (firstFrame base).rs (firstFrame base).rs D)
lemma PL_sup (D : Sq n M) : Supported L (lo D) :=
  sup_sub (ends (secondFrame base).rs (secondFrame base).rs D)
    (ends (zFrame base).rs (zFrame base).rs D)
lemma PU_sa {D : Sq n M} (d : Dᴴ = D) : (up D)ᴴ = up D := by
  rw [PU,Matrix.conjTranspose_add,box_sa (topFrame base).proj d,box_sa (firstFrame base).proj d]
lemma PL_sa {D : Sq n M} (d : Dᴴ = D) : (lo D)ᴴ = lo D := by
  rw [PL,Matrix.conjTranspose_sub,box_sa (secondFrame base).proj d,box_sa (zFrame base).proj d]
lemma cut_J (D : Sq n M) : cut J (up D) = cut J D := by
  have f := firstFrame base
  rw [PU,cut,Matrix.mul_add,Matrix.add_mul,← cut,← cut,f.kill (HE base),zero_add,f.invariant]
lemma cut_F (D : Sq n M) : cut F (up D) = cut F D := by
  have f := topFrame base
  rw [PU,cut,Matrix.mul_add,Matrix.add_mul,← cut,← cut,f.kill (EH base),add_zero,f.invariant]
lemma PU_idem (D : Sq n M) : up (up D) = up D := by
  change box E (up D) + box H (up D) = _
  rw [← (topFrame base).push,← (firstFrame base).push,cut_J base,cut_F base,
    (topFrame base).push,(firstFrame base).push,PU]
lemma PL_box (D : Sq n M) : box T (lo D) = lo D := by
  simp only [PL,box,Matrix.mul_sub,Matrix.sub_mul,← Matrix.mul_assoc,
    (secondFrame base).proj.sq,TZ base]
  simp only [Matrix.mul_assoc,(secondFrame base).proj.sq,ZT base]
lemma PL_z (D : Sq n M) : cut z (lo D) = 0 := by
  rw [PL,cut,Matrix.mul_sub,Matrix.sub_mul,← cut,← cut,(zFrame base).invariant,
    cut,box,← Matrix.mul_assoc,← Matrix.mul_assoc,zT base,Matrix.mul_assoc,Tz base,cut,sub_self]
lemma PL_idem (D : Sq n M) : lo (lo D) = lo D := by
  change box T (lo D) - box Z (lo D) = _
  rw [PL_box base,← (zFrame base).push,PL_z base,put,Matrix.mul_zero,Matrix.zero_mul,sub_zero]
end


def PUclm (fr : RealFrame m) (L : LocalModel m M) (α : ℝ) :
    CStarMatrix (Row n) (Row n) M →L[ℝ] CStarMatrix (Row n) (Row n) M where
  toFun x := ofMatrix (PU fr L α (mat x))
  map_add' x y := by
    apply ofMatrix.symm.injective
    change PU fr L α (mat x + mat y) = PU fr L α (mat x) + PU fr L α (mat y)
    simp only [PU,box,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' t x := by
    apply ofMatrix.symm.injective
    change PU fr L α (t • mat x) = t • PU fr L α (mat x)
    simp [PU,box,Matrix.mul_smul,Matrix.smul_mul,smul_add]
  cont := ci.comp (((continuous_const.matrix_mul co).matrix_mul continuous_const).add
    ((continuous_const.matrix_mul co).matrix_mul continuous_const))

def PLclm (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :
    CStarMatrix (Row n) (Row n) M →L[ℝ] CStarMatrix (Row n) (Row n) M where
  toFun x := ofMatrix (PL fr L α β s (mat x))
  map_add' x y := by
    apply ofMatrix.symm.injective
    change PL fr L α β s (mat x + mat y) = PL fr L α β s (mat x) + PL fr L α β s (mat y)
    simp only [PL,box,Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' t x := by
    apply ofMatrix.symm.injective
    change PL fr L α β s (t • mat x) = t • PL fr L α β s (mat x)
    simp [PL,box,Matrix.mul_smul,Matrix.smul_mul,smul_sub]
  cont := ci.comp (((continuous_const.matrix_mul co).matrix_mul continuous_const).sub
    ((continuous_const.matrix_mul co).matrix_mul continuous_const))

def SpaceA (fr : RealFrame m) (L : LocalModel m M) (α : ℝ) :
    Submodule ℝ (CStarMatrix (Row n) (Row n) M) where
  carrier := {x | Supported L (mat x) ∧ (mat x)ᴴ = mat x ∧ mat x * P fr L α = P fr L α * mat x}
  zero_mem' := by simp [mat, Supported,InCorner,show ofMatrix.symm (0 : CStarMatrix (Row n) (Row n) M) = 0 from rfl]
  add_mem' := by
    rintro x y ⟨a,b,c⟩ ⟨d,e,f⟩
    refine ⟨sup_add a d,?_,?_⟩ <;>
      simp only [show mat (x+y) = mat x + mat y from rfl, Matrix.conjTranspose_add,
        Matrix.mul_add,Matrix.add_mul,b,c,e,f]
  smul_mem' := by
    rintro t x ⟨a,b,c⟩
    refine ⟨(supportedSpace L _ _).smul_mem t (show x ∈ supportedSpace L _ _ from a),?_,?_⟩ <;>
      simp [show mat (t • x) = t • mat x from rfl, Matrix.mul_smul,Matrix.smul_mul,b,c]

def SpaceB (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :
    Submodule ℝ (CStarMatrix (Row n) (Row n) M) where
  carrier := {x | Supported L (mat x) ∧ (mat x)ᴴ = mat x ∧
    mat x * gOp fr L α β s = 0 ∧ cut (ζ_row fr L α β s) (mat x) = 0}
  zero_mem' := by simp [mat,cut,Supported,InCorner,show ofMatrix.symm (0 : CStarMatrix (Row n) (Row n) M) = 0 from rfl]
  add_mem' := by
    rintro x y ⟨a,b,c,d⟩ ⟨e,f,h,i⟩
    unfold cut at d i
    refine ⟨sup_add a e,?_,?_,?_⟩ <;>
      simp [show mat (x+y) = mat x + mat y from rfl,Matrix.add_mul,Matrix.mul_add,b,c,f,h,cut,d,i]
  smul_mem' := by
    rintro t x ⟨a,b,c,d⟩
    refine ⟨(supportedSpace L _ _).smul_mem t (show x ∈ supportedSpace L _ _ from a),?_,?_,?_⟩ <;>
      simp [show mat (t • x) = t • mat x from rfl, Matrix.mul_smul,Matrix.smul_mul,b,c,cut] at d ⊢
    exact Or.inr d

def SpaceW (fr : RealFrame m) (L : LocalModel m M) (α : ℝ) :
    Submodule ℝ (CStarMatrix (Row n) (Fin 2) M) where
  carrier := {x | Supported L (mat x) ∧ P fr L α * mat x = 0}
  zero_mem' := ⟨(supportedSpace L _ _).zero_mem, Matrix.mul_zero _⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨sup_add a c,by rw [show mat (x+y) = mat x + mat y from rfl,Matrix.mul_add,b,d,add_zero]⟩
  smul_mem' := by
    rintro t x ⟨a,b⟩
    exact ⟨(supportedSpace L _ _).smul_mem t (show x ∈ supportedSpace L _ _ from a),
      by rw [show mat (t • x) = t • mat x from rfl,Matrix.mul_smul,b,smul_zero]⟩

lemma closedA : IsClosed (SpaceA fr L α : Set (CStarMatrix (Row n) (Row n) M)) :=
  (supported_closed L).inter ((isClosed_eq co.matrix_conjTranspose co).inter
    (isClosed_eq (co.matrix_mul continuous_const) (continuous_const.matrix_mul co)))
lemma closedB : IsClosed (SpaceB fr L α β s : Set (CStarMatrix (Row n) (Row n) M)) :=
  (supported_closed L).inter ((isClosed_eq co.matrix_conjTranspose co).inter
    ((isClosed_eq (co.matrix_mul continuous_const) continuous_const).inter
      (isClosed_eq ((continuous_const.matrix_mul co).matrix_mul continuous_const) continuous_const)))
lemma closedW : IsClosed (SpaceW fr L α : Set (CStarMatrix (Row n) (Fin 2) M)) :=
  (supported_closed L).inter (isClosed_eq (continuous_const.matrix_mul co) continuous_const)

theorem mem_spaceW_iff (W : Matrix (Row n) (Fin 2) M) :
    ofMatrix W ∈ SpaceW fr L α ↔ Supported L W ∧ H * W = W := by
  change Supported L W ∧ E * W = 0 ↔ _
  refine and_congr_right fun a => ?_
  have e : Irow L * W = W := a.left
  rw [Matrix.sub_mul,e,sub_eq_self]

section
include base
lemma PU_comm (D : Sq n M) : up D * E = E * up D := by
  rw [PU,box,box,Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc (E*D),
    Matrix.mul_assoc (H*D),HE base,Matrix.mul_zero,add_zero,← Matrix.mul_assoc E (H*D),
    ← Matrix.mul_assoc E H,EH base,Matrix.zero_mul,Matrix.zero_mul,add_zero,
    ← Matrix.mul_assoc E (E*D),← Matrix.mul_assoc E E,(topFrame base).proj.sq]
theorem mem_spaceA_iff (A : Sq n M) :
    ofMatrix A ∈ SpaceA fr L α ↔ Supported L A ∧ Aᴴ = A ∧ up A = A := by
  constructor
  · rintro ⟨a,b,c⟩
    change Supported L A at a
    change A * E = E * A at c
    have i : Irow L * A = A := a.left
    have j : A * Irow L = A := a.right
    refine ⟨a,b,?_⟩
    rw [PU,box,box,Matrix.sub_mul,i,Matrix.mul_sub,Matrix.sub_mul,Matrix.sub_mul,
      j,Matrix.mul_assoc E A (Irow L),j,← c,Matrix.mul_assoc,(topFrame base).proj.sq]
    abel
  · rintro ⟨a,b,c⟩
    exact ⟨a,b,show A * E = E * A by simpa only [c] using PU_comm base A⟩

lemma Tg : T * g = 0 := by
  have i : Irow L * g = g := (gFrame base).sup.left
  rw [Pi,Matrix.sub_mul,i,(gFrame base).left,sub_self]

theorem mem_spaceB_box (B : Sq n M) :
    ofMatrix B ∈ SpaceB fr L α β s ↔ Supported L B ∧ Bᴴ = B ∧ box T B = B ∧ box Z B = 0 := by
  constructor
  · rintro ⟨a,b,c,d⟩
    change Supported L B at a
    change Bᴴ = B at b
    change B * g = 0 at c
    change cut z B = 0 at d
    have r : B * T = B := by
      have i : B * Irow L = B := a.right
      rw [Pi,Matrix.mul_sub,i,Gstar,← Matrix.mul_assoc,c,Matrix.zero_mul,sub_zero]
    have l := congrArg Matrix.conjTranspose r
    rw [Matrix.conjTranspose_mul,show Tᴴ = T from (secondFrame base).proj.sa,b] at l
    exact ⟨a,b,by rw [box,l,r],by rw [← (zFrame base).push,d,put,Matrix.mul_zero,Matrix.zero_mul]⟩
  · rintro ⟨a,b,c,d⟩
    refine ⟨a,b,show B * g = 0 by rw [← c,box,Matrix.mul_assoc,Tg base,Matrix.mul_zero],?_⟩
    change cut z B = 0
    rw [← (zFrame base).invariant,d,cut,Matrix.mul_zero,Matrix.zero_mul]

theorem mem_spaceB_iff (B : Sq n M) :
    ofMatrix B ∈ SpaceB fr L α β s ↔ Supported L B ∧ Bᴴ = B ∧ lo B = B := by
  rw [mem_spaceB_box base]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨a,b⟩ => ?_,fun h => ?_⟩
  · rw [PL,a,b,sub_zero]
  · have e := PL_box base B
    have d := PL_z base B
    rw [h] at d e
    exact ⟨e,by rw [← (zFrame base).push,d,put,Matrix.mul_zero,Matrix.zero_mul]⟩
end

abbrev LTarget (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :=
  SpaceA fr L α × SpaceB fr L α β s × SpaceW fr L α × CornerElem L
theorem LTarget_complete : CompleteSpace (LTarget fr L α β s) := by
  letI : CompleteSpace (SpaceA fr L α) := closedA.completeSpace_coe
  letI : CompleteSpace (SpaceB fr L α β s) := closedB.completeSpace_coe
  letI : CompleteSpace (SpaceW fr L α) := closedW.completeSpace_coe
  letI : CompleteSpace (CornerElem L) := (corner_closed L).completeSpace_coe
  infer_instance


/- The vanishing middle factor needs a derivative. The outer factors need only
   be continuous at the origin. -/
open Asymptotics Filter Topology
section
variable {X Y D : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup D] [NormedSpace ℝ D]

theorem no_extra_term {A : Type*} [CStarAlgebra A] {V B : X → A} {DB : X →L[ℝ] A}
    (v : ContinuousAt V 0) (v0 : V 0 = 1) (b0 : B 0 = 0) (b : HasFDerivAt B DB 0) :
    HasFDerivAt (fun x => star (V x) * B x * V x) DB 0 := by
  have a : B =O[𝓝 0] fun x => ‖x‖ := by simpa [b0] using b.isBigO_sub.norm_right
  have c : (fun x => V x - 1) =o[𝓝 0] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr (by simpa [v0] using v.tendsto.sub (tendsto_const_nhds (x := (1 : A))))
  have d : (fun x => star (V x) - 1) =o[𝓝 0] fun _ => (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr (by simpa [v0] using v.star.tendsto.sub (tendsto_const_nhds (x := (1 : A))))
  have p := ((d.mul_isBigO a).mul_isBigO (v.tendsto.isBigO_one ℝ)).add
    (show (fun x => B x * (V x - 1)) =o[𝓝 0] fun x => 1 * ‖x‖ * 1 by
      simpa only [one_mul] using a.mul_isLittleO c)
  simp only [one_mul,mul_one,isLittleO_norm_right] at p
  rw [hasFDerivAt_iff_isLittleO_nhds_zero] at b ⊢
  simp only [zero_add,b0,mul_zero,zero_mul,sub_zero] at b ⊢
  refine (p.of_norm_right.add b).congr_left fun x => ?_
  dsimp
  noncomm_ring

def Jet (f d : X → Y) : Prop := ∃ A : X →L[ℝ] Y, HasFDerivAt f A 0 ∧ ∀ x, A x = d x
namespace Jet
variable {f d : X → Y} {f' d' : X → D}
lemma post (h : Jet f d) (A : Y →L[ℝ] D) : Jet (fun x => A (f x)) (fun x => A (d x)) := by
  obtain ⟨B,b,e⟩ := h
  exact ⟨A.comp B,A.hasFDerivAt.comp _ b,fun x => congrArg A (e x)⟩
lemma pair (h : Jet f d) (k : Jet f' d') : Jet (fun x => (f x,f' x)) (fun x => (d x,d' x)) := by
  obtain ⟨A,a,e⟩ := h
  obtain ⟨B,b,t⟩ := k
  exact ⟨A.prod B,a.prodMk b,fun x => Prod.ext (e x) (t x)⟩
lemma negArg (h : Jet f d) : Jet (fun x => f (-x)) (fun x => d (-x)) := by
  obtain ⟨A,a,e⟩ := h
  have b := (hasFDerivAt_id (𝕜 := ℝ) (0 : X)).neg
  exact ⟨_,(show HasFDerivAt f A (-(0:X)) by simpa using a).comp 0 b,fun x => e (-x)⟩
lemma changeFun (h : Jet f d) {p q : X → Y} (a : ∀ x, f x = p x) (b : ∀ x, d x = q x) :
    Jet p q := by rwa [← funext a,← funext b]
end Jet
end

abbrev raw (x : SkewBlock L) := mat x.val
lemma U_exp (x : SkewBlock L) : ofMatrix (U (raw x)) = U15.expOp x.val := by
  unfold U15.expOp
  rw [NormedSpace.exp_eq_exp ℝ ℂ (CStarMatrix (Idx n) (Idx n) M)]
  rfl
lemma U_adj (x : SkewBlock L) : (U (raw x))ᴴ = U (raw (-x)) := by
  have h := (U15.expOp_unitary x.property.2.2).1
  apply ofMatrix.injective
  change star (ofMatrix (U (raw x))) = _
  rw [U_exp,U_exp]
  exact h

lemma U_jet (L : LocalModel m M) :
    Jet (fun x : SkewBlock L => ofMatrix (U (raw x))) (fun x => x.val) := by
  have h : HasFDerivAt U15.expOp (1 : CStarMatrix (Idx n) (Idx n) M →L[ℝ] _) 0 :=
    hasFDerivAt_exp_zero
  simp only [U_exp]
  exact ⟨_,h.comp 0 (SkewBlock L).subtypeL.hasFDerivAt,fun _ => rfl⟩

theorem conjugation_zero (L : LocalModel m M) (A : Block n M) :
    HasFDerivAt (fun x : SkewBlock L => ofMatrix ((U (raw x))ᴴ * A * U (raw x)))
      ((ContinuousLinearMap.mul ℝ _ (ofMatrix A) -
        (ContinuousLinearMap.mul ℝ _).flip (ofMatrix A)).comp (SkewBlock L).subtypeL) 0 := by
  have e : (fun x : SkewBlock L => ofMatrix ((U (raw x))ᴴ * A * U (raw x))) =
      U15.conjExp (ofMatrix A) ∘ (SkewBlock L).subtypeL := by
    funext x
    change star (ofMatrix (U (raw x))) * ofMatrix A * ofMatrix (U (raw x)) = _
    rw [U_exp,(U15.expOp_unitary x.property.2.2).1]
    rfl
  rw [e]
  exact (U15.hasFDerivAt_conjExp_zero _).comp 0 (SkewBlock L).subtypeL.hasFDerivAt

lemma conj_jet (L : LocalModel m M) (A : Block n M) :
    Jet (fun x : SkewBlock L => ofMatrix ((U (raw x))ᴴ * A * U (raw x)))
      (fun x => ofMatrix (A * raw x - raw x * A)) :=
  ⟨_,conjugation_zero L A,fun _ => rfl⟩

lemma W_cont_zero : Continuous (fun x : SkewBlock L => Wmov fr L α β s (raw x) 0) := by
  have u : Continuous (fun x : SkewBlock L => U (raw x)) := by
    have e : (fun x : SkewBlock L => U (raw x)) = fun x => mat (U15.expOp x.val) :=
      funext fun x => congrArg mat (U_exp x)
    rw [e]
    exact co.comp (U15.differentiable_expOp.continuous.comp continuous_subtype_val)
  have a : Continuous (fun x : SkewBlock L => Lmov fr L α (raw x)) := u.matrix_mul continuous_const
  have b : Continuous (fun x : SkewBlock L => Mmov fr L α β s (raw x)) := u.matrix_mul continuous_const
  apply continuous_matrix
  rintro (i|i) j
  · exact ((a.matrix_conjTranspose.matrix_mul (continuous_const (y := L.Xmat s 0))).matrix_mul b).matrix_elem i j
  · exact ((continuous_const (y := L.Qbᴴ)).matrix_mul b).matrix_elem i j

lemma P_cont {X : Type*} [TopologicalSpace X] {x : X} [DecidableEq κ]
    (L : LocalModel m M) {w : X → Matrix ι κ M} {v : X → Matrix ι ι M}
    (h : ContinuousAt w x) (k : ContinuousAt v x) :
    ContinuousAt (fun t => ofMatrix (unitE L κ - (w t)ᴴ * v t * w t)) x := by
  let r := fun p : Matrix ι κ M × Matrix ι ι M =>
    ofMatrix (unitE L κ - p.1ᴴ * p.2 * p.1)
  have hr : Continuous r := ci.comp (continuous_const.sub
    ((continuous_fst.matrix_conjTranspose.matrix_mul continuous_snd).matrix_mul continuous_fst))
  exact ContinuousAt.comp (f := fun t => (w t,v t)) (show ContinuousAt r (w x,v x) from hr.continuousAt) (h.prodMk k)

include base in
theorem Vmov_cont_zero (hc : 0 < C_R) :
    ContinuousAt (fun x : SkewBlock L => Vmov fr L α β s (raw x) 0) 0 := by
  let w := fun x : SkewBlock L => Wmov fr L α β s (raw x) 0
  have hw : Continuous w := W_cont_zero
  have e : w 0 = W₀ fr L α β s := Wmov_zero _ _ _ _ _
  let a := fun x => ofMatrix (pad L (w x * (w x)ᴴ))
  have ha : Continuous a := ci.comp ((hw.matrix_mul hw.matrix_conjTranspose).add continuous_const)
  have unit : IsUnit (a 0) := by
    unfold a
    rw [e]
    exact (stable base hc (Wbase_sup base) (by
      rw [sub_self]
      change ‖(0 : CStarMatrix (Out n) (Fin n) M)‖ < (8*C_R)⁻¹
      rw [norm_zero]
      positivity)).unit
  have hi : ContinuousAt Ring.inverse (a 0) := NormedRing.inverse_continuousAt unit.unit
  have hg : ContinuousAt (fun x => Ginv L (w x)) 0 :=
    (co.continuousAt.comp (hi.comp ha.continuousAt)).sub continuousAt_const
  have hp : ContinuousAt (fun x => ofMatrix (P_W L (w x))) 0 := by
    exact P_cont L hw.continuousAt hg
  have d : ‖ofMatrix (P_W L (w 0)) - ofMatrix (P₀ fr L)‖ < 1 := by
    rw [e,kernel_zero base hc,sub_self,norm_zero]
    exact zero_lt_one
  have ht := (U15.differentiableAt_transport d).continuousAt.comp
    (f := fun x => ofMatrix (P_W L (w x))) hp
  exact co.continuousAt.comp ht


def sand {δ : Type} [Fintype δ] (A : Matrix ι κ M) (B : Matrix τ δ M) :
    CStarMatrix κ τ M →L[ℝ] CStarMatrix ι δ M where
  toFun x := ofMatrix (A * mat x * B)
  map_add' x y := by
    change A * (mat x + mat y) * B = A * mat x * B + A * mat y * B
    rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' t x := by
    change A * (t • mat x) * B = t • (A * mat x * B)
    rw [Matrix.mul_smul,Matrix.smul_mul]
  cont := ci.comp ((continuous_const.matrix_mul co).matrix_mul continuous_const)

def readCL (L : LocalModel m M) (i : ι) (j : κ) :
    CStarMatrix ι κ M →L[ℝ] CornerElem L where
  toFun x := readC L (mat x i j)
  map_add' x y := by
    apply Subtype.ext
    change L.e * (x i j + y i j) * L.e = L.e * x i j * L.e + L.e * y i j * L.e
    rw [mul_add,add_mul]
  map_smul' t x := by
    apply Subtype.ext
    change L.e * (t • x i j) * L.e = t • (L.e * x i j * L.e)
    rw [mul_smul_comm,smul_mul_assoc]
  cont := ((continuous_const.mul (co.matrix_elem i j)).mul continuous_const).subtype_mk _

def diagCL (L : LocalModel m M) (i : ι) : CStarMatrix ι ι M →L[ℝ] CornerSA L where
  toFun x := readD L (mat x i i)
  map_add' x y := by
    apply Subtype.ext
    simp only [readD,readC,show mat (x+y) = mat x + mat y from rfl,Matrix.add_apply,
      star_add,add_add_add_comm (mat x i i) (mat y i i),smul_add,mul_add,add_mul]
    rfl
  map_smul' t x := by
    apply Subtype.ext
    simp only [readD,readC,show mat (t • x) = t • mat x from rfl,Matrix.smul_apply,
      star_smul,star_trivial,← smul_add,smul_comm (1/2:ℝ) t,mul_smul_comm,smul_mul_assoc]
    rfl
  cont := by
    have h : Continuous (fun x : CStarMatrix ι ι M => mat x i i) := co.matrix_elem i i
    exact ((continuous_const.mul (continuous_const.smul (h.add h.star))).mul continuous_const).subtype_mk _

def readBlock {k : ℕ} {δ : Type} [Fintype δ] (L : LocalModel m M) (idx : δ → Fin k) :
    CStarMatrix (Fin k) (Fin k) M →L[ℝ] (StrictUpper k → CornerElem L) × (δ → CornerSA L) :=
  (ContinuousLinearMap.pi fun p : StrictUpper k => readCL L p.val.1 p.val.2).prod
    (ContinuousLinearMap.pi fun i => diagCL L (idx i))

def bracket (A B : Block n M) := A * B - B * A

lemma comp_jet {k : ℕ} (L : LocalModel m M) (A : Block n M) (Y : Cols n k M) :
    Jet (fun x : SkewBlock L => ofMatrix (compX (U (raw x) * Y) A))
      (fun x => ofMatrix (compX Y (bracket A (raw x)))) := by
  apply ((conj_jet L A).post (sand Yᴴ Y)).changeFun _ (fun _ => rfl)
  intro x
  change Yᴴ * ((U (raw x))ᴴ * A * U (raw x)) * Y = compX (U (raw x) * Y) A
  simp only [compX,Matrix.conjTranspose_mul,Matrix.mul_assoc]

include base in
lemma moving_jet (hc : 0 < C_R) :
    Jet (fun x : SkewBlock L => ofMatrix (compX (Ymov fr L α β s (raw x) 0) (L.Xmat s 0)))
      (fun x => ofMatrix (compX (M₀ fr L α β s) (bracket (L.Xmat s 0) (raw x)))) := by
  obtain ⟨D,h,e⟩ := comp_jet L (L.Xmat s 0) (M₀ fr L α β s)
  let v := fun x : SkewBlock L => ofMatrix (Vmov fr L α β s (raw x) 0)
  have hv : ContinuousAt v 0 := ci.continuousAt.comp (Vmov_cont_zero base hc)
  have h0 : v 0 = 1 := congrArg ofMatrix (Vmov_zero base hc)
  have b : compX (U (raw (0 : SkewBlock L)) * M₀ fr L α β s) (L.Xmat s 0) = 0 := by
    change compX (U 0 * M₀ fr L α β s) (L.Xmat s 0) = 0
    simp [U_zero,compX,M₀,X_zero,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
      Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows]
  simp only [second_coordinates]
  exact ⟨D,no_extra_term hv h0 (congrArg ofMatrix b) h,e⟩


def dΦ₀ (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (x : SkewBlock L) : RealTarget fr L :=
  let d := raw x
  let C := bracket (L.Xmat s 0) d
  let A := compX (L₀ fr L α) C
  let B := compX (M₀ fr L α β s) C
  let D := compX (N₀ fr L α β s) C
  (fun p => readC L ((-(L₀ fr L α)ᴴ * d * L.Qb) p.1 p.2),
   readC L (((p_col L)ᴴ * bracket d (Pi2 fr L α β s) * L19.q_col L) 0 0),
   (upperRead L A,fun i => readD L (A i i)),
   (upperRead L B,keptRead L (lastCol fr) B),
   (upperRead L D,keptRead L (Fin.last 4) D))

include base in
theorem fderiv_eqMap_zero (hc : 0 < C_R) :
    HasFDerivAt (realEquations fr L α β s 0) (fderiv ℝ (realEquations fr L α β s 0) 0) 0 ∧
    ∀ x, fderiv ℝ (realEquations fr L α β s 0) 0 x = dΦ₀ fr L α β s x := by
  have r : Jet (fun x : SkewBlock L => ofMatrix ((Lmov fr L α (raw x))ᴴ * L.Qb))
      (fun x => ofMatrix (-(L₀ fr L α)ᴴ * raw x * L.Qb)) := by
    apply ((U_jet L).negArg.post (sand (L₀ fr L α)ᴴ L.Qb)).changeFun
    · intro x
      change (L₀ fr L α)ᴴ * U (raw (-x)) * L.Qb = (Lmov fr L α (raw x))ᴴ * L.Qb
      rw [Lmov,Matrix.conjTranspose_mul,U_adj]
    · intro x
      change (L₀ fr L α)ᴴ * (-raw x) * L.Qb = -(L₀ fr L α)ᴴ * raw x * L.Qb
      simp only [Matrix.mul_neg,Matrix.neg_mul]
  have t : Jet (fun x : SkewBlock L => ofMatrix (Pi2mov fr L α β s (raw x)))
      (fun x => ofMatrix (bracket (raw x) (Pi2 fr L α β s))) := by
    apply (conj_jet L (Pi2 fr L α β s)).negArg.changeFun
    · intro x
      apply ofMatrix.injective.eq_iff.mpr
      rw [U_adj,neg_neg,← U_adj,Pi2mov,Mmov,Matrix.conjTranspose_mul,← base.second.range_eq]
      simp only [Matrix.mul_assoc]
    · intro x
      change Pi2 fr L α β s * (-raw x) - (-raw x) * Pi2 fr L α β s = bracket (raw x) (Pi2 fr L α β s)
      simp [bracket,sub_eq_add_neg,add_comm]
  have a := r.post (ContinuousLinearMap.pi (fun p : Fin (n-3) × Fin 2 => readCL L p.1 p.2))
  have b := (t.post (sand (p_col L)ᴴ (L19.q_col L))).post (readCL L 0 0)
  have c := (comp_jet L (L.Xmat s 0) (L₀ fr L α)).post (readBlock L id)
  have d := (moving_jet base hc).post (readBlock L (fun i : SecondKeptDiag fr => i.val))
  have f := (comp_jet L (L.Xmat s 0) (N₀ fr L α β s)).post
    (readBlock L (fun i : ThirdKeptDiag => i.val))
  have j : Jet (realEquations fr L α β s 0) (dΦ₀ fr L α β s) :=
    a.pair (b.pair (c.pair (d.pair f)))
  obtain ⟨D,h,e⟩ := j
  rw [h.fderiv]
  exact ⟨h,e⟩


/- Third-colour coordinates. Reindex the six upper entries and the four
   diagonal entries by their indices in the four-column frame. -/
abbrev ThirdTopUpper := {p : ThirdUpper // p.val.2 ≠ Fin.last 4}
abbrev ThirdCross := Fin 4

def topIdx (p : StrictUpper 4) : ThirdUpper :=
  ⟨(p.val.1.castSucc,p.val.2.castSucc),Fin.castSucc_lt_castSucc_iff.mpr p.property⟩
def crossIdx (i : Fin 4) : ThirdUpper := ⟨(i.castSucc,Fin.last 4),Fin.castSucc_lt_last i⟩
def diagIdx (i : Fin 4) : ThirdKeptDiag := ⟨i.castSucc,Fin.castSucc_ne_last i⟩

def topEquiv : StrictUpper 4 ≃ ThirdTopUpper where
  toFun p := ⟨topIdx p,Fin.castSucc_ne_last _⟩
  invFun p := ⟨(⟨p.val.val.1.val,by have := p.val.property; have := p.property; have : (Fin.last 4).val = 4 := rfl; omega⟩,
    ⟨p.val.val.2.val,by have := p.property; have : (Fin.last 4).val = 4 := rfl; omega⟩),p.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
def diagEquiv : Fin 4 ≃ ThirdKeptDiag where
  toFun := diagIdx
  invFun i := ⟨i.val.val,by have := i.property; have : (Fin.last 4).val = 4 := rfl; omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma third_sizes : Fintype.card ThirdTopUpper = 6 ∧ Fintype.card ThirdCross = 4 ∧
    Fintype.card ThirdKeptDiag = 4 := by
  rw [← Fintype.card_congr topEquiv,← Fintype.card_congr diagEquiv,Fintype.card_fin]
  have := upper_card 4
  exact ⟨by omega,rfl,rfl⟩

abbrev Full (L : LocalModel m M) (k : ℕ) :=
  (StrictUpper k → CornerElem L) × (Fin k → CornerSA L)
abbrev Kept (fr : RealFrame m) (L : LocalModel m M) :=
  (SecondUpper n → CornerElem L) × (SecondKeptDiag fr → CornerSA L)
abbrev ReducedTarget (fr : RealFrame m) (L : LocalModel m M) :=
  (Fin (n-3) × Fin 2 → CornerElem L) × CornerElem L × Full L (n-3) × Kept fr L × Full L 4

theorem reduced_complete : CompleteSpace (ReducedTarget fr L) := by
  letI : CompleteSpace (CornerElem L) := (corner_closed L).completeSpace_coe
  letI : CompleteSpace (CornerSA L) := (sa_closed L).completeSpace_coe
  infer_instance

def splitTarget (fr : RealFrame m) (L : LocalModel m M) :
    RealTarget fr L ≃L[ℝ] ReducedTarget fr L × (ThirdCross → CornerElem L) where
  toFun x := ((x.1,x.2.1,x.2.2.1,x.2.2.2.1,x.2.2.2.2.1 ∘ topIdx,
    x.2.2.2.2.2 ∘ diagIdx),x.2.2.2.2.1 ∘ crossIdx)
  invFun y := (y.1.1,y.1.2.1,y.1.2.2.1,y.1.2.2.2.1,
    (fun p => if h : p.val.2 ≠ Fin.last 4 then y.1.2.2.2.2.1 (topEquiv.symm ⟨p,h⟩)
      else y.2 ⟨p.val.1.val,by have := p.property; have : (Fin.last 4).val = 4 := rfl; omega⟩),
    y.1.2.2.2.2.2 ∘ diagEquiv.symm)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
    · funext p
      dsimp only [Function.comp_apply]
      split
      · rfl
      · rename_i h
        apply congrArg x.2.2.2.2.1
        exact Subtype.ext (Prod.ext rfl (not_ne_iff.mp h).symm)
    · rfl
  right_inv y := by
    refine Prod.ext (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ rfl))))) ?_
    · funext p
      dsimp only [Function.comp_apply]
      rw [dif_pos (show (topIdx p).val.2 ≠ Fin.last 4 from Fin.castSucc_ne_last _)]
      rfl
    · funext i
      dsimp only [Function.comp_apply]
      rw [dif_neg (show ¬ (crossIdx i).val.2 ≠ Fin.last 4 from not_not.mpr rfl)]
      rfl
  continuous_toFun := by
    dsimp only [Function.comp_def]
    fun_prop
  continuous_invFun := by
    dsimp only [Function.comp_def]
    refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop)
      (Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop)
        (Continuous.prodMk (continuous_pi fun p => ?_) (by fun_prop)))))
    split <;> fun_prop


section Coordinates
variable {k : ℕ}

def fullRead (L : LocalModel m M) (A : Matrix (Fin k) (Fin k) M) : Full L k :=
  (upperRead L A,fun i => readD L (A i i))
def lowerRead (fr : RealFrame m) (L : LocalModel m M) (A : Matrix (Fin n) (Fin n) M) : Kept fr L :=
  (upperRead L A,keptRead L (lastCol fr) A)

def fill (x : Full L k) : Matrix (Fin k) (Fin k) M := Matrix.of fun i j =>
  if h : i < j then (x.1 ⟨(i,j),h⟩).val else
    if h : j < i then star (x.1 ⟨(j,i),h⟩).val else (x.2 i).val

def extendDiag (y : Kept fr L) : Full L n :=
  (y.1,fun i => if h : i ≠ lastCol fr then y.2 ⟨i,h⟩ else 0)
def rect (v : Fin (n-3) × Fin 2 → CornerElem L) : Matrix (Fin (n-3)) (Fin 2) M :=
  Matrix.of fun i j => (v (i,j)).val

lemma fill_sup (x : Full L k) : Supported L (fill x) := by
  intro i j
  simp only [fill,Matrix.of_apply]
  split
  · exact (x.1 _).property
  split
  · rename_i h
    have r : InCorner L.e (x.1 ⟨(j,i),h⟩).val := (x.1 _).property
    exact ⟨by simpa [star_mul,L.he.sa] using congrArg star r.2,
      by simpa [star_mul,L.he.sa] using congrArg star r.1⟩
  exact (x.2 i).property.1
lemma fill_sa (x : Full L k) : (fill x)ᴴ = fill x := by
  ext i j
  rcases lt_trichotomy i j with h|h|h
  · simp [fill,h,not_lt.mpr h.le]
  · subst j
    simpa [fill] using (x.2 i).property.2
  · simp [fill,h,not_lt.mpr h.le]
lemma fill_diag (x : Full L k) (i : Fin k) : fill x i i = (x.2 i).val := by simp [fill]
lemma readD_eq {x : M} (a : InCorner L.e x) (b : star x = x) : (readD L x).val = x := by
  change (readC L ((1/2:ℝ) • (x + star x))).val = x
  rw [b,← two_smul ℝ x,smul_smul,show (1/2:ℝ)*2 = 1 by norm_num,one_smul,readC_eq a]

lemma full_fill (x : Full L k) : fullRead L (fill x) = x := by
  apply Prod.ext
  · funext p
    apply Subtype.ext
    change (readC L (fill x p.val.1 p.val.2)).val = _
    rw [readC_eq (fill_sup x _ _)]
    simp [fill,p.property]
  · funext i
    apply Subtype.ext
    exact (readD_eq (fill_sup x i i) (diag_sa (fill_sa x) i)).trans (fill_diag x i)

lemma lower_fill (y : Kept fr L) : lowerRead fr L (fill (extendDiag y)) = y := by
  have h := full_fill (extendDiag y)
  have h1 := congrArg Prod.fst h
  refine Prod.ext h1 ?_
  funext i
  exact (congrFun (congrArg Prod.snd h) i.val).trans (by simp [extendDiag,i.property])

lemma fill_full {A : Matrix (Fin k) (Fin k) M} (a : Supported L A) (b : Aᴴ = A) :
    fill (fullRead L A) = A := by
  ext i j
  simp only [fill,Matrix.of_apply,fullRead,upperRead]
  split
  · exact readC_eq (a i j)
  split
  · rw [readC_eq (a j i)]
    exact congrArg (fun B => B i j) b
  · have e : i = j := by omega
    subst j
    exact readD_eq (a i i) (diag_sa b i)

lemma fill_lower {A : Matrix (Fin n) (Fin n) M} (a : Supported L A) (b : Aᴴ = A)
    (d : A (lastCol fr) (lastCol fr) = 0) :
    fill (extendDiag (lowerRead fr L A)) = A := by
  have e : extendDiag (lowerRead fr L A) = fullRead L A := by
    refine Prod.ext rfl ?_
    funext i
    by_cases h : i = lastCol fr
    · subst i
      simp only [extendDiag,fullRead,dif_neg (not_not.mpr rfl)]
      exact ((readD_zero (a _ _) (diag_sa b _)).mpr d).symm
    · simp [extendDiag,h,lowerRead,keptRead,fullRead]
  rw [e,fill_full a b]

lemma rect_sup (v : Fin (n-3) × Fin 2 → CornerElem L) : Supported L (rect v) :=
  fun i j => (v (i,j)).property

lemma last_cut {B : Sq n M} (a : Supported L K) :
    cut K B (lastCol fr) (lastCol fr) =
      cut (K * j_col fr L) B 0 0 := by
  have h := ends a.adj a B
  have e : cut (K * j_col fr L) B = cut (j_col fr L) (cut K B) := by
    simp [cut,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [e]
  generalize hg : cut K B = D
  have hd : Supported L D := hg ▸ (show Supported L (cut K B) from h)
  simp [cut,Matrix.mul_apply,j_apply,apply_ite star,star_zero,L.he.sa,(hd _ _).1,(hd _ _).2]

lemma cut_off {Y : Matrix ι κ M} {X : Matrix ι τ M} (h : Yᴴ * X = 0) (A : Matrix τ τ M) :
    cut Y (put X A) = 0 := by
  rw [cut,put,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.zero_mul,Matrix.zero_mul,Matrix.zero_mul]
end Coordinates


def rectRead (L : LocalModel m M) (A : Matrix (Fin (n-3)) (Fin 2) M) :=
  fun p : Fin (n-3) × Fin 2 => readC L (A p.1 p.2)

def pack (x : LTarget fr L α β s) : ReducedTarget fr L :=
  (rectRead L ((-1/2:ℝ) • (Jᴴ * mat x.2.2.1.val)), (1/2:ℝ) • x.2.2.2,
   fullRead L (cut J (mat x.1.val)),lowerRead fr L (cut K (mat x.2.1.val)),
   fullRead L (cut F (mat x.1.val)))

def toReduced (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :
    LTarget fr L α β s →L[ℝ] ReducedTarget fr L := by
  let a := (SpaceA fr L α).subtypeL.comp
    (ContinuousLinearMap.fst ℝ (↥(SpaceA fr L α)) (↥(SpaceB fr L α β s) × ↥(SpaceW fr L α) × ↥(CornerElem L)))
  let rest := ContinuousLinearMap.snd ℝ (↥(SpaceA fr L α)) (↥(SpaceB fr L α β s) × ↥(SpaceW fr L α) × ↥(CornerElem L))
  let b := (SpaceB fr L α β s).subtypeL.comp ((ContinuousLinearMap.fst ℝ _ _).comp rest)
  let bottom := (ContinuousLinearMap.snd ℝ _ _).comp rest
  let w := (SpaceW fr L α).subtypeL.comp ((ContinuousLinearMap.fst ℝ _ _).comp bottom)
  let d := (ContinuousLinearMap.snd ℝ _ _).comp bottom
  let r := (ContinuousLinearMap.pi (fun p : Fin (n-3) × Fin 2 => readCL L p.1 p.2)).comp
    ((-1/2:ℝ) • ((sand (L0_up fr L α)ᴴ (1 : Matrix (Fin 2) (Fin 2) M)).comp w))
  let c := (readBlock L id).comp ((sand (L0_up fr L α)ᴴ (L0_up fr L α)).comp a)
  let e := (readBlock L (fun i : SecondKeptDiag fr => i.val)).comp
    ((sand (M0_low fr L α β s)ᴴ (M0_low fr L α β s)).comp b)
  let f := (readBlock L id).comp ((sand (Fstar fr L α)ᴴ (Fstar fr L α)).comp a)
  exact r.prod (((1/2:ℝ) • d).prod (c.prod (e.prod f)))

lemma toReduced_apply (x : LTarget fr L α β s) : toReduced fr L α β s x = pack x := by
  refine Prod.ext ?_ rfl
  change rectRead L ((-1/2:ℝ) • (Jᴴ * mat x.2.2.1.val * (1 : Matrix (Fin 2) (Fin 2) M))) = _
  rw [Matrix.mul_one]
  rfl

def unpackA (fr : RealFrame m) (L : LocalModel m M) (α : ℝ) (y : ReducedTarget fr L) :=
  put (Fstar fr L α) (fill y.2.2.2.2) + put (L0_up fr L α) (fill y.2.2.1)
def unpackB (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) (y : ReducedTarget fr L) :=
  put (M0_low fr L α β s) (fill (extendDiag y.2.2.2.1))
def unpackW (fr : RealFrame m) (L : LocalModel m M) (α : ℝ) (y : ReducedTarget fr L) :=
  (-2:ℝ) • (L0_up fr L α * rect y.1)

local notation "ua" => unpackA fr L α
local notation "ub" => unpackB fr L α β s
local notation "uw" => unpackW fr L α
section
include base
lemma JF : Jᴴ * F = 0 := by
  rw [← (firstFrame base).right,← (topFrame base).left,Matrix.mul_assoc,
    ← Matrix.mul_assoc H,HE base,Matrix.zero_mul,Matrix.mul_zero]
lemma FJ : Fᴴ * J = 0 := by
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero] using congrArg Matrix.conjTranspose (JF base)

lemma unpack_J (y : ReducedTarget fr L) : cut J (ua y) = fill y.2.2.1 := by
  rw [unpackA,cut,Matrix.mul_add,Matrix.add_mul,← cut,← cut,cut_off (JF base),
    zero_add,(firstFrame base).pull (fill_sup _)]
lemma unpack_F (y : ReducedTarget fr L) : cut F (ua y) = fill y.2.2.2.2 := by
  rw [unpackA,cut,Matrix.mul_add,Matrix.add_mul,← cut,← cut,cut_off (FJ base),
    add_zero,(topFrame base).pull (fill_sup _)]
lemma unpack_K (y : ReducedTarget fr L) : cut K (ub y) = fill (extendDiag y.2.2.2.1) :=
  (secondFrame base).pull (fill_sup _)
lemma last_entry (D : Sq n M) : cut K D (lastCol fr) (lastCol fr) = cut z D 0 0 := by
  rw [z_last base,last_cut (secondFrame base).sup]

lemma ua_mem (y : ReducedTarget fr L) : ofMatrix (ua y) ∈ SpaceA fr L α := by
  have a := firstFrame base
  have b := topFrame base
  rw [mem_spaceA_iff base]
  refine ⟨sup_add (ends b.sup b.sup.adj _) (ends a.sup a.sup.adj _),?_,?_⟩
  · rw [unpackA,Matrix.conjTranspose_add,put_sa _ (fill_sa _),put_sa _ (fill_sa _)]
  · rw [PU,← b.push,← a.push,unpack_F base,unpack_J base]
    rfl
lemma ub_mem (y : ReducedTarget fr L) : ofMatrix (ub y) ∈ SpaceB fr L α β s := by
  have b := secondFrame base
  rw [mem_spaceB_box base]
  refine ⟨ends b.sup b.sup.adj _,put_sa _ (fill_sa _),?_,?_⟩
  · rw [← b.push,unpack_K base]
    rfl
  · have h : cut z (ub y) = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      change cut z (ub y) 0 0 = 0
      rw [← last_entry base,unpack_K base,fill_diag,extendDiag]
      simp
    rw [← (zFrame base).push,h,put,Matrix.mul_zero,Matrix.zero_mul]
lemma uw_mem (y : ReducedTarget fr L) : ofMatrix (uw y) ∈ SpaceW fr L α := by
  rw [mem_spaceW_iff]
  refine ⟨fun i j => (CornerElem L).smul_mem (-2:ℝ)
    (((firstFrame base).sup.mul (rect_sup y.1)) i j),?_⟩
  rw [unpackW,Matrix.mul_smul,← Matrix.mul_assoc,(firstFrame base).left]

def unpack (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
    (y : ReducedTarget fr L) : LTarget fr L α β s :=
  (⟨_,ua_mem base y⟩,⟨_,ub_mem base y⟩,⟨_,uw_mem base y⟩,(2:ℝ) • y.2.1)

theorem pack_unpack (y : ReducedTarget fr L) : pack (unpack base y) = y := by
  change (rectRead L ((-1/2:ℝ) • (Jᴴ * uw y)),(1/2:ℝ) • ((2:ℝ) • y.2.1),
    fullRead L (cut J (ua y)),lowerRead fr L (cut K (ub y)),fullRead L (cut F (ua y))) = _
  rw [unpack_J base,unpack_F base,unpack_K base,full_fill,full_fill,lower_fill,unpackW,
    Matrix.mul_smul,← Matrix.mul_assoc,(firstFrame base).gram,(rect_sup _).left,
    smul_smul,smul_smul,show (-1/2:ℝ)* -2 = 1 by norm_num,show (1/2:ℝ)*2 = 1 by norm_num,
    one_smul,one_smul]
  exact Prod.ext (funext fun p => Subtype.ext (readC_eq (rect_sup y.1 p.1 p.2))) rfl

theorem unpack_pack (x : LTarget fr L α β s) : unpack base (pack x) = x := by
  have a := (mem_spaceA_iff base (mat x.1.val)).mp x.1.property
  have b := (mem_spaceB_box base (mat x.2.1.val)).mp x.2.1.property
  have w := (mem_spaceW_iff (fr := fr) (α := α) (mat x.2.2.1.val)).mp x.2.2.1.property
  have j := firstFrame base
  have f := topFrame base
  have k := secondFrame base
  refine Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) (Prod.ext (Subtype.ext ?_) ?_))
  · change put F (fill (fullRead L (cut F (mat x.1.val)))) +
        put J (fill (fullRead L (cut J (mat x.1.val)))) = mat x.1.val
    rw [fill_full (A := cut F (mat x.1.val)) (ends f.sup.adj f.sup _) (cut_sa _ a.2.1),
      fill_full (A := cut J (mat x.1.val)) (ends j.sup.adj j.sup _) (cut_sa _ a.2.1),f.push,j.push]
    exact a.2.2
  · have z0 : cut z (mat x.2.1.val) = 0 := x.2.1.property.2.2.2
    have d := last_entry base (mat x.2.1.val)
    rw [z0] at d
    change put K (fill (extendDiag (lowerRead fr L (cut K (mat x.2.1.val))))) = mat x.2.1.val
    rw [fill_lower (A := cut K (mat x.2.1.val)) (ends k.sup.adj k.sup _) (cut_sa _ b.2.1) d,k.push,b.2.2.1]
  · have e : rect (pack x).1 = (-1/2:ℝ) • (Jᴴ * mat x.2.2.1.val) := by
      ext i l
      exact readC_eq (L := L) ((CornerElem L).smul_mem (-1/2:ℝ) ((j.sup.adj.mul w.1) i l))
    change (-2:ℝ) • (J * rect (pack x).1) = mat x.2.2.1.val
    rw [e,Matrix.mul_smul,← Matrix.mul_assoc,j.ran,w.2,smul_smul,show (-2:ℝ)*(-1/2) = 1 by norm_num,one_smul]
  · change (2:ℝ) • ((1/2:ℝ) • x.2.2.2) = _
    rw [smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]
end


section Estimates
variable {k : ℕ} {r : ℝ}
lemma op_smul (t : ℝ) (A : Matrix ι κ M) :
    opNorm (t • A) = ‖t‖ * opNorm A := norm_smul t (ofMatrix A)
lemma norm_entry (A : Matrix ι κ M) (i : ι) (j : κ) : ‖A i j‖ ≤ opNorm A :=
  CStarMatrix.norm_entry_le_norm (M := ofMatrix A) (i := i) (j := j)

lemma cut_bound {Y : Matrix ι κ M} {D : Matrix ι ι M}
    (h : opNorm Y ≤ 1) (d : opNorm D ≤ r) : opNorm (cut Y D) ≤ r := by
  classical
  have t : opNorm Yᴴ ≤ 1 := (op_star Y).le.trans h
  simpa only [one_mul,mul_one] using mul_bound (mul_bound t d) h
lemma put_bound {Y : Matrix ι κ M} {D : Matrix κ κ M}
    (h : opNorm Y ≤ 1) (d : opNorm D ≤ r) : opNorm (put Y D) ≤ r := by
  classical
  have t : opNorm Yᴴ ≤ 1 := (op_star Y).le.trans h
  simpa only [one_mul,mul_one] using mul_bound (mul_bound h d) t

lemma fill_bound {x : Full L k} (h : ‖x‖ ≤ r) :
    opNorm (fill x) ≤ (k:ℝ)^2 * r := by
  have h₁ : ‖x.1‖ ≤ r := (le_max_left _ _).trans h
  have h₂ : ‖x.2‖ ≤ r := (le_max_right _ _).trans h
  have u (p : StrictUpper k) : ‖(x.1 p).val‖ ≤ r := (norm_le_pi_norm x.1 p).trans h₁
  have v (i : Fin k) : ‖(x.2 i).val‖ ≤ r := (norm_le_pi_norm x.2 i).trans h₂
  apply (op_entries (fill x) (b := r) ?_).trans (by simp)
  intro i j
  simp only [fill,Matrix.of_apply]
  split
  · exact u _
  split
  · rw [norm_star]
    exact u _
  exact v _

lemma extend_bound {y : Kept fr L} (h : ‖y‖ ≤ r) : ‖extendDiag y‖ ≤ r := by
  have p := (norm_nonneg _).trans h
  refine max_le ((le_max_left _ _).trans h) ((pi_norm_le_iff_of_nonneg p).mpr ?_)
  intro i
  simp only [extendDiag]
  split
  · exact (norm_le_pi_norm y.2 _).trans ((le_max_right _ _).trans h)
  simpa using p

lemma rect_bound {v : Fin (n-3) × Fin 2 → CornerElem L} (h : ‖v‖ ≤ r) :
    opNorm (rect v) ≤ 2 * ((↑(n-3):ℝ) * r) := by
  apply (opNorm_le_sum _).trans
  have u (i : Fin (n-3)) (j : Fin 2) : ‖rect v i j‖ ≤ r :=
    (norm_le_pi_norm v (i,j)).trans h
  apply (Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => u i j).trans
  simp

lemma read_bound {x : M} (L : LocalModel m M) (h : ‖x‖ ≤ r) : ‖readC L x‖ ≤ r := by
  have a : ∀ y : M, ‖L.e*y‖ ≤ ‖y‖ := fun y =>
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (proj_norm L.he))
  exact (norm_mul_le (L.e*x) L.e).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm L.he)).trans ((a x).trans h))

lemma diag_bound {x : M} (L : LocalModel m M) (h : ‖x‖ ≤ r) : ‖readD L x‖ ≤ r := by
  apply read_bound (x := (1/2:ℝ) • (x + star x)) L
  rw [norm_smul]
  have a := norm_add_le x (star x)
  rw [norm_star] at a
  norm_num
  linarith

lemma full_bound {D : Matrix (Fin k) (Fin k) M} (L : LocalModel m M) (h : opNorm D ≤ r) :
    ‖fullRead L D‖ ≤ r := by
  have p := (op_nonneg _).trans h
  exact max_le ((pi_norm_le_iff_of_nonneg p).mpr fun i =>
    read_bound L ((norm_entry D i.val.1 i.val.2).trans h))
    ((pi_norm_le_iff_of_nonneg p).mpr fun i => diag_bound L ((norm_entry D i i).trans h))
lemma lower_bound {D : Matrix (Fin n) (Fin n) M} (fr : RealFrame m) (L : LocalModel m M)
    (h : opNorm D ≤ r) : ‖lowerRead fr L D‖ ≤ r := by
  have p := (op_nonneg _).trans h
  exact max_le ((pi_norm_le_iff_of_nonneg p).mpr fun i =>
    read_bound L ((norm_entry D i.val.1 i.val.2).trans h))
    ((pi_norm_le_iff_of_nonneg p).mpr fun i => diag_bound L ((norm_entry D i.val i.val).trans h))

def coordBound (n : ℕ) : ℝ := 18 + (n:ℝ)^2 + (↑(n-3):ℝ)^2 + 4 * (↑(n-3):ℝ)

include base in
theorem unpack_bound (y : ReducedTarget fr L) : ‖unpack base y‖ ≤ coordBound n * ‖y‖ := by
  have yr := norm_nonneg y
  have h : ‖y.1‖ ≤ ‖y‖ ∧ ‖y.2.1‖ ≤ ‖y‖ ∧ ‖y.2.2.1‖ ≤ ‖y‖ ∧ ‖y.2.2.2.1‖ ≤ ‖y‖ ∧ ‖y.2.2.2.2‖ ≤ ‖y‖ :=
    max_le_iff.mp (le_refl ‖y‖) |>.imp_right fun v => (max_le_iff.mp v).imp_right fun u =>
      (max_le_iff.mp u).imp_right max_le_iff.mp
  obtain ⟨w,d,j,k,f⟩ := h
  have a : opNorm (ua y) ≤ coordBound n * ‖y‖ := by
    apply (op_add _ _).trans
    apply (add_le_add (put_bound (topFrame base).bound (fill_bound f))
      (put_bound (firstFrame base).bound (fill_bound j))).trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ yr
    unfold coordBound
    norm_num
    nlinarith [Nat.cast_nonneg (α := ℝ) (n-3)]
  have b : opNorm (ub y) ≤ coordBound n * ‖y‖ := by
    apply (put_bound (secondFrame base).bound (fill_bound (extend_bound k))).trans
    apply mul_le_mul_of_nonneg_right _ yr
    unfold coordBound
    nlinarith [Nat.cast_nonneg (α := ℝ) (n-3)]
  have c : opNorm (uw y) ≤ coordBound n * ‖y‖ := by
    rw [unpackW,op_smul]
    apply (mul_le_mul_of_nonneg_left (mul_bound (firstFrame base).bound (rect_bound w))
      (norm_nonneg (-2:ℝ))).trans
    norm_num
    unfold coordBound
    nlinarith [mul_nonneg (sq_nonneg (n:ℝ)) yr,mul_nonneg (sq_nonneg (↑(n-3):ℝ)) yr]
  have e : ‖(2:ℝ) • y.2.1‖ ≤ coordBound n * ‖y‖ := by
    rw [norm_smul]
    norm_num
    apply (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ) ≤ 2)).trans
    apply mul_le_mul_of_nonneg_right _ yr
    unfold coordBound
    nlinarith [Nat.cast_nonneg (α := ℝ) (n-3)]
  exact max_le a (max_le b (max_le c e))
end Estimates


include base in
theorem toReduced_bound : ‖toReduced fr L α β s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [toReduced_apply,one_mul]
  have a : opNorm (mat x.1.val) ≤ ‖x‖ := le_max_left _ _
  have h : ‖x.2‖ ≤ ‖x‖ := le_max_right _ _
  have b : opNorm (mat x.2.1.val) ≤ ‖x‖ := (le_max_left _ _).trans h
  have t : ‖x.2.2‖ ≤ ‖x‖ := (le_max_right _ _).trans h
  have w : opNorm (mat x.2.2.1.val) ≤ ‖x‖ := (le_max_left _ _).trans t
  have d : ‖x.2.2.2‖ ≤ ‖x‖ := (le_max_right _ _).trans t
  have j := (firstFrame base).bound
  have r : opNorm ((-1/2:ℝ) • (Jᴴ * mat x.2.2.1.val)) ≤ ‖x‖ := by
    rw [op_smul]
    have e := mul_bound ((op_star J).le.trans j) w
    rw [one_mul] at e
    exact (mul_le_of_le_one_left (op_nonneg _) (by norm_num)).trans e
  have v : ‖(1/2:ℝ) • x.2.2.2‖ ≤ ‖x‖ := by
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans d
  have u : ‖rectRead L ((-1/2:ℝ) • (Jᴴ * mat x.2.2.1.val))‖ ≤ ‖x‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      read_bound L ((norm_entry _ i.1 i.2).trans r)
  exact max_le u (max_le v (max_le (full_bound L (cut_bound j a))
    (max_le (lower_bound fr L (cut_bound (secondFrame base).bound b))
      (full_bound L (cut_bound (topFrame base).bound a)))))

def coordEquiv (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    LTarget fr L α β s ≃ₗ[ℝ] ReducedTarget fr L where
  toFun := toReduced fr L α β s
  map_add' := map_add _
  map_smul' := map_smul _
  invFun := unpack base
  left_inv x := by rw [toReduced_apply,unpack_pack base]
  right_inv y := by rw [toReduced_apply,pack_unpack base]

def fromReduced (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    ReducedTarget fr L →L[ℝ] LTarget fr L α β s :=
  (coordEquiv base).symm.toLinearMap.mkContinuous (coordBound n) (unpack_bound base)

theorem fromReduced_bound (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    ‖fromReduced base‖ ≤ coordBound n :=
  ContinuousLinearMap.opNorm_le_bound _ (by unfold coordBound; positivity) (unpack_bound base)

def reducedEquiv (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    LTarget fr L α β s ≃L[ℝ] ReducedTarget fr L where
  toLinearEquiv := coordEquiv base
  continuous_toFun := (toReduced fr L α β s).continuous
  continuous_invFun := (fromReduced base).continuous

theorem equiv_reduced (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    (∀ y, toReduced fr L α β s (fromReduced base y) = y) ∧
    (∀ x, fromReduced base (toReduced fr L α β s x) = x) ∧
    ‖toReduced fr L α β s‖ ≤ 1 ∧ ‖fromReduced base‖ ≤ coordBound n :=
  ⟨(reducedEquiv base).apply_symm_apply,(reducedEquiv base).symm_apply_apply,
    toReduced_bound base,fromReduced_bound base⟩


/- Formulas (7.1) and (7.3) on the row space. -/
def upperPart (L : LocalModel m M) (s : M) (V : Sq n M) :=
  V * L.D_s s + L.D_s s * Vᴴ
def lowerPart (L : LocalModel m M) (s : M) (V : Sq n M) :=
  -(L.D_s s * V + Vᴴ * L.D_s s)

def rowIn (L : LocalModel m M) : RowMat L →L[ℝ] CStarMatrix (Row n) (Row n) M :=
  (supportedSpace L _ _).subtypeL
def rowAdj (L : LocalModel m M) : RowMat L →L[ℝ] CStarMatrix (Row n) (Row n) M where
  toFun V := star V.val
  map_add' x y := star_add x.val y.val
  map_smul' t x := by
    change star (t • x.val) = t • star x.val
    simp [star_smul]
  cont := continuous_subtype_val.star

def leftD (L : LocalModel m M) (s : M) :=
  ContinuousLinearMap.mul ℝ _ (ofMatrix (L.D_s s))
def rightD (L : LocalModel m M) (s : M) :=
  (ContinuousLinearMap.mul ℝ _).flip (ofMatrix (L.D_s s))

include base in
lemma D_sa : (L.D_s s)ᴴ = L.D_s s := by
  rw [LocalModel.D_s,Matrix.diagonal_conjTranspose]
  apply congrArg Matrix.diagonal
  funext i
  cases i using Fin.cases <;> simp [base.base.input.s_sa,star_smul,L.he.sa]

def LA (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    RowMat L →L[ℝ] SpaceA fr L α :=
  ((PUclm fr L α).comp ((rightD L s).comp (rowIn L) +
    (leftD L s).comp (rowAdj L))).codRestrict _ (by
      intro V
      change ofMatrix (up (upperPart L s (mat V.val))) ∈ _
      rw [mem_spaceA_iff base]
      refine ⟨PU_sup base _,PU_sa base ?_,PU_idem base _⟩
      simp [upperPart,D_sa base,add_comm])

def LB (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    RowMat L →L[ℝ] SpaceB fr L α β s :=
  ((PLclm fr L α β s).comp (-((leftD L s).comp (rowIn L) +
    (rightD L s).comp (rowAdj L)))).codRestrict _ (by
      intro V
      change ofMatrix (lo (lowerPart L s (mat V.val))) ∈ _
      rw [mem_spaceB_iff base]
      refine ⟨PL_sup base _,PL_sa base ?_,PL_idem base _⟩
      simp [lowerPart,D_sa base,add_comm])

lemma Qb_supported (L : LocalModel m M) : Supported L (Qb_row L) :=
  fun i j => Q_sup L (.inr i) j
lemma p_supported (L : LocalModel m M) : Supported L (p_row L) :=
  fun i j => p_sup L (.inl i) j
lemma q_supported (L : LocalModel m M) : Supported L (q_row L) :=
  fun i j => q_sup L (.inr i) j

def LW (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    RowMat L →L[ℝ] SpaceW fr L α :=
  ((-2:ℝ) • ((sand H (Qb_row L)).comp (rowIn L))).codRestrict _ (by
    intro V
    change ofMatrix ((-2:ℝ) • (H * mat V.val * Qb_row L)) ∈ _
    rw [mem_spaceW_iff]
    refine ⟨fun i j => (CornerElem L).smul_mem (-2:ℝ)
      (ends (firstFrame base).rs (Qb_supported L) (mat V.val) i j),?_⟩
    rw [Matrix.mul_smul,← Matrix.mul_assoc,← Matrix.mul_assoc,(firstFrame base).proj.sq])

def Llast (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :
    RowMat L →L[ℝ] CornerElem L :=
  (-2:ℝ) • ((readCL L 0 0).comp
    ((sand (p_row L)ᴴ (Pi fr L α β s * q_row L)).comp (rowIn L)))

def Lmap (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    RowMat L →L[ℝ] LTarget fr L α β s :=
  (LA base).prod ((LB base).prod ((LW base).prod (Llast fr L α β s)))

theorem Lmap_apply (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (V : RowMat L) :
    let v := mat V.val
    let y := Lmap base V
    mat y.1.val = up (v * L.D_s s + L.D_s s * vᴴ) ∧
    mat y.2.1.val = lo (-(L.D_s s * v + vᴴ * L.D_s s)) ∧
    mat y.2.2.1.val = (-2:ℝ) • (H * v * Qb_row L) ∧
    y.2.2.2.val = (-2:ℝ) • (((p_row L)ᴴ * v * T * q_row L) 0 0) := by
  refine ⟨rfl,rfl,rfl,?_⟩
  change (-2:ℝ) • (readC L (((p_row L)ᴴ * mat V.val * (T * q_row L)) 0 0)).val = _
  rw [← Matrix.mul_assoc,Matrix.mul_assoc (p_row L)ᴴ (mat V.val) T,readC_eq (ends (p_supported L).adj (q_supported L)
    (mat V.val * T) 0 0)]


/- In the second coordinates PL removes just the (last,last) entry. -/
include base in
theorem cut_PL (D : Sq n M) :
    cut K (lo D) = cut K D - P₀ fr L * cut K D * P₀ fr L := by
  have k := secondFrame base
  have e : Z = K * P₀ fr L * Kᴴ := by
    rw [Zstar,z_last base,Matrix.conjTranspose_mul,P₀]
    simp only [Matrix.mul_assoc]
  have l : Kᴴ * Z = P₀ fr L * Kᴴ := by
    rw [e,← Matrix.mul_assoc,← Matrix.mul_assoc,k.gram,(P₀_piece fr L).left]
  have r : Z * K = K * P₀ fr L := by
    rw [e,Matrix.mul_assoc, k.gram,Matrix.mul_assoc,(P₀_piece fr L).right]
  rw [PL,cut,Matrix.mul_sub,Matrix.sub_mul,← cut,k.invariant,box,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,l,Matrix.mul_assoc _ Z,r]
  simp only [cut,Matrix.mul_assoc]

include base in
theorem kept_PL (D : Sq n M) : lowerRead fr L (cut K (lo D)) = lowerRead fr L (cut K D) := by
  rw [cut_PL base]
  have e (i j : Fin n) (a : i ≠ lastCol fr ∨ j ≠ lastCol fr) :
      (P₀ fr L * cut K D * P₀ fr L) i j = 0 := by
    rcases a with a|a
    · simp [Matrix.mul_apply,P₀_entry,a]
    · simp [Matrix.mul_apply,P₀_entry,a]
  apply Prod.ext
  · funext p
    have t : p.val.1 ≠ lastCol fr ∨ p.val.2 ≠ lastCol fr := by
      by_contra! k
      exact ne_of_lt p.property (k.1.trans k.2.symm)
    simp [lowerRead,upperRead,e _ _ t]
  · funext i
    simp [lowerRead,keptRead,e _ _ (Or.inl i.property)]

lemma comp_L (A B : Sq n M) : compX (L₀ fr L α) (fromBlocks A 0 0 B) = cut J A := by
  simp [compX,L₀,cut,L0_up,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows]
lemma comp_M (A B : Sq n M) : compX (M₀ fr L α β s) (fromBlocks A 0 0 B) = cut K B := by
  simp [compX,M₀,cut,M0_low,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks,Matrix.fromCols_mul_fromRows]
lemma comp_N_top (A B : Sq n M) (i j : Fin 4) :
    compX (N₀ fr L α β s) (fromBlocks A 0 0 B) i.castSucc j.castSucc = cut F A i j := by
  simp [compX,N₀,cut,Matrix.mul_apply,Fintype.sum_sum_type]

lemma comp_N_cross (A B C D : Sq n M) (i : Fin 4) :
    compX (N₀ fr L α β s) (fromBlocks A B C D) i.castSucc (Fin.last 4) = (Fᴴ * B * g) i 0 := by
  simp only [compX,N₀,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.conjTranspose_apply,
    Matrix.of_apply,Sum.elim_inl,Sum.elim_inr,Fin.lastCases_last,Fin.lastCases_castSucc]
  simp

/-- The exceptional rectangle for a general direction, before the restriction to Ω_off. -/
theorem third_cross_formula (x : SkewBlock L) (i : Fin 4) :
    (splitTarget fr L (dΦ₀ fr L α β s x)).2 i =
    readC L ((Fᴴ * (bracket (L.Xmat s 0) (raw x)).toBlocks₁₂ * g) i 0) := by
  change readC L (compX (N₀ fr L α β s) (bracket (L.Xmat s 0) (raw x)) i.castSucc (Fin.last 4)) = _
  generalize bracket (L.Xmat s 0) (raw x) = D
  have e : fromBlocks D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁ D.toBlocks₂₂ = D := by
    ext (i|i) (j|j) <;> rfl
  rw [← comp_N_cross (fr := fr) (L := L) (α := α) (β := β) (s := s)
    D.toBlocks₁₁ D.toBlocks₁₂ D.toBlocks₂₁ D.toBlocks₂₂ i,e]

def offTable (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) (V : Sq n M) :
    ReducedTarget fr L :=
  (rectRead L ((L0_up fr L α)ᴴ * V * Qb_row L),
    readC L ((-((p_row L)ᴴ * V * Pi fr L α β s * q_row L)) 0 0),
    fullRead L (cut (L0_up fr L α) (upperPart L s V)),
    lowerRead fr L (cut (M0_low fr L α β s) (lowerPart L s V)),
    fullRead L (cut (Fstar fr L α) (upperPart L s V)))

theorem off_coordinates (V : RowMat L) :
    splitTarget fr L (dΦ₀ fr L α β s (Ω_offCLM L V)) =
      (offTable fr L α β s (mat V.val),0) := by
  let v := mat V.val
  let A := upperPart L s v
  let B := lowerPart L s v
  have e : bracket (L.Xmat s 0) (raw (Ω_offCLM L V)) = fromBlocks A 0 0 B :=
    commutator_offdiag L s v
  apply Prod.ext
  · let D := compX (N₀ fr L α β s) (fromBlocks A 0 0 B)
    have t (i j : Fin 4) : D i.castSucc j.castSucc = cut F A i j := comp_N_top A B i j
    have h : dΦ₀ fr L α β s (Ω_offCLM L V) =
        (rectRead L (Jᴴ * v * Qb_row L),readC L ((-((p_row L)ᴴ * v * T * q_row L)) 0 0),
         fullRead L (cut J A),lowerRead fr L (cut K B),
         upperRead L D,keptRead L (Fin.last 4) D) := by
      dsimp only [dΦ₀]
      rw [e,comp_L,comp_M]
      change (rectRead L (-(L₀ fr L α)ᴴ * Ω_off v * L.Qb),
        readC L (((p_col L)ᴴ * (Ω_off v * Pi2 fr L α β s - Pi2 fr L α β s * Ω_off v) *
          L19.q_col L) 0 0),_) = _
      rw [first_rect,second_rect]
      rfl
    rw [h]
    refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))))
    · funext p
      exact congrArg (readC L) (t p.val.1 p.val.2)
    · funext i
      exact congrArg (readD L) (t i i)
  · funext i
    rw [third_cross_formula,e]
    change readC L ((Fᴴ * (0 : Sq n M) * g) i 0) = 0
    apply Subtype.ext
    simp [readC]


/-- The first rectangle is rescaled by -1/2 after applying Jᴴ.
    The last scalar is rescaled by +1/2, since its differential has a minus sign. -/
theorem toReduced_Lmap (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (V : RowMat L) :
    toReduced fr L α β s (Lmap base V) = offTable fr L α β s (mat V.val) := by
  let v := mat V.val
  rw [toReduced_apply]
  change (rectRead L ((-1/2:ℝ) • (Jᴴ * ((-2:ℝ) • (H * v * Qb_row L)))),
    (1/2:ℝ) • ((-2:ℝ) • readC L (((p_row L)ᴴ * v * (T * q_row L)) 0 0)),
    fullRead L (cut J (up (upperPart L s v))),
    lowerRead fr L (cut K (lo (lowerPart L s v))),
    fullRead L (cut F (up (upperPart L s v)))) = _
  rw [cut_J base,kept_PL base,cut_F base,Matrix.mul_smul,← Matrix.mul_assoc,
    ← Matrix.mul_assoc,(firstFrame base).right,smul_smul,smul_smul,
    show (-1/2:ℝ)*(-2) = 1 by norm_num,show (1/2:ℝ)*(-2) = -1 by norm_num,
    one_smul,neg_one_smul,← Matrix.mul_assoc]
  refine Prod.ext rfl (Prod.ext (Subtype.ext ?_) rfl)
  change -(L.e * (((p_row L)ᴴ * v * T * q_row L) 0 0) * L.e) =
    L.e * ((-((p_row L)ᴴ * v * T * q_row L)) 0 0) * L.e
  rw [Matrix.neg_apply,mul_neg,neg_mul]

/-- The full derivative at h = Ω = 0, and its restriction to off-diagonal
    skew directions. The second factor is reserved for L26. -/
theorem result (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (hc : 0 < C_R) :
    HasFDerivAt (realEquations fr L α β s 0) (fderiv ℝ (realEquations fr L α β s 0) 0) 0 ∧
    (∀ x, fderiv ℝ (realEquations fr L α β s 0) 0 x = dΦ₀ fr L α β s x) ∧
    ∀ V : RowMat L, splitTarget fr L
      (fderiv ℝ (realEquations fr L α β s 0) 0 (Ω_offCLM L V)) =
      (toReduced fr L α β s (Lmap base V),0) := by
  obtain ⟨h,e⟩ := fderiv_eqMap_zero base hc
  refine ⟨h,e,fun V => ?_⟩
  rw [e,off_coordinates,toReduced_Lmap base]

end
end Compression.Work.L20

