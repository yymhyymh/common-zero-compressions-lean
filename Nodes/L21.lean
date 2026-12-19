import Approved
import Nodes.L20
import Nodes.U08

/-! L21 · 下册 §§7.4–7.5。矩阵指标上的迹不作归一化。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix Topology
open CStarMatrix (ofMatrix)
open Filter
namespace Compression.Work.L21
open L14 L17 L18 L19 L20
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
universe u
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
variable {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s : M}
variable {ι κ τ δ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [Fintype δ]

structure CornerTrace (L : LocalModel m M) where
  tr : M →ₗ[ℝ] ℝ
  cyclic : ∀ x y, tr (x * y) = tr (y * x)
  star_eq : ∀ x, tr (star x) = tr x
  faithful : ∀ x, InCorner L.e x → tr (star x * x) = 0 → x = 0
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |tr x| ≤ C * ‖x‖

theorem CornerTrace.continuous (t : CornerTrace L) : Continuous t.tr := by
  obtain ⟨C, _, h⟩ := t.bound
  exact (t.tr.mkContinuous C (by simpa [Real.norm_eq_abs] using h)).continuous

section Factor
variable [WStarAlgebra M] (F : II1 M)

theorem abs_tr_le (x : M) : |F.tr x| ≤ ‖x‖ := by
  have h1 : F.n2sq 1 = 1 := by simp [II1.n2sq, F.traceFacts.one]
  have h := F.traceCS 1 x
  have k := U08.n2sq_mul_left F x 1
  rw [star_one, one_mul, h1, one_mul] at h
  rw [mul_one, h1, mul_one] at k
  exact (Complex.abs_re_le_norm _).trans (le_of_sq_le_sq (h.trans k) (norm_nonneg _))

def CornerTrace.ofII1 (he : 0 < F.tr L.e) : CornerTrace L where
  tr := F.cornerTr L.e
  cyclic x y := by rw [F.cornerTr_apply, F.cornerTr_apply, F.traceFacts.cyclic]
  star_eq x := by rw [F.cornerTr_apply, F.cornerTr_apply, F.tr_eq_re, F.star_eq]; rfl
  faithful x _ h := by
    rw [F.cornerTr_apply] at h
    exact F.faithful x ((div_eq_zero_iff.mp h).resolve_right he.ne')
  bound := by
    refine ⟨_, inv_nonneg.mpr he.le, fun x => ?_⟩
    change |(F.tr L.e)⁻¹ * F.tr x| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.mpr he)]
    exact mul_le_mul_of_nonneg_left (abs_tr_le F x) (inv_nonneg.mpr he.le)

theorem CornerTrace.ofII1_apply (he : 0 < F.tr L.e) (x : M) :
    (CornerTrace.ofII1 F he).tr x = (F.tr L.e)⁻¹ * F.tr x := rfl
end Factor

variable (t : CornerTrace L)

def elemPair (y x : M) : ℝ := t.tr (star y * x)
def matPair (Y X : Matrix ι κ M) : ℝ := ∑ i, ∑ j, t.tr (star (Y i j) * X i j)

theorem matPair_trace (Y X : Matrix ι κ M) :
    matPair t Y X = ∑ j, t.tr ((Yᴴ * X) j j) := by
  simp only [matPair, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  exact Finset.sum_comm

lemma elemPair_symm (y x : M) : elemPair t y x = elemPair t x y := by
  unfold elemPair
  rw [← t.star_eq (star y * x), star_mul, star_star]

theorem matPair_symm (Y X : Matrix ι κ M) : matPair t Y X = matPair t X Y :=
  Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => elemPair_symm t (Y i j) (X i j)

lemma matPair_add (Y X Z : Matrix ι κ M) :
    matPair t Y (X + Z) = matPair t Y X + matPair t Y Z := by
  simp [matPair, mul_add, Finset.sum_add_distrib]

lemma matPair_sub (Y X Z : Matrix ι κ M) :
    matPair t Y (X - Z) = matPair t Y X - matPair t Y Z := by
  simp [matPair, mul_sub, Finset.sum_sub_distrib]

lemma matPair_neg (Y X : Matrix ι κ M) : matPair t Y (-X) = -matPair t Y X := by
  simp [matPair, Finset.sum_neg_distrib]

lemma matPair_smul (r : ℝ) (Y X : Matrix ι κ M) :
    matPair t Y (r • X) = r * matPair t Y X := by
  simp [matPair, mul_smul_comm, Finset.mul_sum]

lemma matPair_add_left (Y X Z : Matrix ι κ M) :
    matPair t (Y + X) Z = matPair t Y Z + matPair t X Z := by
  rw [matPair_symm, matPair_add, matPair_symm t Z Y, matPair_symm t Z X]

lemma matPair_sub_left (Y X Z : Matrix ι κ M) :
    matPair t (Y - X) Z = matPair t Y Z - matPair t X Z := by
  rw [matPair_symm, matPair_sub, matPair_symm t Z Y, matPair_symm t Z X]

lemma matPair_smul_left (r : ℝ) (Y X : Matrix ι κ M) :
    matPair t (r • Y) X = r * matPair t Y X := by
  rw [matPair_symm, matPair_smul, matPair_symm]

theorem matPair_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y X : Matrix ι κ M,
      |matPair t Y X| ≤ C * opNorm Y * opNorm X := by
  obtain ⟨c, hc, h⟩ := t.bound
  refine ⟨(Fintype.card ι : ℝ) * Fintype.card κ * c, by positivity, fun Y X => ?_⟩
  calc
    _ ≤ ∑ _i : ι, ∑ _j : κ, c * (opNorm Y * opNorm X) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (h _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) hc)
      rw [norm_star]
      exact mul_le_mul (norm_entry Y i j) (norm_entry X i j) (norm_nonneg _) ((norm_nonneg _).trans (norm_entry Y i j))
    _ = _ := by simp [nsmul_eq_mul]; ring

theorem matPair_continuous :
    Continuous (fun p : Matrix ι κ M × Matrix ι κ M => matPair t p.1 p.2) := by
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    t.continuous.comp ((continuous_fst.matrix_elem i j).star.mul (continuous_snd.matrix_elem i j))

section Faithfulness
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-- The trace need not be assumed positive. Apply faithfulness to the square
root of the sum in the algebra, before splitting it into summands. -/
lemma CornerTrace.zero_of_nonneg {a : M} (ha : 0 ≤ a) (he : a * L.e = a)
    (hz : t.tr a = 0) : a = 0 := by
  let b := CFC.sqrt a
  have sa : star b = b := IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg
  have sq : b * b = a := CFC.sqrt_mul_sqrt_self _ ha
  have h : b * L.e = b := by
    have z : b * (1 - L.e) = 0 := by
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      rw [star_mul, sa, mul_assoc, ← mul_assoc b b, sq, mul_sub, mul_one, he, sub_self, mul_zero]
    rwa [mul_sub, mul_one, sub_eq_zero, eq_comm] at z
  have l : L.e * b = b := by simpa [star_mul, sa, L.he.sa] using congrArg star h
  have hb := t.faithful b ⟨l,h⟩ (by rw [sa, sq, hz])
  rw [← sq, hb, zero_mul]

theorem matPair_self_eq_zero {X : Matrix ι κ M} (hx : Supported L X)
    (h : matPair t X X = 0) : X = 0 := by
  have z : ∑ i, ∑ j, star (X i j) * X i j = 0 := by
    apply t.zero_of_nonneg
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => star_mul_self_nonneg _
    · simp only [Finset.sum_mul, mul_assoc, fun i j => (hx i j).2]
    · simpa only [map_sum] using h
  ext i j
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    Finset.sum_nonneg fun j _ => star_mul_self_nonneg (X i j))).mp z i (Finset.mem_univ _)
  exact (CStarRing.star_mul_self_eq_zero_iff _).mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => star_mul_self_nonneg (X i j))).mp
      hrow j (Finset.mem_univ _))
end Faithfulness

theorem matPair_nondegenerate {X : Matrix ι κ M} (hx : Supported L X)
    (h : ∀ Y, Supported L Y → matPair t Y X = 0) : X = 0 :=
  matPair_self_eq_zero t hx (h X hx)


section Calculus
variable {E₁ E₂ E₃ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]

structure IsPairing (p : E₁ → E₁ → ℝ) : Prop where
  symm : ∀ x y, p x y = p y x
  add : ∀ x y z, p x (y + z) = p x y + p x z
  smul : ∀ r : ℝ, ∀ x y, p x (r • y) = r * p x y
  continuous : Continuous (fun z : E₁ × E₁ => p z.1 z.2)

def IsAdjoint (p₁ : E₁ → E₁ → ℝ) (p₂ : E₂ → E₂ → ℝ)
    (T : E₁ →L[ℝ] E₂) (Tdag : E₂ →L[ℝ] E₁) : Prop :=
  ∀ x y, p₂ y (T x) = p₁ (Tdag y) x

variable {p₁ : E₁ → E₁ → ℝ} {p₂ : E₂ → E₂ → ℝ} {p₃ : E₃ → E₃ → ℝ}

namespace IsPairing
variable (h : IsPairing p₁)
include h
lemma add_left (x y z) : p₁ (x + y) z = p₁ x z + p₁ y z := by
  rw [h.symm, h.add, h.symm z x, h.symm z y]
lemma smul_left (r : ℝ) (x y) : p₁ (r • x) y = r * p₁ x y := by
  rw [h.symm, h.smul, h.symm]
lemma neg (x y) : p₁ x (-y) = -p₁ x y := by simpa using h.smul (-1) x y
lemma sub (x y z) : p₁ x (y - z) = p₁ x y - p₁ x z := by
  rw [sub_eq_add_neg, h.add, h.neg, sub_eq_add_neg]
lemma zero (x) : p₁ x 0 = 0 := by simpa using h.smul 0 x x
lemma pull (f : E₂ →L[ℝ] E₁) : IsPairing (fun x y => p₁ (f x) (f y)) where
  symm _ _ := h.symm _ _
  add _ _ _ := by rw [map_add, h.add]
  smul _ _ _ := by rw [map_smul, h.smul]
  continuous := h.continuous.comp
    ((f.continuous.comp continuous_fst).prodMk (f.continuous.comp continuous_snd))
end IsPairing

namespace IsAdjoint
variable {T U : E₁ →L[ℝ] E₂} {D V : E₂ →L[ℝ] E₁}

theorem unique (a : IsAdjoint p₁ p₂ T D) (b : IsAdjoint p₁ p₂ T V)
    (p : IsPairing p₁) (nd : ∀ z, (∀ x, p₁ x z = 0) → z = 0) : D = V := by
  apply ContinuousLinearMap.ext
  intro y
  apply sub_eq_zero.mp
  apply nd
  intro x
  rw [p.sub, p.symm x, p.symm x, ← a x y, ← b x y, sub_self]

theorem id (p : E₁ → E₁ → ℝ) :
    IsAdjoint p p (ContinuousLinearMap.id ℝ E₁) (ContinuousLinearMap.id ℝ E₁) :=
  fun _ _ => rfl

theorem smul (a : IsAdjoint p₁ p₂ T D) (p : IsPairing p₁) (q : IsPairing p₂) (r : ℝ) :
    IsAdjoint p₁ p₂ (r • T) (r • D) := by
  intro x y
  simp only [ContinuousLinearMap.smul_apply, q.smul, p.smul_left, a x y]

theorem add (a : IsAdjoint p₁ p₂ T D) (b : IsAdjoint p₁ p₂ U V)
    (p : IsPairing p₁) (q : IsPairing p₂) : IsAdjoint p₁ p₂ (T + U) (D + V) := by
  intro x y
  simp only [ContinuousLinearMap.add_apply, q.add, p.add_left, a x y, b x y]

theorem neg (a : IsAdjoint p₁ p₂ T D) (p : IsPairing p₁) (q : IsPairing p₂) :
    IsAdjoint p₁ p₂ (-T) (-D) := by simpa using a.smul p q (-1)

theorem sub (a : IsAdjoint p₁ p₂ T D) (b : IsAdjoint p₁ p₂ U V)
    (p : IsPairing p₁) (q : IsPairing p₂) : IsAdjoint p₁ p₂ (T - U) (D - V) := by
  simpa [sub_eq_add_neg] using a.add (b.neg p q) p q

theorem comp {S : E₂ →L[ℝ] E₃} {R : E₃ →L[ℝ] E₂}
    (a : IsAdjoint p₁ p₂ T D) (b : IsAdjoint p₂ p₃ S R) :
    IsAdjoint p₁ p₃ (S.comp T) (D.comp R) :=
  fun x y => (b (T x) y).trans (a x (R y))

theorem symm (a : IsAdjoint p₁ p₂ T D) (p : ∀ x y, p₁ x y = p₁ y x)
    (q : ∀ x y, p₂ x y = p₂ y x) : IsAdjoint p₂ p₁ D T := by
  intro y x
  rw [p, ← a x y, q]

theorem symm_iff (p : ∀ x y, p₁ x y = p₁ y x) (q : ∀ x y, p₂ x y = p₂ y x) :
    IsAdjoint p₁ p₂ T D ↔ IsAdjoint p₂ p₁ D T :=
  ⟨fun a => a.symm p q, fun a => a.symm q p⟩

/-- With inclusion T and its adjoint D, the ambient map T ∘ D is self-adjoint. -/
theorem projection (a : IsAdjoint p₁ p₂ T D) (p : IsPairing p₁) (q : IsPairing p₂) :
    IsAdjoint p₂ p₂ (T.comp D) (T.comp D) :=
  (a.symm p.symm q.symm).comp a

theorem tendsto {I : Type*} {l : Filter I} [l.NeBot]
    {A : I → E₁ →L[ℝ] E₂} {B : I → E₂ →L[ℝ] E₁}
    (p : Continuous (fun z : E₁ × E₁ => p₁ z.1 z.2))
    (q : Continuous (fun z : E₂ × E₂ => p₂ z.1 z.2))
    (ha : Tendsto A l (𝓝 T)) (hb : Tendsto B l (𝓝 D))
    (h : ∀ i, IsAdjoint p₁ p₂ (A i) (B i)) : IsAdjoint p₁ p₂ T D := by
  intro x y
  have f : Continuous (fun a : E₁ →L[ℝ] E₂ => p₂ y (a x)) :=
    q.comp (continuous_const.prodMk (continuous_id.clm_apply continuous_const))
  have g : Continuous (fun b : E₂ →L[ℝ] E₁ => p₁ (b y) x) :=
    p.comp ((continuous_id.clm_apply continuous_const).prodMk continuous_const)
  exact tendsto_nhds_unique ((f.tendsto _).comp ha)
    (((g.tendsto _).comp hb).congr (fun i => (h i x y).symm))
end IsAdjoint
end Calculus

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

def opPair (Y X : CStarMatrix ι κ M) : ℝ := matPair t (mat Y) (mat X)
def subPair {S : Submodule ℝ (CStarMatrix ι κ M)} (Y X : S) : ℝ := opPair t Y.val X.val
def cornerPair (y x : CornerElem L) : ℝ := elemPair t y.val x.val
def rowPair (Y X : RowMat L) : ℝ := matPair t (mat Y.val) (mat X.val)
def targetPair (y x : LTarget fr L α β s) : ℝ :=
  matPair t (mat y.1.val) (mat x.1.val) +
  matPair t (mat y.2.1.val) (mat x.2.1.val) +
  matPair t (mat y.2.2.1.val) (mat x.2.2.1.val) +
  t.tr (star y.2.2.2.val * x.2.2.2.val)

theorem elemPair_isPairing : IsPairing (elemPair t) where
  symm := elemPair_symm t
  add _ _ _ := by simp [elemPair, mul_add]
  smul _ _ _ := by simp [elemPair, mul_smul_comm]
  continuous := t.continuous.comp (continuous_fst.star.mul continuous_snd)

theorem opPair_isPairing : IsPairing (opPair (ι := ι) (κ := κ) t) where
  symm _ _ := matPair_symm t _ _
  add _ _ _ := matPair_add t _ _ _
  smul _ _ _ := matPair_smul t _ _ _
  continuous := (matPair_continuous t).comp ((co.comp continuous_fst).prodMk (co.comp continuous_snd))

theorem subPair_isPairing {S : Submodule ℝ (CStarMatrix ι κ M)} :
    IsPairing (subPair (S := S) t) := (opPair_isPairing t).pull S.subtypeL

theorem cornerPair_isPairing : IsPairing (cornerPair t) :=
  (elemPair_isPairing t).pull (CornerElem L).subtypeL

theorem rowPair_isPairing : IsPairing (rowPair t) :=
  (opPair_isPairing t).pull (rowIn L)

theorem targetPair_isPairing : IsPairing (targetPair (fr := fr) (α := α) (β := β) (s := s) t) := by
  let f := subPair (S := SpaceA fr L α) t
  let g := subPair (S := SpaceB fr L α β s) t
  let w := subPair (S := SpaceW fr L α) t
  let e := cornerPair t
  have hf : IsPairing f := subPair_isPairing t
  have hg : IsPairing g := subPair_isPairing t
  have hw : IsPairing w := subPair_isPairing t
  have he : IsPairing e := cornerPair_isPairing t
  change IsPairing (fun y x : LTarget fr L α β s =>
    f y.1 x.1 + g y.2.1 x.2.1 + w y.2.2.1 x.2.2.1 + e y.2.2.2 x.2.2.2)
  constructor
  · intro x y
    rw [hf.symm, hg.symm, hw.symm, he.symm]
  · intro x y z
    simp only [Prod.fst_add, Prod.snd_add, hf.add, hg.add, hw.add, he.add]
    ring
  · intro r x y
    simp only [Prod.smul_fst, Prod.smul_snd, hf.smul, hg.smul, hw.smul, he.smul, mul_add]
  · exact (((hf.continuous.comp (continuous_fst.fst.prodMk continuous_snd.fst)).add
      (hg.continuous.comp (continuous_fst.snd.fst.prodMk continuous_snd.snd.fst))).add
      (hw.continuous.comp (continuous_fst.snd.snd.fst.prodMk continuous_snd.snd.snd.fst))).add
      (he.continuous.comp (continuous_fst.snd.snd.snd.prodMk continuous_snd.snd.snd.snd))

lemma subPair_self_eq_zero {S : Submodule ℝ (CStarMatrix ι κ M)} (x : S)
    (hx : Supported L (mat x.val)) (h : subPair t x x = 0) : x = 0 :=
  Subtype.ext (ofMatrix.symm.injective (matPair_self_eq_zero t hx h))

theorem rowPair_nondegenerate (x : RowMat L) (h : ∀ y, rowPair t y x = 0) : x = 0 :=
  subPair_self_eq_zero t x x.property (h x)

theorem targetPair_nondegenerate (x : LTarget fr L α β s)
    (h : ∀ y, targetPair t y x = 0) : x = 0 := by
  have a : x.1 = 0 := by
    apply subPair_self_eq_zero t _ x.1.property.1
    simpa [targetPair, matPair, subPair, opPair, mat] using h (x.1,0,0,0)
  have b : x.2.1 = 0 := by
    apply subPair_self_eq_zero t _ x.2.1.property.1
    simpa [targetPair, matPair, subPair, opPair, mat] using h (0,x.2.1,0,0)
  have w : x.2.2.1 = 0 := by
    apply subPair_self_eq_zero t _ x.2.2.1.property.1
    simpa [targetPair, matPair, subPair, opPair, mat] using h (0,0,x.2.2.1,0)
  have e : x.2.2.2 = 0 := by
    apply Subtype.ext
    apply t.faithful _ x.2.2.2.property
    simpa [targetPair, matPair, mat] using h (0,0,0,x.2.2.2)
  exact Prod.ext a (Prod.ext b (Prod.ext w e))


/-! ### Rectangular trace rules and the bounded maps of §7.4 -/

lemma trace_mul_comm (A : Matrix ι κ M) (B : Matrix κ ι M) :
    ∑ i, t.tr ((A * B) i i) = ∑ j, t.tr ((B * A) j j) := by
  simp only [Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => t.cyclic (A i j) (B j i)

theorem matPair_mul_left (Y : Matrix ι τ M) (A : Matrix ι κ M) (X : Matrix κ τ M) :
    matPair t Y (A * X) = matPair t (Aᴴ * Y) X := by
  rw [matPair_trace, matPair_trace, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem matPair_mul_right (Y : Matrix ι τ M) (X : Matrix ι κ M) (B : Matrix κ τ M) :
    matPair t Y (X * B) = matPair t (Y * Bᴴ) X := by
  rw [matPair_trace, matPair_trace, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    ← Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem matPair_sand (Y : Matrix ι δ M) (A : Matrix ι κ M) (X : Matrix κ τ M)
    (B : Matrix τ δ M) : matPair t Y (A * X * B) = matPair t (Aᴴ * Y * Bᴴ) X := by
  rw [matPair_mul_right, matPair_mul_left, Matrix.mul_assoc]

theorem matPair_adj (Y : Matrix κ ι M) (X : Matrix ι κ M) :
    matPair t Y Xᴴ = matPair t Yᴴ X := by
  rw [matPair_symm, matPair_trace, matPair_trace, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_conjTranspose, trace_mul_comm]

theorem sand_adjoint (A : Matrix ι κ M) (B : Matrix τ δ M) :
    IsAdjoint (opPair t) (opPair t) (sand A B) (sand Aᴴ Bᴴ) :=
  fun x y => matPair_sand t (mat y) A (mat x) B

def adjCL : CStarMatrix ι κ M →L[ℝ] CStarMatrix κ ι M where
  toFun x := ofMatrix (mat x)ᴴ
  map_add' x y := Matrix.conjTranspose_add (mat x) (mat y)
  map_smul' r x := by
    change (r • mat x)ᴴ = r • (mat x)ᴴ
    simp
  cont := ci.comp co.matrix_conjTranspose

theorem adjCL_adjoint :
    IsAdjoint (opPair t) (opPair t) (adjCL : CStarMatrix ι κ M →L[ℝ] _) adjCL :=
  fun x y => matPair_adj t (mat y) (mat x)

def selfPart : CStarMatrix ι ι M →L[ℝ] CStarMatrix ι ι M :=
  (1/2 : ℝ) • (ContinuousLinearMap.id ℝ _ + adjCL)

theorem selfPart_adjoint :
    IsAdjoint (opPair t) (opPair t) (selfPart (ι := ι)) selfPart :=
  ((IsAdjoint.id _).add (adjCL_adjoint t) (opPair_isPairing t) (opPair_isPairing t)).smul
    (opPair_isPairing t) (opPair_isPairing t) _

def entryCL (i : ι) (j : κ) : CStarMatrix ι κ M →L[ℝ] M where
  toFun x := mat x i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := co.matrix_elem i j

section Single
variable [DecidableEq ι] [DecidableEq κ]

def singleMat (i : ι) (j : κ) (x : M) : Matrix ι κ M :=
  Matrix.of fun a b => if a = i then (if b = j then x else 0) else 0

def singleCL (i : ι) (j : κ) : M →L[ℝ] CStarMatrix ι κ M where
  toFun x := ofMatrix (singleMat i j x)
  map_add' x y := by
    change singleMat i j (x+y) = singleMat i j x + singleMat i j y
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [singleMat, ha, hb]
  map_smul' r x := by
    change singleMat i j (r • x) = r • singleMat i j x
    ext a b
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [singleMat, ha, hb]
  cont := ci.comp (continuous_matrix fun a b => by
    by_cases ha : a = i <;> by_cases hb : b = j <;> simp [singleMat, ha, hb, continuous_const]
    exact continuous_id)

theorem entry_adjoint (i : ι) (j : κ) :
    IsAdjoint (opPair t) (elemPair t) (entryCL i j) (singleCL i j) := by
  intro X y
  change elemPair t y (mat X i j) = matPair t (singleMat i j y) (mat X)
  simp [matPair, elemPair, singleMat, apply_ite, ite_mul]
end Single

def columnCL (j : κ) : CStarMatrix ι κ M →L[ℝ] CStarMatrix ι (Fin 1) M where
  toFun x := ofMatrix (Matrix.of fun i _ => mat x i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ci.comp (continuous_matrix fun i _ => co.matrix_elem i j)

def putColumn [DecidableEq κ] (j : κ) : CStarMatrix ι (Fin 1) M →L[ℝ] CStarMatrix ι κ M where
  toFun x := ofMatrix (Matrix.of fun i k => if k = j then mat x i 0 else 0)
  map_add' x y := by
    apply ofMatrix.symm.injective
    ext i k
    change (if k = j then mat x i 0 + mat y i 0 else 0) =
      (if k = j then mat x i 0 else 0) + (if k = j then mat y i 0 else 0)
    split <;> simp
  map_smul' r x := by
    apply ofMatrix.symm.injective
    ext i k
    change (if k = j then r • mat x i 0 else 0) = r • (if k = j then mat x i 0 else 0)
    split <;> simp
  cont := ci.comp (continuous_matrix fun i k => by
    by_cases h : k = j <;> simp only [Matrix.of_apply, h, if_true, if_false]
    · exact co.matrix_elem i 0
    · exact continuous_const)

theorem column_adjoint [DecidableEq κ] (j : κ) :
    IsAdjoint (opPair t) (opPair t) (columnCL (ι := ι) j) (putColumn j) := by
  intro X Y
  change matPair t (mat Y) (Matrix.of fun i _ => mat X i j) =
    matPair t (Matrix.of fun i k => if k = j then mat Y i 0 else 0) (mat X)
  simp [matPair, apply_ite, ite_mul, Fin.sum_univ_one]

def diagCopy [DecidableEq ι] : M →L[ℝ] CStarMatrix ι ι M where
  toFun x := ofMatrix (Matrix.diagonal fun _ => x)
  map_add' x y := by
    change (Matrix.diagonal fun _ : ι => x+y) =
      (Matrix.diagonal fun _ => x) + (Matrix.diagonal fun _ => y)
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
  map_smul' r x := by
    change (Matrix.diagonal fun _ : ι => r • x) = r • (Matrix.diagonal fun _ => x)
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
  cont := ci.comp (continuous_matrix fun i j => by
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h, continuous_const]
    exact continuous_id)

def diagSum : CStarMatrix ι ι M →L[ℝ] M where
  toFun x := ∑ i, mat x i i
  map_add' x y := Finset.sum_add_distrib
  map_smul' r x := by
    change ∑ i, r • mat x i i = r • ∑ i, mat x i i
    rw [Finset.smul_sum]
  cont := continuous_finset_sum _ fun i _ => co.matrix_elem i i

theorem diagCopy_adjoint [DecidableEq ι] :
    IsAdjoint (elemPair t) (opPair t) (diagCopy (ι := ι)) diagSum := by
  intro x Y
  change matPair t (mat Y) (Matrix.diagonal fun _ => x) =
    elemPair t (∑ i, mat Y i i) x
  simp [matPair, elemPair, Matrix.diagonal_apply, mul_ite, apply_ite, star_sum, Finset.sum_mul]


/-! ### Orthogonal projections. On an ambient matrix over M, the right
corner support must also be imposed when projecting onto W. -/

variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
local notation "H" => (Irow L - P fr L α)
local notation "Π₀" => L20.Pi fr L α β s
local notation "up" => PU fr L α
local notation "lo" => PL fr L α β s

lemma matPair_box [DecidableEq ι] {R : Matrix ι ι M} (h : Projection R)
    (Y X : Matrix ι ι M) : matPair t Y (box R X) = matPair t (box R Y) X := by
  rw [box, matPair_sand, show Rᴴ = R from h.sa, box]

section
include base

lemma matPair_PU (Y X : L20.Sq n M) : matPair t Y (up X) = matPair t (up Y) X := by
  rw [PU, matPair_add, matPair_box t (topFrame base).proj, matPair_box t (firstFrame base).proj,
    ← matPair_add_left, PU]

lemma matPair_PL (Y X : L20.Sq n M) : matPair t Y (lo X) = matPair t (lo Y) X := by
  rw [PL, matPair_sub, matPair_box t (secondFrame base).proj, matPair_box t (zFrame base).proj,
    ← matPair_sub_left, PL]
end

def saPart (X : Matrix ι ι M) := (1/2 : ℝ) • (X + Xᴴ)
omit [Fintype ι] in
lemma saPart_sa (X : Matrix ι ι M) : (saPart X)ᴴ = saPart X := by
  simp [saPart, add_comm]
omit [Fintype ι] in
lemma saPart_fixed {X : Matrix ι ι M} (h : Xᴴ = X) : saPart X = X := by
  rw [saPart, h, ← two_smul ℝ X, smul_smul, show (1/2:ℝ)*2 = 1 by norm_num, one_smul]
lemma matPair_saPart (Y X : Matrix ι ι M) :
    matPair t Y (saPart X) = matPair t (saPart Y) X :=
  selfPart_adjoint t (ofMatrix X) (ofMatrix Y)

def projA (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    CStarMatrix (Row n) (Row n) M →L[ℝ] SpaceA fr L α :=
  ((PUclm fr L α).comp selfPart).codRestrict _ (by
    intro X
    change ofMatrix (up (saPart (mat X))) ∈ _
    rw [mem_spaceA_iff base]
    exact ⟨PU_sup base _, PU_sa base (saPart_sa _), PU_idem base _⟩)

def projB (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    CStarMatrix (Row n) (Row n) M →L[ℝ] SpaceB fr L α β s :=
  ((PLclm fr L α β s).comp selfPart).codRestrict _ (by
    intro X
    change ofMatrix (lo (saPart (mat X))) ∈ _
    rw [mem_spaceB_iff base]
    exact ⟨PL_sup base _, PL_sa base (saPart_sa _), PL_idem base _⟩)

abbrev WMat (L : LocalModel m M) := ↥(supportedSpace L (Row n) (Fin 2))

def inclW (fr : RealFrame m) (L : LocalModel m M) (α : ℝ) :
    SpaceW fr L α →L[ℝ] WMat L :=
  (SpaceW fr L α).subtypeL.codRestrict _ (fun W => W.property.1)

def projWFull (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    CStarMatrix (Row n) (Fin 2) M →L[ℝ] SpaceW fr L α :=
  (sand H (unitE L (Fin 2))).codRestrict _ (by
    intro X
    change ofMatrix (H * mat X * unitE L (Fin 2)) ∈ _
    rw [mem_spaceW_iff]
    have hu : Supported L (unitE L (Fin 2)) :=
      Supported.of_eq (unit_proj L _).sq (unit_proj L _).sq
    refine ⟨ends (firstFrame base).rs hu _, ?_⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, (firstFrame base).proj.sq])

def projW (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    WMat L →L[ℝ] SpaceW fr L α :=
  (projWFull base).comp (supportedSpace L _ _).subtypeL

def projElem (L : LocalModel m M) : CornerElem L →L[ℝ] CornerElem L :=
  ContinuousLinearMap.id ℝ _

def compressElem (L : LocalModel m M) : M →L[ℝ] CornerElem L where
  toFun := readC L
  map_add' x y := by
    apply Subtype.ext
    change L.e * (x + y) * L.e = L.e * x * L.e + L.e * y * L.e
    rw [mul_add, add_mul]
  map_smul' r x := by
    apply Subtype.ext
    change L.e * (r • x) * L.e = r • (L.e * x * L.e)
    rw [mul_smul_comm, smul_mul_assoc]
  cont := ((continuous_const.mul continuous_id).mul continuous_const).subtype_mk _

theorem projElem_adjoint : IsAdjoint (cornerPair t) (cornerPair t) (projElem L) (projElem L) :=
  IsAdjoint.id _

theorem compressElem_adjoint :
    IsAdjoint (cornerPair t) (elemPair t) (CornerElem L).subtypeL (compressElem L) := by
  intro x y
  change t.tr (star y * x.val) = t.tr (star (L.e * y * L.e) * x.val)
  rw [star_mul, star_mul, L.he.sa, mul_assoc, mul_assoc, x.property.1,
    t.cyclic L.e, mul_assoc, x.property.2]

section
include base

theorem projA_apply (X : CStarMatrix (Row n) (Row n) M) :
    mat (projA base X).val = up (saPart (mat X)) := rfl
theorem projB_apply (X : CStarMatrix (Row n) (Row n) M) :
    mat (projB base X).val = lo (saPart (mat X)) := rfl
theorem projW_apply (X : WMat L) : mat (projW base X).val = H * mat X.val := by
  change H * mat X.val * unitE L (Fin 2) = _
  rw [Matrix.mul_assoc, (show Supported L (mat X.val) from X.property).right]

theorem projA_fixed (A : SpaceA fr L α) : projA base A.val = A := by
  obtain ⟨_, sa, h⟩ := (mem_spaceA_iff base (mat A.val)).mp A.property
  apply Subtype.ext
  apply ofMatrix.symm.injective
  change up (saPart (mat A.val)) = mat A.val
  rw [saPart_fixed sa, h]

theorem projB_fixed (B : SpaceB fr L α β s) : projB base B.val = B := by
  obtain ⟨_, sa, h⟩ := (mem_spaceB_iff base (mat B.val)).mp B.property
  apply Subtype.ext
  apply ofMatrix.symm.injective
  change lo (saPart (mat B.val)) = mat B.val
  rw [saPart_fixed sa, h]

theorem projW_fixed (W : SpaceW fr L α) : projW base (inclW fr L α W) = W := by
  apply Subtype.ext
  apply ofMatrix.symm.injective
  exact (projW_apply base _).trans ((mem_spaceW_iff (fr := fr) (α := α)
    (L := L) (mat W.val)).mp W.property).2

theorem projA_adjoint :
    IsAdjoint (subPair t) (opPair t) (SpaceA fr L α).subtypeL (projA base) := by
  intro A X
  obtain ⟨_, sa, h⟩ := (mem_spaceA_iff base (mat A.val)).mp A.property
  change matPair t (mat X) (mat A.val) = matPair t (up (saPart (mat X))) (mat A.val)
  rw [← matPair_PU t base, h, ← matPair_saPart, saPart_fixed sa]

theorem projB_adjoint :
    IsAdjoint (subPair t) (opPair t) (SpaceB fr L α β s).subtypeL (projB base) := by
  intro B X
  obtain ⟨_, sa, h⟩ := (mem_spaceB_iff base (mat B.val)).mp B.property
  change matPair t (mat X) (mat B.val) = matPair t (lo (saPart (mat X))) (mat B.val)
  rw [← matPair_PL t base, h, ← matPair_saPart, saPart_fixed sa]

theorem projWFull_adjoint :
    IsAdjoint (subPair t) (opPair t) (SpaceW fr L α).subtypeL (projWFull base) := by
  intro W X
  obtain ⟨hw, h⟩ := (mem_spaceW_iff (fr := fr) (α := α) (L := L) (mat W.val)).mp W.property
  change matPair t (mat X) (mat W.val) =
    matPair t (H * mat X * unitE L (Fin 2)) (mat W.val)
  rw [matPair_symm t (H * _ * _), matPair_sand, show Hᴴ = H from (firstFrame base).proj.sa,
    unit_sa, h, hw.right, matPair_symm]

theorem projW_adjoint :
    IsAdjoint (subPair t) (subPair t) (inclW fr L α) (projW base) :=
  fun W X => projWFull_adjoint t base W X.val
end


/-! ### Equation (7.5) -/

def lambdaMat (x : M) : Matrix (Fin 1) (Fin 1) M := Matrix.of fun _ _ => x

def Rformula (y : LTarget fr L α β s) : L20.Sq n M :=
  mat y.1.val * L.D_s s - L.D_s s * mat y.2.1.val -
    mat y.2.2.1.val * (Qb_row L)ᴴ -
    p_row L * lambdaMat y.2.2.2.val * (q_row L)ᴴ * Π₀

include base in
lemma D_supported : Supported L (L.D_s s) := by
  intro i j
  rw [LocalModel.D_s, Matrix.diagonal_apply]
  split
  · cases i using Fin.cases
    · exact base.base.input.s_corner
    · simp [InCorner, mul_smul_comm, smul_mul_assoc, L.he.sq]
  · exact (CornerElem L).zero_mem

include base in
theorem Rformula_supported (y : LTarget fr L α β s) : Supported L (Rformula y) := by
  have a : Supported L (mat y.1.val) := y.1.property.1
  have b : Supported L (mat y.2.1.val) := y.2.1.property.1
  have w : Supported L (mat y.2.2.1.val) := y.2.2.1.property.1
  exact sup_sub (sup_sub (sup_sub (a.mul (D_supported base)) ((D_supported base).mul b))
    (w.mul (Qb_supported L).adj))
    ((ends (p_supported L) (q_supported L).adj _).mul (secondFrame base).rs)

def Rmap (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    LTarget fr L α β s →L[ℝ] RowMat L where
  toFun y := ⟨ofMatrix (Rformula y), Rformula_supported base y⟩
  map_add' x y := by
    apply Subtype.ext
    apply ofMatrix.symm.injective
    change Rformula (x+y) = Rformula x + Rformula y
    have lm (a b : M) : lambdaMat (a+b) = lambdaMat a + lambdaMat b := rfl
    have ma {i j : Type} (a b : CStarMatrix i j M) : mat (a+b) = mat a + mat b := rfl
    simp only [Rformula, Prod.fst_add, Prod.snd_add, Submodule.coe_add, ma, lm,
      Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' r x := by
    apply Subtype.ext
    apply ofMatrix.symm.injective
    change Rformula (r • x) = r • Rformula x
    have lm (a : M) : lambdaMat (r • a) = r • lambdaMat a := rfl
    have ma {i j : Type} (a : CStarMatrix i j M) : mat (r • a) = r • mat a := rfl
    simp only [Rformula, Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul_of_tower,
      ma, lm, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
  cont := by
    have ha : Continuous (fun y : LTarget fr L α β s => mat y.1.val) :=
      co.comp (continuous_subtype_val.comp continuous_fst)
    have hb : Continuous (fun y : LTarget fr L α β s => mat y.2.1.val) :=
      co.comp (continuous_subtype_val.comp continuous_snd.fst)
    have hw : Continuous (fun y : LTarget fr L α β s => mat y.2.2.1.val) :=
      co.comp (continuous_subtype_val.comp continuous_snd.snd.fst)
    have he : Continuous (fun y : LTarget fr L α β s => lambdaMat y.2.2.2.val) :=
      continuous_matrix fun _ _ => continuous_subtype_val.comp continuous_snd.snd.snd
    exact (ci.comp ((((ha.matrix_mul continuous_const).sub
      (continuous_const.matrix_mul hb)).sub (hw.matrix_mul continuous_const)).sub
      (((continuous_const.matrix_mul he).matrix_mul continuous_const).matrix_mul
        continuous_const))).subtype_mk _

theorem Rmap_apply (y : LTarget fr L α β s) :
    mat (Rmap base y).val = mat y.1.val * L.D_s s - L.D_s s * mat y.2.1.val -
      mat y.2.2.1.val * (Qb_row L)ᴴ -
      p_row L * lambdaMat y.2.2.2.val * (q_row L)ᴴ * Π₀ := rfl

section
include base

theorem pair_A (A : SpaceA fr L α) (V : L20.Sq n M) :
    matPair t (mat A.val) (up (V * L.D_s s + L.D_s s * Vᴴ)) =
      2 * matPair t (mat A.val * L.D_s s) V := by
  obtain ⟨_, sa, h⟩ := (mem_spaceA_iff base (mat A.val)).mp A.property
  rw [matPair_PU t base, h, matPair_add, matPair_mul_right, D_sa base,
    matPair_mul_left, matPair_adj, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, sa, two_mul]

theorem pair_B (B : SpaceB fr L α β s) (V : L20.Sq n M) :
    matPair t (mat B.val) (lo (-(L.D_s s * V + Vᴴ * L.D_s s))) =
      -2 * matPair t (L.D_s s * mat B.val) V := by
  obtain ⟨_, sa, h⟩ := (mem_spaceB_iff base (mat B.val)).mp B.property
  rw [matPair_PL t base, h, matPair_neg, matPair_add, matPair_mul_left,
    matPair_mul_right, matPair_adj, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, sa, D_sa base, neg_mul, two_mul]

theorem pair_W (W : SpaceW fr L α) (V : L20.Sq n M) :
    matPair t (mat W.val) ((-2:ℝ) • (H * V * Qb_row L)) =
      -2 * matPair t (mat W.val * (Qb_row L)ᴴ) V := by
  have h := ((mem_spaceW_iff (fr := fr) (α := α) (L := L) (mat W.val)).mp W.property).2
  rw [matPair_smul, matPair_sand, show Hᴴ = H from (firstFrame base).proj.sa, h]

theorem pair_lambda (a : CornerElem L) (V : L20.Sq n M) :
    t.tr (star a.val * ((-2:ℝ) • (((p_row L)ᴴ * V * Π₀ * q_row L) 0 0))) =
      -2 * matPair t (p_row L * lambdaMat a.val * (q_row L)ᴴ * Π₀) V := by
  have h (X : Matrix (Fin 1) (Fin 1) M) :
      t.tr (star a.val * X 0 0) = matPair t (lambdaMat a.val) X := by
    simp [matPair, lambdaMat, Fin.sum_univ_one]
  rw [mul_smul_comm, map_smul, smul_eq_mul, h, matPair_mul_right, matPair_sand,
    Matrix.conjTranspose_conjTranspose, show Π₀ᴴ = Π₀ from (secondFrame base).proj.sa,
    ← Matrix.mul_assoc (p_row L) (lambdaMat a.val)]
end

theorem Lmap_adjoint (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (t : CornerTrace L) :
    IsAdjoint (rowPair t) (targetPair t) (L20.Lmap base) ((2 : ℝ) • Rmap base) := by
  intro V y
  obtain ⟨a,b,w,e⟩ := Lmap_apply base V
  unfold targetPair
  rw [a, b, w, e, pair_A t base, pair_B t base, pair_W t base, pair_lambda t base,
    ContinuousLinearMap.smul_apply, (rowPair_isPairing t).smul_left]
  unfold rowPair
  rw [Rmap_apply, matPair_sub_left, matPair_sub_left, matPair_sub_left]
  ring

theorem right_inverse_of_left_inverse
    (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (t : CornerTrace L)
    (J : RowMat L →L[ℝ] LTarget fr L α β s)
    (Jdag : LTarget fr L α β s →L[ℝ] RowMat L)
    (hadj : IsAdjoint (rowPair t) (targetPair t) J Jdag)
    (hleft : ∀ y, J (Rmap base y) = y) :
    ∀ y, L20.Lmap base ((1 / 2 : ℝ) • Jdag y) = y := by
  intro y
  apply sub_eq_zero.mp
  apply targetPair_nondegenerate t
  intro x
  rw [(targetPair_isPairing t).sub, Lmap_adjoint base t, ContinuousLinearMap.smul_apply,
    (rowPair_isPairing t).smul_left, (rowPair_isPairing t).smul, (rowPair_isPairing t).symm,
    ← hadj, hleft, (targetPair_isPairing t).symm y x]
  ring


/-- The adjoint equation and the implication used in L25. The construction
of J and its bounded adjoint is left to the recovery steps L22–L25. -/
theorem result (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (t : CornerTrace L) :
    IsAdjoint (rowPair t) (targetPair t) (L20.Lmap base) ((2 : ℝ) • Rmap base) ∧
    ∀ (J : RowMat L →L[ℝ] LTarget fr L α β s)
      (Jdag : LTarget fr L α β s →L[ℝ] RowMat L),
      IsAdjoint (rowPair t) (targetPair t) J Jdag →
      (∀ y, J (Rmap base y) = y) →
      ∀ y, L20.Lmap base ((1 / 2 : ℝ) • Jdag y) = y :=
  ⟨Lmap_adjoint base t, right_inverse_of_left_inverse base t⟩

theorem result_II1 [WStarAlgebra M] (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
    (F : II1 M) (he : 0 < F.tr L.e) :
    let t := CornerTrace.ofII1 F he
    IsAdjoint (rowPair t) (targetPair t) (L20.Lmap base) ((2 : ℝ) • Rmap base) ∧
    ∀ (J : RowMat L →L[ℝ] LTarget fr L α β s)
      (Jdag : LTarget fr L α β s →L[ℝ] RowMat L),
      IsAdjoint (rowPair t) (targetPair t) J Jdag →
      (∀ y, J (Rmap base y) = y) →
      ∀ y, L20.Lmap base ((1 / 2 : ℝ) • Jdag y) = y :=
  result base (CornerTrace.ofII1 F he)

end
end Compression.Work.L21

