import Approved
import Nodes.L16
import Nodes.L21
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! L22 · §7.6 普通块的恢复。共同对角项仅在坐标指标上重复。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
open CStarMatrix (ofMatrix)
namespace Compression.Work.L22
open L14 L17 L18 L19 L20 L21
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000
universe u
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
variable {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s : M}
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

/- L16 的四个未知块为 A、B、u、独立行 v。最后一个方程是迹。 -/
abbrev VarIdx := L16.ColI
abbrev EqIdx := L16.RowI

def D₀ (fr : RealFrame m) : Matrix (EqIdx n) (VarIdx n) ℝ :=
  L16.coeff m.D m.b fr.Hstar (1 - fr.P_V)

theorem D₀_inj (hA : CondA fr) : Function.Injective (D₀ fr).mulVec := by
  have h := L16.pA_good fr hA
  have hv := L16.gram_unit fr.gram
  rw [L16.pA, L16.Q_eq (by rw [hv]; exact one_ne_zero : L16.d fr.V ≠ 0),
    hv, one_smul, L16.P_unit fr.gram] at h
  exact L16.gram_inj h.ne'

theorem D₀_injective (hA : CondA fr) (v : VarIdx n → ℝ)
    (hv : D₀ fr *ᵥ v = 0) : v = 0 :=
  D₀_inj hA (hv.trans (Matrix.mulVec_zero _).symm)

-- node.py 的 --decl 只接受 ASCII 标识符。
theorem D0_injective (hA : CondA fr) (v : VarIdx n → ℝ)
    (hv : D₀ fr *ᵥ v = 0) : v = 0 := D₀_injective hA v hv

def G₀ (fr : RealFrame m) := (D₀ fr)ᵀ * D₀ fr
theorem G₀_posDef (hA : CondA fr) : (G₀ fr).PosDef := by
  simpa only [G₀, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] using
    Matrix.PosDef.one.conjTranspose_mul_mul_same (D₀_inj hA)

def L_inv (fr : RealFrame m) : Matrix (VarIdx n) (EqIdx n) ℝ :=
  (G₀ fr)⁻¹ * (D₀ fr)ᵀ

theorem L_inv_mul (hA : CondA fr) : L_inv fr * D₀ fr = 1 := by
  rw [L_inv, Matrix.mul_assoc]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (G₀_posDef hA).det_pos.ne')

section Tuple
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

def applyReal (C : Matrix ι κ ℝ) : (κ → E) →L[ℝ] (ι → E) where
  toFun v i := ∑ k, C i k • v k
  map_add' x y := by funext i; simp [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
  cont := continuous_pi fun _ => continuous_finset_sum _ fun k _ =>
    continuous_const.smul (continuous_apply k)

omit [Fintype ι] in
theorem applyReal_apply (C : Matrix ι κ ℝ) (v : κ → E) (i : ι) :
    applyReal C v i = ∑ k, C i k • v k := rfl

omit [Fintype ι] in
theorem applyReal_mul (C : Matrix ι κ ℝ) (B : Matrix κ τ ℝ) (v : τ → E) :
    applyReal (C * B) v = applyReal C (applyReal B v) := by
  funext i
  simp only [applyReal_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]

theorem applyReal_one [DecidableEq ι] (v : ι → E) :
    applyReal (1 : Matrix ι ι ℝ) v = v := by
  funext i
  simp [applyReal_apply, Matrix.one_apply, ite_smul]

def mass (C : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ k, |C i k|
lemma mass_nonneg (C : Matrix ι κ ℝ) : 0 ≤ mass C := by unfold mass; positivity

theorem applyReal_bound (C : Matrix ι κ ℝ) :
    ‖applyReal (E := E) C‖ ≤ ∑ i, ∑ k, |C i k| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mass_nonneg C)
  intro v
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg (mass_nonneg C) (norm_nonneg v))).mpr fun i => ?_
  rw [applyReal_apply]
  refine (norm_sum_le _ _).trans ?_
  have hi : ∑ k, |C i k| ≤ mass C :=
    Finset.single_le_sum (f := fun j => ∑ k, |C j k|) (fun _ _ => by positivity)
      (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (norm_nonneg v))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v k) (abs_nonneg _)

def tuplePair (t : CornerTrace L) (w v : ι → M) : ℝ := ∑ i, t.tr (star (w i) * v i)

theorem applyReal_adjoint (t : CornerTrace L) (C : Matrix ι κ ℝ) :
    IsAdjoint (tuplePair t) (tuplePair t) (applyReal C) (applyReal Cᵀ) := by
  intro v w
  simp only [tuplePair, applyReal_apply, Matrix.transpose_apply, star_sum, star_smul,
    star_trivial, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum]
  rw [Finset.sum_comm]
end Tuple


local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

abbrev OrdOut (L : LocalModel m M) :=
  ↥(supportedSpace L (Fin n) (Fin n)) × ↥(supportedSpace L (Fin n) (Fin n)) ×
  ↥(supportedSpace L (Fin n) (Fin 1))

def ordPair (t : CornerTrace L) (y x : OrdOut L) :=
  subPair t y.1 x.1 + subPair t y.2.1 x.2.1 + subPair t y.2.2 x.2.2

theorem ordPair_isPairing (t : CornerTrace L) : IsPairing (ordPair t) := by
  have a := subPair_isPairing (S := supportedSpace L (Fin n) (Fin n)) t
  have b := subPair_isPairing (S := supportedSpace L (Fin n) (Fin 1)) t
  unfold ordPair
  constructor
  · intro x y
    rw [a.symm x.1, a.symm x.2.1, b.symm]
  · intro x y z
    simp only [Prod.fst_add, Prod.snd_add, a.add, b.add]
    ring
  · intro r x y
    simp only [Prod.smul_fst, Prod.smul_snd, a.smul, b.smul, mul_add]
  · exact ((a.continuous.comp (continuous_fst.fst.prodMk continuous_snd.fst)).add
      (a.continuous.comp (continuous_fst.snd.fst.prodMk continuous_snd.snd.fst))).add
      (b.continuous.comp (continuous_fst.snd.snd.prodMk continuous_snd.snd.snd))

def oo (X : L20.Sq n M) := X.submatrix Fin.succ Fin.succ

def packVars (A B : Matrix (Fin n) (Fin n) M) (u v : Fin n → M) : VarIdx n → M :=
  Sum.elim (fun ij => A ij.1 ij.2) (Sum.elim (fun ij => B ij.1 ij.2) (Sum.elim u v))

def packOrd (z : OrdOut L) : VarIdx n → M :=
  packVars (mat z.1.val) (mat z.2.1.val) (fun i => mat z.2.2.val i 0) 0

def fillEq (R : RowMat L) : EqIdx n → M :=
  let X := oo (mat R.val)
  Sum.elim (fun ij => X ij.1 ij.2) (Sum.elim (fun ij => Xᴴ ij.1 ij.2) 0)

def firstEq (v : EqIdx n → M) := Matrix.of fun i j => v (.inl (i,j))
def secondEq (v : EqIdx n → M) := Matrix.of fun i j => v (.inr (.inl (i,j)))
def pad (X : Matrix (Fin n) (Fin n) M) : L20.Sq n M :=
  Matrix.of (Fin.cons 0 fun i => Fin.cons 0 (X i))

def inside (L : LocalModel m M) {I : Type} (v : I → M) := ∀ i, v i ∈ CornerElem L

omit [Fintype ι] in
lemma applyReal_inside {v : κ → M} (C : Matrix ι κ ℝ) (h : inside L v) :
    inside L (applyReal C v) := fun _ =>
  (CornerElem L).sum_mem fun _ _ => (CornerElem L).smul_mem _ (h _)

lemma pack_inside (z : OrdOut L) : inside L (packOrd z) := by
  rintro (⟨i,j⟩|⟨i,j⟩|i|i)
  · exact z.1.property i j
  · exact z.2.1.property i j
  · exact z.2.2.property i 0
  · exact (CornerElem L).zero_mem

lemma fill_inside (R : RowMat L) : inside L (fillEq R) := by
  have h : Supported L (oo (mat R.val)) := fun i j => R.property i.succ j.succ
  rintro (⟨i,j⟩|⟨i,j⟩|i)
  · exact h i j
  · exact h.adj i j
  · exact (CornerElem L).zero_mem

def readOrd (v : VarIdx n → M) (h : inside L v) : OrdOut L :=
  (⟨ofMatrix (Matrix.of fun i j => v (.inl (i,j))), fun i j => h (.inl (i,j))⟩,
   ⟨ofMatrix (Matrix.of fun i j => v (.inr (.inl (i,j)))), fun i j => h (.inr (.inl (i,j)))⟩,
   ⟨ofMatrix (Matrix.of fun i _ => v (.inr (.inr (.inl i)))), fun i _ => h (.inr (.inr (.inl i)))⟩)

def putRow (v : EqIdx n → M) (h : inside L v) : RowMat L :=
  ⟨ofMatrix (pad (firstEq v + (secondEq v)ᴴ)), by
    have a : Supported L (firstEq v) := fun i j => h (.inl (i,j))
    have b : Supported L (secondEq v) := fun i j => h (.inr (.inl (i,j)))
    intro i j
    cases i using Fin.cases
    · exact (CornerElem L).zero_mem
    · cases j using Fin.cases
      · exact (CornerElem L).zero_mem
      · exact sup_add a b.adj _ _⟩

lemma read_pair (t : CornerTrace L) (v : VarIdx n → M) (h : inside L v) (z : OrdOut L) :
    ordPair t z (readOrd v h) = tuplePair t (packOrd z) v := by
  simp only [ordPair, subPair, opPair, matPair, tuplePair, Fintype.sum_sum_type,
    Fintype.sum_prod_type, packOrd, packVars, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    star_zero, zero_mul, map_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_one, add_assoc]
  rfl

lemma pad_pair (t : CornerTrace L) (Y : Matrix (Fin n) (Fin n) M) (X : L20.Sq n M) :
    matPair t (pad Y) X = matPair t Y (oo X) := by
  simp [matPair, pad, Fin.sum_univ_succ, oo]

lemma fill_pair (t : CornerTrace L) (v : EqIdx n → M) (h : inside L v) (R : RowMat L) :
    tuplePair t v (fillEq R) = rowPair t (putRow v h) R := by
  change _ = matPair t (pad (firstEq v + (secondEq v)ᴴ)) (mat R.val)
  rw [pad_pair, matPair_add_left, ← matPair_adj]
  simp only [tuplePair, fillEq, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero, map_zero, Finset.sum_const_zero,
    add_zero, matPair, firstEq, secondEq, Matrix.of_apply]

def recoverLin (fr : RealFrame m) (L : LocalModel m M) : RowMat L →ₗ[ℝ] OrdOut L where
  toFun R := readOrd _ (applyReal_inside (L_inv fr) (fill_inside R))
  map_add' R S := by
    have e : fillEq (R+S) = fillEq R + fillEq S := by
      funext i
      rcases i with ⟨i,j⟩|⟨i,j⟩|i
      · rfl
      · exact star_add _ _
      · exact (add_zero (0 : M)).symm
    simp only [e, map_add]
    rfl
  map_smul' r R := by
    have e : fillEq (r • R) = r • fillEq R := by
      funext i
      rcases i with ⟨i,j⟩|⟨i,j⟩|i
      · rfl
      · exact (star_smul r (mat R.val j.succ i.succ)).trans (by rw [star_trivial]; rfl)
      · exact (smul_zero r).symm
    simp only [e, map_smul]
    rfl

def dagLin (fr : RealFrame m) (L : LocalModel m M) : OrdOut L →ₗ[ℝ] RowMat L where
  toFun z := putRow _ (applyReal_inside (L_inv fr)ᵀ (pack_inside z))
  map_add' x y := by
    have e : packOrd (x+y) = packOrd x + packOrd y := by
      funext i
      rcases i with i|i|i|i
      · rfl
      · rfl
      · rfl
      · exact (add_zero (0 : M)).symm
    simp only [e, map_add]
    apply Subtype.ext
    apply ofMatrix.symm.injective
    ext i j
    cases i using Fin.cases
    · exact (add_zero (0 : M)).symm
    · cases j using Fin.cases
      · exact (add_zero (0 : M)).symm
      · rename_i i j
        let v := applyReal (L_inv fr)ᵀ (packOrd x)
        let w := applyReal (L_inv fr)ᵀ (packOrd y)
        change (firstEq v i j + firstEq w i j) + star (secondEq v j i + secondEq w j i) =
          (firstEq v i j + star (secondEq v j i)) + (firstEq w i j + star (secondEq w j i))
        rw [star_add, add_add_add_comm]
  map_smul' r x := by
    have e : packOrd (r • x) = r • packOrd x := by
      funext i
      rcases i with i|i|i|i
      · rfl
      · rfl
      · rfl
      · exact (smul_zero r).symm
    simp only [e, map_smul, RingHom.id_apply]
    apply Subtype.ext
    apply ofMatrix.symm.injective
    ext i j
    cases i using Fin.cases
    · exact (smul_zero r).symm
    · cases j using Fin.cases
      · exact (smul_zero r).symm
      · rename_i i j
        let v := applyReal (L_inv fr)ᵀ (packOrd x)
        change r • firstEq v i j + star (r • secondEq v j i) =
          r • (firstEq v i j + star (secondEq v j i))
        rw [star_smul, star_trivial, smul_add]


lemma fill_bound (R : RowMat L) : ‖fillEq R‖ ≤ ‖R‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg R)).mpr
  rintro (⟨i,j⟩|⟨i,j⟩|i)
  · exact norm_entry (mat R.val) i.succ j.succ
  · change ‖star (mat R.val j.succ i.succ)‖ ≤ _
    rw [norm_star]
    exact norm_entry (mat R.val) j.succ i.succ
  · exact (norm_zero (E := M)).le.trans (norm_nonneg R)

lemma pack_bound (z : OrdOut L) : ‖packOrd z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  have a : ‖z.1‖ ≤ ‖z‖ := le_max_left _ _
  have b : ‖z.2‖ ≤ ‖z‖ := le_max_right _ _
  rintro (⟨i,j⟩|⟨i,j⟩|i|i)
  · exact (norm_entry (mat z.1.val) i j).trans a
  · exact (norm_entry (mat z.2.1.val) i j).trans ((le_max_left _ _).trans b)
  · exact (norm_entry (mat z.2.2.val) i 0).trans ((le_max_right _ _).trans b)
  · exact (norm_zero (E := M)).le.trans (norm_nonneg z)

lemma read_bound (v : VarIdx n → M) (h : inside L v) :
    ‖readOrd v h‖ ≤ ((n:ℝ) + 1)^2 * ‖v‖ := by
  have a : (n:ℝ)^2 ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have b : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  refine max_le ?_ (max_le ?_ ?_)
  · refine (op_entries (mat (readOrd v h).1.val)
      (fun i j => norm_le_pi_norm v (.inl (i,j)))).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right a (norm_nonneg v)
  · refine (op_entries (mat (readOrd v h).2.1.val)
      (fun i j => norm_le_pi_norm v (.inr (.inl (i,j))))).trans ?_
    rw [Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right a (norm_nonneg v)
  · refine (opNorm_le_sum (mat (readOrd v h).2.2.val)).trans ?_
    rw [Fin.sum_univ_one]
    refine (Finset.sum_le_sum (fun i _ => norm_le_pi_norm v (.inr (.inr (.inl i))))).trans ?_
    simpa using mul_le_mul_of_nonneg_right b (norm_nonneg v)

lemma put_bound (v : EqIdx n → M) (h : inside L v) :
    ‖putRow v h‖ ≤ ((n:ℝ) + 1)^2 * (2 * ‖v‖) := by
  refine (op_entries (pad (firstEq v + (secondEq v)ᴴ)) (b := 2 * ‖v‖) ?_).trans (by simp only [L14.Row, Fintype.card_fin, Nat.cast_add, Nat.cast_one, le_refl])
  intro i j
  have z : ‖(0:M)‖ ≤ 2 * ‖v‖ := by rw [norm_zero]; positivity
  cases i using Fin.cases
  · exact z
  · cases j using Fin.cases
    · exact z
    · rename_i i j
      rw [two_mul]
      refine (norm_add_le (firstEq v i j) (star (secondEq v j i))).trans ?_
      rw [norm_star]
      exact add_le_add (norm_le_pi_norm v (.inl (i,j))) (norm_le_pi_norm v (.inr (.inl (j,i))))

lemma applied_bound (C : Matrix ι κ ℝ) (v : κ → M) {r : ℝ} (h : ‖v‖ ≤ r) :
    ‖applyReal C v‖ ≤ mass C * r :=
  by
    have hC : ‖applyReal (E := M) C‖ ≤ mass C := applyReal_bound (E := M) C
    exact ((applyReal (E := M) C).le_opNorm v).trans
      (mul_le_mul hC h (norm_nonneg v) (mass_nonneg C))

def C_ord (fr : RealFrame m) :=
  1 + ((n:ℝ) + 1)^2 * (mass (L_inv fr) + 2 * mass (L_inv fr)ᵀ)

theorem C_ord_pos (fr : RealFrame m) : 0 < C_ord fr := by
  unfold C_ord
  have := mass_nonneg (L_inv fr)
  have := mass_nonneg (L_inv fr)ᵀ
  positivity

lemma recover_bound (fr : RealFrame m) (R : RowMat L) :
    ‖recoverLin fr L R‖ ≤ C_ord fr * ‖R‖ := by
  refine (read_bound _ (applyReal_inside (L_inv fr) (fill_inside R))).trans ?_
  refine (mul_le_mul_of_nonneg_left (applied_bound _ _ (fill_bound R)) (sq_nonneg _)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg R)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (by norm_num) (mass_nonneg (L_inv fr)ᵀ))) (sq_nonneg _)).trans
    (le_add_of_nonneg_left zero_le_one)

lemma dag_bound (fr : RealFrame m) (z : OrdOut L) :
    ‖dagLin fr L z‖ ≤ C_ord fr * ‖z‖ := by
  refine (put_bound _ (applyReal_inside (L_inv fr)ᵀ (pack_inside z))).trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (applied_bound _ _ (pack_bound z)) (by norm_num)) (sq_nonneg _)).trans ?_
  rw [← mul_assoc 2, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg z)
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mass_nonneg (L_inv fr))) (sq_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)

def recoverOrd (fr : RealFrame m) (L : LocalModel m M) : RowMat L →L[ℝ] OrdOut L :=
  (recoverLin fr L).mkContinuous (C_ord fr) (recover_bound fr)

def recoverOrdDag (fr : RealFrame m) (L : LocalModel m M) : OrdOut L →L[ℝ] RowMat L :=
  (dagLin fr L).mkContinuous (C_ord fr) (dag_bound fr)

theorem recoverOrd_adjoint (fr : RealFrame m) (t : CornerTrace L) :
    IsAdjoint (rowPair t) (ordPair t) (recoverOrd fr L) (recoverOrdDag fr L) := by
  intro R z
  exact (read_pair t _ (applyReal_inside (L_inv fr) (fill_inside R)) z).trans
    ((applyReal_adjoint t (L_inv fr) (fillEq R) (packOrd z)).trans
      (fill_pair t _ (applyReal_inside (L_inv fr)ᵀ (pack_inside z)) R))

theorem norm_bounds (fr : RealFrame m) (L : LocalModel m M) :
    ‖recoverOrd fr L‖ ≤ C_ord fr ∧ ‖recoverOrdDag fr L‖ ≤ C_ord fr :=
  ⟨ContinuousLinearMap.opNorm_le_bound _ (C_ord_pos fr).le (recover_bound fr),
   ContinuousLinearMap.opNorm_le_bound _ (C_ord_pos fr).le (dag_bound fr)⟩

theorem uniform_bounds (fr : RealFrame m) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N),
      ‖recoverOrd fr K‖ ≤ C ∧ ‖recoverOrdDag fr K‖ ≤ C :=
  ⟨C_ord fr, C_ord_pos fr, fun K => norm_bounds fr K⟩


/- §7.6. 只在普通指标上平移。 -/
def θ (A : SpaceA fr L α) : M :=
  (n : ℝ)⁻¹ • ∑ j : Fin n, mat A.val j.succ j.succ

theorem θ_corner (A : SpaceA fr L α) : InCorner L.e (θ A) :=
  (CornerElem L).smul_mem _ ((CornerElem L).sum_mem fun j _ => A.property.1 j.succ j.succ)

theorem θ_sa (A : SpaceA fr L α) : star (θ A) = θ A := by
  rw [θ, star_smul, star_trivial, star_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ =>
    congrArg (fun X => X j.succ j.succ) A.property.2.1)

def shift (X : L20.Sq n M) (a : M) := oo X - Matrix.diagonal (fun _ => a)
def A_tilde (A : SpaceA fr L α) := shift (mat A.val) (θ A)
def B_tilde (A : SpaceA fr L α) (B : SpaceB fr L α β s) := shift (mat B.val) (θ A)
def u (W : SpaceW fr L α) : Matrix (Fin n) (Fin 1) M :=
  Matrix.of fun i _ => mat W.val i.succ 1

lemma shift_supported {X : L20.Sq n M} (hX : Supported L X) (A : SpaceA fr L α) :
    Supported L (shift X (θ A)) := by
  refine L20.sup_sub (A := oo X) (fun i j => hX i.succ j.succ) ?_
  intro i j
  rw [Matrix.diagonal_apply]
  split
  · exact θ_corner A
  · exact (CornerElem L).zero_mem

def ordinary (y : LTarget fr L α β s) : OrdOut L :=
  (⟨ofMatrix (A_tilde y.1), shift_supported y.1.property.1 y.1⟩,
   ⟨ofMatrix (B_tilde y.1 y.2.1), shift_supported y.2.1.property.1 y.1⟩,
   ⟨ofMatrix (u y.2.2.1), fun i _ => y.2.2.1.property.1 i.succ 1⟩)

lemma shift_sa {X : L20.Sq n M} (hx : Xᴴ = X) (A : SpaceA fr L α) :
    (shift X (θ A))ᴴ = shift X (θ A) := by
  have ho : (oo X)ᴴ = oo X := congrArg oo hx
  rw [shift, Matrix.conjTranspose_sub, ho, Matrix.diagonal_conjTranspose]
  simp [θ_sa]

theorem trace_A_tilde (A : SpaceA fr L α) : ∑ i, A_tilde A i i = 0 := by
  have hn : n ≠ 0 := by
    rintro rfl
    have h := m.unit
    simp at h
  simp only [A_tilde, shift, oo, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply_eq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, θ]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn),
    one_smul, sub_self]


/- 逐格用任意实线性泛函检验有限个线性等式。φ 不必保持乘法或伴随。
   取伴随后的方程使用另一个泛函 φ ∘ star。 -/
def starTest (φ : Module.Dual ℝ M) : Module.Dual ℝ M where
  toFun x := φ (star x)
  map_add' x y := by simp
  map_smul' r x := by simp [star_smul]

omit [Fintype ι] in
lemma test_sa (φ : Module.Dual ℝ M) {X : Matrix ι ι M} (h : Xᴴ = X) :
    (X.map (starTest φ))ᵀ = X.map φ := by
  exact congrArg (fun Y => Y.map φ) h

variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)

theorem oo_Rmap (y : LTarget fr L α β s) (i j : Fin n) :
    oo (mat (Rmap base y).val) i j =
      m.δ j • A_tilde y.1 i j - m.δ i • B_tilde y.1 y.2.1 i j -
      m.b j • u y.2.2.1 i 0 := by
  have ha : mat y.1.val i.succ j.succ * L.e = mat y.1.val i.succ j.succ :=
    (y.1.property.1 i.succ j.succ).2
  have hb : L.e * mat y.2.1.val i.succ j.succ = mat y.2.1.val i.succ j.succ :=
    (y.2.1.property.1 i.succ j.succ).1
  have hw : mat y.2.2.1.val i.succ 1 * L.e = mat y.2.2.1.val i.succ 1 :=
    (y.2.2.1.property.1 i.succ 1).2
  have hp : (p_row L * lambdaMat y.2.2.2.val * (q_row L)ᴴ * Pi fr L α β s) i.succ j.succ = 0 := by
    simp [Matrix.mul_apply, p_row, p_col]
  simp only [oo, Rmap_apply, Matrix.submatrix_apply, Matrix.sub_apply, hp, sub_zero,
    LocalModel.D_s, Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.cons_succ,
    mul_smul_comm, smul_mul_assoc, ha, hb]
  have hq : (mat y.2.2.1.val * (Qb_row L)ᴴ) i.succ j.succ =
      m.b j • u y.2.2.1 i 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Qb_row, LocalModel.Qb, star_smul,
      L.he.sa, mul_smul_comm, hw, u]
  rw [hq]
  simp only [A_tilde, B_tilde, shift, oo, Matrix.sub_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply]
  split
  · subst j
    simp only [smul_sub]
    abel
  · simp

theorem test_first (y : LTarget fr L α β s) (φ : Module.Dual ℝ M) :
    (A_tilde y.1).map φ * m.D - m.D * (B_tilde y.1 y.2.1).map φ -
      Matrix.vecMulVec (fun i => φ (u y.2.2.1 i 0)) m.b =
      (oo (mat (Rmap base y).val)).map φ := by
  ext i j
  simp only [Matrix.sub_apply, DiagModel.D, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.vecMulVec_apply, Matrix.map_apply, oo_Rmap, map_sub, map_smul, smul_eq_mul]
  ring

theorem test_second (y : LTarget fr L α β s) (φ : Module.Dual ℝ M) :
    m.D * (A_tilde y.1).map φ - (B_tilde y.1 y.2.1).map φ * m.D -
      Matrix.vecMulVec m.b (fun i => φ (star (u y.2.2.1 i 0))) =
      (oo (mat (Rmap base y).val))ᴴ.map φ := by
  have e := congrArg Matrix.transpose (test_first base y (starTest φ))
  have a : (A_tilde y.1)ᴴ = A_tilde y.1 := shift_sa y.1.property.2.1 y.1
  have b : (B_tilde y.1 y.2.1)ᴴ = B_tilde y.1 y.2.1 :=
    shift_sa y.2.1.property.2.1 y.1
  rw [Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    test_sa φ a, test_sa φ b, show m.Dᵀ = m.D from Matrix.diagonal_transpose _] at e
  have h : (Matrix.vecMulVec (fun i => starTest φ (u y.2.2.1 i 0)) m.b)ᵀ =
      Matrix.vecMulVec m.b (fun i => φ (star (u y.2.2.1 i 0))) := by
    ext i j
    exact mul_comm _ _
  rw [h] at e
  exact e


include base in
theorem test_u (W : SpaceW fr L α) (φ : Module.Dual ℝ M) :
    fr.Hstarᵀ *ᵥ (fun i => φ (u W i 0)) = 0 := by
  have hw : P fr L α * mat W.val = 0 := W.property.2
  have he : (Fstar fr L α)ᴴ * mat W.val = 0 := by
    rw [← (topFrame base).right, Matrix.mul_assoc, hw, Matrix.mul_zero]
  funext k
  have e := congrArg (fun X => φ (X k.succ 1)) he
  have hw' (i : Fin n) : L.e * mat W.val i.succ 1 = mat W.val i.succ 1 :=
    (W.property.1 i.succ 1).1
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, Fstar,
    Matrix.map_apply, Fstarℝ, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, headF,
    weight, Fin.succ_ne_zero, if_false, zero_smul, one_mul, star_zero, zero_mul, zero_add,
    star_smul, star_trivial, L.he.sa, smul_mul_assoc, hw', Matrix.zero_apply,
    map_sum, map_smul, smul_eq_mul, map_zero] at e
  exact e

lemma perp_V (fr : RealFrame m) : (1 - fr.P_V) * fr.V = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, RealFrame.P_V, Matrix.mul_assoc, fr.gram,
    Matrix.mul_one, sub_self]

lemma perp_H (fr : RealFrame m) : (1 - fr.P_V) * fr.Hstar = 0 := by
  ext i k
  exact congrArg (fun X => X i k.succ) (perp_V fr)

/- 先把 AF 的后三列写成 F 的线性组合，再取普通行。 -/
include base in
theorem test_range (A : SpaceA fr L α) (φ : Module.Dual ℝ M) :
    ∃ Y : Matrix (Fin 4) (Fin 3) ℝ, (oo (mat A.val)).map φ * fr.Hstar = fr.V * Y := by
  let F := Fstar fr L α
  let K := Fᴴ * (mat A.val * F)
  have hf : Supported L F := (topFrame base).sup
  have ha : Supported L (mat A.val) := A.property.1
  have hk : Supported L K := hf.adj.mul (ha.mul hf)
  have e : mat A.val * F = F * K := by
    change mat A.val * F = F * (Fᴴ * (mat A.val * F))
    rw [← Matrix.mul_assoc]
    change mat A.val * F = P fr L α * (mat A.val * F)
    rw [← Matrix.mul_assoc, ← A.property.2.2, Matrix.mul_assoc, (topFrame base).left]
  refine ⟨Matrix.of fun j k => weight α j * φ (K j k.succ), ?_⟩
  ext i k
  calc
    _ = φ ((mat A.val * F) i.succ k.succ) := by
      have h (j : Fin n) : mat A.val i.succ j.succ * L.e = mat A.val i.succ j.succ :=
        (ha _ _).2
      conv_rhs => rw [Matrix.mul_apply, Fin.sum_univ_succ]
      simp only [F, Fstar, Matrix.map_apply, Fstarℝ, Matrix.of_apply, Fin.cons_zero,
        Fin.cons_succ, headF, weight, Fin.succ_ne_zero, if_false, zero_smul, one_mul,
        mul_zero, zero_add, mul_smul_comm, h, map_sum, map_smul, smul_eq_mul,
        Matrix.mul_apply, oo, Matrix.submatrix_apply, RealFrame.Hstar, id_eq]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = _ := by
      rw [e, Matrix.mul_apply, map_sum, Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro j _
      have hF : F i.succ j = (weight α j * fr.V i j) • L.e := by
        simp [F, Fstar, Fstarℝ]
      rw [hF, smul_mul_assoc, (hk j k.succ).1, map_smul, smul_eq_mul, Matrix.of_apply]
      ring

include base in
theorem test_perp (A : SpaceA fr L α) (φ : Module.Dual ℝ M) :
    (1 - fr.P_V) * (A_tilde A).map φ * fr.Hstar = 0 := by
  obtain ⟨Y, hY⟩ := test_range base A φ
  have hd : (Matrix.diagonal (fun _ : Fin n => θ A)).map φ =
      φ (θ A) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, h]
  rw [A_tilde, shift, Matrix.map_sub φ (map_sub φ), hd, Matrix.mul_assoc,
    Matrix.sub_mul ((oo (mat A.val)).map φ), hY, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
    ← Matrix.mul_assoc, perp_V, Matrix.zero_mul, Matrix.mul_smul, perp_H, smul_zero, sub_zero]

include base in
theorem test_perp_adj (A : SpaceA fr L α) (φ : Module.Dual ℝ M) :
    fr.Hstarᵀ * (A_tilde A).map φ * (1 - fr.P_V) = 0 := by
  have e := congrArg Matrix.transpose (test_perp base A (starTest φ))
  have hs : (A_tilde A)ᴴ = A_tilde A := shift_sa A.property.2.1 A
  have hp : fr.P_Vᵀ = fr.P_V := by
    rw [RealFrame.P_V, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, test_sa φ hs, Matrix.transpose_sub,
    Matrix.transpose_one, hp, Matrix.transpose_zero, ← Matrix.mul_assoc] at e
  exact e


def ordVars (y : LTarget fr L α β s) : VarIdx n → M :=
  packVars (A_tilde y.1) (B_tilde y.1 y.2.1) (fun i => u y.2.2.1 i 0)
    (fun i => star (u y.2.2.1 i 0))

theorem tested_equations (y : LTarget fr L α β s) (φ : Module.Dual ℝ M) :
    D₀ fr *ᵥ (φ ∘ ordVars y) = φ ∘ fillEq (Rmap base y) := by
  let A := (A_tilde y.1).map φ
  let B := (B_tilde y.1 y.2.1).map φ
  let w := fun i => φ (u y.2.2.1 i 0)
  let v := fun i => φ (star (u y.2.2.1 i 0))
  let X := oo (mat (Rmap base y).val)
  have hin : φ ∘ ordVars y = L16.pack A B w v := by
    funext i
    rcases i with i|i|i|i <;> rfl
  have hout : φ ∘ fillEq (Rmap base y) = L16.outputs (X.map φ) (Xᴴ.map φ) 0 0 0 0 0 := by
    funext i
    rcases i with i|i|i|i|i|i|i
    · rfl
    · rfl
    all_goals exact map_zero φ
  have ht : A.trace = 0 := by
    simpa only [A, Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum, map_zero] using
      congrArg φ (trace_A_tilde y.1)
  rw [hin, hout, D₀, L16.coeff_apply]
  change L16.outputs (A * m.D - m.D * B - Matrix.vecMulVec w m.b)
    (m.D * A - B * m.D - Matrix.vecMulVec m.b v)
    (fr.Hstarᵀ *ᵥ w) (fr.Hstarᵀ *ᵥ v)
    ((1 - fr.P_V) * A * fr.Hstar) (fr.Hstarᵀ * A * (1 - fr.P_V)) A.trace = _
  have hv : fr.Hstarᵀ *ᵥ v = 0 := test_u base y.2.2.1 (starTest φ)
  rw [ht, hv]
  unfold A B w v
  rw [test_first base, test_second base, test_u base, test_perp base, test_perp_adj base]

/-- 七组算子等式。星号所在的第四个未知块在左逆中仍是独立变量。 -/
theorem D₀_Rmap (y : LTarget fr L α β s) :
    applyReal (D₀ fr) (ordVars y) = fillEq (Rmap base y) := by
  funext i
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℝ]
  intro φ
  rw [map_sub, sub_eq_zero, applyReal_apply, map_sum]
  simp only [map_smul, smul_eq_mul]
  exact congrFun (tested_equations base y φ) i

theorem solve_Rmap (hA : CondA fr) (y : LTarget fr L α β s) :
    applyReal (L_inv fr) (fillEq (Rmap base y)) = ordVars y := by
  rw [← D₀_Rmap, ← applyReal_mul, L_inv_mul hA, applyReal_one]

theorem recoverOrd_Rmap (hA : CondA fr) (y : LTarget fr L α β s) :
    recoverOrd fr L (Rmap base y) = ordinary y := by
  change readOrd _ (applyReal_inside (L_inv fr) (fill_inside (Rmap base y))) = ordinary y
  simp only [solve_Rmap base hA]
  rfl

theorem result (hA : CondA fr) (y : LTarget fr L α β s) :
    recoverOrd fr L (Rmap base y) = ordinary y ∧
    (∀ t : CornerTrace L, IsAdjoint (rowPair t) (ordPair t)
      (recoverOrd fr L) (recoverOrdDag fr L)) ∧
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N),
      ‖recoverOrd fr K‖ ≤ C ∧ ‖recoverOrdDag fr K‖ ≤ C :=
  ⟨recoverOrd_Rmap base hA y, recoverOrd_adjoint fr, uniform_bounds fr⟩

end
end Compression.Work.L22
