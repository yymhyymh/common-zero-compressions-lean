import Approved
import Nodes.U14
import Nodes.U15
import Nodes.U18

/-! U19 · §6.6. 角内非交换箭头。方式乙把末对角存入目标的 i₀ 槽。 -/
open Compression Compression.Library
namespace Compression.Work.U19
open U07 U18 U15
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u
variable {M : Type u} [CStarAlgebra M] {e : M} {m n : ℕ}
  {v : Fin (m+1) → M} {x : Fin (m+1) → ℝ} {y : Fin m → ℝ}

abbrev CornerSub (e : M) := ↥(U14.rectCorner e e)

def saSpace (e : M) : Submodule ℝ M where
  carrier := {a | InCorner e a ∧ star a = a}
  zero_mem' := ⟨(U14.rectCorner e e).zero_mem, star_zero _⟩
  add_mem' := fun {a b} ha hb => ⟨(U14.rectCorner e e).add_mem ha.1 hb.1,
    by rw [star_add, ha.2, hb.2]⟩
  smul_mem' := fun r a ha => ⟨(U14.rectCorner e e).smul_mem r ha.1,
    by rw [star_smul, star_trivial, ha.2]⟩

abbrev CornerSA (e : M) := ↥(saSpace e)
scoped instance completeSA (e : M) : CompleteSpace (CornerSA e) :=
  U14.complete_subspace _ ((U14.isClosed_inCorner e).inter U14.isClosed_selfAdjoint)

abbrev Upper (m : ℕ) := {p : Fin m × Fin m // p.1 < p.2}
abbrev Param (e : M) (m : ℕ) := (Fin m → CornerSA e) × (Upper m → CornerSub e)
abbrev TargetA (e : M) (m : ℕ) := Param e m
abbrev TargetB (e : M) (m : ℕ) := Param e m

private theorem projNorm (he : Projection e) : ‖e‖ ≤ 1 := by
  have h : ‖star (e) * (e)‖ = ‖e‖ * ‖e‖ := CStarRing.norm_star_mul_self
  rw [he.sa, he.sq] at h
  nlinarith

private theorem colNorm {w : Fin n → M} (hw : ColFrame e w) (i : Fin n) : ‖w i‖ ≤ 1 := by
  have h : ‖star ((w i)) * ((w i))‖ = ‖(w i)‖ * ‖(w i)‖ := CStarRing.norm_star_mul_self
  rw [(hw.equivBy i).initial] at h
  nlinarith [projNorm hw.proj]

private theorem sandwich {a b : M} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (T : M) :
    ‖a * T * b‖ ≤ ‖T‖ := by
  calc
    _ ≤ ‖a * T‖ * ‖b‖ := norm_mul_le _ _
    _ ≤ (1 * ‖T‖) * 1 := mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right ha (norm_nonneg _))) hb (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem starCorner (he : Projection e) {a : M} (ha : InCorner e a) :
    InCorner e (star a) :=
  ⟨by simpa only [star_mul, he.sa] using congrArg star ha.2,
   by simpa only [star_mul, he.sa] using congrArg star ha.1⟩

def topK (g : Fin m → ℝ) (p : Param e m) (i j : Fin m) : M :=
  if h : i < j then (g i * g j) • (p.2 ⟨(i,j), h⟩).val
  else if h : j < i then -((g j * g i) • star (p.2 ⟨(j,i), h⟩).val)
  else 0

def K_mat (g : Fin m → ℝ) (p : Param e m) : Matrix (Fin (m+1)) (Fin (m+1)) M :=
  Matrix.of (Fin.lastCases (Fin.lastCases 0 (fun i => -(g i • (p.1 i).val)))
    (fun i => Fin.lastCases (g i • (p.1 i).val) (topK g p i)))

@[simp] theorem K_top (g : Fin m → ℝ) (p : Param e m) (i j : Fin m) :
    K_mat g p i.castSucc j.castSucc = topK g p i j := by simp [K_mat]
@[simp] theorem K_col (g : Fin m → ℝ) (p : Param e m) (i : Fin m) :
    K_mat g p i.castSucc (Fin.last m) = g i • (p.1 i).val := by simp [K_mat]
@[simp] theorem K_row (g : Fin m → ℝ) (p : Param e m) (i : Fin m) :
    K_mat g p (Fin.last m) i.castSucc = -(g i • (p.1 i).val) := by simp [K_mat]
@[simp] theorem K_end (g : Fin m → ℝ) (p : Param e m) :
    K_mat g p (Fin.last m) (Fin.last m) = 0 := by simp [K_mat]

theorem K_corner (he : Projection e) (g : Fin m → ℝ) (p : Param e m) :
    ∀ i j, InCorner e (K_mat g p i j) := by
  let S := U14.rectCorner e e
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp only [K_top,K_end,K_row,K_col]
  · exact S.zero_mem
  · exact S.neg_mem (S.smul_mem _ (p.1 _).property.1)
  · exact S.smul_mem _ (p.1 _).property.1
  · unfold topK
    split
    · exact S.smul_mem _ (p.2 _).property
    split
    · exact S.neg_mem (S.smul_mem _ (starCorner he (p.2 _).property))
    exact S.zero_mem

theorem K_skew (g : Fin m → ℝ) (p : Param e m) :
    (K_mat g p).conjTranspose = -K_mat g p := by
  have hs (i) : star (p.1 i).val = (p.1 i).val := (p.1 i).property.2
  ext i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;> simp [star_smul, hs]
  rename_i i j
  rcases lt_trichotomy i j with h|h|h
  · simp [topK, h, not_lt.mpr h.le, star_smul]
  · subst j; simp [topK]
  · simp [topK, h, not_lt.mpr h.le, star_smul]


private theorem first_le (p : Param e m) (i : Fin m) : ‖(p.1 i).val‖ ≤ ‖p‖ :=
  (norm_le_pi_norm p.1 i).trans (le_max_left _ _)
private theorem second_le (p : Param e m) (i : Upper m) : ‖(p.2 i).val‖ ≤ ‖p‖ :=
  (norm_le_pi_norm p.2 i).trans (le_max_right _ _)

private theorem sumBound {E : Type*} [NormedAddCommGroup E] {a : Fin n → E} {r : ℝ} (h : ∀ i, ‖a i‖ ≤ r) :
    ‖∑ i, a i‖ ≤ n * r := by
  simpa using norm_sum_le_of_le Finset.univ (f := a) (n := fun _ => r) (fun i _ => h i)

private theorem assemblyBound {w : Fin n → M} (hw : ColFrame e w)
    {A : Matrix (Fin n) (Fin n) M} {r : ℝ} (h : ∀ i j, ‖A i j‖ ≤ r) :
    ‖assemble w w A‖ ≤ n * (n * r) :=
  sumBound fun i => sumBound fun j => (sandwich (colNorm hw i)
    ((norm_star _).le.trans (colNorm hw j)) _).trans (h i j)

def genBound (g : Fin m → ℝ) : ℝ :=
  ((m+1 : ℕ) : ℝ) * (((m+1 : ℕ) : ℝ) * (‖g‖ + ‖g‖ * ‖g‖))

private theorem genEst (hv : ColFrame e v) (g : Fin m → ℝ) (p : Param e m) :
    ‖assemble v v (K_mat g p)‖ ≤ genBound g * ‖p‖ := by
  unfold genBound
  rw [mul_assoc, mul_assoc]
  apply assemblyBound hv
  have ht (i : Fin m) : ‖g i • (p.1 i).val‖ ≤ (‖g‖ + ‖g‖ * ‖g‖) * ‖p‖ := by
    rw [norm_smul]
    exact mul_le_mul ((norm_le_pi_norm g i).trans (le_add_of_nonneg_right (by positivity)))
      (first_le p i) (norm_nonneg _) (by positivity)
  have hz (i j : Fin m) (k : Upper m) :
      ‖g i * g j‖ * ‖(p.2 k).val‖ ≤ (‖g‖ + ‖g‖ * ‖g‖) * ‖p‖ := by
    have b := mul_le_mul (norm_le_pi_norm g i) (norm_le_pi_norm g j)
      (norm_nonneg _) (norm_nonneg _)
    exact mul_le_mul (((norm_mul_le _ _).trans b).trans (le_add_of_nonneg_left (norm_nonneg _)))
      (second_le p k) (norm_nonneg _) (by positivity)
  intro i j
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [K_end, K_top, K_col, K_row, norm_neg, norm_zero]
  · positivity
  · exact ht _
  · exact ht _
  · unfold topK
    split
    · rw [norm_smul]; exact hz _ _ _
    split
    · rw [norm_neg, norm_smul, norm_star]; exact hz _ _ _
    · rw [norm_zero]; positivity

private def genLinear (v : Fin (m+1) → M) (g : Fin m → ℝ) : Param e m →ₗ[ℝ] M where
  toFun p := assemble v v (K_mat g p)
  map_add' p q := by
    have h (i j) : K_mat g (p+q) i j = K_mat g p i j + K_mat g q i j := by
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [topK, smul_add] <;> (try split_ifs) <;> simp [smul_add, add_comm]
    simp only [assemble, h, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' r p := by
    have h (i j) : K_mat g (r • p) i j = r • K_mat g p i j := by
      cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
        simp [topK, smul_comm _ r, smul_neg]
    simp only [assemble, h, RingHom.id_apply, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

def skewGen (hv : ColFrame e v) (g : Fin m → ℝ) : Param e m →L[ℝ] M :=
  (genLinear v g).mkContinuous (genBound g) (genEst hv g)

theorem skewGen_norm (hv : ColFrame e v) (g : Fin m → ℝ) :
    ‖skewGen hv g‖ ≤ genBound g :=
  ContinuousLinearMap.opNorm_le_bound _ (by unfold genBound; positivity) (genEst hv g)

theorem skewGen_spec (hv : ColFrame e v) (g : Fin m → ℝ) (p : Param e m) :
    InCorner (frameProj v) (skewGen hv g p) ∧ star (skewGen hv g p) = -skewGen hv g p ∧
    coords v v (skewGen hv g p) = K_mat g p := by
  refine ⟨assemble_support hv hv _, ?_, coords_assemble hv hv (K_corner hv.proj g p)⟩
  change star (assemble v v (K_mat g p)) = -assemble v v (K_mat g p)
  rw [star_assemble, K_skew]
  simp [assemble]

def model (e : M) (v : Fin (m+1) → M) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :=
  liftReal (e := e) v (arrowMatrix y (arrowCoupling x y) (arrowLast x y))

theorem model_coords (hv : ColFrame e v) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :
    coords v v (model e v x y) =
      Matrix.of fun i j => arrowMatrix y (arrowCoupling x y) (arrowLast x y) i j • e := by
  apply coords_assemble hv hv
  intro i j
  constructor <;> simp [mul_smul_comm, smul_mul_assoc, hv.proj.sq]


def commD (T : M) := ContinuousLinearMap.mul ℝ M T - (ContinuousLinearMap.mul ℝ M).flip T

/-- (6.3) 与两个对角公式。无需在算子之间交换乘法次序。 -/
theorem commutator (hv : ColFrame e v) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ)
    (p : Param e m) :
    let g := arrowCoupling x y
    let T := model e v x y
    let K := skewGen hv g p
    let A := coords v v (T * K - K * T)
    (∀ i : Fin m, A i.castSucc i.castSucc = -(2 * g i ^ 2) • (p.1 i).val) ∧
    A (Fin.last m) (Fin.last m) = (2 : ℝ) • ∑ i, g i ^ 2 • (p.1 i).val ∧
    ∀ i j : Fin m, ∀ hij : i < j, A i.castSucc j.castSucc =
      (g i * g j) • ((y i - y j) • (p.2 ⟨(i,j),hij⟩).val - (p.1 i).val - (p.1 j).val) := by
  intro g T K A
  let B := arrowMatrix y g (arrowLast x y)
  have ht : InCorner (frameProj v) T := assemble_support hv hv _
  obtain ⟨hk,_,hc⟩ := skewGen_spec hv g p
  have eq : A = coords v v T * coords v v K - coords v v K * coords v v T := by
    rw [← coords_mul, ← coords_mul, ht.2, hk.2]
    ext i j
    simp only [A, K, coords, Matrix.sub_apply, Matrix.of_apply, mul_sub, sub_mul]
  have entry (i j) : A i j =
      (∑ k, B i k • K_mat g p k j) - ∑ k, B k j • K_mat g p i k := by
    have ct : coords v v T = Matrix.of fun i j => B i j • e := model_coords hv x y
    change coords v v K = _ at hc
    rw [eq, hc, ct, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
    simp only [Matrix.of_apply, smul_mul_assoc, mul_smul_comm,
      (K_corner hv.proj g p _ _).1, (K_corner hv.proj g p _ _).2]
  have top (i j : Fin m) : A i.castSucc j.castSucc =
      y i • topK g p i j + g i • -(g j • (p.1 j).val) -
        (y j • topK g p i j + g j • (g i • (p.1 i).val)) := by
    rw [entry, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc,
      Fintype.sum_eq_single i, Fintype.sum_eq_single j]
    · simp [B]
    · intro k hk'; simp [B, Matrix.diagonal_apply_ne _ hk']
    · intro k hk'; simp [B, Matrix.diagonal_apply_ne _ hk'.symm]
  refine ⟨fun i => ?_, ?_, fun i j hij => ?_⟩
  · rw [top]; module
  · rw [entry, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    simp only [B, arrowMatrix_row, arrowMatrix_col, K_row, K_col, K_end, smul_zero,
      add_zero, ← Finset.sum_sub_distrib, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    module
  · rw [top, topK, dif_pos hij]
    module


/-! ### 右逆。s = none 为甲，s = some i₀ 为乙。
乙的输入 d i₀ 是末对角扰动。先补出上部第 i₀ 个一阶读数，再统一解 t 和 z。 -/
def fill (s : Option (Fin m)) (d : Fin m → CornerSA e) (i : Fin m) : CornerSA e :=
  if s = some i then -(∑ j, d j) else d i

def solveT (s : Option (Fin m)) (g : Fin m → ℝ) (d : Fin m → CornerSA e) (i : Fin m) :=
  (-(2 * g i ^ 2)⁻¹) • fill s d i

private def forgetSA (e : M) : CornerSA e →ₗ[ℝ] CornerSub e :=
  Submodule.inclusion (show saSpace e ≤ U14.rectCorner e e from fun _ h => h.1)

def inverseData (s : Option (Fin m)) (g y : Fin m → ℝ) (p : Param e m) : Param e m :=
  let t := solveT s g p.1
  (t, fun k => (y k.val.1 - y k.val.2)⁻¹ •
    ((g k.val.1 * g k.val.2)⁻¹ • p.2 k + forgetSA e (t k.val.1) + forgetSA e (t k.val.2)))

private def invLinear (s : Option (Fin m)) (g y : Fin m → ℝ) : Param e m →ₗ[ℝ] Param e m where
  toFun := inverseData s g y
  map_add' p q := by
    have h (i) : solveT s g (p.1+q.1) i = solveT s g p.1 i + solveT s g q.1 i := by
      unfold solveT fill
      split <;> simp [Finset.sum_add_distrib, smul_add, add_comm]
    apply Prod.ext
    · exact funext h
    · funext k
      simp only [inverseData, Prod.fst_add, Prod.snd_add, Pi.add_apply, h, map_add, smul_add]
      abel
  map_smul' r p := by
    have h (i) : solveT s g (r • p.1) i = r • solveT s g p.1 i := by
      unfold solveT fill
      split <;> simp [← Finset.smul_sum, smul_comm _ r]
    apply Prod.ext
    · exact funext h
    · funext k
      simp only [inverseData, RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
        h, map_smul, smul_add, smul_comm _ r]

def tBound (g : Fin m → ℝ) := ‖fun i => (2 * g i ^ 2)⁻¹‖ * ((m : ℝ) + 1)
def invBound (g y : Fin m → ℝ) :=
  max (tBound g) (‖fun k : Upper m => (y k.val.1 - y k.val.2)⁻¹‖ *
    (‖fun k : Upper m => (g k.val.1 * g k.val.2)⁻¹‖ + tBound g + tBound g))

private theorem invEst (s : Option (Fin m)) (g y : Fin m → ℝ) (p : Param e m) :
    ‖inverseData s g y p‖ ≤ invBound g y * ‖p‖ := by
  have hn : 0 ≤ tBound g := by unfold tBound; positivity
  have ht (i) : ‖solveT s g p.1 i‖ ≤ tBound g * ‖p‖ := by
    rw [solveT, norm_smul, norm_neg, tBound, mul_assoc]
    apply mul_le_mul (norm_le_pi_norm (fun j => (2 * g j ^ 2)⁻¹) i) _ (norm_nonneg _) (norm_nonneg _)
    unfold fill
    split
    · rw [norm_neg, add_mul]
      exact (sumBound (a := p.1) (r := ‖p‖) (first_le p)).trans
        (le_add_of_nonneg_right (by positivity))
    · rw [add_mul, one_mul]
      exact (first_le p i).trans (le_add_of_nonneg_left (by positivity))
  rw [Prod.norm_def, invBound, max_mul_of_nonneg _ _ (norm_nonneg p)]
  apply max_le_max
  · exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr ht
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro k
    dsimp only [inverseData]
    rw [norm_smul, mul_assoc, add_mul, add_mul]
    apply mul_le_mul (norm_le_pi_norm (fun j : Upper m => (y j.val.1 - y j.val.2)⁻¹) k) _
      (norm_nonneg _) (norm_nonneg _)
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add ?_ (ht _))) (ht _))
    rw [norm_smul]
    exact mul_le_mul (norm_le_pi_norm (fun j : Upper m => (g j.val.1 * g j.val.2)⁻¹) k)
      (second_le p k) (norm_nonneg _) (norm_nonneg _)

def rightInv (e : M) (s : Option (Fin m)) (g y : Fin m → ℝ) : Param e m →L[ℝ] Param e m :=
  (invLinear s g y).mkContinuous (invBound g y) (invEst s g y)

def rightInvA (e : M) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) : TargetA e m →L[ℝ] Param e m :=
  rightInv e none (arrowCoupling x y) y
def rightInvB (e : M) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (i₀ : Fin m) :
    TargetB e m →L[ℝ] Param e m :=
  rightInv e (some i₀) (arrowCoupling x y) y

theorem rightInv_norm (e : M) (s : Option (Fin m)) (g y : Fin m → ℝ) :
    ‖rightInv e s g y‖ ≤ invBound g y :=
  ContinuousLinearMap.opNorm_le_bound _ (by unfold invBound tBound; positivity) (invEst s g y)

theorem rightInvB_free (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (i₀ : Fin m) (p : TargetB e m) :
    (rightInvB e x y i₀ p).1 i₀ = (2 * arrowCoupling x y i₀ ^ 2)⁻¹ •
      (p.1 i₀ + ∑ i ∈ Finset.univ.erase i₀, p.1 i) := by
  change solveT (some i₀) _ _ _ = _
  rw [solveT, fill, if_pos rfl, neg_smul, smul_neg, neg_neg,
    Finset.add_sum_erase _ _ (Finset.mem_univ _)]


/-! ### 实线性读数。对角读取自伴部分，故映射定义在整个环境空间。 -/
def slot (s : Option (Fin m)) (i : Fin m) : Fin (m+1) :=
  if s = some i then Fin.last m else i.castSucc

private def symPart (T : M) := (2 : ℝ)⁻¹ • (T + star T)
private theorem symSA (T : M) : star (symPart T) = symPart T := by
  simp [symPart, star_smul, add_comm]
private theorem symFix {T : M} (h : star T = T) : symPart T = T := by
  rw [symPart, h, ← two_smul ℝ, inv_smul_smul₀ (by norm_num)]
private theorem coordSA {T : M} (h : star T = T) (i j : Fin (m+1)) :
    star (coords v v T i j) = coords v v T j i := by
  simp [coords, star_mul, h, mul_assoc]

private def readLinear (hv : ColFrame e v) (s : Option (Fin m)) : M →ₗ[ℝ] Param e m where
  toFun T := (fun i => ⟨coords v v (symPart T) (slot s i) (slot s i),
    coords_inCorner hv hv _ _ _, coordSA (symSA T) _ _⟩,
    fun k => ⟨coords v v T k.val.1.castSucc k.val.2.castSucc, coords_inCorner hv hv _ _ _⟩)
  map_add' T X := by
    have hs : symPart (T + X) = symPart T + symPart X := by
      simp only [symPart, star_add, smul_add]; abel
    apply Prod.ext <;> funext i <;> apply Subtype.ext <;> simp [coords, hs, mul_add, add_mul]
  map_smul' r T := by
    have hs : symPart (r • T) = r • symPart T := by
      simp only [symPart, star_smul, star_trivial, ← smul_add, smul_comm _ r]
    apply Prod.ext <;> funext i <;> apply Subtype.ext <;>
      simp [coords, hs, mul_smul_comm, smul_mul_assoc]

private theorem readEst (hv : ColFrame e v) (s : Option (Fin m)) (T : M) :
    ‖readLinear hv s T‖ ≤ 1 * ‖T‖ := by
  have h (X : M) (i j) : ‖coords v v X i j‖ ≤ ‖X‖ :=
    sandwich ((norm_star _).le.trans (colNorm hv i)) (colNorm hv j) X
  rw [one_mul, Prod.norm_def]
  apply max_le <;> apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  · intro i
    refine (h (symPart T) (slot s i) (slot s i)).trans ?_
    rw [symPart, norm_smul, Real.norm_of_nonneg (by positivity)]
    have ht := norm_add_le T (star T)
    rw [norm_star] at ht
    linarith
  · exact fun k => h T k.val.1.castSucc k.val.2.castSucc

def readout (hv : ColFrame e v) (s : Option (Fin m)) : M →L[ℝ] Param e m :=
  (readLinear hv s).mkContinuous 1 (readEst hv s)

theorem readout_diag (hv : ColFrame e v) (s : Option (Fin m)) {T : M} (h : star T = T) (i) :
    ((readout hv s T).1 i).val = coords v v T (slot s i) (slot s i) := by
  change coords v v (symPart T) _ _ = _
  rw [symFix h]

theorem readout_upper (hv : ColFrame e v) (s : Option (Fin m)) (T : M) (k : Upper m) :
    ((readout hv s T).2 k).val = coords v v T k.val.1.castSucc k.val.2.castSucc := rfl


private theorem fill_sum (i : Fin m) (d : Fin m → CornerSA e) :
    ∑ j, fill (some i) d j = -d i := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  have h : ∑ j ∈ Finset.univ.erase i, fill (some i) d j =
      ∑ j ∈ Finset.univ.erase i, d j := by
    apply Finset.sum_congr rfl
    intro j hj
    simp [fill, (Finset.ne_of_mem_erase hj).symm]
  rw [h, fill, if_pos rfl, ← Finset.sum_erase_add _ d (Finset.mem_univ i)]
  abel

theorem model_sa (hv : ColFrame e v) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :
    star (model e v x y) = model e v x y := by
  rw [model, liftReal_star hv.proj, arrowMatrix_transpose]

def linearization (hv : ColFrame e v) (s : Option (Fin m)) (x : Fin (m+1) → ℝ)
    (y : Fin m → ℝ) :=
  ((readout hv s).comp (commD (model e v x y))).comp (skewGen hv (arrowCoupling x y))

theorem rightInv_id (h : StrictInterlace x y) (hv : ColFrame e v) (s : Option (Fin m)) :
    (linearization hv s x y).comp (rightInv e s (arrowCoupling x y) y) =
      ContinuousLinearMap.id ℝ (Param e m) := by
  apply ContinuousLinearMap.ext
  intro p
  let g := arrowCoupling x y
  let q := inverseData s g y p
  let T := model e v x y
  let K := skewGen hv g q
  let W := T * K - K * T
  have hs : star W = W := by
    have ht : star T = T := model_sa hv x y
    have hk : star K = -K := (skewGen_spec hv g q).2.1
    simp only [W, star_sub, star_mul, ht, hk, neg_mul, mul_neg]
    abel
  have ng (i) : g i ≠ 0 := (arrowCoupling_pos h i).ne'
  obtain ⟨hd,hl,hu⟩ := commutator hv x y q
  have dt (i) : -(2 * g i ^ 2) • (q.1 i).val = (fill s p.1 i).val := by
    change -(2 * g i ^ 2) • ((-(2 * g i ^ 2)⁻¹) • (fill s p.1 i).val) = _
    rw [neg_smul, neg_smul, smul_neg, neg_neg,
      smul_inv_smul₀ (mul_ne_zero (by norm_num) (pow_ne_zero _ (ng i)))]
  change readout hv s W = p
  apply Prod.ext
  · funext i
    apply Subtype.ext
    rw [readout_diag hv s hs, slot]
    split
    · rename_i hi
      subst s
      refine hl.trans ?_
      have e₁ := congrArg (fun z : CornerSA e => z.val) (fill_sum i p.1)
      simp only [Submodule.coe_sum, Submodule.coe_neg] at e₁
      rw [← neg_inj, ← e₁, Finset.smul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← dt, neg_smul, smul_smul]
    · rename_i hi
      exact (hd i).trans ((dt i).trans (by rw [fill, if_neg hi]))
  · funext k
    apply Subtype.ext
    rw [readout_upper]
    obtain ⟨⟨i,j⟩,hij⟩ := k
    refine (hu i j hij).trans ?_
    change (g i * g j) • ((y i - y j) • ((y i - y j)⁻¹ •
        ((g i * g j)⁻¹ • (p.2 ⟨(i,j),hij⟩).val + (q.1 i).val + (q.1 j).val)) -
          (q.1 i).val - (q.1 j).val) = _
    rw [smul_inv_smul₀ (sub_ne_zero.mpr (h.monoY hij).ne),
      add_sub_right_comm, add_sub_cancel_right, add_sub_cancel_right,
      smul_inv_smul₀ (mul_ne_zero (ng i) (ng j))]

theorem rightInvA_spec (h : StrictInterlace x y) (hv : ColFrame e v) :
    (linearization hv none x y).comp (rightInvA e x y) = ContinuousLinearMap.id ℝ (TargetA e m) ∧
    ‖rightInvA e x y‖ ≤ invBound (arrowCoupling x y) y :=
  ⟨rightInv_id h hv none, rightInv_norm e none _ _⟩

theorem rightInvB_spec (h : StrictInterlace x y) (hv : ColFrame e v) (i₀ : Fin m) :
    (linearization hv (some i₀) x y).comp (rightInvB e x y i₀) =
      ContinuousLinearMap.id ℝ (TargetB e m) ∧
    ‖rightInvB e x y i₀‖ ≤ invBound (arrowCoupling x y) y :=
  ⟨rightInv_id h hv (some i₀), rightInv_norm e (some i₀) _ _⟩


/-! ### 环境指数与角内酉元 -/
def CornerUnitary (f U : M) : Prop :=
  InCorner f U ∧ star U * U = f ∧ U * star U = f

theorem cornerExp {f K : M} (hf : Projection f) (hk : InCorner f K) (hs : star K = -K) :
    let U := f * expOp K
    Commute f (expOp K) ∧ CornerUnitary f U ∧
    ∀ T, InCorner f T → star U * T * U = conjExp T K ∧ InCorner f (conjExp T K) := by
  have hc : Commute f K := hk.1.trans hk.2.symm
  have h : Commute f (expOp K) := hc.exp_right ℝ
  obtain ⟨h₁,h₂,h₃⟩ := expOp_unitary hs
  have hu : InCorner f (f * expOp K) :=
    ⟨by rw [← mul_assoc, hf.sq], by rw [mul_assoc, ← h.eq, ← mul_assoc, hf.sq]⟩
  refine ⟨h, ⟨hu, ?_, ?_⟩, fun T ht => ?_⟩
  · rw [star_mul, hf.sa, h₁, mul_assoc, hu.1, h.eq, ← mul_assoc, h₂, one_mul]
  · rw [star_mul, hf.sa, h₁, ← mul_assoc, mul_assoc f, h₃, mul_one, hf.sq]
  · have eq : star (f * expOp K) * T * (f * expOp K) = conjExp T K := by
      rw [star_mul, hf.sa, h₁, mul_assoc _ f T, ht.1, ← mul_assoc, mul_assoc _ T f, ht.2]
      rfl
    refine ⟨eq, ?_⟩
    rw [← eq]
    exact ⟨by rw [← mul_assoc, ← mul_assoc f (star (f * expOp K)) T, (starCorner hf hu).1],
      by rw [mul_assoc, hu.2]⟩

private theorem expNear {f K : M} (hf : Projection f) (h : ‖K‖ ≤ 1) :
    ‖f * expOp K - f‖ ≤ Real.exp 1 * ‖K‖ := by
  have b := (expOp_bounds 1).lip K h 0 (by change ‖(0 : M)‖ ≤ 1; simp)
  rw [show expOp (0 : M) = 1 from NormedSpace.exp_zero, sub_zero] at b
  rw [show f * expOp K - f = f * (expOp K - 1) by rw [mul_sub, mul_one]]
  exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (projNorm hf)
    (norm_nonneg _)).trans (by rw [one_mul]; exact b))

private theorem cuNorm {f U : M} (hf : Projection f) (hu : CornerUnitary f U) : ‖U‖ ≤ 1 := by
  have h : ‖star U * U‖ = ‖U‖ * ‖U‖ := CStarRing.norm_star_mul_self
  rw [hu.2.1] at h
  nlinarith [projNorm hf]

private theorem cuMul {f U V : M} (hu : CornerUnitary f U) (hv : CornerUnitary f V) :
    CornerUnitary f (U * V) := by
  refine ⟨⟨by rw [← mul_assoc, hu.1.1], by rw [mul_assoc, hv.1.2]⟩, ?_, ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star U), hu.2.1, hv.1.1, hv.2.1]
  · rw [star_mul, ← mul_assoc, mul_assoc U, hv.2.2, hu.1.2, hu.2.2]


/-! ### 一致求根。直接以环境空间 M 为未知量空间，右逆已经包含生成元。 -/
def derivBound (N : ℝ) := max 2 (4 * Real.exp (2*1) * (N+1))
def threshold (N C : ℝ) := min 1 (U14.uniformDelta (derivBound N) C 1)
def control (C : ℝ) := (1 + Real.exp 1) * (2*C)

private theorem derivEst {T A K : M} {δ N : ℝ} (hn : ‖A‖ ≤ N) (hd : δ ≤ 1)
    (ht : ‖T-A‖ ≤ δ) (hk : ‖K‖ ≤ 1) :
    ‖fderiv ℝ (conjExp T) K - commD A‖ ≤ derivBound N * (δ + ‖K‖) := by
  have hδ := (norm_nonneg _).trans ht
  have ht' : ‖T‖ ≤ N+1 := by linarith only [norm_sub_norm_le T A, ht, hd, hn]
  have h0 : fderiv ℝ (conjExp T) 0 = commD T := (hasFDerivAt_conjExp_zero T).fderiv
  have h := (conjExp_bounds T 1).lipD K hk 0 (by change ‖(0 : M)‖ ≤ 1; simp)
  rw [sub_zero, h0] at h
  have h₁ : ‖commD T - commD A‖ ≤ 2 * δ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro H
    change ‖T*H-H*T-(A*H-H*A)‖ ≤ _
    rw [show T*H-H*T-(A*H-H*A) = (T-A)*H-H*(T-A) by noncomm_ring]
    have h₂ := norm_mul_le (T-A) H
    have h₃ := norm_mul_le H (T-A)
    linarith only [norm_sub_le ((T-A)*H) (H*(T-A)), h₂, h₃,
      mul_le_mul_of_nonneg_right ht (norm_nonneg H)]
  rw [← sub_add_sub_cancel _ (commD T) (commD A), mul_add, add_comm (derivBound N * δ)]
  refine (norm_add_le _ _).trans (add_le_add (h.trans ?_) (h₁.trans ?_))
  · exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left ht' (by positivity :
      0 ≤ 4 * Real.exp (2*1))).trans (le_max_right _ _)) (norm_nonneg _)
  · exact mul_le_mul_of_nonneg_right (le_max_left _ _) hδ

private theorem localRoot {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T A : M} {N C : ℝ} (hn : ‖A‖ ≤ N) (hc : 1 ≤ C)
    (Q : M →L[ℝ] E) (R : E →L[ℝ] M) (b : E)
    (hq : ‖Q‖ ≤ 1) (hr : ‖R‖ ≤ C)
    (hi : (Q.comp (commD A)).comp R = ContinuousLinearMap.id ℝ E)
    (ht : ‖T-A‖ ≤ threshold N C) (hb : ‖Q A - b‖ ≤ threshold N C) :
    ∃ w, Q (conjExp T (R w)) = b ∧ ‖R w‖ ≤ 1 ∧ ‖R w‖ ≤ 2*C*‖Q T - b‖ := by
  let δ := threshold N C
  let B := derivBound N
  have hB : 1 ≤ B := le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)
  have hd : 0 ≤ δ := (norm_nonneg _).trans ht
  let Φ := fun K => Q (conjExp T K) - b
  let D := fun K => Q.comp (fderiv ℝ (conjExp T) K)
  have z : Φ 0 = Q T - b := by simp [Φ, conjExp, expOp]
  have hz : ‖Φ 0‖ ≤ B * δ := by
    have h : ‖Q T - Q A‖ ≤ δ := by
      rw [← map_sub]
      exact (Q.le_opNorm _).trans ((mul_le_mul hq ht (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
    rw [z, ← sub_add_sub_cancel (Q T) (Q A) b]
    exact (norm_add_le _ _).trans ((add_le_add h hb).trans
      (by rw [← two_mul]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) hd))
  have diff (K) (hk : K ∈ Metric.closedBall (0 : M) 1) : HasFDerivAt Φ (D K) K := by
    rw [Metric.mem_closedBall, dist_zero_right] at hk
    exact (Q.hasFDerivAt.comp K ((conjExp_bounds T 1).diff K hk).hasFDerivAt).sub_const b
  have bd (K) (hk : K ∈ Metric.closedBall (0 : M) 1) :
      ‖D K - Q.comp (commD A)‖ ≤ B * (δ + ‖K‖) := by
    rw [Metric.mem_closedBall, dist_zero_right] at hk
    unfold D
    rw [← ContinuousLinearMap.comp_sub]
    exact (Q.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_right hq (norm_nonneg _)).trans
      (by rw [one_mul]; exact derivEst hn (min_le_left _ _) ht hk))
  obtain ⟨w,hw,K,rfl,hk,_,hK,_⟩ := U14.small_residual_uniform hB hc zero_lt_one hd
    (min_le_right _ _) Φ _ R D hi hr hz diff bd
  rw [z] at hK
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  exact ⟨w, sub_eq_zero.mp hk, (R.le_opNorm w).trans
    ((mul_le_mul hr hw (norm_nonneg _) (by positivity)).trans (U14.uniformRadius_bounds hB hc).1), hK⟩


def modelBound (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :=
  let A := arrowMatrix y (arrowCoupling x y) (arrowLast x y)
  ((m+1 : ℕ) : ℝ) * (((m+1 : ℕ) : ℝ) * ‖fun i j => A i j‖)

private theorem normModel (hv : ColFrame e v) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :
    ‖model e v x y‖ ≤ modelBound x y := by
  let A := arrowMatrix y (arrowCoupling x y) (arrowLast x y)
  apply assemblyBound hv
  intro i j
  change ‖A i j • e‖ ≤ ‖fun i j => A i j‖
  rw [norm_smul]
  exact (mul_le_mul_of_nonneg_left (projNorm hv.proj) (norm_nonneg _)).trans
    (by rw [mul_one]; exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm (fun i j => A i j) i))

def combinedBound (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :=
  let g := arrowCoupling x y
  max 1 (genBound g * invBound g y)

def delta (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :=
  threshold (modelBound x y) (combinedBound x y)
def factor (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) := control (combinedBound x y)

theorem delta_pos (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) : 0 < delta x y :=
  lt_min zero_lt_one (U14.uniformDelta_pos
    (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)) (le_max_left _ _) zero_lt_one)

theorem factor_pos (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) : 0 < factor x y := by
  unfold factor control combinedBound
  dsimp only
  positivity

/-- 两个线性估计使用同一初始残差 r。 -/
def Rotation (f : M) (c r : ℝ) (K : M) : Prop :=
  let U := f * expOp K
  InCorner f K ∧ star K = -K ∧ CornerUnitary f U ∧ ‖K‖ ≤ c*r ∧ ‖U-f‖ ≤ c*r

private theorem solveReadout (h : StrictInterlace x y) (hv : ColFrame e v)
    (s : Option (Fin m)) {T : M} (ht : InCorner (frameProj v) T)
    (hn : ‖T - model e v x y‖ ≤ delta x y) (b : Param e m)
    (hb : ‖readout hv s (model e v x y) - b‖ ≤ delta x y) :
    ∃ K, Rotation (frameProj v) (factor x y) ‖readout hv s T - b‖ K ∧
      let U := frameProj v * expOp K
      readout hv s (star U * T * U) = b := by
  let Q := readout hv s
  let g := arrowCoupling x y
  let R := (skewGen hv g).comp (rightInv e s g y)
  let C := combinedBound x y
  have hc : 1 ≤ C := le_max_left _ _
  have hq : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (readEst hv s)
  have hr : ‖R‖ ≤ C := by
    refine ((skewGen hv g).opNorm_comp_le _).trans (le_trans ?_ (le_max_right _ _))
    exact mul_le_mul (skewGen_norm hv g) (rightInv_norm e s g y) (norm_nonneg _)
      (by unfold genBound; positivity)
  have hi : (Q.comp (commD (model e v x y))).comp R = ContinuousLinearMap.id ℝ (Param e m) := by
    unfold R
    rw [← ContinuousLinearMap.comp_assoc]
    exact rightInv_id h hv s
  obtain ⟨w,hw,hw₁,hw₂⟩ := localRoot (normModel hv x y) hc Q R b hq hr hi hn hb
  have hk : InCorner (frameProj v) (R w) ∧ star (R w) = -R w :=
    ⟨(skewGen_spec hv g _).1, (skewGen_spec hv g _).2.1⟩
  obtain ⟨_,hu,he⟩ := cornerExp hv.projection hk.1 hk.2
  have hC : 0 ≤ 2*C := by positivity
  refine ⟨R w, ⟨hk.1,hk.2,hu,?_,?_⟩, ?_⟩
  · change ‖R w‖ ≤ (1 + Real.exp 1) * (2*C) * ‖Q T - b‖
    rw [mul_assoc, add_mul, one_mul]
    exact hw₂.trans (le_add_of_nonneg_right (by positivity))
  · change ‖frameProj v * expOp (R w) - frameProj v‖ ≤ (1 + Real.exp 1) * (2*C) * ‖Q T - b‖
    rw [mul_assoc, add_mul]
    exact (expNear hv.projection hw₁).trans ((mul_le_mul_of_nonneg_left hw₂
      (Real.exp_pos _).le).trans (le_add_of_nonneg_left (by positivity)))
  · dsimp only
    rw [(he T ht).1]
    exact hw

/-! ### 指定格。d 存放 m 个指定对角，b 仅在非对角使用。 -/
def pack (d : Fin m → M) (b : Matrix (Fin m) (Fin m) M)
    (hd : ∀ i, InCorner e (d i) ∧ star (d i) = d i)
    (hb : ∀ i j, i ≠ j → InCorner e (b i j)) : Param e m :=
  (fun i => ⟨d i, hd i⟩, fun k => ⟨b k.val.1 k.val.2, hb _ _ k.property.ne⟩)

def diagBase (e : M) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (s : Option (Fin m)) (i : Fin m) :=
  (if s = some i then arrowLast x y else y i) • e

private theorem nearPack (hv : ColFrame e v) (s : Option (Fin m))
    {d : Fin m → M} {b : Matrix (Fin m) (Fin m) M}
    (hd : ∀ i, InCorner e (d i) ∧ star (d i) = d i)
    (hb : ∀ i j, i ≠ j → InCorner e (b i j))
    (nd : ∀ i, ‖d i - diagBase e x y s i‖ ≤ delta x y)
    (nb : ∀ i j, i ≠ j → ‖b i j‖ ≤ delta x y) :
    ‖readout hv s (model e v x y) - pack d b hd hb‖ ≤ delta x y := by
  rw [norm_sub_rev, Prod.norm_def]
  apply max_le <;> apply (pi_norm_le_iff_of_nonneg (delta_pos x y).le).mpr
  · intro i
    change ‖d i - ((readout hv s (model e v x y)).1 i).val‖ ≤ _
    rw [readout_diag hv s (model_sa hv x y), model_coords hv]
    by_cases hi : s = some i <;> simpa [slot, diagBase, hi] using nd i
  · rintro ⟨⟨i,j⟩,hij⟩
    change ‖b i j - ((readout hv s (model e v x y)).2 ⟨(i,j),hij⟩).val‖ ≤ _
    rw [readout_upper hv s, model_coords hv]
    simpa [Matrix.diagonal_apply_ne _ hij.ne] using nb i j hij.ne

private theorem hitPack (hv : ColFrame e v) (s : Option (Fin m))
    {d : Fin m → M} {b : Matrix (Fin m) (Fin m) M}
    {hd : ∀ i, InCorner e (d i) ∧ star (d i) = d i}
    {hb : ∀ i j, i ≠ j → InCorner e (b i j)}
    (hs : ∀ i j, i ≠ j → b j i = star (b i j))
    {Y : M} (hy : star Y = Y) (he : readout hv s Y = pack d b hd hb) :
    (∀ i, coords v v Y (slot s i) (slot s i) = d i) ∧
    ∀ i j : Fin m, i ≠ j → coords v v Y i.castSucc j.castSucc = b i j := by
  have top (i j : Fin m) (hij : i < j) : coords v v Y i.castSucc j.castSucc = b i j := by
    rw [← readout_upper hv s Y ⟨(i,j),hij⟩, he]
    rfl
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rw [← readout_diag hv s hy, he]
    rfl
  rcases lt_or_gt_of_ne hij with h|h
  · exact top i j h
  · rw [← coordSA hy, top j i h, hs j i h.ne]


/-! ### 两种起点。false 从箭头出发，true 从对角出发并左乘提升的 O。 -/
def orth (e : M) (v : Fin (m+1) → M) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :=
  liftReal (e := e) v (arrowOrthogonal x y)

def baseOp (diag : Bool) (e : M) (v : Fin (m+1) → M) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) :=
  if diag then liftReal (e := e) v (Matrix.diagonal x) else model e v x y

def prepare (diag : Bool) (O X : M) := if diag then star O * X * O else X
def basis (diag : Bool) (O U : M) := if diag then O * U else U

private theorem conjSA {T : M} (h : star T = T) (U : M) :
    star (star U * T * U) = star U * T * U := by simp [star_mul,h,mul_assoc]

private theorem prepare_spec (h : StrictInterlace x y) (hv : ColFrame e v) (diag : Bool)
    {X : M} (hx : InCorner (frameProj v) X) (hs : star X = X)
    (hn : ‖X - baseOp diag e v x y‖ ≤ delta x y) :
    let O := orth e v x y
    let T := prepare diag O X
    InCorner (frameProj v) T ∧ star T = T ∧ ‖T - model e v x y‖ ≤ delta x y := by
  cases diag
  · exact ⟨hx, hs, hn⟩
  let O := orth e v x y
  obtain ⟨ho,hl,hr,he⟩ := liftReal_arrow h hv
  have hu : CornerUnitary (frameProj v) O := ⟨ho,hl,hr⟩
  have hb := cuNorm hv.projection hu
  change InCorner _ (star O * X * O) ∧ _ ∧ ‖star O * X * O - model e v x y‖ ≤ _
  refine ⟨⟨by rw [← mul_assoc, ← mul_assoc, (starCorner hv.projection hu.1).1],
    by rw [mul_assoc, hu.1.2]⟩, conjSA hs O, ?_⟩
  have eq : star O * baseOp true e v x y * O = model e v x y := he
  rw [← eq, ← sub_mul, ← mul_sub]
  exact (sandwich ((norm_star _).le.trans hb) hb _).trans hn

/-- r 是初始指定格残差的最大范数。总换基在对角起点为 O * U_K。 -/
def Solved (diag : Bool) (f O X : M) (c r : ℝ) (P : M → Prop) : Prop :=
  ∃ K, Rotation f c r K ∧
    let U := basis diag O (f * expOp K)
    CornerUnitary f U ∧ P (star U * X * U)

private theorem solveCells (h : StrictInterlace x y) (hv : ColFrame e v) (diag : Bool)
    {X : M} (hx : InCorner (frameProj v) X) (hs : star X = X)
    (hn : ‖X - baseOp diag e v x y‖ ≤ delta x y) (s : Option (Fin m))
    {d : Fin m → M} {b : Matrix (Fin m) (Fin m) M}
    (hd : ∀ i, InCorner e (d i) ∧ star (d i) = d i)
    (hb : ∀ i j, i ≠ j → InCorner e (b i j))
    (hbs : ∀ i j, i ≠ j → b j i = star (b i j))
    (nd : ∀ i, ‖d i - diagBase e x y s i‖ ≤ delta x y)
    (nb : ∀ i j, i ≠ j → ‖b i j‖ ≤ delta x y)
    (P : M → Prop)
    (hit : ∀ Y, (∀ i, coords v v Y (slot s i) (slot s i) = d i) →
      (∀ i j : Fin m, i ≠ j → coords v v Y i.castSucc j.castSucc = b i j) → P Y) :
    let O := orth e v x y
    Solved diag (frameProj v) O X (factor x y)
      ‖readout hv s (prepare diag O X) - pack d b hd hb‖ P := by
  intro O
  obtain ⟨ht,hts,htn⟩ := prepare_spec h hv diag hx hs hn
  obtain ⟨K,hk,he⟩ := solveReadout h hv s ht htn _ (nearPack hv s hd hb nd nb)
  let V := frameProj v * expOp K
  have hv' : CornerUnitary (frameProj v) V := hk.2.2.1
  obtain ⟨ha,hb'⟩ := hitPack hv s hbs (conjSA hts V) he
  refine ⟨K,hk,?_,?_⟩
  · cases diag
    · exact hv'
    · obtain ⟨hc,hl,hr,_⟩ := liftReal_arrow h hv
      exact cuMul (show CornerUnitary (frameProj v) O from ⟨hc,hl,hr⟩) hv'
  · have eq : star (basis diag O V) * X * basis diag O V =
        star V * prepare diag O X * V := by
      cases diag <;> simp [basis, prepare, star_mul, mul_assoc]
    rw [eq]
    exact hit _ ha hb'


/-- 甲指定整个上部主块。 -/
def ModeA (diag : Bool) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (δ c : ℝ) : Prop :=
  ∀ {M : Type u} [CStarAlgebra M] {e : M} {v : Fin (m+1) → M} (hv : ColFrame e v)
    (X : M), InCorner (frameProj v) X → star X = X → ‖X - baseOp diag e v x y‖ ≤ δ →
    ∀ S : Matrix (Fin m) (Fin m) M, ∀ hS : ∀ i j, InCorner e (S i j),
    ∀ hsa : ∀ i j, S j i = star (S i j),
    (∀ i j, ‖S i j - Matrix.diagonal y i j • e‖ ≤ δ) →
    let O := orth e v x y
    let b := pack (fun i => S i i) S (fun i => ⟨hS i i, (hsa i i).symm⟩) (fun i j _ => hS i j)
    Solved diag (frameProj v) O X c ‖readout hv none (prepare diag O X) - b‖
      (fun Y => ∀ i j : Fin m, star (v i.castSucc) * Y * v j.castSucc = S i j)

/-- 乙目标对角的存储约定。i₀ 槽存末对角，d i₀ 不参与任何条件。 -/
def diagB (i₀ : Fin m) (a : M) (d : Fin m → M) (i : Fin m) := if i = i₀ then a else d i

private theorem diagB_ok {i₀ : Fin m} {a : M} {d : Fin m → M}
    (ha : InCorner e a ∧ star a = a)
    (hd : ∀ i, i ≠ i₀ → InCorner e (d i) ∧ star (d i) = d i) (i : Fin m) :
    InCorner e (diagB i₀ a d i) ∧ star (diagB i₀ a d i) = diagB i₀ a d i := by
  unfold diagB
  split
  · exact ha
  · exact hd i (by assumption)

/-- 乙的上部唯一自由格为 (i₀,i₀)。末对角为 a，其余上部对角为 d，非对角为 b。 -/
def ModeB (diag : Bool) (x : Fin (m+1) → ℝ) (y : Fin m → ℝ) (i₀ : Fin m) (δ c : ℝ) : Prop :=
  ∀ {M : Type u} [CStarAlgebra M] {e : M} {v : Fin (m+1) → M} (hv : ColFrame e v)
    (X : M), InCorner (frameProj v) X → star X = X → ‖X - baseOp diag e v x y‖ ≤ δ →
    ∀ (a : M) (d : Fin m → M) (b : Matrix (Fin m) (Fin m) M),
    ∀ ha : InCorner e a ∧ star a = a,
    ∀ hd : ∀ i, i ≠ i₀ → InCorner e (d i) ∧ star (d i) = d i,
    ∀ hb : ∀ i j, i ≠ j → InCorner e (b i j),
    (∀ i j, i ≠ j → b j i = star (b i j)) →
    ‖a - arrowLast x y • e‖ ≤ δ →
    (∀ i, i ≠ i₀ → ‖d i - y i • e‖ ≤ δ) →
    (∀ i j, i ≠ j → ‖b i j‖ ≤ δ) →
    let O := orth e v x y
    let target := pack (diagB i₀ a d) b (diagB_ok ha hd) hb
    Solved diag (frameProj v) O X c ‖readout hv (some i₀) (prepare diag O X) - target‖
      (fun Y => star (v (Fin.last m)) * Y * v (Fin.last m) = a ∧
        (∀ i : Fin m, i ≠ i₀ → star (v i.castSucc) * Y * v i.castSucc = d i) ∧
        ∀ i j : Fin m, i ≠ j → star (v i.castSucc) * Y * v j.castSucc = b i j)

private theorem modeA_aux (h : StrictInterlace x y) (diag : Bool) :
    ModeA.{u} diag x y (delta x y) (factor x y) := by
  intro M inst e v hv X hx hs hn S hS hsa hnear
  apply solveCells h hv diag hx hs hn none (d := fun i => S i i) (b := S)
    (fun i => ⟨hS i i, (hsa i i).symm⟩) (fun i j _ => hS i j) (fun i j _ => hsa i j)
  · intro i
    simpa [diagBase] using hnear i i
  · intro i j hij
    simpa [Matrix.diagonal_apply_ne _ hij] using hnear i j
  · intro Y hd hb i j
    by_cases hij : i = j
    · subst j
      exact hd i
    exact hb i j hij

private theorem modeB_aux (h : StrictInterlace x y) (diag : Bool) (i₀ : Fin m) :
    ModeB.{u} diag x y i₀ (delta x y) (factor x y) := by
  intro M inst e v hv X hx hs hn a d b ha hd hb hbs na nd nb
  refine solveCells h hv diag hx hs hn (some i₀) (d := diagB i₀ a d) (b := b)
    (diagB_ok ha hd) hb hbs ?_ nb _ ?_
  · intro i
    by_cases hi : i = i₀
    · subst i
      simpa [diagBase, diagB] using na
    simpa [diagBase, diagB, hi, Ne.symm hi] using nd i hi

  · intro Y hdiag hoff
    refine ⟨?_,fun i hi => ?_,hoff⟩
    · simpa [slot, diagB, coords] using hdiag i₀
    · simpa [slot, diagB, coords, hi, hi.symm] using hdiag i

theorem solve_modeA (h : StrictInterlace x y) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ModeA.{u} false x y δ c :=
  ⟨_, _, delta_pos x y, factor_pos x y, modeA_aux h false⟩

theorem solve_modeA_from_diag (h : StrictInterlace x y) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ModeA.{u} true x y δ c :=
  ⟨_, _, delta_pos x y, factor_pos x y, modeA_aux h true⟩

theorem solve_modeB (h : StrictInterlace x y) (i₀ : Fin m) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ModeB.{u} false x y i₀ δ c :=
  ⟨_, _, delta_pos x y, factor_pos x y, modeB_aux h false i₀⟩

theorem solve_modeB_from_diag (h : StrictInterlace x y) (i₀ : Fin m) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ModeB.{u} true x y i₀ δ c :=
  ⟨_, _, delta_pos x y, factor_pos x y, modeB_aux h true i₀⟩

/-- 同一对标量常数同时适用于两种起点、各行角及所有自由格选择。 -/
theorem result (h : StrictInterlace x y) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ModeA.{u} false x y δ c ∧ ModeA.{u} true x y δ c ∧
      ∀ i₀ : Fin m, ModeB.{u} false x y i₀ δ c ∧ ModeB.{u} true x y i₀ δ c :=
  ⟨_, _, delta_pos x y, factor_pos x y, modeA_aux h false, modeA_aux h true,
    fun i₀ => ⟨modeB_aux h false i₀, modeB_aux h true i₀⟩⟩

end
end Compression.Work.U19
