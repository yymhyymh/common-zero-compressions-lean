import Approved
import Nodes.L13
import Nodes.U15
import Nodes.U41

/-! L17 · 下册 §6.1。先在实直线上构造列，再在正收缩上代入。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix Topology
open Matrix (diagonal fromBlocks)
namespace Compression.Work.L17
open L14
open U41 (cornerFC cornerFC_mem cornerFC_mul cornerFC_star cornerFC_const cornerFC_affine)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u
variable {n : ℕ} {m : DiagModel n} (fr : RealFrame m)
variable {M : Type u} [CStarAlgebra M] (L : LocalModel m M)
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable (α β : ℝ)

def a := Real.sqrt (1 - α ^ 2)
def k := α * β / a α
def dInvF (r : Fin n) := (m.δ r)⁻¹ * fr.f' r
def weight (j : Fin 4) := if j = 0 then a α else 1
def headF (j : Fin 4) := if j = 0 then α else 0

def Fstarℝ : Matrix (Row n) (Fin 4) ℝ := Matrix.of <|
  Fin.cons (headF α) (fun r j => weight α j * fr.V r j)
def fℝ : Row n → ℝ := Fin.cons α (fun r => a α * fr.f' r)
def Hstarℝ : Matrix (Row n) (Fin 3) ℝ := Matrix.of (Fin.cons 0 fr.Hstar)

theorem Fstar_cols :
    (Fstarℝ fr α).col 0 = fℝ fr α ∧
    (Fstarℝ fr α).submatrix id Fin.succ = Hstarℝ fr := by
  constructor
  · funext i
    cases i using Fin.cases <;> simp [Matrix.col, Fstarℝ, fℝ, headF, weight, RealFrame.f']
  · ext i j
    cases i using Fin.cases <;> simp [Fstarℝ, Hstarℝ, headF, weight, RealFrame.Hstar]

def vℝ (x : ℝ) : Row n → ℝ :=
  Fin.cons β fun r => fr.g' r - k α β * dInvF fr r * x
def qNormSq (x : ℝ) := vℝ fr α β x ⬝ᵥ vℝ fr α β x
def root (x : ℝ) := Real.sqrt (qNormSq fr α β x)
def rinv (x : ℝ) := (root fr α β x)⁻¹
def gℝ (x : ℝ) := rinv fr α β x • vℝ fr α β x
def D_x (m : DiagModel n) (x : ℝ) : Matrix (Row n) (Row n) ℝ :=
  diagonal (Fin.cons x m.δ)

variable {α β}
theorem a_pos (ha : 0 < α) (ha' : α < 1) : 0 < a α :=
  Real.sqrt_pos.mpr (by nlinarith)

private theorem gramV (i j : Fin 4) :
    ∑ r, fr.V r i * fr.V r j = if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using
    congrArg (fun A => A i j) fr.gram

theorem Fstar_real_gram (ha : 0 < α) (ha' : α < 1) :
    (Fstarℝ fr α)ᵀ * Fstarℝ fr α = 1 := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ, Fstarℝ,
    Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.one_apply]
  simp_rw [show ∀ r, weight α i * fr.V r i * (weight α j * fr.V r j) =
    (weight α i * weight α j) * (fr.V r i * fr.V r j) by intros; ring]
  rw [← Finset.mul_sum, gramV]
  by_cases h : i = j
  · subst j
    by_cases hi : i = 0
    · simp [headF, weight, hi, a, ← sq, Real.sq_sqrt (show 0 ≤ 1 - α^2 by nlinarith)]
    · simp [headF, weight, hi]
  · by_cases hi : i = 0
    · have hj : j ≠ 0 := by exact fun hj => h (hi.trans hj.symm)
      simp [headF, h, hj]
    · simp [headF, h, hi]

variable (α β)
theorem qNormSq_formula (x : ℝ) : qNormSq fr α β x =
    1 + β^2 + k α β ^ 2 * (dInvF fr ⬝ᵥ dInvF fr) * x^2 -
      2 * k α β * (fr.g' ⬝ᵥ dInvF fr) * x := by
  simp only [qNormSq, dotProduct, Fin.sum_univ_succ, vℝ, Fin.cons_zero, Fin.cons_succ]
  simp_rw [show ∀ r, (fr.g' r - k α β * dInvF fr r * x) *
    (fr.g' r - k α β * dInvF fr r * x) =
    fr.g' r ^ 2 + (k α β ^ 2 * x^2) * (dInvF fr r * dInvF fr r) -
    (2 * k α β * x) * (fr.g' r * dInvF fr r) by intros; ring]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, fr.unit, ← Finset.mul_sum,
    ← Finset.mul_sum]
  ring

theorem qNormSq_lower (x : ℝ) : β^2 ≤ qNormSq fr α β x := by
  rw [qNormSq, dotProduct, Fin.sum_univ_succ, sq]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem continuous_v (i : Row n) : Continuous (fun x => vℝ fr α β x i) := by
  cases i using Fin.cases <;> simp only [vℝ, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

theorem continuous_q : Continuous (qNormSq fr α β) := by
  simp_rw [funext (qNormSq_formula fr α β)]
  fun_prop

variable {α β}
theorem root_pos (hb : 0 < β) (x : ℝ) : 0 < root fr α β x :=
  Real.sqrt_pos.mpr ((sq_pos_of_pos hb).trans_le (qNormSq_lower fr α β x))

theorem continuous_inv (hb : 0 < β) : Continuous (rinv fr α β) :=
  (continuous_q fr α β).sqrt.inv₀ fun x => (root_pos fr hb x).ne'

theorem continuous_g (hb : 0 < β) (i : Row n) :
    Continuous (fun x => gℝ fr α β x i) :=
  (continuous_inv fr hb).mul (continuous_v fr α β i)

theorem rinv_sq (hb : 0 < β) (x : ℝ) :
    rinv fr α β x * rinv fr α β x * qNormSq fr α β x = 1 := by
  rw [rinv, ← mul_inv, root, Real.mul_self_sqrt
    ((sq_nonneg _).trans (qNormSq_lower fr α β x)),
    inv_mul_cancel₀ ((sq_pos_of_pos hb).trans_le (qNormSq_lower fr α β x)).ne']

theorem g_real_unit (hb : 0 < β) (x : ℝ) : gℝ fr α β x ⬝ᵥ gℝ fr α β x = 1 := by
  rw [gℝ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact rinv_sq fr hb x

theorem cancel_real_v (ha : 0 < α) (ha' : α < 1) (β x : ℝ) :
    ((Fstarℝ fr α)ᵀ * D_x m x) *ᵥ vℝ fr α β x = 0 := by
  funext j
  simp only [Matrix.mulVec, dotProduct, D_x, Matrix.mul_diagonal, Matrix.transpose_apply,
    Fin.sum_univ_succ, Fstarℝ, Matrix.of_apply, vℝ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
  have he (r : Fin n) :
      weight α j * fr.V r j * m.δ r * (fr.g' r - k α β * dInvF fr r * x) =
      weight α j * (fr.g' r * (m.δ r * fr.V r j)) -
      (weight α j * k α β * x) * (fr.V r j * fr.V r 0) := by
    unfold dInvF RealFrame.f'
    field_simp [(m.pos r).ne']
    ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, fr.orth, gramV]
  by_cases hj : j = 0
  · simp [headF, weight, hj, k]
    field_simp [(a_pos ha ha').ne']
    ring
  · simp [headF, hj]

theorem cancel_real (ha : 0 < α) (ha' : α < 1) (β x : ℝ) :
    ((Fstarℝ fr α)ᵀ * D_x m x) *ᵥ gℝ fr α β x = 0 := by
  rw [gℝ, Matrix.mulVec_smul, cancel_real_v fr ha ha', smul_zero]

variable (α β)
/-- 与角及 s 无关的 Gram 上界。 -/
def bound := 1 + β^2 + k α β ^ 2 * (dInvF fr ⬝ᵥ dInvF fr) +
  |2 * k α β * (fr.g' ⬝ᵥ dInvF fr)|

theorem qNormSq_upper {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    qNormSq fr α β x ≤ bound fr α β := by
  have hn : 0 ≤ dInvF fr ⬝ᵥ dInvF fr := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  have ht : x^2 ≤ 1 := by nlinarith [hx.1, hx.2]
  rw [qNormSq_formula, bound, sub_eq_add_neg]
  refine add_le_add (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) ht)) ?_
  exact (neg_le_abs _).trans (by rw [abs_mul, abs_of_nonneg hx.1]
                                 exact mul_le_of_le_one_right (abs_nonneg _) hx.2)

theorem bound_pos : 0 < bound fr α β := by
  have hn : 0 ≤ dInvF fr ⬝ᵥ dInvF fr := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  unfold bound
  positivity

def Fstar : Matrix (Row n) (Fin 4) M := (Fstarℝ fr α).map (· • L.e)
def f := (Fstar fr L α).col 0
def P := Fstar fr L α * (Fstar fr L α)ᴴ
def vOp (s : M) : Matrix (Row n) (Fin 1) M := Matrix.of fun i _ =>
  (Fin.cons (β • L.e) (fun r => fr.g' r • L.e - (k α β * dInvF fr r) • s) : Row n → M) i
def vGram (s : M) := ((vOp fr L α β s)ᴴ * vOp fr L α β s) 0 0
def invRoot (s : M) := cornerFC L.e s (rinv fr α β)
def gOp (s : M) : Matrix (Row n) (Fin 1) M :=
  Matrix.of fun i j => vOp fr L α β s i j * invRoot fr L α β s
def Gstar (s : M) := gOp fr L α β s * (gOp fr L α β s)ᴴ
def q_col : Matrix (Row n) (Fin 1) M := Matrix.of fun i _ =>
  (Fin.cons L.e (fun _ => 0) : Row n → M) i
def qRead (s : M) := ((gOp fr L α β s)ᴴ * q_col L) 0 0
def qInv (s : M) := β⁻¹ • CFC.sqrt (vGram fr L α β s)
def invBound := β⁻¹ * Real.sqrt (bound fr α β)

variable {L α β} {s h : M}

private theorem proj_nonneg {e : M} (he : Projection e) : 0 ≤ e := by
  simpa only [he.sa, he.sq] using star_mul_self_nonneg e

private theorem proj_le_one {e : M} (he : Projection e) : e ≤ 1 :=
  sub_nonneg.mp (proj_nonneg ((show Piece e 1 from ⟨he,mul_one _,one_mul _⟩).compl
    ⟨one_mul _,star_one _⟩).proj)

theorem spectrum_unit (hs : L.Input s h) : spectrum ℝ s ⊆ Set.Icc (0 : ℝ) 1 := by
  have hp : 0 ≤ s := by obtain ⟨z,hz⟩ := hs.nonneg; rw [hz]; exact star_mul_self_nonneg _
  have hc : s ≤ L.e := by
    obtain ⟨z,hz⟩ := hs.contract
    rw [← sub_nonneg, hz]
    exact star_mul_self_nonneg _
  have hn := (CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr (hc.trans (proj_le_one L.he))
  rcases subsingleton_or_nontrivial M with ht | ht
  · simp
  exact fun t ht => ⟨spectrum_nonneg_of_nonneg hp ht,
    (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem ht).trans hn)⟩

private theorem fc_sum {ι : Type} [Fintype ι] (e s : M) (b : ι → ℝ → ℝ)
    (hb : ∀ i, Continuous (b i)) :
    (∑ i, cornerFC e s (b i)) = cornerFC e s (fun t => ∑ i, b i t) := by
  have he : (fun t => ∑ i, b i t) = ∑ i, b i := by ext t; simp [Finset.sum_apply]
  simp only [cornerFC, he, cfc_sum b s _ (fun i _ => (hb i).continuousOn), Finset.sum_mul]

private theorem fc_compress (hs : L.Input s h) (b : ℝ → ℝ) :
    L.e * cfc b s * L.e = cornerFC L.e s b := by
  rw [mul_assoc]
  exact (cornerFC_mem L.he hs.s_corner b).1

theorem vOp_cfc (hs : L.Input s h) (α β : ℝ) (i : Row n) (j : Fin 1) :
    vOp fr L α β s i j = cornerFC L.e s (fun x => vℝ fr α β x i) := by
  cases i using Fin.cases with
  | zero => simp [vOp, vℝ, cornerFC_const L.e hs.s_sa]
  | succ i =>
    simpa [vOp, vℝ, sub_eq_add_neg] using
      (cornerFC_affine hs.s_corner hs.s_sa (fr.g' i) (-(k α β * dInvF fr i))).symm

theorem gOp_cfc (hs : L.Input s h) (α : ℝ) (hb : 0 < β) (i : Row n) (j : Fin 1) :
    gOp fr L α β s i j = cornerFC L.e s (fun x => gℝ fr α β x i) := by
  rw [gOp, Matrix.of_apply, vOp_cfc fr hs, invRoot, cornerFC_mul L.he hs.s_corner
    (continuous_v fr α β i).continuousOn (continuous_inv fr hb).continuousOn]
  simp only [gℝ, Pi.smul_apply, smul_eq_mul, mul_comm (rinv fr α β _)]

private theorem col_gram (hs : L.Input s h) (b : ℝ → Row n → ℝ)
    (hb : ∀ i, Continuous (fun x => b x i)) (Y : Matrix (Row n) (Fin 1) M)
    (hy : ∀ i j, Y i j = cornerFC L.e s (fun x => b x i)) (i j : Fin 1) :
    (Yᴴ * Y) i j = cornerFC L.e s (fun x => b x ⬝ᵥ b x) := by
  rw [Matrix.mul_apply, ← show (∑ r, cornerFC L.e s (fun x => b x r * b x r)) =
      cornerFC L.e s (fun x => b x ⬝ᵥ b x) from
      fc_sum L.e s (fun r x => b x r * b x r) (fun r => (hb r).mul (hb r))]
  apply Finset.sum_congr rfl
  intro r _
  rw [Matrix.conjTranspose_apply, hy, hy, cornerFC_star L.he hs.s_corner,
    cornerFC_mul L.he hs.s_corner (hb r).continuousOn (hb r).continuousOn]

theorem vGram_cfc (hs : L.Input s h) (α β : ℝ) :
    vGram fr L α β s = cornerFC L.e s (qNormSq fr α β) :=
  col_gram hs _ (continuous_v fr α β) _ (vOp_cfc fr hs α β) 0 0

theorem gOp_gram (hs : L.Input s h) (α : ℝ) (hb : 0 < β) :
    (gOp fr L α β s)ᴴ * gOp fr L α β s = diagonal (fun _ => L.e) := by
  ext i j
  rw [col_gram hs _ (continuous_g fr hb) _ (gOp_cfc fr hs α hb),
    funext (g_real_unit fr (α := α) hb), cornerFC_const _ hs.s_sa, one_smul,
    Matrix.diagonal_apply, if_pos (Subsingleton.elim _ _)]

theorem Fstar_gram (L : LocalModel m M) (ha : 0 < α) (ha' : α < 1) :
    (Fstar fr L α)ᴴ * Fstar fr L α = diagonal (fun _ => L.e) := by
  ext i j
  have hh := congrArg (fun A => A j i) (Fstar_real_gram fr ha ha')
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hh
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fstar, Matrix.map_apply,
    star_smul, star_trivial, L.he.sa, smul_mul_assoc, mul_smul_comm, L.he.sq,
    smul_smul, ← Finset.sum_smul, hh, Matrix.diagonal_apply]
  by_cases h : i = j <;> simp [h, eq_comm]

theorem full_bounds (hs : L.Input s h) (α β : ℝ) :
    β^2 • (1 : M) ≤ cfc (qNormSq fr α β) s ∧
    cfc (qNormSq fr α β) s ≤ bound fr α β • (1 : M) := by
  have he (t : ℝ) : t • (1 : M) = cfc (fun _ => t) s := by
    rw [cfc_const t s (show _root_.IsSelfAdjoint s from hs.s_sa), Algebra.algebraMap_eq_smul_one]
  rw [he, he]
  exact ⟨cfc_mono (fun x _ => qNormSq_lower fr α β x) continuousOn_const
    (continuous_q fr α β).continuousOn, cfc_mono
    (fun _ hx => qNormSq_upper fr α β (spectrum_unit hs hx))
    (continuous_q fr α β).continuousOn continuousOn_const⟩

theorem vGram_bounds (hs : L.Input s h) (α β : ℝ) :
    InCorner L.e (vGram fr L α β s) ∧ β^2 • L.e ≤ vGram fr L α β s ∧
      vGram fr L α β s ≤ bound fr α β • L.e := by
  rw [vGram_cfc fr hs]
  obtain ⟨lo,hi⟩ := full_bounds fr hs α β
  refine ⟨cornerFC_mem L.he hs.s_corner _, ?_, ?_⟩
  · simpa only [fc_compress hs, mul_smul_comm, smul_mul_assoc, mul_one, L.he.sa, L.he.sq]
      using conjugate_le_conjugate lo L.e
  · simpa only [fc_compress hs, mul_smul_comm, smul_mul_assoc, mul_one, L.he.sa, L.he.sq]
      using conjugate_le_conjugate hi L.e

/-- 在环境代数上对 qNormSq(s) 用 U15，最后限制到 e。补角上的值为 qNormSq(0)。 -/
theorem invRoot_U15 (hs : L.Input s h) (α : ℝ) (hb : 0 < β) :
    invRoot fr L α β s =
      U15.invSqrt (2 * bound fr α β) (cfc (qNormSq fr α β) s) * L.e ∧
    IsUnit (cfc (qNormSq fr α β) s) ∧
    ‖Ring.inverse (cfc (qNormSq fr α β) s)‖ ≤ (β^2)⁻¹ := by
  obtain ⟨lo,hi⟩ := full_bounds fr hs α β
  have hp := sq_pos_of_pos hb
  have hu := U15.positive_inverse hp lo
  refine ⟨?_,hu⟩
  rw [(U15.invSqrt_cfc hp lo hi).2]
  have hc := continuous_inv fr (α := α) hb
  have he : cfc (rinv fr α β) s * cfc (rinv fr α β) s * cfc (qNormSq fr α β) s = 1 := by
    rw [← cfc_mul _ _ _ hc.continuousOn hc.continuousOn,
      ← cfc_mul _ _ _ (hc.mul hc).continuousOn (continuous_q fr α β).continuousOn,
      funext (rinv_sq fr (α := α) hb), cfc_const _ s (show _root_.IsSelfAdjoint s from hs.s_sa),
      map_one]
  have hn : 0 ≤ cfc (rinv fr α β) s := cfc_nonneg fun x _ => (inv_pos.mpr (root_pos fr hb x)).le
  rw [CFC.sqrt_unique (left_inv_eq_right_inv he (Ring.mul_inverse_cancel _ hu.1)) hn]
  rfl

theorem invRoot_sq (hs : L.Input s h) (α : ℝ) (hb : 0 < β) :
    invRoot fr L α β s * invRoot fr L α β s * vGram fr L α β s = L.e := by
  have hc := continuous_inv fr (α := α) hb
  rw [invRoot, vGram_cfc fr hs, cornerFC_mul L.he hs.s_corner hc.continuousOn hc.continuousOn,
    cornerFC_mul L.he hs.s_corner (hc.mul hc).continuousOn (continuous_q fr α β).continuousOn,
    funext (rinv_sq fr (α := α) hb), cornerFC_const _ hs.s_sa, one_smul]

theorem sqrt_vGram (hs : L.Input s h) (α β : ℝ) :
    CFC.sqrt (vGram fr L α β s) = cornerFC L.e s (root fr α β) := by
  have hc : Continuous (root fr α β) := (continuous_q fr α β).sqrt
  refine CFC.sqrt_unique ?_ ?_
  · rw [cornerFC_mul L.he hs.s_corner hc.continuousOn hc.continuousOn, vGram_cfc fr hs]
    congr 1
    funext x
    exact Real.mul_self_sqrt ((sq_nonneg _).trans (qNormSq_lower fr α β x))
  · rw [← fc_compress hs]
    simpa only [L.he.sa] using conjugate_nonneg
      (cfc_nonneg (a := s) (f := root fr α β) (fun _ _ => Real.sqrt_nonneg _)) L.e

theorem qRead_eq (hs : L.Input s h) (α β : ℝ) :
    qRead fr L α β s = β • invRoot fr L α β s := by
  have hc := cornerFC_mem L.he hs.s_corner (rinv fr α β)
  simp [qRead, Matrix.mul_apply, Fin.sum_univ_succ, q_col, gOp, vOp, invRoot, star_smul,
    L.he.sa, cornerFC_star L.he hs.s_corner, hc.2, mul_smul_comm]

theorem qInv_spec (hs : L.Input s h) (α : ℝ) (hb : 0 < β) :
    InCorner L.e (qInv fr L α β s) ∧
    qRead fr L α β s * qInv fr L α β s = L.e ∧
    qInv fr L α β s * qRead fr L α β s = L.e ∧
    0 < invBound fr α β ∧ ‖qInv fr L α β s‖ ≤ invBound fr α β := by
  rw [qInv, sqrt_vGram fr hs, qRead_eq fr hs, invRoot]
  have hc := continuous_inv fr (α := α) hb
  have hr : Continuous (root fr α β) := (continuous_q fr α β).sqrt
  have hm := cornerFC_mem L.he hs.s_corner (root fr α β)
  refine ⟨⟨by rw [mul_smul_comm, hm.1], by rw [smul_mul_assoc, hm.2]⟩, ?_, ?_,
    mul_pos (inv_pos.mpr hb) (Real.sqrt_pos.mpr (bound_pos fr α β)), ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ hb.ne',
      cornerFC_mul L.he hs.s_corner hc.continuousOn hr.continuousOn,
      show (fun x => rinv fr α β x * root fr α β x) = fun _ => (1 : ℝ) from
        funext fun x => inv_mul_cancel₀ (root_pos fr hb x).ne', cornerFC_const _ hs.s_sa, one_smul]
  · rw [smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ hb.ne',
      cornerFC_mul L.he hs.s_corner hr.continuousOn hc.continuousOn,
      show (fun x => root fr α β x * rinv fr α β x) = fun _ => (1 : ℝ) from
        funext fun x => mul_inv_cancel₀ (root_pos fr hb x).ne', cornerFC_const _ hs.s_sa, one_smul]
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (proj_nonneg L.he)).mpr
        (proj_le_one L.he))).trans ?_)
    refine norm_cfc_le (Real.sqrt_nonneg _) fun x hx => ?_
    rw [Real.norm_of_nonneg (root_pos fr hb x).le]
    exact Real.sqrt_le_sqrt (qNormSq_upper fr α β (spectrum_unit hs hx))

private theorem diag_cfc (hs : L.Input s h) (i : Row n) :
    (Fin.cons s (fun r => m.δ r • L.e) : Row n → M) i =
      cornerFC L.e s (fun x => (Fin.cons x m.δ : Row n → ℝ) i) := by
  cases i using Fin.cases
  · simpa using (cornerFC_affine hs.s_corner hs.s_sa 0 1).symm
  · simp [cornerFC_const _ hs.s_sa]

theorem cancel_v (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1) (β : ℝ) :
    (Fstar fr L α)ᴴ * L.D_s s * vOp fr L α β s = 0 := by
  ext j l
  let b (i : Row n) (x : ℝ) := Fstarℝ fr α i j * (Fin.cons x m.δ : Row n → ℝ) i *
    vℝ fr α β x i
  have hd (i : Row n) : Continuous (fun x => (Fin.cons x m.δ : Row n → ℝ) i) := by
    cases i using Fin.cases <;> simp <;> fun_prop
  have hc (i) : Continuous (b i) :=
    (continuous_const.mul (hd i)).mul (continuous_v fr α β i)
  have hz : (fun x => ∑ i, b i x) = fun _ => (0 : ℝ) := by
    funext x
    simpa only [b, Matrix.mulVec, dotProduct, D_x, Matrix.mul_diagonal,
      Matrix.transpose_apply, Pi.zero_apply] using congrFun (cancel_real_v fr ha ha' β x) j
  rw [Matrix.mul_apply, Matrix.zero_apply]
  trans ∑ i, cornerFC L.e s (b i)
  · apply Finset.sum_congr rfl
    intro i _
    rw [LocalModel.D_s, Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fstar,
      Matrix.map_apply, star_smul, star_trivial, L.he.sa, ← cornerFC_const L.e hs.s_sa,
      diag_cfc hs, vOp_cfc fr hs, cornerFC_mul L.he hs.s_corner continuousOn_const
        (hd i).continuousOn, cornerFC_mul L.he hs.s_corner (continuous_const.mul (hd i)).continuousOn
        (continuous_v fr α β i).continuousOn]
  · rw [fc_sum _ _ _ hc, hz, cornerFC_const _ hs.s_sa, zero_smul]

theorem cancel_g (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1) (β : ℝ) :
    (Fstar fr L α)ᴴ * L.D_s s * gOp fr L α β s = 0 := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [gOp, Matrix.of_apply, ← mul_assoc,
    ← Finset.sum_mul, ← Matrix.mul_apply, cancel_v fr hs ha ha', Matrix.zero_apply, zero_mul]

section Colors
variable (L α β)
def Irow : Matrix (Row n) (Row n) M := diagonal fun _ => L.e
def Pi1 : Block n M := fromBlocks (Irow L - P fr L α) 0 0 0
def Pi2 (s : M) : Block n M := fromBlocks 0 0 0 (Irow L - Gstar fr L α β s)
def Pi3 (s : M) : Block n M := fromBlocks (P fr L α) 0 0 (Gstar fr L α β s)
def N₀ (s : M) : Cols n 5 M := Matrix.of <| Sum.elim
  (fun i => Fin.lastCases 0 (Fstar fr L α i))
  (fun i => Fin.lastCases (gOp fr L α β s i 0) (fun _ : Fin 4 => 0))

theorem Irow_proj : Projection (Irow L) := by
  constructor
  · simp [Irow, Matrix.diagonal_mul_diagonal, L.he.sq]
  · rw [Matrix.star_eq_conjTranspose, Irow, Matrix.diagonal_conjTranspose]
    apply congrArg diagonal
    funext i
    exact L.he.sa

theorem I_e_blocks : L.I_e = fromBlocks (Irow L) 0 0 (Irow L) := by
  rw [Irow, Matrix.fromBlocks_diagonal, LocalModel.I_e]
  apply congrArg diagonal
  funext i
  cases i <;> rfl

theorem Fstar_corner (i : Row n) (j : Fin 4) : InCorner L.e (Fstar fr L α i j) := by
  simp [Fstar, InCorner, mul_smul_comm, smul_mul_assoc, L.he.sq]

variable {L α β}
theorem gOp_corner (hs : L.Input s h) (α β : ℝ) (i : Row n) (j : Fin 1) :
    InCorner L.e (gOp fr L α β s i j) := by
  rw [gOp, Matrix.of_apply, vOp_cfc fr hs, invRoot]
  exact ⟨by rw [← mul_assoc, (cornerFC_mem L.he hs.s_corner _).1],
    by rw [mul_assoc, (cornerFC_mem L.he hs.s_corner _).2]⟩

private theorem range_piece {d : ℕ} {Y : Matrix (Row n) (Fin d) M}
    (hc : ∀ i j, InCorner L.e (Y i j)) (hg : Yᴴ * Y = diagonal (fun _ => L.e)) :
    Piece (Y * Yᴴ) (Irow L) := by
  have hl : Irow L * Y = Y := by
    ext i j
    rw [Irow, Matrix.diagonal_mul, (hc i j).1]
  have hr : Y * diagonal (fun _ => L.e) = Y := by
    ext i j
    rw [Matrix.mul_diagonal, (hc i j).2]
  have hr' : Yᴴ * Irow L = Yᴴ := by
    have he : (Irow L)ᴴ = Irow L := (Irow_proj L).sa
    simpa only [Matrix.conjTranspose_mul, he] using congrArg Matrix.conjTranspose hl
  refine ⟨⟨?_, ?_⟩, by rw [Matrix.mul_assoc, hr'], by rw [← Matrix.mul_assoc, hl]⟩
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc Y Yᴴ, hg, hr]
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem P_piece (L : LocalModel m M) (ha : 0 < α) (ha' : α < 1) :
    Piece (P fr L α) (Irow L) :=
  range_piece (Fstar_corner fr L α) (Fstar_gram fr L ha ha')

theorem Gstar_piece (hs : L.Input s h) (α : ℝ) (hb : 0 < β) :
    Piece (Gstar fr L α β s) (Irow L) :=
  range_piece (gOp_corner fr hs α β) (gOp_gram fr hs α hb)

private theorem blocks_piece {A B : Matrix (Row n) (Row n) M}
    (ha : Piece A (Irow L)) (hb : Piece B (Irow L)) :
    Piece (fromBlocks A 0 0 B) L.I_e := by
  have ea : Aᴴ = A := ha.proj.sa
  have eb : Bᴴ = B := hb.proj.sa
  rw [I_e_blocks]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
    simp [Matrix.fromBlocks_multiply, Matrix.star_eq_conjTranspose,
      Matrix.fromBlocks_conjTranspose, ea, eb, ha.proj.sq, hb.proj.sq, ha.left, hb.left,
      ha.right, hb.right]

theorem piece_corner {A : Block n M} (hp : Piece A L.I_e) (i j : Idx n) :
    InCorner L.e (A i j) := by
  constructor
  · simpa only [LocalModel.I_e, Matrix.diagonal_mul] using congrArg (fun X => X i j) hp.left
  · simpa only [LocalModel.I_e, Matrix.mul_diagonal] using congrArg (fun X => X i j) hp.right

theorem third_rows (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) :
    ColorRows L (N₀ fr L α β s) (Pi3 fr L α β s) := by
  constructor
  · intro i j
    cases i <;> cases j using Fin.lastCases <;>
      simp only [N₀, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last,
        Fin.lastCases_castSucc] <;>
      first | exact Fstar_corner fr L α _ _ | exact gOp_corner fr hs α β _ _ |
        simp [InCorner]
  · ext i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type]
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp only [Matrix.conjTranspose_apply, N₀, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Fin.lastCases_last, Fin.lastCases_castSucc, Matrix.diagonal_apply,
        if_neg (Fin.castSucc_ne_last _), if_neg (Ne.symm (Fin.castSucc_ne_last _))] <;>
      simp
    · simpa [Matrix.mul_apply] using congrArg (fun A => A 0 0) (gOp_gram fr hs α hb)
    · rename_i i j
      simpa [Matrix.mul_apply, Matrix.diagonal_apply] using
        congrArg (fun A => A i j) (Fstar_gram fr L ha ha')
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    cases i <;> cases j <;>
      simp only [N₀, Matrix.conjTranspose_apply, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Fin.lastCases_last, Fin.lastCases_castSucc, Pi3] <;>
      simp [P, Gstar, Matrix.mul_apply]

theorem offdiag_zero (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1) (β : ℝ) :
    P fr L α * L.D_s s * Gstar fr L α β s = 0 ∧
    Gstar fr L α β s * L.D_s s * P fr L α = 0 := by
  have hd : (L.D_s s)ᴴ = L.D_s s := by
    rw [LocalModel.D_s, Matrix.diagonal_conjTranspose]
    apply congrArg diagonal
    funext i
    cases i using Fin.cases <;> simp [hs.s_sa, star_smul, L.he.sa]
  have hz : P fr L α * L.D_s s * Gstar fr L α β s = 0 := by
    rw [P, Gstar, Matrix.mul_assoc (Fstar fr L α) _ (L.D_s s), Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (gOp fr L α β s), cancel_g fr hs ha ha', Matrix.zero_mul,
      Matrix.mul_zero]
  refine ⟨hz,?_⟩
  simpa only [P, Gstar, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero, hd, Matrix.mul_assoc] using congrArg Matrix.conjTranspose hz

structure Colors (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) : Prop where
  first : Piece (Pi1 fr L α) L.I_e
  second : Piece (Pi2 fr L α β s) L.I_e
  third : Piece (Pi3 fr L α β s) L.I_e
  rows : ColorRows L (N₀ fr L α β s) (Pi3 fr L α β s)
  total : Pi1 fr L α + Pi2 fr L α β s + Pi3 fr L α β s = L.I_e
  orth12 : Pi1 fr L α * Pi2 fr L α β s = 0
  orth13 : Pi1 fr L α * Pi3 fr L α β s = 0
  orth23 : Pi2 fr L α β s * Pi3 fr L α β s = 0
  zero1 : Pi1 fr L α * L.Xmat s 0 * Pi1 fr L α = 0
  zero2 : Pi2 fr L α β s * L.Xmat s 0 * Pi2 fr L α β s = 0
  zero3 : Pi3 fr L α β s * L.Xmat s 0 * Pi3 fr L α β s = 0
  exit_first : Pi1 fr L α * L.Qb = 0

theorem colors (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) :
    Colors fr L α β s := by
  have p := P_piece fr L ha ha'
  have g := Gstar_piece fr hs α hb
  have z : Piece 0 (Irow L) := ⟨⟨by simp, by simp⟩, by simp, by simp⟩
  have x : L.Xmat s 0 = fromBlocks 0 (L.D_s s) (L.D_s s) 0 := by
    have he : (Fin.cons (0 : M) (fun _ : Fin n => 0) : Row n → M) = fun _ => 0 := by
      funext i
      cases i using Fin.cases <;> simp
    rw [LocalModel.Xmat, he, Matrix.diagonal_zero]
  obtain ⟨pg,gp⟩ := offdiag_zero fr hs ha ha' β
  refine ⟨blocks_piece (p.compl (Irow_proj L)) z, blocks_piece z (g.compl (Irow_proj L)),
    blocks_piece p g, third_rows fr hs ha ha' hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Pi1, Pi2, Pi3, Matrix.fromBlocks_add, I_e_blocks]
  · simp [Pi1, Pi2, Matrix.fromBlocks_multiply]
  · simp [Pi1, Pi3, Matrix.fromBlocks_multiply, sub_mul, p.left, p.proj.sq]
  · simp [Pi2, Pi3, Matrix.fromBlocks_multiply, sub_mul, g.left, g.proj.sq]
  · simp [Pi1, x, Matrix.fromBlocks_multiply]
  · simp [Pi2, x, Matrix.fromBlocks_multiply]
  · simp [Pi3, x, Matrix.fromBlocks_multiply, pg, gp]
  · ext i j
    cases i <;> simp [Pi1, Matrix.mul_apply, Fintype.sum_sum_type, LocalModel.Qb]
end Colors

/-! ### 三色迹。只用循环性。 -/
include fr in
theorem four_le : 4 ≤ n := by
  have h := (Matrix.rank_mul_le_right fr.Vᵀ fr.V).trans fr.V.rank_le_card_height
  simpa only [fr.gram, Matrix.rank_one, Fintype.card_fin] using h

private theorem trace_range {d : ℕ} (tr : M →ₗ[ℝ] ℝ)
    (cyc : ∀ x y, tr (x * y) = tr (y * x)) {Y : Matrix (Row n) (Fin d) M}
    (hg : Yᴴ * Y = diagonal (fun _ => L.e)) :
    ∑ i, tr ((Y * Yᴴ) i i) = d * tr L.e := by
  calc
    _ = ∑ i, tr ((Yᴴ * Y) i i) := by
      simp only [Matrix.mul_apply, map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => cyc _ _
    _ = _ := by simp [hg]

def TraceCounts (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (tr : M →ₗ[ℝ] ℝ) : Prop :=
  blockTrace tr (Pi1 fr L α) = ((n - 3 : ℕ) : ℝ) * tr L.e ∧
  blockTrace tr (Pi2 fr L α β s) = n * tr L.e ∧
  blockTrace tr (Pi3 fr L α β s) = 5 * tr L.e

theorem traces (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1) (hb : 0 < β)
    (tr : M →ₗ[ℝ] ℝ) (cyc : ∀ x y, tr (x * y) = tr (y * x)) :
    TraceCounts fr L α β s tr := by
  have hp : ∑ i, tr (P fr L α i i) = (4 : ℕ) * tr L.e :=
    trace_range tr cyc (Fstar_gram fr L ha ha')
  have hg : ∑ i, tr (Gstar fr L α β s i i) = (1 : ℕ) * tr L.e :=
    trace_range tr cyc (gOp_gram fr hs α hb)
  have hn : 3 ≤ n := le_trans (by decide : 3 ≤ 4) (four_le fr)
  simp [TraceCounts, blockTrace, Fintype.sum_sum_type, Pi1, Pi2, Pi3,
    Irow, Finset.sum_sub_distrib, hp, hg, Nat.cast_sub hn, L14.Row]
  repeat' constructor
  all_goals ring

theorem traces_II1 [WStarAlgebra M] (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1)
    (hb : 0 < β) (F : II1 M) : TraceCounts fr L α β s F.tr :=
  traces fr hs ha ha' hb F.tr F.traceFacts.cyclic

/-! ### 参数趋于零时的一致性。紧性只用在实参数空间上。 -/
abbrev Params := (ℝ × ℝ) × ℝ

private theorem tube {ι : Type} [Finite ι] (b : ι → Params → ℝ)
    (hc : ∀ i x, ContinuousAt (b i) ((0,0),x))
    (hz : ∀ i x, b i ((0,0),x) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α β : ℝ, |α| < δ → |β| < δ →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i, |b i ((α,β),x)| < ε := by
  let S := {p : Params | ∀ i, |b i p| < ε}
  have hS : {(0,0)} ×ˢ Set.Icc (0 : ℝ) 1 ⊆ interior S := by
    rintro ⟨p,x⟩ ⟨hp,_⟩
    change p = _ at hp
    subst p
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ y in 𝓝 ((0,0),x), ∀ i, |b i y| < ε
    exact Filter.eventually_all.mpr fun i =>
      (hc i x).abs.eventually_lt continuousAt_const (by rw [hz i x, abs_zero]; exact hε)
  obtain ⟨U,V,ho,_,hu,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hS
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho (0,0) (hu rfl)
  refine ⟨δ,hδ,fun α β ha hb x hx => ?_⟩
  have hm : (α,β) ∈ U := hd (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using And.intro ha hb)
  exact interior_subset (huv (show ((α,β),x) ∈ U ×ˢ V from ⟨hm,hv hx⟩))

private theorem q_at (x : ℝ) :
    ContinuousAt (fun p : Params => qNormSq fr p.1.1 p.1.2 p.2) ((0,0),x) := by
  simp only [qNormSq_formula, k, a]
  fun_prop (disch := norm_num)

@[simp] theorem q_zero (x : ℝ) : qNormSq fr 0 0 x = 1 := by
  simp [qNormSq_formula, k]

theorem uniform_q {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α β : ℝ, |α| < δ → |β| < δ →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |qNormSq fr α β x - 1| < ε := by
  obtain ⟨δ,hδ,he⟩ := tube (fun (_ : Unit) p => qNormSq fr p.1.1 p.1.2 p.2 - 1)
    (fun _ x => (q_at fr x).sub continuousAt_const) (by simp) hε
  exact ⟨δ,hδ,fun α β ha hb x hx => he α β ha hb x hx ()⟩

def Nreal (α β x : ℝ) : Cols n 5 ℝ := Matrix.of <| Sum.elim
  (fun i => Fin.lastCases 0 (Fstarℝ fr α i))
  (fun i => Fin.lastCases (gℝ fr α β x i) (fun _ : Fin 4 => 0))

private theorem v_at (i : Row n) (x : ℝ) :
    ContinuousAt (fun p : Params => vℝ fr p.1.1 p.1.2 p.2 i) ((0,0),x) := by
  cases i using Fin.cases <;> simp only [vℝ, Fin.cons_zero, Fin.cons_succ, k, a] <;>
    fun_prop (disch := norm_num)

private theorem g_at (i : Row n) (x : ℝ) :
    ContinuousAt (fun p : Params => gℝ fr p.1.1 p.1.2 p.2 i) ((0,0),x) :=
  ((q_at fr x).sqrt.inv₀ (by simp)).mul (v_at fr i x)

private theorem N_at (i : Idx n) (j : Fin 5) (x : ℝ) :
    ContinuousAt (fun p : Params => Nreal fr p.1.1 p.1.2 p.2 i j) ((0,0),x) := by
  cases i with
  | inl i =>
    cases i using Fin.cases <;> cases j using Fin.lastCases <;>
      simp only [Nreal, Matrix.of_apply, Sum.elim_inl, Fin.lastCases_last,
        Fin.lastCases_castSucc, Fstarℝ, Fin.cons_zero, Fin.cons_succ, headF, weight, a] <;>
      first | fun_prop | split <;> fun_prop
  | inr i =>
    cases j using Fin.lastCases <;> simp only [Nreal, Matrix.of_apply, Sum.elim_inr,
      Fin.lastCases_last, Fin.lastCases_castSucc]
    · exact g_at fr i x
    · exact continuousAt_const

theorem Nreal_zero (x : ℝ) : Nreal fr 0 0 x = Nreal fr 0 0 0 := by
  ext i j
  cases i with
  | inl i => rfl
  | inr i =>
    cases j using Fin.lastCases <;> cases i using Fin.cases <;>
      simp [Nreal, gℝ, rinv, root, vℝ, k]

theorem uniform_Nreal {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α β : ℝ, |α| < δ → |β| < δ →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ i j, |Nreal fr α β x i j - Nreal fr 0 0 0 i j| < ε := by
  obtain ⟨δ,hδ,he⟩ := tube (fun (ij : Idx n × Fin 5) p =>
      Nreal fr p.1.1 p.1.2 p.2 ij.1 ij.2 - Nreal fr 0 0 0 ij.1 ij.2)
    (fun ij x => (N_at fr ij.1 ij.2 x).sub continuousAt_const)
    (fun ij x => by simp only [Nreal_zero fr x, sub_self]) hε
  exact ⟨δ,hδ,fun α β ha hb x hx i j => he α β ha hb x hx (i,j)⟩

theorem embed_eq (L : LocalModel m M) (i : Idx n) (j : Fin 5) :
    L.embedThird fr i j = Nreal fr 0 0 0 i j • L.e := by
  cases i with
  | inl i | inr i =>
    cases i using Fin.cases <;> cases j using Fin.lastCases <;>
      simp only [LocalModel.embedThird, Nreal, Matrix.of_apply, Sum.elim_inl,
        Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, LocalModel.upper, LocalModel.lower,
        Fin.lastCases_last, Fin.lastCases_castSucc, Fstarℝ] <;>
      simp [headF, weight, a, gℝ, rinv, root, vℝ, k]

theorem N_cfc (hs : L.Input s h) (α : ℝ) (hb : 0 < β) (i : Idx n) (j : Fin 5) :
    N₀ fr L α β s i j = cornerFC L.e s (fun x => Nreal fr α β x i j) := by
  cases i <;> cases j using Fin.lastCases <;>
    simp only [N₀, Nreal, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last,
      Fin.lastCases_castSucc, Fstar, Matrix.map_apply, cornerFC_const _ hs.s_sa,
      zero_smul, gOp_cfc fr hs α hb]

theorem continuous_N (α : ℝ) (hb : 0 < β) (i : Idx n) (j : Fin 5) :
    Continuous (fun x => Nreal fr α β x i j) := by
  cases i <;> cases j using Fin.lastCases <;>
    simp only [Nreal, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Fin.lastCases_last,
      Fin.lastCases_castSucc] <;> first | exact continuous_const | exact continuous_g fr hb _


open CStarMatrix WithCStarModule in
theorem opNorm_le_sum {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ M) :
    opNorm A ≤ ∑ j, ∑ i, ‖A i j‖ := by
  let B := CStarMatrix.ofMatrix A
  change ‖B‖ ≤ ∑ j, ∑ i, ‖B i j‖
  rw [norm_def]
  refine (toCLM B).opNorm_le_bound (by positivity) fun v => ?_
  simp only [toCLM_apply_eq_sum, equiv_symm_pi_apply, Finset.sum_mul]
  apply pi_norm_le_sum_norm _ |>.trans
  gcongr with i _
  apply norm_sum_le _ _ |>.trans
  gcongr with j _
  apply norm_mul_le _ _ |>.trans
  rw [mul_comm]
  gcongr
  exact norm_apply_le_norm v j

private theorem fc_norm_sub (hs : L.Input s h) {b : ℝ → ℝ} (hc : Continuous b)
    (c : ℝ) {ε : ℝ} (he : 0 ≤ ε) (hb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |b x - c| ≤ ε) :
    ‖cornerFC L.e s b - c • L.e‖ ≤ ε := by
  rw [← cornerFC_const L.e hs.s_sa, cornerFC, cornerFC, ← sub_mul,
    ← cfc_sub _ _ _ hc.continuousOn continuousOn_const]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ (proj_nonneg L.he)).mpr
      (proj_le_one L.he))).trans ?_)
  exact norm_cfc_le he fun x hx => by
    rw [Real.norm_eq_abs]
    exact hb x (spectrum_unit hs hx)

theorem uniform_gram {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α β : ℝ, |α| < δ → |β| < δ →
      ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (s h : A), K.Input s h →
        ‖vGram fr K α β s - K.e‖ < ε := by
  obtain ⟨δ,hδ,he⟩ := uniform_q fr (half_pos hε)
  refine ⟨δ,hδ,fun α β ha hb A _ K s h hs => ?_⟩
  rw [vGram_cfc fr hs]
  simpa only [one_smul] using lt_of_le_of_lt
    (fc_norm_sub hs (continuous_q fr α β) 1 (half_pos hε).le
      (fun x hx => (he α β ha hb x hx).le)) (half_lt_self hε)

/-- δ 的选择在量化代数、角和输入之前完成。 -/
theorem uniform_close {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ →
      ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (s h : A), K.Input s h →
        opNorm (N₀ fr K α β s - K.embedThird fr) < ε := by
  let d : ℝ := (Fintype.card (Fin 5) : ℝ) * Fintype.card (Idx n)
  have hd : 0 < d := by unfold d; positivity
  let r := (ε/2) / d
  have hr : 0 < r := div_pos (half_pos hε) hd
  obtain ⟨δ,hδ,he⟩ := uniform_Nreal fr hr
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun α β ha ha' hb hb' A _ K s h hs => ?_⟩
  have hm := he α β (by rw [abs_of_pos ha]; exact (lt_min_iff.mp ha').1)
    (by rw [abs_of_pos hb]; exact (lt_min_iff.mp hb').1)
  apply lt_of_le_of_lt (opNorm_le_sum _)
  calc
    _ ≤ ∑ _j : Fin 5, ∑ _i : Idx n, r := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      rw [Matrix.sub_apply, N_cfc fr hs α hb, embed_eq]
      exact fc_norm_sub hs (continuous_N fr α hb i j) _ hr.le fun x hx => (hm x hx i j).le
    _ = d * r := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, d, mul_assoc]
    _ = ε/2 := mul_div_cancel₀ _ hd.ne'
    _ < ε := half_lt_self hε


/-! ### 交付接口。数据是显式公式，结构只记录这些公式的性质。 -/

theorem q_col_eq (L : LocalModel m M) (i : Row n) :
    q_col L i 0 = L.Qb (Sum.inr i) 0 := by
  cases i using Fin.cases <;> simp [q_col, LocalModel.Qb]

theorem invRoot_positive (hs : L.Input s h) (α β : ℝ) :
    InCorner L.e (invRoot fr L α β s) ∧ 0 ≤ invRoot fr L α β s := by
  refine ⟨cornerFC_mem L.he hs.s_corner _, ?_⟩
  rw [invRoot, ← fc_compress hs]
  simpa only [L.he.sa] using conjugate_nonneg
    (cfc_nonneg (a := s) (f := rinv fr α β) (fun _ _ => inv_nonneg.mpr (Real.sqrt_nonneg _))) L.e

theorem qRead_corner (hs : L.Input s h) (α β : ℝ) :
    InCorner L.e (qRead fr L α β s) := by
  have hc := (invRoot_positive fr hs α β).1
  rw [qRead_eq fr hs]
  exact ⟨by rw [mul_smul_comm, hc.1], by rw [smul_mul_assoc, hc.2]⟩

structure ScalarPoint (fr : RealFrame m) (α β : ℝ) : Prop where
  pos : 0 < a α
  gram : (Fstarℝ fr α)ᵀ * Fstarℝ fr α = 1
  formula : ∀ x, qNormSq fr α β x =
    1 + β^2 + k α β ^ 2 * (dInvF fr ⬝ᵥ dInvF fr) * x^2 -
      2 * k α β * (fr.g' ⬝ᵥ dInvF fr) * x
  lower : ∀ x, β^2 ≤ qNormSq fr α β x
  upper : ∀ x ∈ Set.Icc (0 : ℝ) 1, qNormSq fr α β x ≤ bound fr α β
  continuous : ∀ i, Continuous (fun x => gℝ fr α β x i)
  unit : ∀ x, gℝ fr α β x ⬝ᵥ gℝ fr α β x = 1
  cancelV : ∀ x, ((Fstarℝ fr α)ᵀ * D_x m x) *ᵥ vℝ fr α β x = 0
  cancelG : ∀ x, ((Fstarℝ fr α)ᵀ * D_x m x) *ᵥ gℝ fr α β x = 0

theorem scalar_point (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) :
    ScalarPoint fr α β :=
  ⟨a_pos ha ha', Fstar_real_gram fr ha ha', qNormSq_formula fr α β,
    qNormSq_lower fr α β, fun _ hx => qNormSq_upper fr α β hx, continuous_g fr hb,
    g_real_unit fr hb, cancel_real_v fr ha ha' β, cancel_real fr ha ha' β⟩

structure BasePoint (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) : Prop where
  input : L.Input s 0
  params : 0 < α ∧ α < 1 ∧ 0 < β
  scalar : ScalarPoint fr α β
  upperGram : (Fstar fr L α)ᴴ * Fstar fr L α = diagonal (fun _ => L.e)
  upperPiece : Piece (P fr L α) (Irow L)
  gramFC : vGram fr L α β s = cornerFC L.e s (qNormSq fr α β)
  bounds : InCorner L.e (vGram fr L α β s) ∧ β^2 • L.e ≤ vGram fr L α β s ∧
    vGram fr L α β s ≤ bound fr α β • L.e
  positive : InCorner L.e (invRoot fr L α β s) ∧ 0 ≤ invRoot fr L α β s
  inverseRoot : invRoot fr L α β s * invRoot fr L α β s * vGram fr L α β s = L.e
  viaU15 : invRoot fr L α β s =
    U15.invSqrt (2 * bound fr α β) (cfc (qNormSq fr α β) s) * L.e
  lowerFC : ∀ i j, gOp fr L α β s i j = cornerFC L.e s (fun x => gℝ fr α β x i)
  lowerGram : (gOp fr L α β s)ᴴ * gOp fr L α β s = diagonal (fun _ => L.e)
  lowerPiece : Piece (Gstar fr L α β s) (Irow L)
  cancelV : (Fstar fr L α)ᴴ * L.D_s s * vOp fr L α β s = 0
  cancelG : (Fstar fr L α)ᴴ * L.D_s s * gOp fr L α β s = 0
  colors : Colors fr L α β s
  counts : ∀ tr : M →ₗ[ℝ] ℝ, (∀ x y, tr (x * y) = tr (y * x)) → TraceCounts fr L α β s tr
  readCorner : InCorner L.e (qRead fr L α β s)
  read : qRead fr L α β s = β • invRoot fr L α β s
  inverse : InCorner L.e (qInv fr L α β s) ∧
    qRead fr L α β s * qInv fr L α β s = L.e ∧
    qInv fr L α β s * qRead fr L α β s = L.e ∧
    0 < invBound fr α β ∧ ‖qInv fr L α β s‖ ≤ invBound fr α β
  close : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ t b : ℝ, 0 < t → t < δ → 0 < b → b < δ →
      ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (y z : A), K.Input y z →
        opNorm (N₀ fr K t b y - K.embedThird fr) < ε
  gramClose : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ t b : ℝ, |t| < δ → |b| < δ →
      ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (y z : A), K.Input y z →
        ‖vGram fr K t b y - K.e‖ < ε

/-- 输入中的 h 可以任意。所有压零等式使用 Xmat s 0。 -/
theorem result (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) :
    BasePoint fr L α β s where
  input := ⟨hs.s_corner, by simp [InCorner], hs.s_sa, star_zero _, hs.nonneg, hs.contract⟩
  params := ⟨ha,ha',hb⟩
  scalar := scalar_point fr ha ha' hb
  upperGram := Fstar_gram fr L ha ha'
  upperPiece := P_piece fr L ha ha'
  gramFC := vGram_cfc fr hs α β
  bounds := vGram_bounds fr hs α β
  positive := invRoot_positive fr hs α β
  inverseRoot := invRoot_sq fr hs α hb
  viaU15 := (invRoot_U15 fr hs α hb).1
  lowerFC := gOp_cfc fr hs α hb
  lowerGram := gOp_gram fr hs α hb
  lowerPiece := Gstar_piece fr hs α hb
  cancelV := cancel_v fr hs ha ha' β
  cancelG := cancel_g fr hs ha ha' β
  colors := colors fr hs ha ha' hb
  counts := traces fr hs ha ha' hb
  readCorner := qRead_corner fr hs α β
  read := qRead_eq fr hs α β
  inverse := qInv_spec fr hs α hb
  close := fun _ => uniform_close fr
  gramClose := fun _ => uniform_gram fr

private theorem toPos {y : M} (hy : 0 ≤ y) : Library.Pos y := by
  refine ⟨CFC.sqrt y, ?_⟩
  rw [(_root_.IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (a := y))).star_eq,
    CFC.sqrt_mul_sqrt_self _ hy]

theorem of_order (hc : InCorner L.e s) (hsa : star s = s) (hp : 0 ≤ s) (hle : s ≤ L.e)
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) : BasePoint fr L α β s :=
  result fr (h := 0) ⟨hc, by simp [InCorner], hsa, star_zero _, toPos hp,
    toPos (sub_nonneg.mpr hle)⟩ ha ha' hb

theorem at_zero (L : LocalModel m M) (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) :
    BasePoint fr L α β 0 :=
  of_order fr (by simp [InCorner]) (star_zero _) le_rfl (proj_nonneg L.he) ha ha' hb

/-- 给定 mi : L13.MainInterface ...，用 of_mainInterface mi.input frame ha ha' hb。
只取 input 字段，避免把 L13.s 中极分解的选择带入本定理。 -/
theorem of_mainInterface {data : U37.MomentData n} {d : U37.ScalarModel data}
    {e : M} {he : Projection e} (input : (L13.model d he).Input s h)
    (frame : RealFrame (DiagModel.ofScalarModel d))
    (ha : 0 < α) (ha' : α < 1) (hb : 0 < β) :
    BasePoint frame (L13.model d he) α β s :=
  result frame input ha ha' hb

end
end Compression.Work.L17

