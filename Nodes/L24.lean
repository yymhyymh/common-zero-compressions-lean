import Approved
import Nodes.L23

/-! L24 · §§7.8–7.9. 先首行后首列。所有读格公式均定义在整个行矩阵空间。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix Topology
open CStarMatrix (ofMatrix)
namespace Compression.Work.L24
open L14 L17 L18 L19 L20 L21 L22 L23 U41
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 4000
universe u
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
variable {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s : M}
variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

def slope (fr : RealFrame m) (α β : ℝ) := k α β * (fr.g' ⬝ᵥ dInvF fr)
abbrev Small (fr : RealFrame m) (α β : ℝ) := |slope fr α β| ≤ 1/2

theorem small_param_exists (fr : RealFrame m) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ →
      |k α β * (fr.g' ⬝ᵥ dInvF fr)| < 1/2 := by
  have h : ContinuousAt (fun p : ℝ × ℝ => slope fr p.1 p.2) (0,0) := by
    unfold slope k a
    fun_prop (disch := norm_num)
  have e := h.abs.eventually_lt (continuousAt_const (y := (1/2 : ℝ)))
    (by norm_num [slope, k])
  obtain ⟨δ, hd, he⟩ := Metric.mem_nhds_iff.mp e
  refine ⟨δ,hd,fun x y hx hx' hy hy' => he (show (x,y) ∈ Metric.ball _ δ from ?_)⟩
  simp [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos hx, abs_of_pos hy, hx', hy']

def g_o (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :=
  Matrix.of fun (i : Fin n) (j : Fin 1) => gOp fr L α β s i.succ j
def c_s (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :=
  L.e - slope fr α β • s
def cInv (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :=
  cornerFC L.e s (fun x => (1 - slope fr α β * x)⁻¹)
def coeff (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :=
  (∑ i, fr.g' i • g_o fr L α β s i 0) * star (qRead fr L α β s)
def coeffInv (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) :=
  β⁻¹ • (vGram fr L α β s * cInv fr L α β s)

local notation "G" => g_o fr L α β s
local notation "Q" => qRead fr L α β s
local notation "J" => invRoot fr L α β s
local notation "Cₛ" => c_s fr L α β s
local notation "Cᵢ" => cInv fr L α β s
local notation "Kᵢ" => coeffInv fr L α β s

theorem g_o_apply (i : Fin n) :
    G i 0 = (fr.g' i • L.e - (k α β * dInvF fr i) • s) * J := by
  simp [g_o, gOp, vOp]

theorem g_contract : (∑ i, fr.g' i • G i 0) = Cₛ * J := by
  simp only [g_o_apply, ← smul_mul_assoc, ← Finset.sum_mul, smul_sub,
    Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul]
  have hu : ∑ i, fr.g' i * fr.g' i = 1 := by simpa only [sq] using fr.unit
  rw [hu, one_smul, c_s, slope, dotProduct, Finset.mul_sum]
  simp only [mul_left_comm (fr.g' _) (k α β)]

lemma norm_e (L : LocalModel m M) : ‖L.e‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := L.e)
  rw [L.he.sa,L.he.sq] at h
  nlinarith

section Inverses
include base

lemma g_zero : gOp fr L α β s 0 0 = Q := by
  rw [base.base.read]
  simp [gOp, vOp, smul_mul_assoc, base.base.positive.1.1]

lemma q_sa : star Q = Q := by
  rw [base.base.read, star_smul, star_trivial, invRoot,
    cornerFC_star L.he base.base.input.s_corner]

lemma qInv_sa : star (qInv fr L α β s) = qInv fr L α β s := by
  rw [qInv, sqrt_vGram fr base.base.input, star_smul, star_trivial,
    cornerFC_star L.he base.base.input.s_corner]

lemma norm_s : ‖s‖ ≤ 1 := by
  have h : cornerFC L.e s (fun x => 0 + 1*x) = s := by
    rw [cornerFC_affine base.base.input.s_corner base.base.input.s_sa, zero_smul,
      one_smul, zero_add]
  calc
    _ = ‖cornerFC L.e s (fun x => 0 + 1*x)‖ := by rw [h]
    _ ≤ _ := by
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_e L)).trans
        (norm_cfc_le zero_le_one fun x hx => ?_))
      have t := spectrum_unit base.base.input hx
      simpa [Real.norm_eq_abs, abs_of_nonneg t.1] using t.2

lemma denom (hs : Small fr α β) (x : ℝ) (hx : x ∈ spectrum ℝ s) :
    1/2 ≤ 1 - slope fr α β * x := by
  have t := spectrum_unit base.base.input hx
  linarith [mul_le_of_le_one_right (abs_nonneg (slope fr α β)) t.2,
    mul_le_mul_of_nonneg_right (le_abs_self (slope fr α β)) t.1,
    show |slope fr α β| ≤ 1/2 from hs]

lemma cont_inv (hs : Small fr α β) :
    ContinuousOn (fun x => (1 - slope fr α β * x)⁻¹) (spectrum ℝ s) :=
  ContinuousOn.inv₀ (by fun_prop) fun x hx => ne_of_gt (by linarith [denom base hs x hx])

theorem cInv_spec (hs : Small fr α β) :
    InCorner L.e Cᵢ ∧ star Cᵢ = Cᵢ ∧ Cₛ * Cᵢ = L.e ∧ Cᵢ * Cₛ = L.e ∧ ‖Cᵢ‖ ≤ 2 := by
  have hc := base.base.input.s_corner
  have ht := base.base.input.s_sa
  have ha : Cₛ = cornerFC L.e s (fun x => 1 + -slope fr α β * x) := by
    rw [cornerFC_affine hc ht, one_smul, neg_smul, ← sub_eq_add_neg]; rfl
  have hstar : star Cᵢ = Cᵢ := cornerFC_star L.he hc _
  have h : Cₛ * Cᵢ = L.e := by
    rw [ha, cInv, cornerFC_mul L.he hc (by fun_prop) (cont_inv base hs)]
    have e : (spectrum ℝ s).EqOn
        (fun x => (1 + -slope fr α β * x) * (1 - slope fr α β * x)⁻¹) (fun _ => 1) := by
      intro x hx
      dsimp only
      rw [neg_mul, ← sub_eq_add_neg, mul_inv_cancel₀ (ne_of_gt (by linarith [denom base hs x hx]))]
    unfold cornerFC
    rw [cfc_congr e]
    exact (cornerFC_const L.e ht 1).trans (one_smul _ _)
  refine ⟨cornerFC_mem L.he hc _, hstar, h, ?_, ?_⟩
  · have e := congrArg star h
    rw [star_mul, hstar, ha, cornerFC_star L.he hc, L.he.sa, ← ha] at e
    exact e
  · refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_e L)).trans
      (norm_cfc_le (by norm_num) fun x hx => ?_))
    have d := denom base hs x hx
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (by linarith)), inv_le_comm₀ (by linarith) (by norm_num)]
    linarith


lemma gram_bound : ‖vGram fr L α β s‖ ≤ L17.bound fr α β := by
  rw [base.base.gramFC]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_e L)).trans
    (norm_cfc_le (bound_pos fr α β).le fun x hx => ?_))
  rw [Real.norm_of_nonneg ((sq_nonneg _).trans (qNormSq_lower fr α β x))]
  exact qNormSq_upper fr α β (spectrum_unit base.base.input hx)

theorem coeffInv_spec (hs : Small fr α β) :
    InCorner L.e Kᵢ ∧ star Kᵢ = Kᵢ ∧
    Kᵢ * coeff fr L α β s = L.e ∧ coeff fr L α β s * Kᵢ = L.e ∧
    ‖Kᵢ‖ ≤ |β⁻¹| * (L17.bound fr α β * 2) := by
  obtain ⟨hc,_,h₁,h₂,hb⟩ := cInv_spec base hs
  have he := base.base.input.s_corner
  have hv := base.base.bounds.1
  have hj : star J = J := cornerFC_star L.he he _
  have hr := congrArg star base.base.inverseRoot
  have hg : star (vGram fr L α β s) = vGram fr L α β s := by
    rw [base.base.gramFC, cornerFC_star L.he he]
  rw [star_mul,star_mul,hj,hg,L.he.sa,← mul_assoc] at hr
  have hcs : InCorner L.e Cₛ :=
    (CornerElem L).sub_mem (show L.e ∈ CornerElem L from ⟨L.he.sq,L.he.sq⟩)
      ((CornerElem L).smul_mem _ he)
  rw [coeff, g_contract, q_sa base, base.base.read, coeffInv]
  refine ⟨(CornerElem L).smul_mem _
    (show InCorner L.e (vGram fr L α β s * Cᵢ) from
      ⟨by rw [← mul_assoc,hv.1], by rw [mul_assoc,hc.2]⟩), ?_, ?_, ?_, ?_⟩
  · rw [star_smul, star_trivial, base.base.gramFC, cInv,
      cornerFC_mul L.he he (continuous_q fr α β).continuousOn (cont_inv base hs),
      cornerFC_star L.he he]
  · rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, inv_smul_smul₀ base.base.params.2.2.ne',
      ← mul_assoc, ← mul_assoc, mul_assoc _ Cᵢ, h₂, hv.2, hr]
  · rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, inv_smul_smul₀ base.base.params.2.2.ne',
      mul_assoc Cₛ, mul_assoc Cₛ, ← mul_assoc (J * J), base.base.inverseRoot, hc.1, h₁]
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (gram_bound base) hb (norm_nonneg _) (bound_pos fr α β).le)) (abs_nonneg _)

lemma g_bound (i : Row n) : ‖gOp fr L α β s i 0‖ ≤ 1 :=
  (norm_entry _ _ _).trans (gFrame base).bound

end Inverses


/- 逐格运算。每条公式同时给出正向映射、迹伴随和二者的共同上界。
   cost 在量化代数、局部模型和移动基点之前选定。 -/
variable {ι κ : Type} [Fintype ι] [Fintype κ]
abbrev Grid (L : LocalModel m M) (ι κ : Type) [Fintype ι] [Fintype κ] :=
  ↥(supportedSpace L ι κ)

section Bounds
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {b c : ℝ}

lemma comp_le {f : E →L[ℝ] F} {g : F →L[ℝ] H} (hf : ‖f‖ ≤ b) (hg : ‖g‖ ≤ c) :
    ‖g.comp f‖ ≤ b * c := by
  rw [mul_comm]
  exact (g.opNorm_comp_le f).trans (mul_le_mul hg hf (norm_nonneg _) ((norm_nonneg _).trans hg))

lemma add_le {f g : E →L[ℝ] F} (hf : ‖f‖ ≤ b) (hg : ‖g‖ ≤ c) :
    ‖f+g‖ ≤ b+c := (norm_add_le _ _).trans (add_le_add hf hg)

lemma scale_le (r : ℝ) {f : E →L[ℝ] F} (hf : ‖f‖ ≤ b) :
    ‖r • f‖ ≤ |r| * b := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (abs_nonneg _) ((norm_nonneg _).trans hf))
  intro x
  rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (f.le_of_opNorm_le hf x) (abs_nonneg _)

omit [NormedSpace ℝ E] in
lemma sum_le {x : ι → E} {b : ι → ℝ} (h : ∀ i, ‖x i‖ ≤ b i) :
    ‖∑ i, x i‖ ≤ ∑ i, b i := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => h i)

lemma pair_sum {p : E → E → ℝ} (hp : IsPairing p) (x : ι → E) (y : E) :
    p (∑ i, x i) y = ∑ i, p (x i) y := by
  let f : E →ₗ[ℝ] ℝ := ⟨⟨fun z => p z y, fun _ _ => hp.add_left _ _ _⟩,
    fun _ _ => hp.smul_left _ _ _⟩
  exact map_sum f x _
end Bounds

structure Cell (fr : RealFrame m) (α β : ℝ) where
  cost : ℝ
  run : ∀ {N : Type u} [CStarAlgebra N] {K : LocalModel m N}
    {v : N} {c d w i r : ℝ} (_p : MovingBase fr K α β v c d w i r), RowMat K →L[ℝ] CornerElem K
  dag : ∀ {N : Type u} [CStarAlgebra N] {K : LocalModel m N}
    {v : N} {c d w i r : ℝ} (_p : MovingBase fr K α β v c d w i r), CornerElem K →L[ℝ] RowMat K
  adj : ∀ {N : Type u} [CStarAlgebra N] {K : LocalModel m N}
    {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r) (t : CornerTrace K),
    IsAdjoint (rowPair t) (cornerPair t) (run p) (dag p)
  bounds : ∀ {N : Type u} [CStarAlgebra N] {K : LocalModel m N}
    {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r), Small fr α β → ‖run p‖ ≤ cost ∧ ‖dag p‖ ≤ cost

namespace Cell
variable (x y : Cell.{u} fr α β)

def plus : Cell.{u} fr α β where
  cost := x.cost + y.cost
  run p := x.run p + y.run p
  dag p := x.dag p + y.dag p
  adj p t := (x.adj p t).add (y.adj p t) (rowPair_isPairing t) (cornerPair_isPairing t)
  bounds p h := ⟨add_le (x.bounds p h).1 (y.bounds p h).1, add_le (x.bounds p h).2 (y.bounds p h).2⟩

def scale (r : ℝ) : Cell.{u} fr α β where
  cost := |r| * x.cost
  run p := r • x.run p
  dag p := r • x.dag p
  adj p t := (x.adj p t).smul (rowPair_isPairing t) (cornerPair_isPairing t) r
  bounds p h := ⟨scale_le r (x.bounds p h).1, scale_le r (x.bounds p h).2⟩

def minus := x.plus (y.scale (-1))

def total (z : ι → Cell.{u} fr α β) : Cell.{u} fr α β where
  cost := ∑ i, (z i).cost
  run p := ∑ i, (z i).run p
  dag p := ∑ i, (z i).dag p
  adj p t := by
    intro X Y
    rw [ContinuousLinearMap.sum_apply, ContinuousLinearMap.sum_apply, pair_sum (rowPair_isPairing t),
      (cornerPair_isPairing t).symm, pair_sum (cornerPair_isPairing t)]
    exact Finset.sum_congr rfl fun i _ =>
      ((cornerPair_isPairing t).symm _ _).trans ((z i).adj p t X Y)
  bounds p h := ⟨sum_le (x := fun i => (z i).run p) (b := fun i => (z i).cost) fun i => ((z i).bounds p h).1,
    sum_le (x := fun i => (z i).dag p) (b := fun i => (z i).cost) fun i => ((z i).bounds p h).2⟩

def val (p : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (X : RowMat L) : M :=
  (x.run p X).val

variable (X : RowMat L)
@[simp] lemma val_plus : (x.plus y).val base X = x.val base X + y.val base X := rfl
@[simp] lemma val_scale (r : ℝ) : (x.scale r).val base X = r • x.val base X := rfl
@[simp] lemma val_minus : (x.minus y).val base X = x.val base X - y.val base X := by
  rw [minus, val_plus, val_scale, neg_one_smul, sub_eq_add_neg]
@[simp] lemma val_total (z : ι → Cell.{u} fr α β) :
    (total z).val base X = ∑ i, (z i).val base X := by
  simp only [val, total, ContinuousLinearMap.sum_apply, Submodule.coe_sum]

end Cell

lemma star_mem {x : M} (h : InCorner L.e x) : InCorner L.e (star x) :=
  ⟨by simpa [star_mul,L.he.sa] using congrArg star h.2,
   by simpa [star_mul,L.he.sa] using congrArg star h.1⟩

def flipStar (L : LocalModel m M) : CornerElem L →L[ℝ] CornerElem L where
  toFun x := ⟨star x.val, star_mem x.property⟩
  map_add' _ _ := Subtype.ext (star_add _ _)
  map_smul' _ _ := Subtype.ext (by simp [star_smul])
  cont := (continuous_star.comp continuous_subtype_val).subtype_mk _

def Cell.conj (x : Cell.{u} fr α β) : Cell.{u} fr α β where
  cost := x.cost
  run p := (flipStar _).comp (x.run p)
  dag p := (x.dag p).comp (flipStar _)
  adj p t := (x.adj p t).comp (by
    intro a b
    change t.tr (star b.val * star a.val) = t.tr (star (star b.val) * a.val)
    rw [← star_mul, t.star_eq, star_star, t.cyclic])
  bounds := by
    intro N inst K v c d w i r p h
    have e : ‖flipStar K‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      exact (norm_star z.val).le.trans (one_mul _).symm.le
    exact ⟨(comp_le (x.bounds p h).1 e).trans (mul_one _).le,
      (comp_le e (x.bounds p h).2).trans (one_mul _).le⟩

@[simp] lemma Cell.val_conj (x : Cell.{u} fr α β) (X : RowMat L) :
    x.conj.val base X = star (x.val base X) := rfl


structure Factor (fr : RealFrame m) (α β : ℝ) where
  cost : ℝ
  get : ∀ {N : Type u} [CStarAlgebra N] {K : LocalModel m N}
    {v : N} {c d w i r : ℝ} (_p : MovingBase fr K α β v c d w i r), CornerElem K
  bound : ∀ {N : Type u} [CStarAlgebra N] {K : LocalModel m N}
    {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r), Small fr α β → ‖(get p).val‖ ≤ cost

def leftCL (x : CornerElem L) : CornerElem L →L[ℝ] CornerElem L :=
  (((ContinuousLinearMap.mul ℝ M) x.val).comp (CornerElem L).subtypeL).codRestrict _
    (fun y => show InCorner L.e (x.val * y.val) from
      ⟨by rw [← mul_assoc,x.property.1], by rw [mul_assoc,y.property.2]⟩)

lemma leftCL_bound (x : CornerElem L) : ‖leftCL x‖ ≤ ‖x.val‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => norm_mul_le x.val y.val

def Factor.adj (z : Factor.{u} fr α β) : Factor.{u} fr α β where
  cost := z.cost
  get p := flipStar _ (z.get p)
  bound p h := (norm_star (z.get p).val).le.trans (z.bound p h)

def Cell.left (x : Cell.{u} fr α β) (z : Factor.{u} fr α β) : Cell.{u} fr α β where
  cost := x.cost * z.cost
  run p := (leftCL (z.get p)).comp (x.run p)
  dag p := (x.dag p).comp (leftCL (z.adj.get p))
  adj p t := (x.adj p t).comp (by
    intro a b
    change t.tr (star b.val * ((z.get p).val * a.val)) =
      t.tr (star (star (z.get p).val * b.val) * a.val)
    rw [star_mul, star_star, mul_assoc])
  bounds p h := ⟨comp_le (x.bounds p h).1 ((leftCL_bound (z.get p)).trans (z.bound p h)),
    (comp_le ((leftCL_bound (z.adj.get p)).trans (z.adj.bound p h)) (x.bounds p h).2).trans (mul_comm _ _).le⟩

def Cell.right (x : Cell.{u} fr α β) (z : Factor.{u} fr α β) :=
  (x.conj.left z.adj).conj

@[simp] lemma Cell.val_left (x : Cell.{u} fr α β) (z : Factor.{u} fr α β) (X : RowMat L) :
    (x.left z).val base X = (z.get base).val * x.val base X := rfl

@[simp] lemma Cell.val_right (x : Cell.{u} fr α β) (z : Factor.{u} fr α β) (X : RowMat L) :
    (x.right z).val base X = x.val base X * (z.get base).val := by
  change star (star (z.get base).val * star (x.val base X)) = _
  rw [star_mul,star_star,star_star]

def gf (i : Row n) : Factor fr α β where
  cost := 1
  get p := ⟨_, (gFrame p).sup i 0⟩
  bound p _ := g_bound p i

def sf : Factor fr α β where
  cost := 1
  get p := ⟨_, p.base.input.s_corner⟩
  bound p _ := norm_s p

def qi : Factor fr α β where
  cost := invBound fr α β
  get p := ⟨_,p.base.inverse.1⟩
  bound p _ := p.base.inverse.2.2.2.2

def ciFactor : Factor fr α β where
  cost := |β⁻¹| * (L17.bound fr α β * 2)
  get := by
    intro N inst K v c d w i r p
    refine ⟨coeffInv fr K α β v, (CornerElem K).smul_mem _ ?_⟩
    have hc : InCorner K.e (cInv fr K α β v) := cornerFC_mem K.he p.base.input.s_corner _
    exact ⟨by rw [← mul_assoc,p.base.bounds.1.1], by rw [mul_assoc,hc.2]⟩
  bound p h := (coeffInv_spec p h).2.2.2.2

def piFactor : Factor fr α β where
  cost := 1
  get p := ⟨_, (secondFrame p).rs 0 0⟩
  bound := by
    intro N inst K v c d w i r p _
    exact (norm_entry (Pi fr K α β v) 0 0).trans (op_proj (secondFrame p).proj)

def df (i : Row n) : Factor fr α β where
  cost := (Fin.cons 1 (fun j => |m.δ j|) : Row n → ℝ) i
  get p := ⟨_,D_supported p i i⟩
  bound := by
    intro N inst K v c d w j r p _
    change ‖K.D_s v i i‖ ≤ _
    rw [LocalModel.D_s, Matrix.diagonal_apply_eq]
    cases i using Fin.cases
    · exact norm_s p
    · simp only [Fin.cons_succ,norm_smul,Real.norm_eq_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) (norm_e K)

section Coordinates
variable [DecidableEq ι] [DecidableEq κ]
def pick (L : LocalModel m M) (i : ι) (j : κ) : Grid L ι κ →L[ℝ] CornerElem L :=
  ((entryCL i j).comp (supportedSpace L ι κ).subtypeL).codRestrict _ fun X => X.property i j

def fillOne (L : LocalModel m M) (i : ι) (j : κ) : CornerElem L →L[ℝ] Grid L ι κ :=
  ((singleCL i j).comp (CornerElem L).subtypeL).codRestrict _ (by
    intro x a b
    change InCorner L.e (singleMat i j x.val a b)
    simp only [singleMat,Matrix.of_apply]
    split_ifs <;> first | exact x.property | exact (CornerElem L).zero_mem)

lemma pick_adj (t : CornerTrace L) (i : ι) (j : κ) :
    IsAdjoint (subPair t) (cornerPair t) (pick L i j) (fillOne L i j) :=
  fun X x => entry_adjoint t i j X.val x.val

omit [DecidableEq ι] [DecidableEq κ] in
lemma pick_le (L : LocalModel m M) (i : ι) (j : κ) : ‖pick L i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro X
  rw [one_mul]
  exact norm_entry (mat X.val) i j

lemma fill_le (L : LocalModel m M) (i : ι) (j : κ) : ‖fillOne L i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  apply (opNorm_le_sum (singleMat i j x.val)).trans
  simp [singleMat, apply_ite]
end Coordinates

def input (i j : Row n) : Cell fr α β where
  cost := 1
  run _ := pick _ i j
  dag _ := fillOne _ i j
  adj _ t := pick_adj t i j
  bounds _ _ := ⟨pick_le _ _ _, fill_le _ _ _⟩


abbrev OCol (L : LocalModel m M) := Grid L (Fin n) (Fin 1)
abbrev ColMat (L : LocalModel m M) := Grid L (Row n) (Fin 1)
abbrev TwoColMat (L : LocalModel m M) := Grid L (Row n) (Fin 2)

def getA (L : LocalModel m M) : OrdOut L →L[ℝ] OrdBlock L := ContinuousLinearMap.fst ℝ _ _
def putA (L : LocalModel m M) : OrdBlock L →L[ℝ] OrdOut L := ContinuousLinearMap.inl ℝ _ _
lemma getA_adj (t : CornerTrace L) :
    IsAdjoint (ordPair t) (subPair t) (getA L) (putA L) := by
  intro X Y
  change subPair t Y X.1 = ordPair t (Y,0,0) X
  have z (a : OrdBlock L) : subPair t 0 a = 0 :=
    ((subPair_isPairing t).symm _ _).trans ((subPair_isPairing t).zero _)
  have w (a : OCol L) : subPair t 0 a = 0 :=
    ((subPair_isPairing t).symm _ _).trans ((subPair_isPairing t).zero _)
  simp only [ordPair,z,w,zero_add,add_zero]

lemma getA_le (L : LocalModel m M) : ‖getA L‖ ≤ 1 ∧ ‖putA L‖ ≤ 1 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    change ‖X.1‖ ≤ 1 * ‖X‖
    simp only [one_mul,Prod.norm_def]
    exact le_max_left _ _
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro Y
    change ‖((Y,0,0) : OrdOut L)‖ ≤ 1 * ‖Y‖
    simp [Prod.norm_def]

lemma chain_bound {E F H T : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (a : E →L[ℝ] F) (b : F →L[ℝ] H) (c : H →L[ℝ] T)
    (d : F →L[ℝ] E) (e : H →L[ℝ] F) (f : T →L[ℝ] H)
    {C : ℝ} (h : ‖a‖ ≤ C ∧ ‖d‖ ≤ C) (g : ‖b‖ ≤ 1 ∧ ‖e‖ ≤ 1)
    (i : ‖c‖ ≤ 1) (j : ‖f‖ ≤ 1) :
    ‖c.comp (b.comp a)‖ ≤ C ∧ ‖(d.comp e).comp f‖ ≤ C :=
  ⟨(comp_le (comp_le h.1 g.1) i).trans ((mul_one _).trans (mul_one C)).le,
   (comp_le j (comp_le g.2 h.2)).trans ((one_mul _).trans (one_mul C)).le⟩

lemma srcA_adj (i j : Fin n) (t : CornerTrace L) :
    IsAdjoint (rowPair t) (cornerPair t)
      ((pick L i j).comp ((getA L).comp (recoverFullOrd base)))
      (((recoverFullOrdDag base).comp (putA L)).comp (fillOne L i j)) :=
  ((recoverFullOrd_adjoint base t).comp (getA_adj t)).comp (pick_adj t i j)

lemma srcA_bound (i j : Fin n) :
    ‖(pick L i j).comp ((getA L).comp (recoverFullOrd base))‖ ≤ C_full fr ∧
    ‖((recoverFullOrdDag base).comp (putA L)).comp (fillOne L i j)‖ ≤ C_full fr :=
  chain_bound (C := C_full fr) (recoverFullOrd base) (getA L) (pick L i j)
    (recoverFullOrdDag base) (putA L) (fillOne L i j)
    (L23.norm_bounds base).2.2.2 (getA_le L) (pick_le L i j) (fill_le L i j)

def ordA (i j : Fin n) : Cell fr α β where
  cost := C_full fr
  run p := (pick _ i j).comp ((getA _).comp (recoverFullOrd p))
  dag p := ((recoverFullOrdDag p).comp (putA _)).comp (fillOne _ i j)
  adj p t := srcA_adj p i j t
  bounds p _ := srcA_bound p i j

@[simp] lemma ordA_val (X : RowMat L) (i j : Fin n) :
    (ordA i j).val base X = mat (recoverFullOrd base X).1.val i j := rfl

def getB (L : LocalModel m M) : OrdOut L →L[ℝ] OrdBlock L := blockB L
def putB (L : LocalModel m M) : OrdBlock L →L[ℝ] OrdOut L := insertB L
lemma getB_adj (t : CornerTrace L) :
    IsAdjoint (ordPair t) (subPair t) (getB L) (putB L) := by
  intro X Y
  change subPair t Y X.2.1 = ordPair t (0,Y,0) X
  have z (a : OrdBlock L) : subPair t 0 a = 0 :=
    ((subPair_isPairing t).symm _ _).trans ((subPair_isPairing t).zero _)
  have w (a : OCol L) : subPair t 0 a = 0 :=
    ((subPair_isPairing t).symm _ _).trans ((subPair_isPairing t).zero _)
  simp only [ordPair,z,w,zero_add,add_zero]

lemma getB_le (L : LocalModel m M) : ‖getB L‖ ≤ 1 ∧ ‖putB L‖ ≤ 1 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    change ‖X.2.1‖ ≤ 1 * ‖X‖
    simp only [one_mul,Prod.norm_def]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro Y
    change ‖((0,Y,0) : OrdOut L)‖ ≤ 1 * ‖Y‖
    simp [Prod.norm_def]

lemma srcB_adj (i j : Fin n) (t : CornerTrace L) :
    IsAdjoint (rowPair t) (cornerPair t)
      ((pick L i j).comp ((getB L).comp (recoverFullOrd base)))
      (((recoverFullOrdDag base).comp (putB L)).comp (fillOne L i j)) :=
  ((recoverFullOrd_adjoint base t).comp (getB_adj t)).comp (pick_adj t i j)

lemma srcB_bound (i j : Fin n) :
    ‖(pick L i j).comp ((getB L).comp (recoverFullOrd base))‖ ≤ C_full fr ∧
    ‖((recoverFullOrdDag base).comp (putB L)).comp (fillOne L i j)‖ ≤ C_full fr :=
  chain_bound (C := C_full fr) (recoverFullOrd base) (getB L) (pick L i j)
    (recoverFullOrdDag base) (putB L) (fillOne L i j)
    (L23.norm_bounds base).2.2.2 (getB_le L) (pick_le L i j) (fill_le L i j)

def ordB (i j : Fin n) : Cell fr α β where
  cost := C_full fr
  run p := (pick _ i j).comp ((getB _).comp (recoverFullOrd p))
  dag p := ((recoverFullOrdDag p).comp (putB _)).comp (fillOne _ i j)
  adj p t := srcB_adj p i j t
  bounds p _ := srcB_bound p i j

@[simp] lemma ordB_val (X : RowMat L) (i j : Fin n) :
    (ordB i j).val base X = mat (recoverFullOrd base X).2.1.val i j := rfl

def getU (L : LocalModel m M) : OrdOut L →L[ℝ] OCol L := (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
def putU (L : LocalModel m M) : OCol L →L[ℝ] OrdOut L := (ContinuousLinearMap.inr ℝ _ _).comp (ContinuousLinearMap.inr ℝ _ _)
lemma getU_adj (t : CornerTrace L) :
    IsAdjoint (ordPair t) (subPair t) (getU L) (putU L) := by
  intro X Y
  change subPair t Y X.2.2 = ordPair t (0,0,Y) X
  have z (a : OrdBlock L) : subPair t 0 a = 0 :=
    ((subPair_isPairing t).symm _ _).trans ((subPair_isPairing t).zero _)
  have w (a : OCol L) : subPair t 0 a = 0 :=
    ((subPair_isPairing t).symm _ _).trans ((subPair_isPairing t).zero _)
  simp only [ordPair,z,w,zero_add,add_zero]

lemma getU_le (L : LocalModel m M) : ‖getU L‖ ≤ 1 ∧ ‖putU L‖ ≤ 1 := by
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro X
    change ‖X.2.2‖ ≤ 1 * ‖X‖
    simp only [one_mul,Prod.norm_def]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro Y
    change ‖((0,0,Y) : OrdOut L)‖ ≤ 1 * ‖Y‖
    simp [Prod.norm_def]

lemma srcU_adj (i : Fin n) (t : CornerTrace L) :
    IsAdjoint (rowPair t) (cornerPair t)
      ((pick L i (0 : Fin 1)).comp ((getU L).comp (recoverFullOrd base)))
      (((recoverFullOrdDag base).comp (putU L)).comp (fillOne L i (0 : Fin 1))) :=
  ((recoverFullOrd_adjoint base t).comp (getU_adj t)).comp (pick_adj t i (0 : Fin 1))

lemma srcU_bound (i : Fin n) :
    ‖(pick L i (0 : Fin 1)).comp ((getU L).comp (recoverFullOrd base))‖ ≤ C_full fr ∧
    ‖((recoverFullOrdDag base).comp (putU L)).comp (fillOne L i (0 : Fin 1))‖ ≤ C_full fr :=
  chain_bound (C := C_full fr) (recoverFullOrd base) (getU L) (pick L i (0 : Fin 1))
    (recoverFullOrdDag base) (putU L) (fillOne L i (0 : Fin 1))
    (L23.norm_bounds base).2.2.2 (getU_le L) (pick_le L i (0 : Fin 1)) (fill_le L i (0 : Fin 1))

def ordU (i : Fin n) : Cell fr α β where
  cost := C_full fr
  run p := (pick _ i (0 : Fin 1)).comp ((getU _).comp (recoverFullOrd p))
  dag p := ((recoverFullOrdDag p).comp (putU _)).comp (fillOne _ i (0 : Fin 1))
  adj p t := srcU_adj p i t
  bounds p _ := srcU_bound p i

@[simp] lemma ordU_val (X : RowMat L) (i : Fin n) :
    (ordU i ).val base X = mat (recoverFullOrd base X).2.2.val i (0 : Fin 1) := rfl


section Assemble
variable (z : ι → κ → Cell.{u} fr α β)

def assemble : RowMat L →L[ℝ] Grid L ι κ where
  toFun X := ⟨ofMatrix (Matrix.of fun i j => (z i j).val base X),
    fun i j => ((z i j).run base X).property⟩
  map_add' X Y := by
    apply Subtype.ext
    apply congrArg ofMatrix
    ext i j
    simp [Cell.val]
    rfl
  map_smul' r X := by
    apply Subtype.ext
    apply congrArg ofMatrix
    ext i j
    simp [Cell.val]
    rfl
  cont := (ci.comp (continuous_matrix fun i j =>
    continuous_subtype_val.comp ((z i j).run base).continuous)).subtype_mk _

def assembleDag : Grid L ι κ →L[ℝ] RowMat L :=
  ∑ i, ∑ j, ((z i j).dag base).comp (pick L i j)

def gridCost := ∑ i, ∑ j, (z i j).cost

theorem assemble_apply (X : RowMat L) (i : ι) (j : κ) :
    mat (assemble base z X).val i j = (z i j).val base X := rfl

theorem assemble_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (assemble base z) (assembleDag base z) := by
  intro X Y
  simp only [assembleDag, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply,
    pair_sum (rowPair_isPairing t)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (z i j).adj base t X (pick L i j Y)

theorem assemble_bounds (hs : Small fr α β) :
    ‖assemble base z‖ ≤ gridCost z ∧ ‖assembleDag base z‖ ≤ gridCost z := by
  have h (i : ι) (j : κ) := (z i j).bounds base hs
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _
      (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        (norm_nonneg ((z i j).run base)).trans (h i j).1)
    intro X
    refine (opNorm_le_sum (mat (assemble base z X).val)).trans ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => ((z i j).run base).le_of_opNorm_le (h i j).1 X
  · unfold assembleDag gridCost
    exact sum_le (x := fun i => ∑ j, ((z i j).dag base).comp (pick L i j))
      (b := fun i => ∑ j, (z i j).cost) fun i =>
        sum_le (x := fun j => ((z i j).dag base).comp (pick L i j)) (b := fun j => (z i j).cost)
          fun j => (comp_le (pick_le L i j) (h i j).2).trans (one_mul _).le
end Assemble


/- §§7.8–7.9. 数值矩阵按行作用。两个逆分别放在右端和左端。 -/
namespace Formula
open Cell
variable (fr : RealFrame m) (α β : ℝ)

def solveB (v : Fin n → Cell.{u} fr α β) :=
  ((total fun i => (v i).right (gf i.succ)).right qi).scale (-1)

def bo (i : Fin n) : Cell fr α β := solveB fr α β (ordB i)
def br (i : Fin n) : Cell fr α β := (bo fr α β i).conj
def bh : Cell fr α β := solveB fr α β (br fr α β)

def block (h : Cell.{u} fr α β) (r c : Fin n → Cell.{u} fr α β)
    (o : Fin n → Fin n → Cell.{u} fr α β) : Row n → Row n → Cell.{u} fr α β :=
  Fin.cons (Fin.cons h r) fun i => Fin.cons (c i) (o i)

def B := block fr α β (bh fr α β) (br fr α β) (bo fr α β) ordB

def dot (v : Fin n → ℝ) (x : Fin n → Cell.{u} fr α β) :=
  total fun i => (x i).scale (v i)
def wh : Cell fr α β := (dot fr α β fr.f' ordU).scale (-(a α / α))
def wb : Row n → Cell fr α β := Fin.cons (wh fr α β) ordU

def af (i : Fin n) : Cell fr α β := dot fr α β fr.f' (ordA i)
def xp (i : Fin n) := (dot fr α β ((1 - fr.P_V) i) (af fr α β)).scale (-(a α / α))
def yc (i : Fin n) : Cell fr α β :=
  ((((input 0 i.succ).conj.plus ((bo fr α β i).right sf)).plus
    ((wh fr α β).conj.scale (m.b i))).minus ((xp fr α β i).scale (m.δ i)))
def ls := (dot fr α β fr.g' (yc fr α β)).left ciFactor
def lam := (ls fr α β).conj

def ao (i : Fin n) := (xp fr α β i).plus
  (((yc fr α β i).minus (((ls fr α β).left (gf 0).adj).left (gf i.succ))).scale (m.δ i)⁻¹)
def ar (i : Fin n) := (ao fr α β i).conj
def ah := (dot fr α β fr.f' (af fr α β)).plus
  ((dot fr α β fr.f' (ar fr α β)).scale ((α^2 - (a α)^2) / (α * a α)))
def A := block fr α β (ah fr α β) (ar fr α β) (ao fr α β) ordA

/-- 右乘 q 只保留首列，p 的第 i 格是 δᵢ₀ e。 -/
def wq (i : Row n) : Cell fr α β :=
  ((((A fr α β i 0).right sf).minus ((B fr α β i 0).left (df i))).minus
    (((lam fr α β).right piFactor).scale (if i = 0 then 1 else 0))).minus (input i 0)
def W (i : Row n) : Fin 2 → Cell fr α β := ![wq fr α β i, wb fr α β i]
end Formula

open Formula

@[simp] lemma input_val (X : RowMat L) (i j : Row n) :
    (input i j).val base X = mat X.val i j := rfl
@[simp] lemma gf_val (i : Row n) : ((gf i).get base).val = gOp fr L α β s i 0 := rfl
@[simp] lemma qi_val : (qi.get base).val = qInv fr L α β s := rfl
@[simp] lemma sf_val : (sf.get base).val = s := rfl
@[simp] lemma df_val (i : Row n) : ((df i).get base).val = L.D_s s i i := rfl
@[simp] lemma pi_val : (piFactor.get base).val = Pi fr L α β s 0 0 := rfl
@[simp] lemma ci_val : (ciFactor.get base).val = Kᵢ := rfl
@[simp] lemma factor_adj (z : Factor.{u} fr α β) :
    (z.adj.get base).val = star (z.get base).val := rfl


/- 全域有界实线性读回与逐项反向运算。 -/

def B_o0 : RowMat L →L[ℝ] OCol L := assemble base (fun i (_ : Fin 1) => bo fr α β i)
def B_o0Dag : OCol L →L[ℝ] RowMat L := assembleDag base (fun i (_ : Fin 1) => bo fr α β i)
theorem B_o0_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (B_o0 base) (B_o0Dag base) :=
  assemble_adjoint base (fun i (_ : Fin 1) => bo fr α β i) t
theorem B_o0_bounds (hs : Small fr α β) :
    ‖B_o0 base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => bo fr α β i) ∧
    ‖B_o0Dag base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => bo fr α β i) :=
  assemble_bounds base (fun i (_ : Fin 1) => bo fr α β i) hs

def B_0o : RowMat L →L[ℝ] Grid L (Fin 1) (Fin n) := assemble base (fun _ : Fin 1 => br fr α β)
def B_0oDag : Grid L (Fin 1) (Fin n) →L[ℝ] RowMat L := assembleDag base (fun _ : Fin 1 => br fr α β)
theorem B_0o_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (B_0o base) (B_0oDag base) :=
  assemble_adjoint base (fun _ : Fin 1 => br fr α β) t
theorem B_0o_bounds (hs : Small fr α β) :
    ‖B_0o base‖ ≤ gridCost.{u} (fun _ : Fin 1 => br fr α β) ∧
    ‖B_0oDag base‖ ≤ gridCost.{u} (fun _ : Fin 1 => br fr α β) :=
  assemble_bounds base (fun _ : Fin 1 => br fr α β) hs

def B_00 : RowMat L →L[ℝ] CornerElem L := (bh fr α β).run base
def B_00Dag : CornerElem L →L[ℝ] RowMat L := (bh fr α β).dag base
theorem B_00_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (cornerPair t) (B_00 base) (B_00Dag base) :=
  (bh fr α β).adj base t
theorem B_00_bounds (hs : Small fr α β) :
    ‖B_00 base‖ ≤ (Cell.cost.{u} (bh fr α β)) ∧
    ‖B_00Dag base‖ ≤ (Cell.cost.{u} (bh fr α β)) :=
  (bh fr α β).bounds base hs

def recB : RowMat L →L[ℝ] RowMat L := assemble base (B fr α β)
def recBDag : RowMat L →L[ℝ] RowMat L := assembleDag base (B fr α β)
theorem recB_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (recB base) (recBDag base) :=
  assemble_adjoint base (B fr α β) t
theorem recB_bounds (hs : Small fr α β) :
    ‖recB base‖ ≤ gridCost.{u} (B fr α β) ∧
    ‖recBDag base‖ ≤ gridCost.{u} (B fr α β) :=
  assemble_bounds base (B fr α β) hs

def W_b0 : RowMat L →L[ℝ] CornerElem L := (wh fr α β).run base
def W_b0Dag : CornerElem L →L[ℝ] RowMat L := (wh fr α β).dag base
theorem W_b0_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (cornerPair t) (W_b0 base) (W_b0Dag base) :=
  (wh fr α β).adj base t
theorem W_b0_bounds (hs : Small fr α β) :
    ‖W_b0 base‖ ≤ (Cell.cost.{u} (wh fr α β)) ∧
    ‖W_b0Dag base‖ ≤ (Cell.cost.{u} (wh fr α β)) :=
  (wh fr α β).bounds base hs

def recWb : RowMat L →L[ℝ] ColMat L := assemble base (fun i (_ : Fin 1) => wb fr α β i)
def recWbDag : ColMat L →L[ℝ] RowMat L := assembleDag base (fun i (_ : Fin 1) => wb fr α β i)
theorem recWb_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (recWb base) (recWbDag base) :=
  assemble_adjoint base (fun i (_ : Fin 1) => wb fr α β i) t
theorem recWb_bounds (hs : Small fr α β) :
    ‖recWb base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => wb fr α β i) ∧
    ‖recWbDag base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => wb fr α β i) :=
  assemble_bounds base (fun i (_ : Fin 1) => wb fr α β i) hs

def x_perp : RowMat L →L[ℝ] OCol L := assemble base (fun i (_ : Fin 1) => xp fr α β i)
def x_perpDag : OCol L →L[ℝ] RowMat L := assembleDag base (fun i (_ : Fin 1) => xp fr α β i)
theorem x_perp_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (x_perp base) (x_perpDag base) :=
  assemble_adjoint base (fun i (_ : Fin 1) => xp fr α β i) t
theorem x_perp_bounds (hs : Small fr α β) :
    ‖x_perp base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => xp fr α β i) ∧
    ‖x_perpDag base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => xp fr α β i) :=
  assemble_bounds base (fun i (_ : Fin 1) => xp fr α β i) hs

def y_col : RowMat L →L[ℝ] OCol L := assemble base (fun i (_ : Fin 1) => yc fr α β i)
def y_colDag : OCol L →L[ℝ] RowMat L := assembleDag base (fun i (_ : Fin 1) => yc fr α β i)
theorem y_col_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (y_col base) (y_colDag base) :=
  assemble_adjoint base (fun i (_ : Fin 1) => yc fr α β i) t
theorem y_col_bounds (hs : Small fr α β) :
    ‖y_col base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => yc fr α β i) ∧
    ‖y_colDag base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => yc fr α β i) :=
  assemble_bounds base (fun i (_ : Fin 1) => yc fr α β i) hs

def recLambdaStar : RowMat L →L[ℝ] CornerElem L := (ls fr α β).run base
def recLambdaStarDag : CornerElem L →L[ℝ] RowMat L := (ls fr α β).dag base
theorem recLambdaStar_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (cornerPair t) (recLambdaStar base) (recLambdaStarDag base) :=
  (ls fr α β).adj base t
theorem recLambdaStar_bounds (hs : Small fr α β) :
    ‖recLambdaStar base‖ ≤ (Cell.cost.{u} (ls fr α β)) ∧
    ‖recLambdaStarDag base‖ ≤ (Cell.cost.{u} (ls fr α β)) :=
  (ls fr α β).bounds base hs

def recLambda : RowMat L →L[ℝ] CornerElem L := (lam fr α β).run base
def recLambdaDag : CornerElem L →L[ℝ] RowMat L := (lam fr α β).dag base
theorem recLambda_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (cornerPair t) (recLambda base) (recLambdaDag base) :=
  (lam fr α β).adj base t
theorem recLambda_bounds (hs : Small fr α β) :
    ‖recLambda base‖ ≤ (Cell.cost.{u} (lam fr α β)) ∧
    ‖recLambdaDag base‖ ≤ (Cell.cost.{u} (lam fr α β)) :=
  (lam fr α β).bounds base hs

def A_o0 : RowMat L →L[ℝ] OCol L := assemble base (fun i (_ : Fin 1) => ao fr α β i)
def A_o0Dag : OCol L →L[ℝ] RowMat L := assembleDag base (fun i (_ : Fin 1) => ao fr α β i)
theorem A_o0_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (A_o0 base) (A_o0Dag base) :=
  assemble_adjoint base (fun i (_ : Fin 1) => ao fr α β i) t
theorem A_o0_bounds (hs : Small fr α β) :
    ‖A_o0 base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => ao fr α β i) ∧
    ‖A_o0Dag base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => ao fr α β i) :=
  assemble_bounds base (fun i (_ : Fin 1) => ao fr α β i) hs

def A_0o : RowMat L →L[ℝ] Grid L (Fin 1) (Fin n) := assemble base (fun _ : Fin 1 => ar fr α β)
def A_0oDag : Grid L (Fin 1) (Fin n) →L[ℝ] RowMat L := assembleDag base (fun _ : Fin 1 => ar fr α β)
theorem A_0o_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (A_0o base) (A_0oDag base) :=
  assemble_adjoint base (fun _ : Fin 1 => ar fr α β) t
theorem A_0o_bounds (hs : Small fr α β) :
    ‖A_0o base‖ ≤ gridCost.{u} (fun _ : Fin 1 => ar fr α β) ∧
    ‖A_0oDag base‖ ≤ gridCost.{u} (fun _ : Fin 1 => ar fr α β) :=
  assemble_bounds base (fun _ : Fin 1 => ar fr α β) hs

def A_00 : RowMat L →L[ℝ] CornerElem L := (ah fr α β).run base
def A_00Dag : CornerElem L →L[ℝ] RowMat L := (ah fr α β).dag base
theorem A_00_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (cornerPair t) (A_00 base) (A_00Dag base) :=
  (ah fr α β).adj base t
theorem A_00_bounds (hs : Small fr α β) :
    ‖A_00 base‖ ≤ (Cell.cost.{u} (ah fr α β)) ∧
    ‖A_00Dag base‖ ≤ (Cell.cost.{u} (ah fr α β)) :=
  (ah fr α β).bounds base hs

def recA : RowMat L →L[ℝ] RowMat L := assemble base (A fr α β)
def recADag : RowMat L →L[ℝ] RowMat L := assembleDag base (A fr α β)
theorem recA_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (recA base) (recADag base) :=
  assemble_adjoint base (A fr α β) t
theorem recA_bounds (hs : Small fr α β) :
    ‖recA base‖ ≤ gridCost.{u} (A fr α β) ∧
    ‖recADag base‖ ≤ gridCost.{u} (A fr α β) :=
  assemble_bounds base (A fr α β) hs

def recWq : RowMat L →L[ℝ] ColMat L := assemble base (fun i (_ : Fin 1) => wq fr α β i)
def recWqDag : ColMat L →L[ℝ] RowMat L := assembleDag base (fun i (_ : Fin 1) => wq fr α β i)
theorem recWq_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (recWq base) (recWqDag base) :=
  assemble_adjoint base (fun i (_ : Fin 1) => wq fr α β i) t
theorem recWq_bounds (hs : Small fr α β) :
    ‖recWq base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => wq fr α β i) ∧
    ‖recWqDag base‖ ≤ gridCost.{u} (fun i (_ : Fin 1) => wq fr α β i) :=
  assemble_bounds base (fun i (_ : Fin 1) => wq fr α β i) hs

def recW : RowMat L →L[ℝ] TwoColMat L := assemble base (W fr α β)
def recWDag : TwoColMat L →L[ℝ] RowMat L := assembleDag base (W fr α β)
theorem recW_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (subPair t) (recW base) (recWDag base) :=
  assemble_adjoint base (W fr α β) t
theorem recW_bounds (hs : Small fr α β) :
    ‖recW base‖ ≤ gridCost.{u} (W fr α β) ∧
    ‖recWDag base‖ ≤ gridCost.{u} (W fr α β) :=
  assemble_bounds base (W fr α β) hs


set_option maxHeartbeats 500000

/- 从 L23 的三块普通数据开始验证像上的值。 -/
section Recovery
set_option quotPrecheck false
variable (hA : CondA fr) (hs : Small fr α β) (y : LTarget fr L α β s)
local notation "R₁" => Rmap base y
local notation "Ay" => mat y.1.val
local notation "By" => mat y.2.1.val
local notation "Wy" => mat y.2.2.1.val
local notation "λy" => y.2.2.2.val
local notation "F" => Fstar fr L α

include base in
lemma B_first (i : Row n) :
    -( (∑ j : Fin n, By i j.succ * G j 0) * qInv fr L α β s) = By i 0 := by
  have e := congrArg (fun X => X i 0) y.2.1.property.2.2.1
  dsimp only at e
  rw [Matrix.mul_apply, Fin.sum_univ_succ, g_zero base, Matrix.zero_apply] at e
  have h : ∑ j : Fin n, By i j.succ * G j 0 = -(By i 0 * Q) := eq_neg_of_add_eq_zero_left
    (by rw [add_comm]; exact e)
  rw [h, neg_mul, neg_neg, mul_assoc, base.base.inverse.2.1, (y.2.1.property.1 i 0).2]

include hA in
lemma bo_eq (i : Fin n) : (bo fr α β i).val base R₁ = By i.succ 0 := by
  simp only [bo, solveB, Cell.val_scale, Cell.val_right, Cell.val_total, qi_val,
    gf_val, ordB_val, recoverFullOrd_Rmap base hA, neg_one_smul]
  exact B_first base y i.succ

include hA in
lemma br_eq (i : Fin n) : (br fr α β i).val base R₁ = By 0 i.succ := by
  rw [br, Cell.val_conj, bo_eq base hA]
  exact congrArg (fun X => X 0 i.succ) y.2.1.property.2.1

include hA in
lemma bh_eq : (bh fr α β).val base R₁ = By 0 0 := by
  simp only [bh, solveB, Cell.val_scale, Cell.val_right, Cell.val_total, qi_val,
    gf_val, br_eq base hA, neg_one_smul]
  exact B_first base y 0

include hA in
theorem recB_Rmap : (recB base R₁).val = y.2.1.val := by
  apply congrArg ofMatrix
  ext i j
  change (B fr α β i j).val base R₁ = By i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [B,block,Fin.cons_zero,Fin.cons_succ,bh_eq base hA,br_eq base hA,
      bo_eq base hA,ordB_val,recoverFullOrd_Rmap base hA]
  rfl

include base in
lemma wb_head :
    -(a α / α) • (∑ i : Fin n, fr.f' i • Wy i.succ 1) = Wy 0 1 := by
  have he : Fᴴ * Wy = 0 := by
    rw [← (topFrame base).right, Matrix.mul_assoc, y.2.2.1.property.2, Matrix.mul_zero]
  have e := congrArg (fun X => X 0 1) he
  have hw (i : Row n) : L.e * Wy i 1 = Wy i 1 := (y.2.2.1.property.1 i 1).1
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, Fstar,
    Matrix.map_apply, Fstarℝ, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, headF, weight,
    if_true, star_smul, star_trivial, L.he.sa, smul_mul_assoc, hw, Matrix.zero_apply,
    ← smul_smul, ← Finset.smul_sum] at e
  have h : α • Wy 0 1 + a α • (∑ i : Fin n, fr.f' i • Wy i.succ 1) = 0 := e
  apply (smul_right_injective M base.base.params.1.ne')
  dsimp only
  rw [smul_smul, mul_neg, mul_div_cancel₀ _ base.base.params.1.ne', neg_smul]
  exact (eq_neg_of_add_eq_zero_left h).symm

include hA in
lemma wh_eq : (wh fr α β).val base R₁ = Wy 0 1 := by
  simp only [wh, dot, Cell.val_scale, Cell.val_total, ordU_val, recoverFullOrd_Rmap base hA]
  exact wb_head base y


def afOrd (y : LTarget fr L α β s) (i : Fin n) :=
  ∑ j : Fin n, fr.f' j • mat y.1.val i.succ j.succ

include hA in
lemma af_eq (i : Fin n) : (af fr α β i).val base R₁ = afOrd y i := by
  simp only [af, dot, Cell.val_total, Cell.val_scale, ordA_val, recoverFullOrd_Rmap base hA]
  rfl

lemma AF_apply (i : Row n) :
    (Ay * F) i 0 = α • Ay i 0 + a α • ∑ j : Fin n, fr.f' j • Ay i j.succ := by
  have h (j : Row n) : Ay i j * L.e = Ay i j := (y.1.property.1 i j).2
  simp only [Matrix.mul_apply, Fin.sum_univ_succ, Fstar, Matrix.map_apply, Fstarℝ,
    Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, headF, weight, if_true,
    mul_smul_comm, h, Finset.smul_sum, smul_smul, RealFrame.f']

def coord (y : LTarget fr L α β s) (j : Fin 4) :=
  weight α j • ((Fstar fr L α)ᴴ * (mat y.1.val * Fstar fr L α)) j 0

include base in
lemma AF_range (i : Fin n) :
    α • Ay i.succ 0 + a α • afOrd y i = ∑ j, fr.V i j • coord y j := by
  let K := Fᴴ * (Ay * F)
  have hf : Supported L F := (topFrame base).sup
  have hk : Supported L K := hf.adj.mul ((show Supported L Ay from y.1.property.1).mul hf)
  have e : Ay * F = F * K := by
    unfold K
    rw [← Matrix.mul_assoc]
    change Ay * F = P fr L α * (Ay * F)
    rw [← Matrix.mul_assoc, ← y.1.property.2.2, Matrix.mul_assoc, (topFrame base).left]
  change α • Ay i.succ 0 + a α • (∑ j : Fin n, fr.f' j • Ay i.succ j.succ) = _
  rw [← AF_apply, e, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  have h : F i.succ j = (weight α j * fr.V i j) • L.e := by simp [Fstar,Fstarℝ]
  rw [h, smul_mul_assoc, (hk j 0).1, mul_comm, ← smul_smul]
  rfl

def proj (fr : RealFrame m) (x : Fin n → M) (i : Fin n) :=
  ∑ j, (1 - fr.P_V) i j • x j

lemma proj_V (fr : RealFrame m) (z : Fin 4 → M) (i : Fin n) :
    proj fr (fun j => ∑ k, fr.V j k • z k) i = 0 := by
  simp only [proj, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  rw [← Finset.sum_smul, ← Matrix.mul_apply, perp_V, Matrix.zero_apply, zero_smul]

include hA in
lemma xp_eq (i : Fin n) : (xp fr α β i).val base R₁ = proj fr (fun j => Ay j.succ 0) i := by
  have h := proj_V fr (coord y) i
  unfold proj at h
  simp only [← AF_range base y, smul_add, Finset.sum_add_distrib,
    smul_comm _ α, smul_comm _ (a α), ← Finset.smul_sum] at h
  simp only [xp, dot, Cell.val_scale, Cell.val_total, af_eq base hA, proj]
  apply smul_right_injective M base.base.params.1.ne'
  dsimp only
  rw [smul_smul, mul_neg, mul_div_cancel₀ _ base.base.params.1.ne', neg_smul]
  exact (eq_neg_of_add_eq_zero_left h).symm


include base in
lemma head_relation :
    a α • (α • Ay 0 0 + a α • ∑ j : Fin n, fr.f' j • Ay 0 j.succ) =
    α • (α • (∑ j : Fin n, fr.f' j • Ay 0 j.succ) +
      a α • ∑ i, fr.f' i • afOrd y i) := by
  let K := Fᴴ * (Ay * F)
  have hf : Supported L F := (topFrame base).sup
  have hk : Supported L K := hf.adj.mul ((show Supported L Ay from y.1.property.1).mul hf)
  have e : Ay * F = F * K := by
    unfold K
    rw [← Matrix.mul_assoc]
    change Ay * F = P fr L α * (Ay * F)
    rw [← Matrix.mul_assoc, ← y.1.property.2.2, Matrix.mul_assoc, (topFrame base).left]
  have h₀ : (Ay * F) 0 0 = α • K 0 0 := by
    rw [e,Matrix.mul_apply,Fin.sum_univ_succ]
    simp [Fstar,Fstarℝ,headF,smul_mul_assoc,(hk 0 0).1]
  have hp : ∑ i : Fin n, fr.f' i • (Ay * F) i.succ 0 = coord y 0 := by
    simp only [AF_apply, ← show ∀ i, afOrd y i =
      ∑ j : Fin n, fr.f' j • Ay i.succ j.succ from fun _ => rfl,
      AF_range base y, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have h (j : Fin 4) : ∑ i, fr.f' i * fr.V i j = if j = 0 then 1 else 0 := by
      simpa [Matrix.mul_apply,RealFrame.f',Matrix.one_apply,eq_comm] using
        congrArg (fun X => X 0 j) fr.gram
    simp [← Finset.sum_smul,h]
  have hsa : Kᴴ = K := by
    unfold K
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, y.1.property.2.1, Matrix.mul_assoc]
  have ks : star (K 0 0) = K 0 0 := congrArg (fun X => X 0 0) hsa
  have as' (i j : Row n) : star (Ay i j) = Ay j i :=
    congrArg (fun X => X j i) y.1.property.2.1
  rw [AF_apply] at h₀
  have t := congrArg star h₀
  simp only [star_add, star_smul, star_trivial, star_sum, as', ks] at t
  have eq : (∑ i : Fin n, fr.f' i • Ay 0 i.succ) = ∑ i : Fin n, fr.f' i • Ay i.succ 0 :=
    smul_right_injective M (a_pos base.base.params.1 base.base.params.2.1).ne'
      (add_left_cancel (h₀.trans t.symm))
  rw [h₀,eq,smul_comm (a α) α]
  apply congrArg (α • ·)
  change a α • K 0 0 = _
  have e₀ : coord y 0 = a α • K 0 0 := by simp [coord,weight,K]
  rw [← e₀, ← hp]
  simp only [AF_apply, afOrd, smul_add, Finset.smul_sum, Finset.sum_add_distrib,
    smul_comm _ α, smul_comm _ (a α)]


lemma term_entry (j : Row n) :
    (p_row L * lambdaMat λy * (q_row L)ᴴ * Pi fr L α β s) 0 j =
      λy * Pi fr L α β s 0 j := by
  have hq (i : Row n) : q_row L i 0 = if i = 0 then L.e else 0 := by
    simpa [q_row] using L19.q_col_eq L (.inr i) 0
  simp [Matrix.mul_apply, Fin.sum_univ_one, p_row, p_col, lambdaMat, hq, L.he.sa,
    y.2.2.2.property.1, y.2.2.2.property.2, apply_ite, mul_ite, ite_mul]

include base in
lemma row_equation (i : Fin n) :
    star (mat (R₁).val 0 i.succ) = m.δ i • Ay i.succ 0 - By i.succ 0 * s -
      m.b i • star (Wy 0 1) + G i 0 * star Q * star λy := by
  have ha : star (Ay 0 i.succ) = Ay i.succ 0 :=
    congrArg (fun X => X i.succ 0) y.1.property.2.1
  have hb : star (By 0 i.succ) = By i.succ 0 :=
    congrArg (fun X => X i.succ 0) y.2.1.property.2.1
  have hw : (Wy * (Qb_row L)ᴴ) 0 i.succ = m.b i • Wy 0 1 := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, Qb_row, LocalModel.Qb, star_smul,
      L.he.sa, mul_smul_comm, (y.2.2.1.property.1 0 1).2]
  have hp : star (Pi fr L α β s 0 i.succ) = -(G i 0 * star Q) := by
    have e : star (Pi fr L α β s 0 i.succ) = Pi fr L α β s i.succ 0 :=
      congrArg (fun X => X i.succ 0) (secondFrame base).proj.sa
    rw [e]
    simp [Pi, Irow, Gstar, Matrix.mul_apply, g_zero base, g_o]
  simp only [Rmap_apply,Matrix.sub_apply,term_entry y, hw, LocalModel.D_s,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Fin.cons_zero, Fin.cons_succ,
    mul_smul_comm,(y.1.property.1 0 i.succ).2,star_sub,star_mul,ha,hb,star_smul,
    star_trivial,base.base.input.s_sa,hp,neg_mul,sub_neg_eq_add]

include hA in
lemma yc_eq (i : Fin n) :
    (yc fr α β i).val base R₁ =
      m.δ i • (Ay i.succ 0 - (xp fr α β i).val base R₁) + G i 0 * star Q * star λy := by
  simp only [yc,Cell.val_minus,Cell.val_plus,Cell.val_right,Cell.val_conj,Cell.val_scale,
    input_val,sf_val,bo_eq base hA,wh_eq base hA,row_equation base,smul_sub]
  abel

lemma orth_proj (x : Fin n → M) :
    ∑ i, fr.g' i • (m.δ i • (x i - proj fr x i)) = 0 := by
  have h (i : Fin n) : x i - proj fr x i =
      ∑ k, fr.V i k • ∑ j, fr.V j k • x j := by
    simp only [proj,Matrix.sub_apply,sub_smul,Finset.sum_sub_distrib,
      Matrix.one_apply,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
      Finset.mem_univ,if_true,sub_sub_cancel,RealFrame.P_V,Matrix.mul_apply,
      Matrix.transpose_apply,Finset.sum_smul,Finset.smul_sum,smul_smul]
    exact Finset.sum_comm
  simp only [h]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.smul_sum,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  simp only [smul_smul,← Finset.sum_smul,fr.orth,zero_smul]

include hA in
theorem equation_77 :
    (∑ i, fr.g' i • (yc fr α β i).val base R₁) = coeff fr L α β s * star λy := by
  simp only [yc_eq base hA, xp_eq base hA, smul_add, Finset.sum_add_distrib]
  rw [orth_proj (fr := fr) (fun j => Ay j.succ 0), zero_add, coeff, Finset.sum_mul,
    Finset.sum_mul]
  simp only [smul_mul_assoc]

include hA hs in
lemma ls_eq : (ls fr α β).val base R₁ = star λy := by
  simp only [ls, dot, Cell.val_left, Cell.val_total, Cell.val_scale, ci_val]
  rw [equation_77 base hA y, ← mul_assoc, (coeffInv_spec base hs).2.2.1,
    (star_mem (L := L) y.2.2.2.property).1]

include hA hs in
theorem recLambda_Rmap : recLambda base R₁ = y.2.2.2 := by
  apply Subtype.ext
  change (lam fr α β).val base R₁ = λy
  rw [lam, Cell.val_conj, ls_eq base hA hs, star_star]

include hA hs in
lemma ao_eq (i : Fin n) : (ao fr α β i).val base R₁ = Ay i.succ 0 := by
  simp only [ao, Cell.val_plus, Cell.val_minus, Cell.val_scale, Cell.val_left,
    factor_adj, gf_val, g_zero base, ls_eq base hA hs, yc_eq base hA]
  change _ + (m.δ i)⁻¹ • (_ + G i 0 * star Q * star λy - G i 0 * (star Q * star λy)) = _
  rw [← mul_assoc, add_sub_cancel_right,inv_smul_smul₀ (m.pos i).ne']
  abel


include hA hs in
lemma ar_eq (i : Fin n) : (ar fr α β i).val base R₁ = Ay 0 i.succ := by
  rw [ar, Cell.val_conj, ao_eq base hA hs]
  exact congrArg (fun X => X 0 i.succ) y.1.property.2.1

lemma solve_head {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {X Y Z : M}
    (h : a • (b • X + a • Y) = b • (b • Y + a • Z)) :
    Z + ((b^2 - a^2) / (b*a)) • Y = X := by
  apply smul_right_injective M (mul_pos hb ha).ne'
  dsimp only
  rw [smul_add, smul_smul, mul_div_cancel₀ _ (mul_pos hb ha).ne']
  calc
    _ = b • (b • Y + a • Z) - a • (a • Y) := by module
    _ = _ := by rw [← h]; module

include hA hs in
lemma ah_eq : (ah fr α β).val base R₁ = Ay 0 0 := by
  simp only [ah,dot,Cell.val_plus,Cell.val_total,Cell.val_scale,ar_eq base hA hs,af_eq base hA]
  exact solve_head (a_pos base.base.params.1 base.base.params.2.1) base.base.params.1
    (head_relation base y)

include hA hs in
theorem recA_Rmap : (recA base R₁).val = y.1.val := by
  apply congrArg ofMatrix
  ext i j
  change (A fr α β i j).val base R₁ = Ay i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [A,block,Fin.cons_zero,Fin.cons_succ,ah_eq base hA hs,ar_eq base hA hs,
      ao_eq base hA hs,ordA_val,recoverFullOrd_Rmap base hA]
  rfl


lemma q_read_col {X : L20.Sq n M} (h : Supported L X) (i : Row n) (j : Fin 1) :
    (X * q_row L) i j = X i 0 := by
  have hq (k : Row n) : q_row L k j = if k = 0 then L.e else 0 := by
    simpa [q_row] using L19.q_col_eq L (.inr k) j
  simp [Matrix.mul_apply,hq,mul_ite,(h i 0).2]

lemma term_col (z : CornerElem L) (i : Row n) :
    (p_row L * lambdaMat z.val * (q_row L)ᴴ * Pi fr L α β s) i 0 =
    (if i = 0 then (1 : ℝ) else 0) • (z.val * Pi fr L α β s 0 0) := by
  have hq (k : Row n) : q_row L k 0 = if k = 0 then L.e else 0 := by
    simpa [q_row] using L19.q_col_eq L (.inr k) 0
  by_cases hi : i = 0
  · subst i
    simp [Matrix.mul_apply, Fin.sum_univ_one, p_row, p_col, lambdaMat, hq, L.he.sa,
      z.property.1, z.property.2, apply_ite, mul_ite, ite_mul]
  · simp [Matrix.mul_apply,p_row,p_col,hi]

theorem recWq_apply (X : RowMat L) :
    mat (recWq base X).val =
    (mat (recA base X).val * L.D_s s - L.D_s s * mat (recB base X).val -
      p_row L * lambdaMat (recLambda base X).val * (q_row L)ᴴ * Pi fr L α β s -
      mat X.val) * q_row L := by
  have ha : Supported L (mat (recA base X).val) := (recA base X).property
  have hb : Supported L (mat (recB base X).val) := (recB base X).property
  have hl : Supported L (lambdaMat (recLambda base X).val) :=
    fun _ _ => (recLambda base X).property
  have ht := (((p_supported L).mul hl).mul (q_supported L).adj).mul (secondFrame base).rs
  have hd := D_supported base
  have hu := sup_sub (sup_sub (sup_sub (ha.mul hd) (hd.mul hb)) ht)
    (show Supported L (mat X.val) from X.property)
  ext i j
  rw [q_read_col hu]
  change (wq fr α β i).val base X = _
  simp only [wq, Cell.val_minus, Cell.val_scale, Cell.val_left, Cell.val_right, sf_val, df_val,
    pi_val, input_val, Matrix.sub_apply, term_col, LocalModel.D_s, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Fin.cons_zero, Matrix.diagonal_apply_eq]
  rfl

include hA hs in
theorem recWq_Rmap (i : Row n) :
    (wq fr α β i).val base R₁ = Wy i 0 := by
  have h := recWq_apply base R₁
  rw [recA_Rmap base hA hs,recB_Rmap base hA,recLambda_Rmap base hA hs,Rmap_apply] at h
  have e : Ay * L.D_s s - L.D_s s * By - p_row L * lambdaMat λy * (q_row L)ᴴ * Pi fr L α β s -
      (Ay * L.D_s s - L.D_s s * By - Wy * (Qb_row L)ᴴ -
        p_row L * lambdaMat λy * (q_row L)ᴴ * Pi fr L α β s) = Wy * (Qb_row L)ᴴ := by abel
  rw [e] at h
  have hw : Supported L Wy := y.2.2.1.property.1
  change mat (recWq base R₁).val i 0 = _
  rw [h, q_read_col (hw.mul (Qb_supported L).adj)]
  simp [Matrix.mul_apply,Fin.sum_univ_two,Qb_row,LocalModel.Qb,L.he.sa,(hw i 0).2]

include hA in
lemma wb_eq (i : Row n) : (wb fr α β i).val base R₁ = Wy i 1 := by
  cases i using Fin.cases
  · exact wh_eq base hA y
  · simp only [wb, Fin.cons_succ, ordU_val, recoverFullOrd_Rmap base hA]
    rfl

include hA hs in
theorem recW_Rmap : (recW base R₁).val = y.2.2.1.val := by
  apply congrArg ofMatrix
  ext i j
  change (W fr α β i j).val base R₁ = Wy i j
  fin_cases j
  · exact recWq_Rmap base hA hs y i
  · exact wb_eq base hA y i

end Recovery


/- 未投影的四项。rawOfTarget 仅忘掉自伴、交换及子空间约束。 -/
abbrev RawOut (L : LocalModel m M) := RowMat L × RowMat L × TwoColMat L × CornerElem L

def rawOfTarget (y : LTarget fr L α β s) : RawOut L :=
  (⟨y.1.val,y.1.property.1⟩, ⟨y.2.1.val,y.2.1.property.1⟩,
    ⟨y.2.2.1.val,y.2.2.1.property.1⟩, y.2.2.2)

def rawPair (t : CornerTrace L) (y x : RawOut L) : ℝ :=
  rowPair t y.1 x.1 + rowPair t y.2.1 x.2.1 + subPair t y.2.2.1 x.2.2.1 +
    cornerPair t y.2.2.2 x.2.2.2

theorem rawPair_target (t : CornerTrace L) (y x : LTarget fr L α β s) :
    rawPair t (rawOfTarget y) (rawOfTarget x) = targetPair t y x := rfl

def rawRecover : RowMat L →L[ℝ] RawOut L :=
  (recA base).prod ((recB base).prod ((recW base).prod (recLambda base)))

section Reverse
variable {E H T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup T] [NormedSpace ℝ T]

def merge (f : H →L[ℝ] E) (g : T →L[ℝ] E) : H × T →L[ℝ] E :=
  f.comp (ContinuousLinearMap.fst ℝ _ _) + g.comp (ContinuousLinearMap.snd ℝ _ _)

lemma prod_bounds (f : E →L[ℝ] H) (g : E →L[ℝ] T) (d : H →L[ℝ] E) (e : T →L[ℝ] E)
    {b c : ℝ} (hf : ‖f‖ ≤ b ∧ ‖d‖ ≤ b) (hg : ‖g‖ ≤ c ∧ ‖e‖ ≤ c) :
    ‖f.prod g‖ ≤ b + c ∧ ‖merge d e‖ ≤ b + c := by
  have hb := (norm_nonneg f).trans hf.1
  have hc := (norm_nonneg g).trans hg.1
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hb hc)
    intro x
    change ‖(f x, g x)‖ ≤ _
    rw [Prod.norm_def]
    exact max_le (f.le_of_opNorm_le (hf.1.trans (le_add_of_nonneg_right hc)) x)
      (g.le_of_opNorm_le (hg.1.trans (le_add_of_nonneg_left hb)) x)
  · apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg hb hc)
    intro y
    rw [add_mul]
    exact (norm_add_le (d y.1) (e y.2)).trans (add_le_add
      ((d.le_of_opNorm_le hf.2 y.1).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      ((e.le_of_opNorm_le hg.2 y.2).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hc)))
end Reverse

def rawRecoverDag : RawOut L →L[ℝ] RowMat L :=
  merge (recADag base) (merge (recBDag base) (merge (recWDag base) (recLambdaDag base)))

theorem rawRecoverDag_apply (z : RawOut L) :
    rawRecoverDag base z = recADag base z.1 + (recBDag base z.2.1 +
      (recWDag base z.2.2.1 + recLambdaDag base z.2.2.2)) := rfl

theorem rawRecover_Rmap (hA : CondA fr) (hs : Small fr α β) (y : LTarget fr L α β s) :
    rawRecover base (Rmap base y) = rawOfTarget y :=
  Prod.ext (Subtype.ext (recA_Rmap base hA hs y)) (Prod.ext (Subtype.ext (recB_Rmap base hA y))
    (Prod.ext (Subtype.ext (recW_Rmap base hA hs y)) (recLambda_Rmap base hA hs y)))

theorem rawRecover_adjoint (t : CornerTrace L) :
    IsAdjoint (rowPair t) (rawPair t) (rawRecover base) (rawRecoverDag base) := by
  intro X z
  change subPair t z.1 (recA base X) + subPair t z.2.1 (recB base X) +
    subPair t z.2.2.1 (recW base X) + cornerPair t z.2.2.2 (recLambda base X) = _
  rw [recA_adjoint base t, recB_adjoint base t, recW_adjoint base t, recLambda_adjoint base t,
    rawRecoverDag_apply]
  simp only [(rowPair_isPairing t).add_left,add_assoc]

theorem raw_bounds (hs : Small fr α β) :
    let C := gridCost.{u} (A fr α β) + (gridCost.{u} (B fr α β) +
      (gridCost.{u} (W fr α β) + Cell.cost.{u} (lam fr α β)))
    ‖rawRecover base‖ ≤ C ∧ ‖rawRecoverDag base‖ ≤ C := by
  have hw := prod_bounds (recW base) (recLambda base) (recWDag base) (recLambdaDag base)
    (recW_bounds base hs) (recLambda_bounds base hs)
  have hb := prod_bounds (recB base) _ (recBDag base) _ (recB_bounds base hs) hw
  exact prod_bounds (recA base) _ (recADag base) _ (recA_bounds base hs) hb

theorem uniform_bounds (fr : RealFrame m) (α β : ℝ) (hs : Small fr α β) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖rawRecover p‖ ≤ C ∧ ‖rawRecoverDag p‖ ≤ C := by
  let b := gridCost.{u} (A fr α β) + (gridCost.{u} (B fr α β) +
    (gridCost.{u} (W fr α β) + Cell.cost.{u} (lam fr α β)))
  refine ⟨max 1 b, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N inst K v c d w i r p
  have h : b ≤ max 1 b := le_max_right _ _
  exact ⟨(raw_bounds p hs).1.trans h, (raw_bounds p hs).2.trans h⟩

/-- §7.8–7.9. 条件甲用于 L22，斜率条件只用于最后一次左消元。 -/
theorem result (hA : CondA fr) (hs : Small fr α β) :
    (∀ y : LTarget fr L α β s, rawRecover base (Rmap base y) = rawOfTarget y) ∧
    (∀ t : CornerTrace L, IsAdjoint (rowPair t) (rawPair t) (rawRecover base) (rawRecoverDag base)) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ {N : Type u} [CStarAlgebra N] (K : LocalModel m N)
      {v : N} {c d w i r : ℝ} (p : MovingBase fr K α β v c d w i r),
      ‖rawRecover p‖ ≤ C ∧ ‖rawRecoverDag p‖ ≤ C) :=
  ⟨rawRecover_Rmap base hA hs, rawRecover_adjoint base, uniform_bounds fr α β hs⟩

end
end Compression.Work.L24

