import Approved
import Nodes.L26
import Nodes.L20
import Nodes.L19
import Nodes.U14
import Nodes.U15

/-! 下册 §7.13. 固定参数后的整球估计与缩减方程的精确零点。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
open CStarMatrix (ofMatrix)
open Matrix (fromRows)
open Metric (closedBall)
namespace Compression.Work.L27
open L14 L17 L18 L19 L20 L21
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option linter.unusedSectionVars false
universe u

/- 同时估计两个参数值处的函数和方向导数。t 最终取 ‖h‖ + ‖Ω‖。 -/
section Estimates
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {a b t : ℝ} {p q : F} {r s : G}

structure Close (t a : ℝ) (p q : F) : Prop where
  left : ‖p‖ ≤ a
  right : ‖q‖ ≤ a
  gap : ‖p - q‖ ≤ a * t

lemma Close.nn (h : Close t a p q) : 0 ≤ a := (norm_nonneg _).trans h.left

lemma Close.mono (h : Close t a p q) (ht : 0 ≤ t) (e : a ≤ b) : Close t b p q :=
  ⟨h.left.trans e,h.right.trans e,h.gap.trans (mul_le_mul_of_nonneg_right e ht)⟩

lemma Close.post (h : Close t a p q) (A : F →L[ℝ] G) (ha : ∀ y, ‖A y‖ ≤ ‖y‖) :
    Close t a (A p) (A q) :=
  ⟨(ha _).trans h.left, (ha _).trans h.right, by rw [← map_sub]; exact (ha _).trans h.gap⟩

lemma Close.join (h : Close t a p q) (k : Close t b r s)
    (A : F × G →L[ℝ] H) (ha : ∀ y z, ‖A (y,z)‖ ≤ ‖y‖ + ‖z‖) :
    Close t (a+b) (A (p,r)) (A (q,s)) := by
  refine ⟨(ha _ _).trans (add_le_add h.left k.left),
    (ha _ _).trans (add_le_add h.right k.right), ?_⟩
  rw [← map_sub, add_mul]
  exact (ha (p-q) (r-s)).trans (add_le_add h.gap k.gap)

lemma Close.sum {v w : F} (h : Close t a p q) (k : Close t b v w) :
    Close t (a+b) (p+v) (q+w) := by
  refine ⟨(norm_add_le _ _).trans (add_le_add h.left k.left),
    (norm_add_le _ _).trans (add_le_add h.right k.right), ?_⟩
  rw [add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add h.gap k.gap)

lemma Close.bilin (h : Close t a p q) (k : Close t b r s)
    (A : F →L[ℝ] G →L[ℝ] H) (ha : ∀ y z, ‖A y z‖ ≤ ‖y‖ * ‖z‖) :
    Close t (2*a*b) (A p r) (A q s) := by
  have e : a*b ≤ 2*a*b := by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (mul_nonneg h.nn k.nn) (by norm_num)
  refine ⟨(ha _ _).trans ((mul_le_mul h.left k.left (norm_nonneg _) h.nn).trans e),
    (ha _ _).trans ((mul_le_mul h.right k.right (norm_nonneg _) h.nn).trans e), ?_⟩
  rw [show A p r - A q s = A (p-q) r + A q (r-s) by
    rw [map_sub, ContinuousLinearMap.sub_apply, map_sub]; abel]
  refine (norm_add_le _ _).trans ((add_le_add
    ((ha _ _).trans (mul_le_mul h.gap k.left (norm_nonneg _) ((norm_nonneg _).trans h.gap)))
    ((ha _ _).trans (mul_le_mul h.right k.gap (norm_nonneg _) h.nn))).trans ?_)
  exact le_of_eq (by ring)

structure Control (t a : ℝ) (x : E) (f g : E → F) : Prop where
  pos : 0 ≤ t
  diff : DifferentiableAt ℝ f x
  base : DifferentiableAt ℝ g 0
  val : Close t a (f x) (g 0)
  der : ∀ w, Close t (a * ‖w‖) (fderiv ℝ f x w) (fderiv ℝ g 0 w)

namespace Control
variable {x : E} {f g : E → F} {j k : E → G}

lemma fixed (x : E) (ht : 0 ≤ t) (h : Close t a p q) :
    Control t a x (fun _ => p) (fun _ => q) := by
  refine ⟨ht,differentiableAt_const _,differentiableAt_const _,h,fun w => ?_⟩
  have := h.nn
  constructor <;> simp <;> positivity

lemma const (x : E) (ht : 0 ≤ t) (h : ‖p‖ ≤ a) :
    Control t a x (fun _ => p) (fun _ => p) :=
  fixed x ht ⟨h,h,by rw [sub_self,norm_zero]; exact mul_nonneg ((norm_nonneg _).trans h) ht⟩

lemma post (h : Control t a x f g) (A : F →L[ℝ] G) (ha : ∀ y, ‖A y‖ ≤ ‖y‖) :
    Control t a x (fun y => A (f y)) (fun y => A (g y)) := by
  have d := A.hasFDerivAt.comp x h.diff.hasFDerivAt
  have e := A.hasFDerivAt.comp 0 h.base.hasFDerivAt
  refine ⟨h.pos,d.differentiableAt,e.differentiableAt,h.val.post A ha,fun w => ?_⟩
  change Close _ _ (fderiv ℝ (A ∘ f) x w) (fderiv ℝ (A ∘ g) 0 w)
  rw [d.fderiv,e.fderiv]
  exact (h.der w).post A ha

lemma join (h : Control t a x f g) (l : Control t b x j k)
    (A : F × G →L[ℝ] H) (ha : ∀ y z, ‖A (y,z)‖ ≤ ‖y‖ + ‖z‖) :
    Control t (a+b) x (fun y => A (f y,j y)) (fun y => A (g y,k y)) := by
  have d := A.hasFDerivAt.comp x (h.diff.hasFDerivAt.prodMk l.diff.hasFDerivAt)
  have e := A.hasFDerivAt.comp 0 (h.base.hasFDerivAt.prodMk l.base.hasFDerivAt)
  refine ⟨h.pos,d.differentiableAt,e.differentiableAt,h.val.join l.val A ha,fun w => ?_⟩
  change Close _ _ (fderiv ℝ (A ∘ fun y => (f y,j y)) x w)
    (fderiv ℝ (A ∘ fun y => (g y,k y)) 0 w)
  rw [d.fderiv,e.fderiv,add_mul]
  exact (h.der w).join (l.der w) A ha

lemma pair (h : Control t a x f g) (l : Control t b x j k) :
    Control t (a+b) x (fun y => (f y,j y)) (fun y => (g y,k y)) :=
  h.join l (ContinuousLinearMap.id ℝ _) fun y z =>
    max_le (le_add_of_nonneg_right (norm_nonneg z)) (le_add_of_nonneg_left (norm_nonneg y))

lemma plus {j k : E → F} (h : Control t a x f g) (l : Control t b x j k) :
    Control t (a+b) x (fun y => f y + j y) (fun y => g y + k y) :=
  h.join l (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F) norm_add_le

lemma sub {j k : E → F} (h : Control t a x f g) (l : Control t b x j k) :
    Control t (a+b) x (fun y => f y - j y) (fun y => g y - k y) :=
  h.join l (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F) norm_sub_le

def prodCost (a b : ℝ) := 4*a*b

lemma bilin (h : Control t a x f g) (l : Control t b x j k)
    (A : F →L[ℝ] G →L[ℝ] H) (ha : ∀ y z, ‖A y z‖ ≤ ‖y‖ * ‖z‖) :
    Control t (prodCost a b) x (fun y => A (f y) (j y)) (fun y => A (g y) (k y)) := by
  have d := A.hasFDerivAt_of_bilinear h.diff.hasFDerivAt l.diff.hasFDerivAt
  have e := A.hasFDerivAt_of_bilinear h.base.hasFDerivAt l.base.hasFDerivAt
  refine ⟨h.pos,d.differentiableAt,e.differentiableAt,
    (h.val.bilin l.val A ha).mono h.pos ?_,fun w => ?_⟩
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) h.val.nn) l.val.nn
  rw [d.fderiv,e.fderiv]
  exact ((h.val.bilin (l.der w) A ha).sum ((h.der w).bilin l.val A ha)).mono h.pos
    (le_of_eq (by unfold prodCost; ring))

end Control
end Estimates

variable {M : Type u} [CStarAlgebra M]
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m} {L : LocalModel m M}
variable {α β c₀ C₀ C_W C_inv C_R : ℝ} {s : M}
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

namespace Control
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {a b t : ℝ}

def compCost (a A B D : ℝ) := max (max A (B*a)) (2 * max B (D*a) * a)

lemma comp {f g : E → M} {P : M → M} {S : Set M} {A B D : ℝ}
    (h : Control t a x f g) (l : U15.Bounds P S A B D) (u : f x ∈ S) (v : g 0 ∈ S) :
    Control t (compCost a A B D) x (fun y => P (f y)) (fun y => P (g y)) := by
  have d := (l.diff _ u).hasFDerivAt.comp x h.diff.hasFDerivAt
  have e := (l.diff _ v).hasFDerivAt.comp 0 h.base.hasFDerivAt
  have gap {c r z : ℝ} (hc : 0 ≤ c) (hr : c*a ≤ r) (hz : z ≤ c * ‖f x - g 0‖) :
      z ≤ r*t := by
    refine hz.trans ((mul_le_mul_of_nonneg_left h.val.gap hc).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr h.pos
  have hb := (norm_nonneg _).trans (l.der _ u)
  have ld : Close t (max B (D*a)) (fderiv ℝ P (f x)) (fderiv ℝ P (g 0)) := by
    refine ⟨(l.der _ u).trans (le_max_left ..),(l.der _ v).trans (le_max_left ..),?_⟩
    by_cases hd : 0 ≤ D
    · exact gap hd (le_max_right ..) (l.lipD _ u _ v)
    exact (l.lipD _ u _ v).trans ((mul_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge hd) (norm_nonneg _)).trans (mul_nonneg (hb.trans (le_max_left ..)) h.pos))
  refine ⟨h.pos,d.differentiableAt,e.differentiableAt,
    ⟨(l.val _ u).trans ((le_max_left ..).trans (le_max_left ..)),
     (l.val _ v).trans ((le_max_left ..).trans (le_max_left ..)),
     gap hb ((le_max_right ..).trans (le_max_left ..)) (l.lip _ u _ v)⟩,fun w => ?_⟩
  change Close _ _ (fderiv ℝ (P ∘ f) x w) (fderiv ℝ (P ∘ g) 0 w)
  rw [d.fderiv,e.fderiv]
  refine (ld.bilin (h.der w) (ContinuousLinearMap.id ℝ _) (fun A y => A.le_opNorm y)).mono h.pos ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _)

def mmCL (ι κ τ : Type) [Fintype ι] [Fintype κ] [Fintype τ] (M : Type u) [CStarAlgebra M] :
    CStarMatrix ι κ M →L[ℝ] CStarMatrix κ τ M →L[ℝ] CStarMatrix ι τ M := by
  let A : CStarMatrix ι κ M →ₗ[ℝ] CStarMatrix κ τ M →ₗ[ℝ] CStarMatrix ι τ M :=
    { toFun := fun y =>
        { toFun := fun z => ofMatrix (mat y * mat z)
          map_add' := fun z w => Matrix.mul_add (mat y) (mat z) (mat w)
          map_smul' := fun r z => Matrix.mul_smul (mat y) r (mat z) }
      map_add' := fun y z => LinearMap.ext fun w => Matrix.add_mul (mat y) (mat z) (mat w)
      map_smul' := fun r y => LinearMap.ext fun w => Matrix.smul_mul r (mat y) (mat w) }
  exact A.mkContinuous₂ 1 fun (y : CStarMatrix ι κ M) (z : CStarMatrix κ τ M) => by rw [one_mul]; exact op_mul (mat y) (mat z)

def adjCL (ι κ : Type) [Fintype ι] [Fintype κ] (M : Type u) [CStarAlgebra M] :
    CStarMatrix ι κ M →L[ℝ] CStarMatrix κ ι M where
  toFun y := ofMatrix (mat y)ᴴ
  map_add' y z := Matrix.conjTranspose_add (mat y) (mat z)
  map_smul' r y := by
    change (r • mat y)ᴴ = r • (mat y)ᴴ
    simp
  cont := ci.comp co.matrix_conjTranspose

def rowsCL (ι κ τ : Type) [Fintype ι] [Fintype κ] [Fintype τ] (M : Type u) [CStarAlgebra M] :
    CStarMatrix ι τ M × CStarMatrix κ τ M →L[ℝ] CStarMatrix (ι ⊕ κ) τ M := by
  let A : CStarMatrix ι τ M × CStarMatrix κ τ M →ₗ[ℝ] CStarMatrix (ι ⊕ κ) τ M :=
    { toFun := fun y => ofMatrix (fromRows (mat y.1) (mat y.2))
      map_add' := by
        intro y z
        apply ofMatrix.injective.eq_iff.mpr
        ext (i|i) j <;> rfl
      map_smul' := by
        intro r y
        apply ofMatrix.injective.eq_iff.mpr
        ext (i|i) j <;> rfl }
  exact A.mkContinuous 2 fun (y : CStarMatrix ι τ M × CStarMatrix κ τ M) => by
    rw [two_mul]
    exact (op_fromRows (mat y.1) (mat y.2)).trans (add_le_add (le_max_left ..) (le_max_right ..))

lemma mm {f g : E → CStarMatrix ι κ M} {j k : E → CStarMatrix κ τ M}
    (h : Control t a x f g) (l : Control t b x j k) :
    Control t (prodCost a b) x (fun y => ofMatrix (mat (f y) * mat (j y)))
      (fun y => ofMatrix (mat (g y) * mat (k y))) :=
  h.bilin l (mmCL ι κ τ M) (fun y z => op_mul (mat y) (mat z))

lemma adj {f g : E → CStarMatrix ι κ M} (h : Control t a x f g) :
    Control t a x (fun y => ofMatrix (mat (f y))ᴴ) (fun y => ofMatrix (mat (g y))ᴴ) :=
  h.post (adjCL ι κ M) fun y => (op_star (mat y)).le

lemma rows {f g : E → CStarMatrix ι τ M} {j k : E → CStarMatrix κ τ M}
    (h : Control t a x f g) (l : Control t b x j k) :
    Control t (a+b) x (fun y => ofMatrix (fromRows (mat (f y)) (mat (j y))))
      (fun y => ofMatrix (fromRows (mat (g y)) (mat (k y)))) :=
  h.join l (rowsCL ι κ τ M) fun y z => op_fromRows (mat y) (mat z)

lemma readNorm {k : ℕ} {δ : Type} [Fintype δ] (L : LocalModel m M) (idx : δ → Fin k)
    (y : CStarMatrix (Fin k) (Fin k) M) : ‖readBlock L idx y‖ ≤ ‖y‖ :=
  max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun p : StrictUpper k =>
    read_bound L (norm_entry (mat y) p.val.1 p.val.2))
    ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mpr fun i : δ =>
    diag_bound L (norm_entry (mat y) (idx i) (idx i)))

end Control

open Control (prodCost compCost)
local infixl:70 " ⋄ " => prodCost

namespace Control
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {x : E} {a b t : ℝ} {f g j k : E → M}

lemma mul (h : Control t a x f g) (l : Control t b x j k) :
    Control t (a ⋄ b) x (fun y => f y * j y) (fun y => g y * k y) :=
  h.bilin l (ContinuousLinearMap.mul ℝ M) norm_mul_le

lemma one (x : E) (ht : 0 ≤ t) : Control t 1 x (fun _ => (1:M)) (fun _ => 1) :=
  const x ht (proj_norm ⟨one_mul _,star_one _⟩)

lemma inv (h : Control t a x f g)
    (u : IsUnit (f x) ∧ ‖Ring.inverse (f x)‖ ≤ b)
    (v : IsUnit (g 0) ∧ ‖Ring.inverse (g 0)‖ ≤ b) :
    Control t (compCost a b (b*b) (2*b^3)) x
      (fun y => Ring.inverse (f y)) (fun y => Ring.inverse (g y)) :=
  h.comp (U15.inverse_bounds (s := {z : M | IsUnit z ∧ ‖Ring.inverse z‖ ≤ b})
    (fun _ hz => hz)) u v

def transportCost (a : ℝ) :=
  let l := a ⋄ 1 + (1+a) ⋄ (1+1)
  let d := (a+1) ⋄ (a+1)
  l ⋄ compCost d (1-1/2)⁻¹ (1/(1-1/2)^2) (2/(1-1/2)^3)

lemma transport (h : Control t a x f g) {Q : M} (q : ‖Q‖ ≤ 1)
    (u : ‖f x-Q‖ < 1/2) (v : ‖g 0-Q‖ < 1/2) :
    Control t (transportCost a) x (fun y => U15.transport Q (f y))
      (fun y => U15.transport Q (g y)) := by
  have i := one (M := M) x h.pos
  have j := const x h.pos q
  have l := (h.mul j).plus ((i.sub h).mul (i.sub j))
  have d := h.sub j
  have small (z : M) (hz : ‖z-Q‖ < 1/2) : (z-Q)*(z-Q) ∈ U15.disk (1/2) := by
    refine (norm_mul_le _ _).trans ((mul_le_mul hz.le hz.le (norm_nonneg _) (by norm_num)).trans ?_)
    norm_num
  have r := (d.mul d).comp (U15.invSqrtOneSub_bounds (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)) (small _ u) (small _ v)
  simp only [U15.transport, pow_two]
  exact l.mul r

end Control

/- 所有代价只涉及标量。把 h 的半径再截到 1，即可用 2 C_W 控制 X。 -/
def expCost := compCost 1 (Real.exp 1) (Real.exp 1) (Real.exp 1)
def rowCost := expCost ⋄ 1
def wCost (w : ℝ) := rowCost ⋄ (w+w) ⋄ rowCost + 1 ⋄ rowCost

def pCost (w r : ℝ) :=
  let a := wCost w
  let b := (min (4*r^2)⁻¹ 1)⁻¹
  let i := compCost (a ⋄ a + (1+1)) b (b*b) (2*b^3)
  1 + a ⋄ (i + (1+1)) ⋄ a

def yCost (w r : ℝ) := rowCost ⋄ Control.transportCost (pCost w r)
def eqCost (n : ℕ) (w r : ℝ) :=
  let k := (Fintype.card (Idx n) : ℝ)
  let d := rowCost ⋄ (w+w) ⋄ rowCost
  rowCost ⋄ 1 + (k ⋄ (rowCost ⋄ rowCost) ⋄ k + (d + (yCost w r ⋄ (w+w) ⋄ yCost w r + d)))

variable (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
variable {x : SkewBlock L} {h : CornerSA L}

lemma exp_control (h : CornerSA L) (hx : ‖x‖ ≤ 1) :
    Control (‖h‖ + ‖x‖) expCost x (fun y => ofMatrix (U (raw y)))
      (fun y => ofMatrix (U (raw y))) := by
  have ht := add_nonneg (norm_nonneg h) (norm_nonneg x)
  let A := (SkewBlock L).subtypeL
  have a : Control (‖h‖ + ‖x‖) 1 x A A := by
    refine ⟨ht,A.differentiableAt,A.differentiableAt,⟨hx,?_,?_⟩,fun w => ?_⟩
    · rw [map_zero,norm_zero]; exact zero_le_one
    · rw [map_zero,sub_zero,one_mul]; exact le_add_of_nonneg_left (norm_nonneg _)
    rw [A.hasFDerivAt.fderiv,A.hasFDerivAt.fderiv,one_mul]
    exact ⟨le_rfl,le_rfl,by rw [sub_self,norm_zero]; exact mul_nonneg (norm_nonneg _) ht⟩
  simp only [U_exp]
  exact a.comp (U15.expOp_bounds 1) hx (by
    change ‖A 0‖ ≤ 1
    rw [map_zero,norm_zero]; exact zero_le_one)

include base in
lemma x_control (x : SkewBlock L) (hw : 0 < C_W) (hm : modelBound m ≤ C_W)
    (hh : ‖h‖ ≤ 1) :
    Control (‖h‖ + ‖x‖) (C_W+C_W) x (fun _ => ofMatrix (L.Xmat s h.val))
      (fun _ => ofMatrix (L.Xmat s 0)) := by
  have d : ‖ofMatrix (L.Xmat s h.val) - ofMatrix (L.Xmat s 0)‖ ≤ C_W * ‖h‖ :=
    (X_diff L s h.val).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  have e := (X_bound base.base.input).trans hm
  refine Control.fixed x (by positivity) ⟨?_,e.trans (le_add_of_nonneg_left hw.le),?_⟩
  · exact (sub_le_iff_le_add.mp (norm_sub_norm_le _ (ofMatrix (L.Xmat s 0)))).trans (add_le_add
      (d.trans (mul_le_of_le_one_right hw.le hh)) e)
  exact d.trans (mul_le_mul (le_add_of_nonneg_right hw.le)
    (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _) (by positivity))

include base in
lemma w_control (hw : 0 < C_W) (hm : modelBound m ≤ C_W) (hh : ‖h‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) :
    Control (‖h‖ + ‖x‖) (wCost C_W) x
      (fun y => ofMatrix (Wmov fr L α β s (raw y) h.val))
      (fun y => ofMatrix (Wmov fr L α β s (raw y) 0)) := by
  have u := exp_control h hx
  have l := u.mm (Control.const x u.pos (p := ofMatrix _) (row_norm base.first))
  have b := u.mm (Control.const x u.pos (p := ofMatrix _) (row_norm base.second))
  have q := Control.const x u.pos (p := ofMatrix _) (Q_norm L)
  exact ((l.adj.mm (x_control base x hw hm hh)).mm b).rows (q.adj.mm b)

/-- 由 L19 的两个稳定性证书处理补单位的逆和核投影。 -/
lemma p_control {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z : E} {t : ℝ} {f g : E → Matrix (Out n) (Fin n) M}
    (w : Control t (wCost C_W) z (fun y => ofMatrix (f y)) (fun y => ofMatrix (g y)))
    (u : Stable fr L α β s C_R (f z)) (v : Stable fr L α β s C_R (g 0)) :
    Control t (pCost C_W C_R) z (fun y => ofMatrix (P_W L (f y)))
      (fun y => ofMatrix (P_W L (g y))) := by
  have i := Control.one (M := CStarMatrix (Out n) (Out n) M) z w.pos
  have j := Control.const z w.pos (p := ofMatrix _) (op_proj (unit_proj L (Out n)))
  have k := Control.const z w.pos (p := ofMatrix _) (op_proj (unit_proj L (Fin n)))
  have a := (w.mm w.adj).plus (i.sub j)
  have b := a.inv (b := (min (4*C_R^2)⁻¹ 1)⁻¹) ⟨u.unit,u.invBound⟩ ⟨v.unit,v.invBound⟩
  exact k.sub ((w.adj.mm (b.sub (i.sub j))).mm w)

include base in
lemma y_control (hw : 0 < C_W) (hm : modelBound m ≤ C_W) (hh : ‖h‖ ≤ 1)
    (hx : ‖x‖ ≤ 1) (u : Stable fr L α β s C_R (Wmov fr L α β s (raw x) h.val))
    (v : Stable fr L α β s C_R (Wmov fr L α β s (raw (0 : SkewBlock L)) 0)) :
    Control (‖h‖ + ‖x‖) (yCost C_W C_R) x
      (fun y => ofMatrix (Ymov fr L α β s (raw y) h.val))
      (fun y => ofMatrix (Ymov fr L α β s (raw y) 0)) := by
  have p := p_control (f := fun y => Wmov fr L α β s (raw y) h.val)
    (g := fun y => Wmov fr L α β s (raw y) 0) (w_control base hw hm hh hx) u v
  have j := p.transport (Q := ofMatrix (P₀ fr L)) (op_proj (P₀_piece fr L).proj) u.gap v.gap
  have b := (exp_control h hx).mm (Control.const x p.pos (p := ofMatrix _) (row_norm base.second))
  exact b.mm j

lemma col_bound {Y : Cols n 1 M} (e : ∀ i j, ‖Y i j‖ ≤ 1) :
    opNorm Y ≤ (Fintype.card (Idx n) : ℝ) := by
  refine (opNorm_le_sum _).trans ?_
  rw [Fin.sum_univ_one]
  exact (Finset.sum_le_sum (fun i _ => e i 0)).trans (by simp)

lemma solution_at (hw : 0 < C_W) (hm : modelBound m ≤ C_W) (hr : 0 < C_R)
    (hx : ‖x‖ < radiusΩ C_W C_R) (hh : ‖h‖ < radiusH C_W C_R)
    (p : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    SolutionData fr L α β s C_R (raw x) h.val :=
  on_ball p hw hm hr x.property hx h.property.1 h.property.2 hh

include base in
theorem eq_control (hw : 0 < C_W) (hm : modelBound m ≤ C_W) (hr : 0 < C_R)
    (hx : ‖x‖ < radiusΩ C_W C_R) (hh : ‖h‖ < radiusH C_W C_R) (hh' : ‖h‖ ≤ 1) :
    Control (‖h‖ + ‖x‖) (eqCost n C_W C_R) x (realEquations fr L α β s h)
      (realEquations fr L α β s 0) := by
  have hx' : ‖x‖ ≤ 1 := hx.le.trans (min_le_left ..)
  have r := radii_pos hw hr
  have u := (solution_at hw hm hr hx hh base).stability
  have v := (solution_at (x := 0) (h := 0) hw hm hr (by simpa using r.1)
    (by simpa using r.2) base).stability
  have a := exp_control h hx'
  have l := a.mm (Control.const x a.pos (p := ofMatrix _) (row_norm base.first))
  have b := a.mm (Control.const x a.pos (p := ofMatrix _) (row_norm base.second))
  have d := a.mm (Control.const x a.pos (p := ofMatrix _) (row_norm base.third))
  have y := y_control base hw hm hh' hx' u v
  have X := x_control base x hw hm hh'
  have p := Control.const x a.pos (p := ofMatrix (p_col L))
    (col_bound (Y := p_col L) (by
      intro i j
      simp only [p_col,Matrix.of_apply]
      split
      · exact proj_norm L.he
      · simp))
  have q := Control.const x a.pos (p := ofMatrix (L19.q_col L))
    (col_bound (Y := L19.q_col L) (by
      intro i j
      rw [L19.q_col_eq]
      split
      · exact proj_norm L.he
      · simp))
  have z := l.adj.mm (Control.const x a.pos (p := ofMatrix _) (Q_norm L))
  have z₁ := z.post (ContinuousLinearMap.pi (fun i : Fin (n-3) × Fin 2 => readCL L i.1 i.2))
    (fun A => (pi_norm_le_iff_of_nonneg (norm_nonneg A)).mpr fun i =>
      read_bound L (norm_entry (mat A) i.1 i.2))
  have z₂ := ((p.adj.mm (b.mm b.adj)).mm q).post (readCL L 0 0)
    (fun A => read_bound L (norm_entry (mat A) 0 0))
  have z₃ := ((l.adj.mm X).mm l).post (readBlock L id) (Control.readNorm L id)
  have z₄ := ((y.adj.mm X).mm y).post (readBlock L (fun i : SecondKeptDiag fr => i.val))
    (Control.readNorm L _)
  have z₅ := ((d.adj.mm X).mm d).post (readBlock L (fun i : ThirdKeptDiag => i.val))
    (Control.readNorm L _)
  exact z₁.pair (z₂.pair (z₃.pair (z₄.pair z₅)))

/-- 固定 h 时，整球上的导数取实际的 Fréchet 导数。 -/
structure Estimates (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (h : CornerSA L) (r B : ℝ) : Prop where
  residual : ‖realEquations fr L α β s h 0‖ ≤ B * ‖h‖
  diff : ∀ x ∈ closedBall (0 : SkewBlock L) r, HasFDerivAt (realEquations fr L α β s h)
    (fderiv ℝ (realEquations fr L α β s h) x) x
  gap : ∀ x ∈ closedBall (0 : SkewBlock L) r,
    ‖fderiv ℝ (realEquations fr L α β s h) x - fderiv ℝ (realEquations fr L α β s 0) 0‖ ≤
      B * (‖h‖ + ‖x‖)

include base in
theorem estimates (hw : 0 < C_W) (hm : modelBound m ≤ C_W) (hr : 0 < C_R)
    {r B : ℝ} (ho : r < radiusΩ C_W C_R) (hh : ‖h‖ < radiusH C_W C_R) (hh' : ‖h‖ ≤ 1)
    (hb : 1 ≤ B) (he : eqCost n C_W C_R ≤ B) : Estimates fr L α β s h r B := by
  have a := eq_control base hw hm hr (x := 0) (by simpa using (radii_pos hw hr).1) hh hh'
  have z : realEquations fr L α β s 0 0 = 0 := eqMap_zero base hr
  have e (y : SkewBlock L) (hy : y ∈ closedBall (0 : SkewBlock L) r) :=
    eq_control base hw hm hr (x := y) (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hy) ho) hh hh'
  refine ⟨?_,fun y hy => (e y hy).diff.hasFDerivAt,fun y hy => ?_⟩
  · simpa only [z,sub_zero,norm_zero,add_zero] using (a.val.mono a.pos he).gap
  have hp := zero_le_one.trans hb
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  refine ((e y hy).der w).gap.trans ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he (by positivity)) (norm_nonneg _)

/-- 同一对半径和同一个 B 适用于所有角、首坐标和基点。 -/
theorem uniform_estimates (m : DiagModel n) (hw : 0 < C_W) (hm : modelBound m ≤ C_W)
    (hr : 0 < C_R) :
    ∃ r₀ r_h B : ℝ, 0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧ 0 < r_h ∧ r_h < radiusH C_W C_R ∧
      1 ≤ B ∧ ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) {v : A}
        {F : RealFrame m} {a b l d i : ℝ}, MovingBase F K a b v l d C_W i C_R →
        ∀ h : CornerSA K, ‖h‖ ≤ r_h → Estimates F K a b v h r₀ B := by
  obtain ⟨p,q⟩ := radii_pos hw hr
  refine ⟨radiusΩ C_W C_R / 2, min 1 (radiusH C_W C_R / 2), max 1 (eqCost n C_W C_R),
    half_pos p, half_lt_self p, lt_min zero_lt_one (half_pos q),
    lt_of_le_of_lt (min_le_right ..) (half_lt_self q), le_max_left .., ?_⟩
  intro A inst K v F a b l d i c h hh
  exact estimates c hw hm hr (half_lt_self p) ((le_min_iff.mp hh).2.trans_lt (half_lt_self q))
    (le_min_iff.mp hh).1 (le_max_left ..) (le_max_right ..)

/-- 保留实际右逆的像、方程、位移及 L19 的全部几何数据。 -/
structure Solved (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
    (h : CornerSA L) (r C : ℝ) (x : SkewBlock L) : Prop where
  range : ∃ w, x = L26.R_full base w ∧ ‖w‖ ≤ 2 * ‖realEquations fr L α β s h 0‖
  zero : realEquations fr L α β s h x = 0
  bound : ‖x‖ ≤ C * ‖h‖
  small : opNorm (raw x) < r
  rotation : opNorm (U (raw x) - 1) ≤ Real.exp 1 * C * ‖h‖
  data : SolutionData fr L α β s C_R (raw x) h.val

variable {r C : ℝ} {base}

theorem Solved.eqMap_zero (a : Solved base h r C x) :
    eqMap fr L α β s (raw x) h.val = 0 := a.zero

theorem Solved.residual_bound (a : Solved base h r C x) :
    ‖x‖ ≤ 2 * ‖L26.R_full base‖ * ‖realEquations fr L α β s h 0‖ := by
  obtain ⟨w,hw,hb⟩ := a.range
  rw [hw]
  exact ((L26.R_full base).le_opNorm w).trans
    ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans (le_of_eq (by ring)))

theorem Solved.equations (a : Solved base h r C x) :
    Pi1mov fr L α (raw x) * L.Qb = 0 ∧
    (p_col L)ᴴ * Pi2mov fr L α β s (raw x) * L19.q_col L = 0 ∧
    Pi1mov fr L α (raw x) * L.Xmat s h.val * Pi1mov fr L α (raw x) = 0 ∧
    Pi2mov fr L α β s (raw x) * L.Xmat s h.val * Pi2mov fr L α β s (raw x) =
      Zmov fr L α β s (raw x) h.val * L.Xmat s h.val * Zmov fr L α β s (raw x) h.val ∧
    OnlyAt (Fin.last 4) (compX (Nmov fr L α β s (raw x)) (L.Xmat s h.val)) :=
  a.data.equations.mp a.zero

theorem Solved.isolation (a : Solved base h r C x) :
    Piece (Zmov fr L α β s (raw x) h.val) (Pi2mov fr L α β s (raw x)) ∧
    Zmov fr L α β s (raw x) h.val * L.Qb = 0 ∧
    Pi1mov fr L α (raw x) * L.Xmat s h.val * Zmov fr L α β s (raw x) h.val = 0 :=
  ⟨a.data.automatic.sub,a.data.automatic.exitQ,a.data.automatic.exitX⟩

/-- 选定参数后，进一步限制 h 即可任意缩小位移半径，位移系数 C 保持不变。 -/
theorem Solved.tighten {ε : ℝ} (a : Solved base h r C x) (hc : 0 < C)
    (hh : ‖h‖ < ε / C) : Solved base h ε C x :=
  { a with small := a.bound.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ hc).mp hh) }

/-- 固定 α, β 后，先选常数，再量化代数、基点、迹和误差。
在半径 r₀/2 上用 U14，从而得到严格的 r₀ 界。 -/
theorem fixed_params (fr : RealFrame m) (ha : CondA fr) (hs : L24.Small fr α β)
    (hl : L26.WLower fr α β) (hw : 0 < C_W) (hm : modelBound m ≤ C_W) (hr : 0 < C_R) :
    ∃ r₀ c C : ℝ, 0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧ 0 < c ∧ c < radiusH C_W C_R ∧
      0 < C ∧ ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) {v : A} {l d i : ℝ}
        (p : MovingBase fr K α β v l d C_W i C_R), CornerTrace K →
        ∀ h : CornerSA K, ‖h‖ < c → ∃ x : SkewBlock K, Solved p h r₀ C x := by
  obtain ⟨r₀,r_h,B,ho,ho',hh,hh',hb,E⟩ := uniform_estimates.{u} m hw hm hr
  obtain ⟨D,_,H⟩ := L26.uniform_bounds.{u} fr α β hs hl
  let R := max 1 D
  have hR : 1 ≤ R := le_max_left ..
  have hB := zero_lt_one.trans_le hb
  have hR' := zero_lt_one.trans_le hR
  have h₀ := half_pos ho
  refine ⟨r₀,min r_h (U14.uniformDelta B R (r₀/2)),2 * B * R,ho,ho',
    lt_min hh (U14.uniformDelta_pos hb hR h₀), (min_le_left ..).trans_lt hh',
    by positivity,?_⟩
  intro A inst K v l d i p t h hsmall
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hsmall
  have e := E K p h h₁.le
  have b : ‖L26.R_full p‖ ≤ R := (H K p).2.trans (le_max_right ..)
  letI := target_complete fr K
  have sub := Metric.closedBall_subset_closedBall (x := (0 : SkewBlock K)) (half_lt_self ho).le
  obtain ⟨w,hw',x,hx,hz,hres,hbound,hfinal⟩ :=
    U14.small_residual_uniform hb hR h₀ (norm_nonneg h) h₂.le
      (realEquations fr K α β v h) (fderiv ℝ (realEquations fr K α β v 0) 0)
      (L26.R_full p) (fderiv ℝ (realEquations fr K α β v h))
      (L26.R_full_comp p ha hs hl t) b e.residual
      (fun y hy => e.diff y (sub hy)) (fun y hy => e.gap y (sub hy))
  have bound := hbound.trans hfinal
  have small : ‖x‖ < r₀ := by
    rw [hx]
    exact ((L26.R_full p).le_opNorm w).trans_lt
      ((mul_le_mul b (mem_closedBall_zero_iff.mp hw') (norm_nonneg _) hR'.le).trans_lt
      ((U14.uniformRadius_bounds hb hR).1.trans_lt (half_lt_self ho)))
  have hx' : ‖x‖ < radiusΩ C_W C_R := small.trans ho'
  refine ⟨x,⟨w,hx,hres⟩,hz,bound,small,?_,solution_at hw hm hr hx' (h₁.trans hh') p⟩
  rw [mul_assoc]
  exact (U_bound (Ω := raw x) (hx'.le.trans (min_le_left ..))).trans
    (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le)

/-- §7.13. 先固定小参数和统一常数，再取任意模型、输入和角迹。
y 只用于给出 L18 的输入证书，取 y = 0 即可。 -/
theorem result (fr : RealFrame m) (good : FrameGood fr) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ →
      L24.Small fr α β ∧ L26.WLower fr α β ∧
      ∃ c₀ C₀ C_W C_inv C_R r₀ c C : ℝ, ScalarBase fr α β c₀ C₀ ∧
        0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧ modelBound m ≤ C_W ∧
        0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧ 0 < c ∧ c < radiusH C_W C_R ∧ 0 < C ∧
        ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (v y : A), K.Input v y →
          ∃ p : MovingBase fr K α β v c₀ C₀ C_W C_inv C_R, CornerTrace K →
            ∀ h : CornerSA K, ‖h‖ < c → ∃ x : SkewBlock K, Solved p h r₀ C x := by
  obtain ⟨δ,hδ,hδ',H⟩ := L26.small_params_exists.{u} fr good.condB
  refine ⟨δ,hδ,hδ',?_⟩
  intro a b ha ha' hb hb'
  obtain ⟨hs,hl,l,d,w,i,r,hbase,h₁,h₂,hw,hi,hr,F⟩ := H a b ha ha' hb hb'
  have hw' := hw.trans_le (le_max_left w (modelBound m))
  obtain ⟨r₀,c,C,ho,ho',hc,hc',hC,G⟩ :=
    fixed_params.{u} fr good.condA hs hl hw' (le_max_right ..) hr
  refine ⟨hs,hl,l,d,_,i,r,r₀,c,C,hbase,h₁,h₂,hw',hi,hr,le_max_right ..,ho,ho',hc,hc',hC,?_⟩
  intro A inst K v y hy
  have p := enlarge (F K v y hy) (le_max_left w (modelBound m))
  exact ⟨p,G K p⟩

/-- 正迹角的因子版本。仅在构造 CornerTrace 时调用 L21 的 T01 包装。 -/
theorem result_II1 (fr : RealFrame m) (good : FrameGood fr) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ →
      L24.Small fr α β ∧ L26.WLower fr α β ∧
      ∃ c₀ C₀ C_W C_inv C_R r₀ c C : ℝ, ScalarBase fr α β c₀ C₀ ∧
        0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧ modelBound m ≤ C_W ∧
        0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧ 0 < c ∧ c < radiusH C_W C_R ∧ 0 < C ∧
        ∀ {A : Type u} [CStarAlgebra A] [WStarAlgebra A] (K : LocalModel m A) (v y : A), K.Input v y →
          ∃ p : MovingBase fr K α β v c₀ C₀ C_W C_inv C_R,
            ∀ factor : II1 A, 0 < factor.tr K.e →
            ∀ h : CornerSA K, ‖h‖ < c → ∃ x : SkewBlock K, Solved p h r₀ C x := by
  obtain ⟨δ,hδ,hδ',H⟩ := result.{u} fr good
  refine ⟨δ,hδ,hδ',?_⟩
  intro a b ha ha' hb hb'
  obtain ⟨hs,hl,l,d,w,i,r,r₀,c,C,hbase,h₁,h₂,hw,hi,hr,hm,ho,ho',hc,hc',hC,F⟩ :=
    H a b ha ha' hb hb'
  refine ⟨hs,hl,l,d,w,i,r,r₀,c,C,hbase,h₁,h₂,hw,hi,hr,hm,ho,ho',hc,hc',hC,?_⟩
  intro A inst instW K v y hy
  obtain ⟨p,G⟩ := F K v y hy
  exact ⟨p,fun factor he => G (CornerTrace.ofII1 factor he)⟩

end
end Compression.Work.L27
