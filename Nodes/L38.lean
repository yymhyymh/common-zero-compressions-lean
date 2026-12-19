import Approved
import Nodes.L37
import Nodes.L30
import Nodes.U15

open Compression Compression.Book Compression.Library
open CStarMatrix (ofMatrix)
namespace Compression.Work.L38

open U37 (spow)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {M : Type*} [CStarAlgebra M] {m n s₀ : ℕ}
variable {e P R S T z : M} {c₀ κ K₂ : ℝ} {W : Fin m → M}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-! §9.8. Use the rectangular C*-matrix norm even when the index type is empty. -/

def ColCorner (e : M) (m : ℕ) : Submodule ℂ (CStarMatrix (Fin m) (Fin 1) M) where
  carrier := {Y | ∀ i, InCorner e (Y i 0)}
  zero_mem' := by intro i; change InCorner e (0 : M); simp [InCorner]
  add_mem' := by
    intro X Y hX hY i
    change InCorner e (X i 0 + Y i 0)
    simp only [InCorner, mul_add, add_mul, (hX i).1, (hX i).2, (hY i).1, (hY i).2, and_self]
  smul_mem' := by
    intro c X hX i
    change InCorner e (c • X i 0)
    simp only [InCorner, mul_smul_comm, smul_mul_assoc, (hX i).1, (hX i).2, and_self]

private theorem entry_cont (i : Fin m) :
    Continuous (fun Y : CStarMatrix (Fin m) (Fin 1) M => Y i 0) :=
  (continuous_apply 0).comp ((continuous_apply i).comp CStarMatrix.ofMatrixL.symm.continuous)

theorem col_closed (e : M) (m : ℕ) : IsClosed (ColCorner e m : Set (CStarMatrix (Fin m) (Fin 1) M)) := by
  change IsClosed {Y : CStarMatrix (Fin m) (Fin 1) M | ∀ i, InCorner e (Y i 0)}
  rw [Set.setOf_forall]
  apply isClosed_iInter
  intro i
  have h := entry_cont (M := M) i
  exact (isClosed_eq (continuous_const.mul h) h).inter (isClosed_eq (h.mul continuous_const) h)

theorem col_complete (e : M) (m : ℕ) : CompleteSpace (ColCorner e m) :=
  (col_closed e m).completeSpace_coe

attribute [local instance] col_complete

theorem col_norm (y : ColCorner e m) :
    ‖y‖ = ‖ofMatrix (L37.colMat fun i => y.val i 0)‖ := by
  change ‖y.val‖ = _
  congr 1
  apply CStarMatrix.ext
  intro i j
  rw [Subsingleton.elim j 0]
  rfl

theorem col_bound (y : Fin m → M) {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, ‖y i‖ ≤ B) :
    ‖ofMatrix (L37.colMat y)‖ ≤ √(m : ℝ) * B := by
  refine (L37.col_bound y).trans ?_
  calc
    _ ≤ √(∑ _i : Fin m, B ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (h i) 2)
    _ = _ := by simp [Real.sqrt_mul (Nat.cast_nonneg m), Real.sqrt_sq hb]

theorem col_norm_le (y : ColCorner e m) {B : ℝ} (hb : 0 ≤ B) (h : ∀ i, ‖y.val i 0‖ ≤ B) :
    ‖y‖ ≤ √(m : ℝ) * B := (col_norm y).trans_le (col_bound _ hb h)

def R0_map (e : M) (W : Fin m → M) (c₀ : ℝ) : ColCorner e m →L[ℂ] M where
  toFun y := L37.R₀ e W c₀ (fun i => y.val i 0)
  map_add' x y := map_add (L37.R₀ e W c₀) (fun i => x.val i 0) (fun i => y.val i 0)
  map_smul' c y := map_smul (L37.R₀ e W c₀) c (fun i => y.val i 0)
  cont := (L37.R₀ e W c₀).continuous.comp
    (continuous_pi fun i => (entry_cont i).comp continuous_subtype_val)

theorem R0_norm (h : L37.GramInverse e W c₀) : ‖R0_map e W c₀‖ ≤ 1 / √c₀ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  rw [col_norm y]
  exact h.bound _

theorem R0_rect (h : L37.GramInverse e W c₀) (hp : ∀ i, P * W i = W i) (y : ColCorner e m) :
    P * R0_map e W c₀ y = R0_map e W c₀ y ∧ R0_map e W c₀ y * e = R0_map e W c₀ y :=
  ⟨h.range P hp (fun i => y.val i 0), h.source (fun i => y.val i 0) y.property⟩

theorem R0_right (h : L37.GramInverse e W c₀) (y : ColCorner e m) (i : Fin m) :
    star (W i) * R0_map e W c₀ y = y.val i 0 :=
  congrFun (h.right_inv (fun j => y.val j 0) y.property) i


/-! L29 interface. S denotes the power variable (usually star T * T).
All coefficients are fixed before the argument z is supplied. -/

structure AffineCols (n : ℕ) (R S T e : M) where
  p : M
  q : M
  p_norm : ‖p‖ ≤ 1
  q_norm : ‖q‖ ≤ 1
  pe : p * e = p
  qe : q * e = q
  R_norm : ‖R‖ ≤ 1
  S_norm : ‖S‖ ≤ 1
  T_norm : ‖T‖ ≤ 1
  SR : S * R = S
  u : Fin 5 → M
  v : Fin 5 → M
  c : Fin n → Fin 5 → M
  a : Fin n → Fin 5 → M
  u_mem : ∀ i, InCorner e (u i)
  v_mem : ∀ i, InCorner e (v i)
  c_mem : ∀ t i, InCorner e (c t i)
  a_mem : ∀ t i, InCorner e (a t i)
  c0 : Fin n → Fin 5 → ℝ
  a0 : Fin n → Fin 5 → ℝ

private theorem mul_bound {x y : M} {b d : ℝ} (hx : ‖x‖ ≤ b) (hy : ‖y‖ ≤ d) :
    ‖x * y‖ ≤ b * d :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem isometry_norm (he : Projection e) (hz : star z * z = e) : ‖z‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := z)
  rw [hz] at h
  nlinarith [L19.proj_norm he]

theorem isometry_src (he : Projection e) (hz : star z * z = e) : z * e = z := by
  apply sub_eq_zero.mp
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  simp only [star_sub, star_mul, he.sa, sub_mul, mul_sub, ← mul_assoc,
    mul_assoc e (star z) z, hz, he.sq, sub_self, zero_mul]

namespace AffineCols

variable (F : AffineCols n R S T e)

structure Close (κ : ℝ) : Prop where
  nonneg : 0 ≤ κ
  u_le : ∀ i, ‖F.u i‖ ≤ κ
  v_le : ∀ i, ‖F.v i‖ ≤ κ
  c_le : ∀ t i, ‖F.c t i - F.c0 t i • e‖ ≤ κ
  a_le : ∀ t i, ‖F.a t i - F.a0 t i • e‖ ≤ κ

include F in
theorem spow_succ (j : ℕ) : spow R S (j + 1) = S ^ (j + 1) := by
  induction j with
  | zero => simp [spow, F.SR]
  | succ j ih => rw [spow, ih, ← pow_succ']

include F in
theorem spow_norm (j : ℕ) : ‖spow R S j‖ ≤ 1 := by
  induction j with
  | zero => exact F.R_norm
  | succ j ih => exact (norm_mul_le _ _).trans (mul_le_one₀ F.S_norm (norm_nonneg _) ih)

def constCol (i : Fin 5) := F.p * F.u i + F.q * F.v i

/-- The map is complex linear. Coefficients stay on the right in both summands. -/
def linCol (i : Fin 5) : M →L[ℂ] M where
  toFun z := ∑ t : Fin n, (spow R S t.val * z * F.c t i +
    T * spow R S t.val * z * F.a t i)
  map_add' := by intros; simp only [mul_add, add_mul, add_add_add_comm,
    Finset.sum_add_distrib]
  map_smul' := by intros; simp [mul_smul_comm, smul_mul_assoc, Finset.smul_sum, smul_add]
  cont := by fun_prop

theorem linCol_apply (i : Fin 5) (z : M) :
    F.linCol i z = ∑ t : Fin n, (spow R S t.val * z * F.c t i +
      T * spow R S t.val * z * F.a t i) := rfl

def refOp (i : Fin 5) := ∑ t : Fin n, (F.c0 t i • spow R S t.val +
    F.a0 t i • (T * spow R S t.val))

def fullCol (i : Fin 5) (z : M) := F.constCol i + F.linCol i z

theorem const_src (i : Fin 5) : F.constCol i * e = F.constCol i := by
  rw [constCol, add_mul, mul_assoc, mul_assoc F.q, (F.u_mem i).2, (F.v_mem i).2]

theorem lin_src (i : Fin 5) (z : M) : F.linCol i z * e = F.linCol i z := by
  rw [linCol_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  rw [add_mul, mul_assoc _ (F.c t i), mul_assoc _ (F.a t i), (F.c_mem t i).2, (F.a_mem t i).2]

theorem full_src (i : Fin 5) (z : M) : F.fullCol i z * e = F.fullCol i z := by
  rw [fullCol, add_mul, const_src, lin_src]

variable {F}

theorem const_bound (h : F.Close κ) (i : Fin 5) : ‖F.constCol i‖ ≤ 2 * κ := by
  refine (norm_add_le _ _).trans ?_
  simpa only [one_mul, two_mul] using
    add_le_add (mul_bound F.p_norm (h.u_le i)) (mul_bound F.q_norm (h.v_le i))

private theorem term_bound {x b : M} {r : ℝ} (hx : ‖x‖ ≤ 1)
    (hb : ‖b - r • e‖ ≤ κ) (hz : z * e = z) :
    ‖x * z * b - (r • x) * z‖ ≤ κ * ‖z‖ := by
  rw [show x * z * b - (r • x) * z = x * z * (b - r • e) by
    rw [mul_sub, mul_smul_comm, mul_assoc x z e, hz, smul_mul_assoc]]
  simpa only [one_mul, mul_comm ‖z‖] using mul_bound (mul_bound hx (le_refl ‖z‖)) hb

theorem lin_bound (h : F.Close κ) (i : Fin 5) (hz : z * e = z) :
    ‖F.linCol i z - F.refOp i * z‖ ≤ 2 * (n : ℝ) * κ * ‖z‖ := by
  rw [linCol_apply, refOp, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t : Fin n, (κ * ‖z‖ + κ * ‖z‖) := by
      apply Finset.sum_le_sum
      intro t _
      rw [add_mul, add_sub_add_comm]
      have hs := F.spow_norm t.val
      have ht := (mul_bound F.T_norm hs).trans_eq (one_mul 1)
      exact (norm_add_le _ _).trans (add_le_add (term_bound hs (h.c_le t i) hz)
        (term_bound ht (h.a_le t i) hz))
    _ = _ := by simp; ring

theorem full_bound (h : F.Close κ) (i : Fin 5) (hz : z * e = z) (hn : ‖z‖ ≤ 1) :
    ‖F.fullCol i z - F.refOp i * z‖ ≤ (2 * (n : ℝ) + 2) * κ := by
  rw [fullCol, add_sub_assoc]
  have hk := h.nonneg
  refine (norm_add_le _ _).trans ((add_le_add (const_bound h i) ((lin_bound h i hz).trans
    (mul_le_of_le_one_right (by positivity) hn))).trans_eq ?_)
  ring

theorem left_bound (h : F.Close κ) (he : Projection e) (hz : star z * z = e) (i : Fin 5) :
    ‖F.fullCol i z - F.refOp i * z‖ ≤ (2 * (n : ℝ) + 2) * κ :=
  full_bound h i (isometry_src he hz) (isometry_norm he hz)

end AffineCols


/-! §9.9. The two contributions are the cost of replacing the left column
and the cost of replacing the right linear part, in this order. -/

def bErr (n : ℕ) (K₂ κ : ℝ) : ℝ :=
  (2 * (n : ℝ) + 2) * κ * K₂ * (K₂ + 2 * (n : ℝ) * κ) + 2 * (n : ℝ) * K₂ ^ 2 * κ

theorem bErr_nonneg (n : ℕ) (hK : 1 ≤ K₂) (hk : 0 ≤ κ) : 0 ≤ bErr n K₂ κ := by
  have : 0 ≤ K₂ := zero_le_one.trans hK
  unfold bErr
  positivity

/-- Choose the tolerance before choosing either set of actual coefficients. -/
theorem kappa_threshold (n s₀ : ℕ) {K₂ c₀ tol : ℝ} (_hK : 1 ≤ K₂) (_hc : 0 < c₀)
    (ht : 0 < tol) : ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ κ : ℝ, 0 ≤ κ → κ ≤ κ₀ →
      √(25 * (s₀ : ℝ)) * bErr n K₂ κ / √c₀ ≤ 1 / 2 ∧
      4 * √(25 * (s₀ : ℝ)) * K₂ * κ / √c₀ ≤ tol := by
  let f (x : ℝ) := √(25 * (s₀ : ℝ)) * bErr n K₂ x / √c₀
  let g (x : ℝ) := 4 * √(25 * (s₀ : ℝ)) * K₂ * x / √c₀
  have hf : Continuous f := by unfold f bErr; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have ho : IsOpen {x | f x < 1 / 2 ∧ g x < tol} :=
    (isOpen_lt hf continuous_const).inter (isOpen_lt hg continuous_const)
  have h₀ : f 0 < 1 / 2 ∧ g 0 < tol := by simp [f, g, bErr, ht]
  obtain ⟨δ, hd, hδ⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds h₀)
  refine ⟨δ / 2, half_pos hd, fun x hx hle => ?_⟩
  have h : f x < 1 / 2 ∧ g x < tol := hδ (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx]
    exact hle.trans_lt (half_lt_self hd))
  exact ⟨h.1.le, h.2.le⟩

/-- Data determining (9.5), independent of the Gram certificate and all bounds. -/
structure CrossData (n s₀ : ℕ) (R S T e : M) where
  right : AffineCols n R S T e
  D : Fin 5 → M
  Tcr : Fin s₀ → M
  proj : Projection e
  D_src : ∀ j, D j * e = D j

namespace CrossData

variable (d : CrossData n s₀ R S T e)

private theorem corner (a : Fin s₀) (j : Fin 5) {x : M} (hx : x * e = x) :
    InCorner e (star (d.D j) * star (d.Tcr a) * x) := by
  have h : e * star (d.D j) = star (d.D j) := by
    simpa only [star_mul, d.proj.sa] using congrArg star (d.D_src j)
  exact ⟨by rw [← mul_assoc, ← mul_assoc, h], by rw [mul_assoc, hx]⟩

private def entry (l : L30.TripleIdx s₀) : M →L[ℂ] M where
  toFun z := star (d.D l.2.2) * star (d.Tcr l.1) * d.right.linCol l.2.1 z
  map_add' := by intros; rw [map_add, mul_add]
  map_smul' := by intros; rw [map_smul, mul_smul_comm]; rfl
  cont := by fun_prop

/-- Actual operator on all of M. Its right inverse will take values in P M e. -/
def A_map : M →L[ℂ] ColCorner e (25 * s₀) where
  toFun z := ⟨ofMatrix (L37.colMat fun l => d.entry ((L30.flattenEquiv s₀).symm l) z),
    fun _ => d.corner _ _ (d.right.lin_src _ z)⟩
  map_add' x y := Subtype.ext (CStarMatrix.ext fun l _ =>
    map_add (d.entry ((L30.flattenEquiv s₀).symm l)) x y)
  map_smul' c x := Subtype.ext (CStarMatrix.ext fun l _ =>
    map_smul (d.entry ((L30.flattenEquiv s₀).symm l)) c x)
  cont := (CStarMatrix.ofMatrixL.continuous.comp
    (continuous_pi fun l => continuous_pi fun _ =>
      (d.entry ((L30.flattenEquiv s₀).symm l)).continuous)).subtype_mk _

theorem A_apply (z : M) (a : Fin s₀) (i j : Fin 5) :
    (d.A_map z).val (L30.flattenEquiv s₀ (a,i,j)) 0 =
      star (d.D j) * star (d.Tcr a) * d.right.linCol i z := by
  change d.entry ((L30.flattenEquiv s₀).symm (L30.flattenEquiv s₀ (a,i,j))) z = _
  rw [Equiv.symm_apply_apply]
  rfl

def rhs : ColCorner e (25 * s₀) :=
  ⟨ofMatrix (L37.colMat fun l =>
    let t := (L30.flattenEquiv s₀).symm l;
    -(star (d.D t.2.2) * star (d.Tcr t.1) * d.right.constCol t.2.1)), by
      intro l
      let t := (L30.flattenEquiv s₀).symm l
      have h := d.corner t.1 t.2.2 (d.right.const_src t.2.1)
      change InCorner e (-(star (d.D t.2.2) * star (d.Tcr t.1) * d.right.constCol t.2.1))
      exact ⟨by rw [mul_neg, h.1], by rw [neg_mul, h.2]⟩⟩

theorem rhs_apply (a : Fin s₀) (i j : Fin 5) :
    d.rhs.val (L30.flattenEquiv s₀ (a,i,j)) 0 =
      -(star (d.D j) * star (d.Tcr a) * d.right.constCol i) := by
  let f (t : L30.TripleIdx s₀) := -(star (d.D t.2.2) * star (d.Tcr t.1) * d.right.constCol t.2.1)
  exact congrArg f ((L30.flattenEquiv s₀).symm_apply_apply (a,i,j))

/-- Reference rectangles in exactly the order of L30. -/
def rects (B : Fin 5 → M) (l : Fin (25 * s₀)) : M :=
  L30.U_rect d.Tcr B d.right.refOp ((L30.flattenEquiv s₀).symm l)

theorem reference_identity {B : Fin 5 → M} {z_l : M} {W : Fin (25 * s₀) → M}
    (hp : Projection P) (hw : ∀ l, W l = P * d.rects B l * z_l)
    (hz : P * z = z) (a : Fin s₀) (i j : Fin 5) :
    star (W (L30.flattenEquiv s₀ (a,i,j))) * z =
      star z_l * star (B j) * star (d.Tcr a) * (d.right.refOp i * z) := by
  simp only [hw, rects, Equiv.symm_apply_apply, L30.U_rect, star_mul, star_star,
    hp.sa, mul_assoc, hz]

/-- Bounds for the realized left columns and the still variable right columns.
The reference family has an independent range condition for L37.R₀. -/
structure Comparison (P : M) (W : Fin (25 * s₀) → M) (K₂ κ : ℝ) where
  z_l : M
  B : Fin 5 → M
  z_norm : ‖z_l‖ ≤ 1
  D_norm : ∀ j, ‖d.D j‖ ≤ 1
  D_err : ∀ j, ‖d.D j - B j * z_l‖ ≤ (2 * (n : ℝ) + 2) * κ
  close : d.right.Close κ
  one_le : 1 ≤ K₂
  left_le : ∀ j, ‖B j‖ ≤ K₂
  right_le : ∀ i, ‖d.right.refOp i‖ ≤ K₂
  cross_le : ∀ a, ‖d.Tcr a‖ ≤ K₂
  range : ∀ l, P * W l = W l
  reference : ∀ z, P * z = z → ∀ a i j, star (W (L30.flattenEquiv s₀ (a,i,j))) * z =
    star z_l * star (B j) * star (d.Tcr a) * (d.right.refOp i * z)


variable {d : CrossData n s₀ R S T e} {W : Fin (25 * s₀) → M}

private theorem star_le {x : M} {b : ℝ} (h : ‖x‖ ≤ b) : ‖star x‖ ≤ b := by
  rwa [norm_star]

theorem rhs_entry_bound (h : d.Comparison P W K₂ κ) (l : Fin (25 * s₀)) :
    ‖d.rhs.val l 0‖ ≤ 2 * K₂ * κ := by
  obtain ⟨⟨a,i,j⟩, rfl⟩ := (L30.flattenEquiv s₀).surjective l
  rw [rhs_apply, norm_neg]
  exact (mul_bound (mul_bound (star_le (h.D_norm j)) (star_le (h.cross_le a)))
    (AffineCols.const_bound h.close i)).trans_eq (by ring)

theorem rhs_bound (h : d.Comparison P W K₂ κ) :
    ‖d.rhs‖ ≤ 2 * √(25 * (s₀ : ℝ)) * K₂ * κ := by
  have hk := h.close.nonneg
  have hK := zero_le_one.trans h.one_le
  refine (col_norm_le _ (by positivity) (rhs_entry_bound h)).trans_eq ?_
  push_cast
  ring

theorem entry_bound (h : d.Comparison P W K₂ κ) (hp : P * z = z) (he : z * e = z)
    (l : Fin (25 * s₀)) :
    ‖(d.A_map z).val l 0 - star (W l) * z‖ ≤ bErr n K₂ κ * ‖z‖ := by
  obtain ⟨⟨a,i,j⟩, rfl⟩ := (L30.flattenEquiv s₀).surjective l
  rw [A_apply, h.reference z hp, ← star_mul (h.B j) h.z_l]
  have hr := AffineCols.lin_bound h.close i he
  have hl : ‖d.right.linCol i z‖ ≤ (K₂ + 2 * (n : ℝ) * κ) * ‖z‖ := by
    calc
      _ ≤ ‖d.right.linCol i z - d.right.refOp i * z‖ + ‖d.right.refOp i * z‖ :=
        by simpa only [sub_add_cancel] using
          norm_add_le (d.right.linCol i z - d.right.refOp i * z) (d.right.refOp i * z)
      _ ≤ _ := (add_le_add hr (mul_bound (h.right_le i) (le_refl ‖z‖))).trans_eq (by ring)
  have hb := (mul_bound (h.left_le j) h.z_norm).trans_eq (mul_one _)
  have hc := star_le (h.cross_le a)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (star (h.B j * h.z_l) * star (d.Tcr a) * d.right.linCol i z) _).trans ?_
  rw [← sub_mul, ← sub_mul, ← star_sub, ← mul_sub]
  refine (add_le_add (mul_bound (mul_bound (star_le (h.D_err j)) hc) hl)
    (mul_bound (mul_bound (star_le hb) hc) hr)).trans_eq ?_
  unfold bErr
  ring

theorem comp_bound (h : d.Comparison P W K₂ κ) (g : L37.GramInverse e W c₀) :
    ‖d.A_map.comp (R0_map e W c₀) - ContinuousLinearMap.id ℂ (ColCorner e (25 * s₀))‖ ≤
      √(25 * (s₀ : ℝ)) * bErr n K₂ κ / √c₀ := by
  have hb := bErr_nonneg n h.one_le h.close.nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  let z := R0_map e W c₀ y
  obtain ⟨hp, he⟩ := R0_rect g h.range y
  have hz : ‖z‖ ≤ 1 / √c₀ * ‖y‖ :=
    ((R0_map e W c₀).le_opNorm y).trans
      (mul_le_mul_of_nonneg_right (R0_norm g) (norm_nonneg _))
  have hentry (l : Fin (25 * s₀)) : ‖(d.A_map z - y).val l 0‖ ≤ bErr n K₂ κ * ‖z‖ := by
    change ‖(d.A_map z).val l 0 - y.val l 0‖ ≤ _
    rw [← R0_right g y l]
    exact entry_bound h hp he l
  refine (col_norm_le _ (by positivity) hentry).trans ?_
  push_cast
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz hb)
    (Real.sqrt_nonneg _)).trans_eq ?_
  ring

end CrossData


/-- Geometric inversion also covers the zero space. Only the upper bound on
the norm of the identity is used. -/
theorem inverse_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (h : ‖A - ContinuousLinearMap.id ℂ E‖ ≤ 1 / 2) :
    A.comp (Ring.inverse A) = 1 ∧ (Ring.inverse A).comp A = 1 ∧ ‖Ring.inverse A‖ ≤ 2 := by
  have ha : ‖1 - A‖ ≤ 1 / 2 := by rw [norm_sub_rev]; exact h
  have ht : ‖1 - A‖ < 1 := ha.trans_lt (by norm_num)
  have hu := U15.geometric_inverse ht
  rw [sub_sub_cancel] at hu
  refine ⟨Ring.mul_inverse_cancel _ hu.1, Ring.inverse_mul_cancel _ hu.1, ?_⟩
  rw [hu.2]
  have ho : ‖(1 : E →L[ℂ] E)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hi := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 - 1/2)
    (sub_le_sub_left ha 1)
  rw [one_div, one_div] at hi
  exact (tsum_geometric_le_of_norm_lt_one (1 - A) ht).trans (by linarith)

open CrossData

variable {d : CrossData n s₀ R S T e} {W : Fin (25 * s₀) → M}

def R_actual (d : CrossData n s₀ R S T e) (W : Fin (25 * s₀) → M) (c₀ : ℝ) :
    ColCorner e (25 * s₀) →L[ℂ] M :=
  (R0_map e W c₀).comp (Ring.inverse (d.A_map.comp (R0_map e W c₀)))

theorem actual_rect (h : d.Comparison P W K₂ κ) (g : L37.GramInverse e W c₀)
    (y : ColCorner e (25 * s₀)) :
    P * R_actual d W c₀ y = R_actual d W c₀ y ∧ R_actual d W c₀ y * e = R_actual d W c₀ y :=
  R0_rect g h.range (Ring.inverse (d.A_map.comp (R0_map e W c₀)) y)

theorem actual_inverse (h : d.Comparison P W K₂ κ) (g : L37.GramInverse e W c₀)
    (small : √(25 * (s₀ : ℝ)) * bErr n K₂ κ / √c₀ ≤ 1 / 2) :
    (∀ y, d.A_map (R_actual d W c₀ y) = y) ∧ ‖R_actual d W c₀‖ ≤ 2 / √c₀ := by
  have hi := inverse_half _ ((comp_bound h g).trans small)
  constructor
  · intro y
    exact DFunLike.congr_fun hi.1 y
  · unfold R_actual
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_mul (R0_norm g) hi.2.2 (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Output for L39. The two equations use the same coefficients as the operator.
No isometry condition on the particular solution is imposed. -/
structure SmallParticular (d : CrossData n s₀ R S T e) (P : M) (K₂ κ c₀ : ℝ) where
  rightInv : ColCorner e (25 * s₀) →L[ℂ] M
  rightInv_rect : ∀ y, P * rightInv y = rightInv y ∧ rightInv y * e = rightInv y
  rightInv_apply : ∀ y, d.A_map (rightInv y) = y
  rightInv_norm : ‖rightInv‖ ≤ 2 / √c₀
  z_c : M
  z_eq : z_c = rightInv d.rhs
  rect : P * z_c = z_c ∧ z_c * e = z_c
  equation : ∀ a i j, star (d.D j) * star (d.Tcr a) *
    (d.right.constCol i + d.right.linCol i z_c) = 0
  adjoint : ∀ a i j, star (d.right.constCol i + d.right.linCol i z_c) * d.Tcr a * d.D j = 0
  bound : ‖z_c‖ ≤ 4 * √(25 * (s₀ : ℝ)) * K₂ * κ / √c₀

theorem equation_of_rhs (hz : d.A_map z = d.rhs) (a : Fin s₀) (i j : Fin 5) :
    star (d.D j) * star (d.Tcr a) * (d.right.constCol i + d.right.linCol i z) = 0 := by
  have eq := congrArg (fun y : ColCorner e (25 * s₀) =>
    y.val (L30.flattenEquiv s₀ (a,i,j)) 0) hz
  dsimp only at eq
  rw [A_apply, rhs_apply] at eq
  rw [mul_add, eq, add_neg_cancel]

/-- The concrete solution uses R₀ composed with the inverse on the column space. -/
def particular (h : d.Comparison P W K₂ κ) (g : L37.GramInverse e W c₀)
    (small : √(25 * (s₀ : ℝ)) * bErr n K₂ κ / √c₀ ≤ 1 / 2) :
    SmallParticular d P K₂ κ c₀ := by
  have hi := actual_inverse h g small
  have eq := equation_of_rhs (hi.1 d.rhs)
  refine ⟨R_actual d W c₀, actual_rect h g, hi.1, hi.2, R_actual d W c₀ d.rhs,
    rfl, actual_rect h g d.rhs, eq, ?_, ?_⟩
  · intro a i j
    simpa only [star_mul, star_star, star_zero, mul_assoc] using congrArg star (eq a i j)
  · refine ((R_actual d W c₀).le_opNorm d.rhs).trans ?_
    exact (mul_le_mul hi.2 (rhs_bound h) (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem result (h : d.Comparison P W K₂ κ) (g : L37.GramInverse e W c₀)
    (small : √(25 * (s₀ : ℝ)) * bErr n K₂ κ / √c₀ ≤ 1 / 2) :
    Nonempty (SmallParticular d P K₂ κ c₀) :=
  ⟨particular h g small⟩


theorem SmallParticular.eq95 (p : SmallParticular d P K₂ κ c₀) (a : Fin s₀) (i j : Fin 5) :
    star (d.D j) * star (d.Tcr a) * d.right.linCol i p.z_c =
      -(star (d.D j) * star (d.Tcr a) * d.right.constCol i) := by
  rw [← d.A_apply, p.z_eq, p.rightInv_apply, d.rhs_apply]

/-- Direct L37 interface. L29 supplies the two coefficient bounds and identifies
the realized left columns. Only the actual left columns need a unit ball bound. -/
def ofLeftMomentGram {a : U37.MomentData n} {R_l L_l T_l P_l v : M} {lam : ℝ}
    (left : AffineCols n R_l (star T_l * T_l) T_l e)
    (q : L37.LeftMomentGram a R_l L_l T_l P_l P e (d.rects left.refOp) v lam c₀)
    (hp : Projection P) (hD : ∀ j, d.D j = left.fullCol j q.z_l) (hn : ∀ j, ‖d.D j‖ ≤ 1)
    (hl : left.Close κ) (hr : d.right.Close κ) (hK : 1 ≤ K₂)
    (hB : ∀ j, ‖left.refOp j‖ ≤ K₂) (hR : ∀ i, ‖d.right.refOp i‖ ≤ K₂)
    (hT : ∀ i, ‖d.Tcr i‖ ≤ K₂)
    (small : √(25 * (s₀ : ℝ)) * bErr n K₂ κ / √c₀ ≤ 1 / 2) :
    SmallParticular d P K₂ κ c₀ :=
  particular {
    z_l := q.z_l
    B := left.refOp
    z_norm := isometry_norm d.proj q.isometry
    D_norm := hn
    D_err := fun j => by rw [hD]; exact AffineCols.left_bound hl d.proj q.isometry j
    close := hr
    one_le := hK
    left_le := hB
    right_le := hR
    cross_le := hT
    range := q.W_range
    reference := fun _ hz => d.reference_identity hp q.W_eq hz
  } q.inverse small

end
end Compression.Work.L38

