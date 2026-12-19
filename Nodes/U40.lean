import Approved
import Nodes.U06
import Nodes.U14
import Nodes.U35
import Nodes.U37

open Compression Compression.Book Compression.Library
open scoped Matrix
namespace Compression.Work.U40
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open U37 (MomentData IsAllPos spow)
variable {n : ℕ}

/-! §11.10–11.11. The scalar model is fixed before choosing a corner. -/
abbrev Idx (n : ℕ) := Fin (2*n)
variable (a : MomentData n)

def JMat : U37.Mat (2*n) :=
  Matrix.of fun j i => 2 * Real.sqrt (a.w i) * a.d i ^ (2*j.val)

theorem JMat_isUnit (hpos : IsAllPos a.w) : IsUnit (JMat a) := by
  have fac : JMat a = (Matrix.vandermonde (fun i => a.d i ^ 2))ᵀ *
      Matrix.diagonal (fun i => 2 * Real.sqrt (a.w i)) := by
    ext j i
    rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.vandermonde_apply,
      JMat, Matrix.of_apply, pow_mul, mul_comm]
  rw [Matrix.isUnit_iff_isUnit_det, fac, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact mul_ne_zero (Matrix.det_vandermonde_ne_zero_iff.mpr (U37.sq_injective a))
    (Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero two_ne_zero (Real.sqrt_pos.2 (hpos i)).ne')

def JInv : U37.Mat (2*n) := (JMat a)⁻¹

theorem JMat_JInv (hpos : IsAllPos a.w) : JMat a * JInv a = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (JMat_isUnit a hpos))

def invNorm : ℝ := ∑ i, ∑ j, |JInv a i j|

theorem invNorm_nonneg : 0 ≤ invNorm a :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem invNorm_pos (hpos : IsAllPos a.w) : 0 < invNorm a := by
  have hex : ∃ i j, JInv a i j ≠ 0 := by
    by_contra! hz
    have h := JMat_JInv a hpos
    have he : JInv a = 0 := Matrix.ext fun i j => hz i j
    rw [he, mul_zero] at h
    let i : Idx n := ⟨0, by have := a.hn; omega⟩
    simpa using congrArg (fun A : U37.Mat (2*n) => A i i) h
  obtain ⟨i,j,h⟩ := hex
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    ⟨i, Finset.mem_univ _, Finset.sum_pos' (fun _ _ => abs_nonneg _)
      ⟨j, Finset.mem_univ _, abs_pos.mpr h⟩⟩

def invBound : ℝ := max 1 (invNorm a)
theorem invBound_ge : 1 ≤ invBound a := le_max_left _ _
include a in
private theorem slope_ge : 1 ≤ 4 * (n : ℝ) := by
  have : (2 : ℝ) ≤ n := by exact_mod_cast a.hn
  linarith

def tolEps : ℝ := U14.uniformDelta (4*n) (invBound a) 1 / 2
def tolZc : ℝ := Real.sqrt (tolEps a)
def ballRad : ℝ := invBound a * U14.uniformRadius (4*n) (invBound a) 1

theorem tolEps_pos : 0 < tolEps a :=
  half_pos (U14.uniformDelta_pos (slope_ge a) (invBound_ge a) one_pos)
theorem tolZc_pos : 0 < tolZc a := Real.sqrt_pos.mpr (tolEps_pos a)
theorem ballRad_pos : 0 < ballRad a :=
  mul_pos (one_pos.trans_le (invBound_ge a))
    (U14.uniformRadius_pos (slope_ge a) (invBound_ge a) one_pos)

section MatrixAction
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def act (A : U37.Mat (2*n)) : (Idx n → E) →L[ℝ] (Idx n → E) :=
  ContinuousLinearMap.pi fun i =>
    ∑ j, A i j • (ContinuousLinearMap.proj j : (Idx n → E) →L[ℝ] E)

private theorem act_apply (A : U37.Mat (2*n)) (x : Idx n → E) (i : Idx n) :
    act A x i = ∑ j, A i j • x j := by
  simp [act, ContinuousLinearMap.sum_apply]

private theorem act_inverse (hpos : IsAllPos a.w) :
    (act (E := E) (JMat a)).comp (act (JInv a)) = ContinuousLinearMap.id ℝ _ := by
  apply ContinuousLinearMap.ext
  intro x
  funext i
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    act_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← Matrix.mul_apply, JMat_JInv a hpos]
  simp [Matrix.one_apply]

private theorem act_bound : ‖act (E := E) (JInv a)‖ ≤ invBound a := by
  have hc := invBound_ge a
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro x
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [act_apply]
  calc
    _ ≤ ∑ j, |JInv a i j| * ‖x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (abs_nonneg _)
    _ ≤ invBound a * ‖x‖ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact le_trans (Finset.single_le_sum (f := fun i => ∑ j, |JInv a i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
        (le_max_right _ _)
end MatrixAction

variable {M : Type*} [CStarAlgebra M] {e R L T S W zc v : M}

def SACorner (e : M) : Submodule ℝ M where
  carrier := {x | InCorner e x ∧ star x = x}
  zero_mem' := ⟨⟨mul_zero _, zero_mul _⟩, star_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,sx⟩ ⟨hy,sy⟩
    exact ⟨(U14.rectCorner e e).add_mem hx hy, by rw [star_add, sx, sy]⟩
  smul_mem' := by
    rintro r x ⟨hx,sx⟩
    exact ⟨(U14.rectCorner e e).smul_mem r hx, by rw [star_smul, star_trivial, sx]⟩

theorem SACorner_closed (e : M) : IsClosed (SACorner e : Set M) :=
  (U14.isClosed_inCorner e).inter (isClosed_eq continuous_star continuous_id)

theorem SACorner_complete (e : M) : CompleteSpace (SACorner e) :=
  U14.complete_subspace _ (SACorner_closed e)

local instance (e : M) : CompleteSpace (SACorner e) := SACorner_complete e

abbrev Vec (n : ℕ) (e : M) := Idx n → SACorner e

private theorem sa (x : SACorner e) : star (x : M) = x := x.property.2
private theorem corner (x : SACorner e) : InCorner e (x : M) := x.property.1

private def unitE (he : Projection e) : SACorner e := ⟨e, ⟨he.sq, he.sq⟩, he.sa⟩

private def quad (D x : SACorner e) : SACorner e :=
  ⟨(x : M) * D * x, ⟨by rw [← mul_assoc, ← mul_assoc, (corner x).1],
    by rw [mul_assoc _ (x : M) e, (corner x).2]⟩,
    by rw [star_mul, star_mul, sa, sa, mul_assoc]⟩

private def dq (D x : SACorner e) : SACorner e →L[ℝ] SACorner e :=
  let I := (SACorner e).subtypeL
  (((x : M) * D) • I + (I.smulRight (D : M)).smulRight (x : M)).codRestrict
    (SACorner e) (by
      intro u
      change InCorner e ((x : M) * D * u + (u : M) * D * x) ∧ _
      constructor
      · unfold InCorner
        rw [mul_add, add_mul, ← mul_assoc e, ← mul_assoc e, (corner x).1,
          ← mul_assoc e, ← mul_assoc e, (corner u).1, mul_assoc _ (u : M) e,
          (corner u).2, mul_assoc _ (x : M) e, (corner x).2]
        exact ⟨rfl,rfl⟩
      · change star ((x : M) * D * u + (u : M) * D * x) = _
        simp only [star_add, star_mul, sa, ← mul_assoc]
        exact add_comm _ _)

private theorem quad_deriv (D x : SACorner e) : HasFDerivAt (quad D) (dq D x) x := by
  have h := (SACorner e).subtypeL.hasFDerivAt (x := x)
  have hd := (h.mul_const' (D : M)).mul' h
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd ⊢
  exact hd


private theorem dq_bound (D x u : SACorner e) :
    ‖dq D x u‖ ≤ 2 * ‖D‖ * ‖x‖ * ‖u‖ := by
  change ‖(x : M) * D * u + (u : M) * D * x‖ ≤ 2 * ‖(D : M)‖ * ‖(x : M)‖ * ‖(u : M)‖
  refine (norm_add_le _ _).trans ?_
  have h (p q : M) : ‖p * D * q‖ ≤ ‖p‖ * ‖(D : M)‖ * ‖q‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
  exact (add_le_add (h x u) (h u x)).trans_eq (by ring)

private theorem dq_diff (D P b x u : SACorner e) :
    dq D (b + x) u - dq P b u = dq D x u + dq (D - P) b u := by
  apply Subtype.ext
  change (((b : M) + x) * D * u + (u : M) * D * ((b : M) + x)) -
    ((b : M) * P * u + (u : M) * P * b) =
    ((x : M) * D * u + (u : M) * D * x) +
    ((b : M) * ((D : M) - P) * u + (u : M) * ((D : M) - P) * b)
  simp only [add_mul, mul_add, sub_mul, mul_sub]
  abel

private theorem dq_model (he : Projection e) (r t : ℝ) (u : SACorner e) :
    dq (t • unitE he) (r • unitE he) u = (2 * r * t) • u := by
  apply Subtype.ext
  change (r • e) * (t • e) * (u : M) + (u : M) * (t • e) * (r • e) =
    (2 * r * t) • (u : M)
  simp only [smul_mul_assoc, mul_smul_comm, he.sq, (corner u).1, (corner u).2, smul_smul]
  rw [← add_smul, show t*r+r*t = 2*r*t by ring]

private def basePt (he : Projection e) (i : Idx n) : SACorner e :=
  Real.sqrt (a.w i) • unitE he

private theorem base_norm (he : Projection e) (i : Idx n) : ‖basePt a he i‖ ≤ 1 := by
  have hw : a.w i ≤ 1 := (Finset.single_le_sum (f := a.w)
    (fun j _ => a.nonneg j) (Finset.mem_univ i)).trans_eq a.total
  rw [basePt, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_one₀ (Real.sqrt_le_one.mpr hw) (norm_nonneg _) (U35.proj_norm he)

private theorem quad_base (he : Projection e) (i : Idx n) (D : SACorner e) :
    quad D (basePt a he i) = a.w i • D := by
  apply Subtype.ext
  change (Real.sqrt (a.w i) • e) * (D : M) * (Real.sqrt (a.w i) • e) = a.w i • (D : M)
  rw [smul_mul_assoc, (corner D).1, smul_mul_assoc, mul_smul_comm, (corner D).2,
    smul_smul, Real.mul_self_sqrt (a.nonneg i)]

section Equation
variable (he : Projection e) (D : Idx n → Vec n e) (c : Vec n e)

private def phi (x : Vec n e) : Vec n e := fun j =>
  c j + ∑ i, quad (D j i) (basePt a he i + x i) -
    U37.moment a.d a.w j.val • unitE he

private def dphi (x : Vec n e) : Vec n e →L[ℝ] Vec n e :=
  ContinuousLinearMap.pi fun j =>
    ∑ i, (dq (D j i) (basePt a he i + x i)).comp
      (ContinuousLinearMap.proj i : Vec n e →L[ℝ] SACorner e)

private theorem phi_deriv (x : Vec n e) : HasFDerivAt (phi a he D c) (dphi a he D x) x := by
  unfold phi dphi
  apply hasFDerivAt_pi.mpr
  intro j
  apply HasFDerivAt.sub_const
  apply HasFDerivAt.const_add
  apply HasFDerivAt.sum
  intro i _
  exact (quad_deriv _ _).comp x (HasFDerivAt.const_add (basePt a he i)
    (ContinuousLinearMap.proj i : Vec n e →L[ℝ] SACorner e).hasFDerivAt)

private def model (j i : Idx n) : SACorner e := a.d i ^ (2*j.val) • unitE he

private theorem phi_zero {ε q : ℝ} (hε : 0 ≤ ε) (hq : 0 ≤ q)
    (hd : ∀ j i, ‖D j i - model a he j i‖ ≤ ε) (hc : ∀ j, ‖c j‖ ≤ q) :
    ‖phi a he D c 0‖ ≤ q + ε := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  have eq : phi a he D c 0 j =
      c j + ∑ i, a.w i • (D j i - model a he j i) := by
    simp only [phi, Pi.zero_apply, add_zero, quad_base, U37.moment, Finset.sum_smul,
      smul_sub, model, smul_smul, Finset.sum_sub_distrib, add_sub_assoc]
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add (hc j) ?_)
  calc
    _ ≤ ∑ i, a.w i * ε := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_smul, Real.norm_of_nonneg (a.nonneg i)]
      exact mul_le_mul_of_nonneg_left (hd j i) (a.nonneg i)
    _ = ε := by rw [← Finset.sum_mul, a.total, one_mul]

private theorem dphi_bound {ε : ℝ} (hε : 0 ≤ ε)
    (hd : ∀ j i, ‖D j i - model a he j i‖ ≤ ε) (hD : ∀ j i, ‖D j i‖ ≤ 1)
    (x : Vec n e) : ‖dphi a he D x - act (JMat a)‖ ≤ 4 * n * (ε + ‖x‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro j
  change ‖dphi a he D x u j - act (JMat a) u j‖ ≤ _
  simp only [dphi, ContinuousLinearMap.pi_apply, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, act_apply,
    ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _i : Idx n, 2 * (ε + ‖x‖) * ‖u‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      have hmodel : JMat a j i • u i = dq (model a he j i) (basePt a he i) (u i) :=
        (dq_model he _ _ _).symm
      rw [hmodel, dq_diff]
      refine (norm_add_le _ _).trans ?_
      have hu := norm_le_pi_norm u i
      refine (add_le_add (dq_bound _ _ _) (dq_bound _ _ _)).trans ?_
      calc
        _ ≤ 2 * 1 * ‖x‖ * ‖u‖ + 2 * ε * 1 * ‖u‖ := by
          gcongr
          · exact hD j i
          · exact norm_le_pi_norm x i
          · exact hd j i
          · exact base_norm a he i
        _ = _ := by ring
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]; ring


private theorem uniform_root {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {B C t : ℝ} (hb : 1 ≤ B) (hi : 1 ≤ C)
    (ht : 0 ≤ t) (hd : t ≤ U14.uniformDelta B C 1)
    (f : E → E) (A P : E →L[ℝ] E) (df : E → E →L[ℝ] E)
    (ha : A.comp P = ContinuousLinearMap.id ℝ _) (hr : ‖P‖ ≤ C)
    (hz : ‖f 0‖ ≤ t) (hf : ∀ x, HasFDerivAt f (df x) x)
    (hdf : ∀ x, ‖df x - A‖ ≤ B * (t + ‖x‖)) :
    ∃ x, f x = 0 ∧ ‖x‖ ≤ C * U14.uniformRadius B C 1 ∧ ‖x‖ ≤ 2 * C * t := by
  obtain ⟨w,hw,x,hx,hzero,_,hsize,_⟩ :=
    U14.small_residual_uniform hb hi one_pos ht hd f A P df ha hr
      (hz.trans (le_mul_of_one_le_left ht hb)) (fun x _ => hf x) (fun x _ => hdf x)
  refine ⟨x,hzero,?_,hsize.trans (mul_le_mul_of_nonneg_left hz (by positivity))⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hw
  rw [hx]
  exact (P.le_opNorm w).trans (mul_le_mul hr hw (norm_nonneg _) (by positivity))

/-- The radius is fixed before the algebra. The last bound uses the actual errors. -/
private theorem equation_root (hp : IsAllPos a.w) {ε q : ℝ}
    (hε : 0 ≤ ε) (hq : 0 ≤ q) (hsmall : q + ε ≤ 2 * tolEps a)
    (hd : ∀ j i, ‖D j i - model a he j i‖ ≤ ε) (hD : ∀ j i, ‖D j i‖ ≤ 1)
    (hc : ∀ j, ‖c j‖ ≤ q) :
    ∃ x : Vec n e, phi a he D c x = 0 ∧ ‖x‖ ≤ ballRad a ∧
      ‖x‖ ≤ 2 * invBound a * (q + ε) := by
  have hz := phi_zero a he D c hε hq hd hc
  have hb := slope_ge a
  have hi := invBound_ge a
  have hr := act_bound (E := SACorner e) a
  have hδ : q + ε ≤ U14.uniformDelta (4*n) (invBound a) 1 := by
    unfold tolEps at hsmall
    linarith only [hsmall]
  refine uniform_root hb hi (add_nonneg hq hε) hδ (phi a he D c)
    (act (JMat a)) (act (JInv a)) (dphi a he D) (act_inverse a hp) hr hz
    (phi_deriv a he D c) ?_
  intro x
  exact (dphi_bound a he D hε hd hD x).trans
    (mul_le_mul_of_nonneg_left (add_le_add (le_add_of_nonneg_left hq) le_rfl)
      (zero_le_one.trans hb))

end Equation

/-! The column identity, including the two mixed terms with the particular solution. -/
theorem spow_sa (hr : Projection R) (ht : T * R = T) (j : ℕ) :
    star (spow R (star T*T) j) = spow R (star T*T) j := by
  have fix : R * spow R (star T*T) j = spow R (star T*T) j := by
    simpa only [spow.eq_1, hr.sa, zero_add] using U37.spow_mul hr ht 0 j
  have aux := congrArg star fix
  rw [star_mul, hr.sa] at aux
  exact aux.symm.trans (by simpa only [spow.eq_1, add_zero] using U37.spow_mul hr ht j 0)

private theorem column_norm (he : Projection e) (hv : star v * v = e) : ‖v‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg v), sq, ← CStarRing.norm_star_mul_self, hv]
  exact U35.proj_norm he

private theorem spow_norm (hr : Projection R) (hs : ‖S‖ ≤ 1) (j : ℕ) :
    ‖spow R S j‖ ≤ 1 := by
  induction j with
  | zero => exact U35.proj_norm hr
  | succ j ih => exact (norm_mul_le _ _).trans (mul_le_one₀ hs (norm_nonneg _) ih)

private theorem sandwich_norm (hs : ‖S‖ ≤ 1) (v : M) : ‖star v * S * v‖ ≤ ‖v‖ ^ 2 := by
  refine (norm_mul_le _ _).trans ?_
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  exact mul_le_of_le_one_right (norm_nonneg _) hs

private def compressed (he : Projection e) (hv : v * e = v) (hs : star S = S) :
    SACorner e :=
  ⟨star v * S * v, by
    have h : e * star v = star v := by simpa only [star_mul, he.sa] using congrArg star hv
    exact ⟨by rw [← mul_assoc, ← mul_assoc, h], by rw [mul_assoc _ v e, hv]⟩,
    by rw [star_mul, star_mul, star_star, hs, mul_assoc]⟩

def assemble (zc : M) (v b : Idx n → M) := zc + ∑ i, v i * b i

theorem preserve_left (v b : Idx n → M) (A y : M)
    (hc : A * zc = y) (hv : ∀ i, A * v i = 0) : A * assemble zc v b = y := by
  simp [assemble, mul_add, Finset.mul_sum, ← mul_assoc, hv, hc]

/-- (11.7). No commutation of the right coefficients with the compressions. -/
theorem moment_expansion (v b : Idx n → M) (hb : ∀ i, star (b i) = b i)
    (hs : star S = S) (ho : ∀ i l, i ≠ l → star (v i) * S * v l = 0)
    (hz : ∀ i, star (v i) * S * zc = 0) :
    star (assemble zc v b) * S * assemble zc v b =
      star zc * S * zc + ∑ i, b i * (star (v i) * S * v i) * b i := by
  have hz' (i) : star zc * S * v i = 0 := by
    simpa only [star_mul, hs, star_star, star_zero, ← mul_assoc] using congrArg star (hz i)
  have aux (u : M) : star u * S * assemble zc v b =
      star u * S * zc + ∑ i, star u * S * v i * b i := by
    simp only [assemble, mul_add, Finset.mul_sum, mul_assoc]
  have diag (i) : star (v i) * S * assemble zc v b =
      star (v i) * S * v i * b i := by
    rw [aux, hz, zero_add, Finset.sum_eq_single i]
    · intro l _ h
      rw [ho i l h.symm, zero_mul]
    · simp
  have hc : star zc * S * assemble zc v b = star zc * S * zc := by
    simp only [aux, hz', zero_mul, Finset.sum_const_zero, add_zero]
  unfold assemble at *
  rw [star_add, star_sum, add_mul, add_mul, hc, Finset.sum_mul, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, hb, mul_assoc (b i), mul_assoc (b i), diag, mul_assoc (b i)]

/-- Output with explicit right coefficients. The exact zero moment and both supports
are also available as projections of the U37 input. -/
structure Solution (R L T e zc : M) (v b : Idx n → M) (q ε : ℝ) : Prop where
  coeff : ∀ i, InCorner e (b i) ∧ star (b i) = b i
  radius : ∀ i, ‖b i - Real.sqrt (a.w i) • e‖ ≤ ballRad a
  quantitative : ∀ i, ‖b i - Real.sqrt (a.w i) • e‖ ≤ 2 * invBound a * (q + ε)
  input : U37.Input a R L T e (assemble zc v b)
  isometry : star (assemble zc v b) * assemble zc v b = e
  preserve : ∀ A y : M, A * zc = y → (∀ i, A * v i = 0) → A * assemble zc v b = y


/-- Intrinsic form. Only compressed powers need bounds. In particular, a large
operator on a summand orthogonal to all the columns is harmless. -/
theorem solve_moments_of_bounds (hp : IsAllPos a.w)
    (hr : Projection R) (hl : Projection L) (hrl : R * L = 0)
    (hlt : L * T = T) (htr : T * R = T) (he : Projection e)
    (hrc : R * zc = zc) (hce : zc * e = zc)
    (v : Idx n → M) (hv : ∀ i, R * v i = v i ∧ v i * e = v i ∧ star (v i) * v i = e)
    (ho : ∀ i l, i ≠ l → ∀ j : Idx n, star (v i) * spow R (star T*T) j.val * v l = 0)
    (hz : ∀ i, ∀ j : Idx n, star (v i) * spow R (star T*T) j.val * zc = 0)
    {q ε : ℝ} (hq : 0 ≤ q) (hε : 0 ≤ ε) (hsmall : q + ε ≤ 2 * tolEps a)
    (hc : ∀ j : Idx n, ‖star zc * spow R (star T*T) j.val * zc‖ ≤ q)
    (hD : ∀ i, ∀ j : Idx n, ‖star (v i) * spow R (star T*T) j.val * v i‖ ≤ 1)
    (hd : ∀ i, ∀ j : Idx n,
      ‖star (v i) * spow R (star T*T) j.val * v i - a.d i ^ (2*j.val) • e‖ ≤ ε) :
    ∃ b, Solution a R L T e zc v b q ε := by
  let D : Idx n → Vec n e := fun j i =>
    compressed he (hv i).2.1 (spow_sa hr htr j.val)
  let c : Vec n e := fun j => compressed he hce (spow_sa hr htr j.val)
  obtain ⟨x,zero,rad,quant⟩ := equation_root a he D c hp hε hq hsmall
    (fun j i => hd i j) (fun j i => hD i j) hc
  let b : Idx n → M := fun i => ↑(basePt a he i + x i)
  have hb (i) : InCorner e (b i) ∧ star (b i) = b i := (basePt a he i + x i).property
  have hb' (i) : ‖b i - Real.sqrt (a.w i) • e‖ ≤ ‖x‖ := by
    change ‖Real.sqrt (a.w i) • e + (x i : M) - Real.sqrt (a.w i) • e‖ ≤ _
    rw [add_sub_cancel_left]
    exact norm_le_pi_norm x i
  have hin : U37.Input a R L T e (assemble zc v b) := by
    refine ⟨hr,hl,hrl,hlt,htr,he,?_,?_,?_⟩
    · simp only [assemble, mul_add, hrc, Finset.mul_sum, ← mul_assoc, (hv _).1]
    · simp only [assemble, add_mul, hce, Finset.sum_mul, mul_assoc, (hb _).1.2]
    intro j
    rw [moment_expansion v b (fun i => (hb i).2) (spow_sa hr htr j.val)
      (fun i l h => ho i l h j) (fun i => hz i j)]
    have hj := congrFun zero j
    simp only [phi, Pi.zero_apply, sub_eq_zero] at hj
    have hj' := congrArg (fun y : SACorner e => (y : M)) hj
    simp only [Submodule.coe_add, Submodule.coe_sum, Submodule.coe_smul_of_tower] at hj'
    exact hj'
  exact ⟨b,hb,fun i => (hb' i).trans rad,fun i => (hb' i).trans quant,hin,
    hin.isometry,preserve_left v b⟩

/-- In §11.11 contraction controls the particular column on every power.
The parameter ε can be taken to be the actual maximum window error. -/
theorem solve_moments_with_error (hp : IsAllPos a.w)
    (hr : Projection R) (hl : Projection L) (hrl : R * L = 0)
    (hlt : L * T = T) (htr : T * R = T) (he : Projection e) (hs : ‖star T*T‖ ≤ 1)
    (hrc : R * zc = zc) (hce : zc * e = zc) (hsmall : ‖zc‖ ≤ tolZc a)
    (v : Idx n → M) (hv : ∀ i, R * v i = v i ∧ v i * e = v i ∧ star (v i) * v i = e)
    (ho : ∀ i l, i ≠ l → ∀ j : Idx n, star (v i) * spow R (star T*T) j.val * v l = 0)
    (hz : ∀ i, ∀ j : Idx n, star (v i) * spow R (star T*T) j.val * zc = 0)
    {ε : ℝ} (hε : 0 ≤ ε) (hle : ε ≤ tolEps a)
    (hd : ∀ i, ∀ j : Idx n,
      ‖star (v i) * spow R (star T*T) j.val * v i - a.d i ^ (2*j.val) • e‖ ≤ ε) :
    ∃ b, Solution a R L T e zc v b (‖zc‖^2) ε := by
  have hc : ‖zc‖^2 ≤ tolEps a := by
    exact (pow_le_pow_left₀ (norm_nonneg _) hsmall 2).trans_eq
      (Real.sq_sqrt (tolEps_pos a).le)
  refine solve_moments_of_bounds a hp hr hl hrl hlt htr he hrc hce v hv ho hz
    (sq_nonneg _) hε (by linarith) (fun j => sandwich_norm (spow_norm hr hs j.val) zc) ?_ hd
  intro i j
  exact (sandwich_norm (spow_norm hr hs j.val) _).trans
    (pow_le_one₀ (norm_nonneg _) (column_norm he (hv i).2.2))

theorem solve_moments (hp : IsAllPos a.w)
    (hr : Projection R) (hl : Projection L) (hrl : R * L = 0)
    (hlt : L * T = T) (htr : T * R = T) (he : Projection e) (hs : ‖star T*T‖ ≤ 1)
    (hrc : R * zc = zc) (hce : zc * e = zc) (hsmall : ‖zc‖ ≤ tolZc a)
    (v : Idx n → M) (hv : ∀ i, R * v i = v i ∧ v i * e = v i ∧ star (v i) * v i = e)
    (ho : ∀ i l, i ≠ l → ∀ j : Idx n, star (v i) * spow R (star T*T) j.val * v l = 0)
    (hz : ∀ i, ∀ j : Idx n, star (v i) * spow R (star T*T) j.val * zc = 0)
    (hd : ∀ i, ∀ j : Idx n,
      ‖star (v i) * spow R (star T*T) j.val * v i - a.d i ^ (2*j.val) • e‖ ≤ tolEps a) :
    ∃ b, Solution a R L T e zc v b (‖zc‖^2) (tolEps a) :=
  solve_moments_with_error a hp hr hl hrl hlt htr he hs hrc hce hsmall v hv ho hz
    (tolEps_pos a).le le_rfl hd


/-! §11.11. The power estimate only needs the one-step bound on the given
column. Reduction is used separately for the mixed moments. -/

private theorem fix_of_piece {p q x : M} (hp : Piece p q) (hx : p * x = x) :
    q * x = x := by rw [← hx, ← mul_assoc, hp.left]

private theorem norm_left {x : M} (hx : ‖x‖ ≤ 1) (y : M) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

theorem spow_approx_of_window {d δ : ℝ} (hs : ‖S‖ ≤ 1) (he : Projection e)
    (hw : Piece W R) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hδ : ‖(S - (d^2) • R) * W‖ ≤ δ) (hwv : W * v = v) (hv : star v * v = e)
    (j : ℕ) :
    ‖star v * spow R S j * v - d ^ (2*j) • e‖ ≤ (j : ℝ) * δ := by
  have nv := column_norm he hv
  have rv := fix_of_piece hw hwv
  have step : ‖S * v - d^2 • v‖ ≤ δ := by
    have key : (S - (d^2) • R) * W * v = S * v - d^2 • v := by
      rw [mul_assoc, hwv, sub_mul, smul_mul_assoc, rv]
    rw [← key]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) nv).trans hδ)
  have aux (m : ℕ) : ‖spow R S m * v - d^(2*m) • v‖ ≤ (m : ℝ) * δ := by
    induction m with
    | zero => simp [spow, rv]
    | succ m ih =>
      have eq : spow R S (m+1) * v - d^(2*(m+1)) • v =
          S * (spow R S m * v - d^(2*m) • v) + d^(2*m) • (S*v - d^2 • v) := by
        rw [spow, mul_assoc, mul_sub, mul_smul_comm, smul_sub, smul_smul,
          Nat.mul_succ, pow_add]
        abel
      rw [eq, Nat.cast_succ, add_mul, one_mul]
      refine (norm_add_le _ _).trans (add_le_add ((norm_left hs _).trans ih) ?_)
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hd _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hd hd')).trans step
  have eq : star v * (spow R S j * v - d^(2*j) • v) =
      star v * spow R S j * v - d^(2*j) • e := by
    rw [mul_sub, mul_smul_comm, hv, mul_assoc]
  rw [← eq]
  exact (norm_left (by rw [norm_star]; exact nv) _).trans (aux j)

def windowError (n : ℕ) (δ : ℝ) := ((2*n-1 : ℕ) : ℝ) * δ

theorem spow_approx_fin {d δ : ℝ} (hs : ‖S‖ ≤ 1) (he : Projection e)
    (hw : Piece W R) (hd : 0 ≤ d) (hd' : d ≤ 1)
    (hδ : ‖(S - (d^2) • R) * W‖ ≤ δ) (hwv : W * v = v) (hv : star v * v = e)
    (j : Idx n) :
    ‖star v * spow R S j.val * v - d ^ (2*j.val) • e‖ ≤ windowError n δ := by
  refine (spow_approx_of_window hs he hw hd hd' hδ hwv hv j.val).trans ?_
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by have := j.isLt; omega))
    ((norm_nonneg _).trans hδ)

theorem window_cross {V u : M} (hw : Piece W R) (hs : W * S = S * W)
    (h : W * V = 0) (hwv : W * v = v) (hvu : V * u = u) (j : ℕ) :
    star v * spow R S j * u = 0 := by
  have comm : W * spow R S j = spow R S j * W := by
    induction j with
    | zero => rw [spow, hw.right, hw.left]
    | succ j ih => rw [spow, ← mul_assoc, hs, mul_assoc, ih, mul_assoc]
  have hv : star v * W = star v := by
    simpa only [star_mul, hw.proj.sa] using congrArg star hwv
  have hu : W * u = 0 := by rw [← hvu, ← mul_assoc, h, zero_mul]
  rw [← hv, mul_assoc (star v) W, comm, ← mul_assoc, mul_assoc, hu, mul_zero]


section Windows
variable [WStarAlgebra M] (F : II1 M) {k : ℕ}

/-- All losses are measured with the same ambient trace as the window. -/
def lossExt (A : Fin k → M) : ℝ := ∑ r, F.rk (A r)

private theorem avoid {D : M} (hD : Projection D) (A : Fin k → M) :
    ∃ p, Piece p D ∧ (∀ r, A r * p = 0) ∧ F.tr D - lossExt F A ≤ F.tr p := by
  obtain ⟨p,hp,hz,ht⟩ := U06.avoid_operators F hD A
  exact ⟨p,hp,hz,(sub_le_sub_left
    (Finset.sum_le_sum fun i _ => F.rk_mul_left (A i) D) _).trans ht⟩

private def obstacles (n : ℕ) (R S zc : M) (j : Idx n) : M :=
  star (spow R S j.val * zc)

private theorem obstacle_cost (he : Projection e) (hce : zc * e = zc) :
    lossExt F (obstacles n R S zc) ≤ 2 * (n : ℝ) * F.tr e := by
  have h : F.rk zc ≤ F.tr e := by
    calc
      _ = F.rk (zc * e) := congrArg F.rk hce.symm
      _ ≤ F.rk e := F.rk_mul_right _ _
      _ = F.tr e := F.rk_proj he
  calc
    _ ≤ ∑ _j : Idx n, F.tr e := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [obstacles, F.rk_star]
      exact (F.rk_mul_right _ _).trans h
    _ = _ := by simp [Idx]

private theorem obstacle_zero :
    lossExt F (obstacles n R S 0) = 0 := by
  have h0 : F.rk 0 = 0 :=
    (F.rk_proj (p := 0) ⟨mul_zero _,star_zero _⟩).trans (map_zero _)
  simp [lossExt, obstacles, h0]

private theorem choose_column (he : Projection e) (hw : Projection W)
    (A : Fin k → M)
    (hm : lossExt F (obstacles n R S zc) + lossExt F A + F.tr e ≤ F.tr W) :
    ∃ v : M, W * v = v ∧ v * e = v ∧ star v * v = e ∧
      (∀ r, A r * v = 0) ∧ (∀ j : Idx n, star v * spow R S j.val * zc = 0) := by
  obtain ⟨p,hp,hA,mp⟩ := avoid F hw A
  obtain ⟨q,hq,hB,mq⟩ := avoid F hp.proj (obstacles n R S zc)
  obtain ⟨r,hr,mr⟩ := F.cuts hq.proj (F.tr e) (F.traceFacts.nonneg he)
    (by linarith only [hm,mp,mq])
  obtain ⟨v,hv⟩ := F.equivOfTrace he hr.proj mr.symm
  have qv := fix_of_piece hr hv.onDst
  have pv := fix_of_piece hq qv
  refine ⟨v,fix_of_piece hp pv,hv.onSrc,hv.initial,?_,?_⟩
  · intro i
    rw [← pv, ← mul_assoc, hA, zero_mul]
  · intro j
    have h : obstacles n R S zc j * v = 0 := by rw [← qv, ← mul_assoc, hB, zero_mul]
    simpa only [obstacles, star_mul, star_star, star_zero, mul_assoc] using congrArg star h

/-- Data returned in addition to the completed column. In particular the new
columns, before right multiplication, lie in the prescribed kernels. -/
structure WindowSolution (R L T e zc : M) (W : Idx n → M) (A : Fin k → M)
    (δ : ℝ) (v b : Idx n → M) : Prop where
  support : ∀ i, W i * v i = v i
  columns : ∀ i, R * v i = v i ∧ v i * e = v i ∧ star (v i) * v i = e
  annihilate : ∀ r i, A r * v i = 0
  cross : ∀ i l, i ≠ l → ∀ j : ℕ, star (v i) * spow R (star T*T) j * v l = 0
  avoidZc : ∀ i, ∀ j : Idx n, star (v i) * spow R (star T*T) j.val * zc = 0
  approx : ∀ i, ∀ j : Idx n,
    ‖star (v i) * spow R (star T*T) j.val * v i - a.d i ^ (2*j.val) • e‖ ≤ windowError n δ
  solution : Solution a R L T e zc v b (‖zc‖^2) (windowError n δ)
  preserve : ∀ r, A r * assemble zc v b = A r * zc

private theorem from_windows (hp : IsAllPos a.w)
    (hr : Projection R) (hl : Projection L) (hrl : R * L = 0)
    (hlt : L * T = T) (htr : T * R = T) (he : Projection e) (hs : ‖star T*T‖ ≤ 1)
    (hrc : R * zc = zc) (hce : zc * e = zc) (hsmall : ‖zc‖ ≤ tolZc a)
    (W : Idx n → M) (hw : ∀ i, Piece (W i) R)
    (hcomm : ∀ i, W i * (star T*T) = (star T*T) * W i)
    (ho : Pairwise fun i l => W i * W l = 0)
    {δ : ℝ} (hd : ∀ i, ‖(star T*T - a.d i ^ 2 • R) * W i‖ ≤ δ)
    (hδ : windowError n δ ≤ tolEps a) (A : Fin k → M)
    (hm : ∀ i, lossExt F (obstacles n R (star T*T) zc) + lossExt F A + F.tr e ≤ F.tr (W i)) :
    ∃ v b, WindowSolution a R L T e zc W A δ v b := by
  choose v h using fun i => choose_column F he (hw i).proj A (hm i)
  have hv (i) : R * v i = v i ∧ v i * e = v i ∧ star (v i) * v i = e :=
    ⟨fix_of_piece (hw i) (h i).1, (h i).2.1, (h i).2.2.1⟩
  have hx (i l) (hil : i ≠ l) := window_cross (hw i) (hcomm i) (ho hil) (h i).1 (h l).1
  have hz (i) := (h i).2.2.2.2
  have ha (i) := spow_approx_fin (n := n) hs he (hw i) (a.bounds i).1.le
    (a.bounds i).2.le (hd i) (h i).1 (hv i).2.2
  let i₀ : Idx n := ⟨0, by have := a.hn; omega⟩
  have hn := (norm_nonneg _).trans (ha i₀ i₀)
  obtain ⟨b,hb⟩ := solve_moments_with_error a hp hr hl hrl hlt htr he hs hrc hce hsmall v hv
    (fun i l hij j => hx i l hij j.val) hz hn hδ ha
  have hA (r i) := (h i).2.2.2.1 r
  exact ⟨v,b,fun i => (h i).1,hv,hA,hx,hz,ha,hb,fun r => hb.preserve _ _ rfl (hA r)⟩


/-- Cost of avoiding the particular column. The zero case costs nothing. -/
def extraLoss (n : ℕ) (e zc : M) : ℝ := by
  classical
  exact if zc = 0 then 0 else 2 * (n : ℝ) * F.tr e

@[simp] theorem extraLoss_zero : extraLoss F n e 0 = 0 := by simp [extraLoss]

theorem extraLoss_le (he : Projection e) :
    extraLoss F n e zc ≤ 2 * (n : ℝ) * F.tr e := by
  unfold extraLoss
  split
  · exact mul_nonneg (by positivity) (F.traceFacts.nonneg he)
  · exact le_rfl

theorem lossExt_projection {P : M} (hP : Projection P) :
    lossExt F (fun _ : Fin 1 => P) = F.tr P := by
  simp [lossExt, F.rk_proj hP]

/-- §11.10–11.11, both budgets. Take a singleton family for a forbidden
projection, or an empty family when no external conditions are needed. -/
theorem result (hp : IsAllPos a.w)
    (hr : Projection R) (hl : Projection L) (hrl : R * L = 0)
    (hlt : L * T = T) (htr : T * R = T) (he : Projection e) (hs : ‖star T*T‖ ≤ 1)
    (hrc : R * zc = zc) (hce : zc * e = zc) (hsmall : ‖zc‖ ≤ tolZc a)
    (W : Idx n → M) (hw : ∀ i, Piece (W i) R)
    (hcomm : ∀ i, W i * (star T*T) = (star T*T) * W i)
    (ho : Pairwise fun i l => W i * W l = 0)
    {δ : ℝ} (hd : ∀ i, ‖(star T*T - a.d i ^ 2 • R) * W i‖ ≤ δ)
    (hδ : windowError n δ ≤ tolEps a) (A : Fin k → M)
    (hm : ∀ i, extraLoss F n e zc + lossExt F A + F.tr e ≤ F.tr (W i)) :
    ∃ z, U37.Input a R L T e z ∧ star z * z = e ∧ (∀ r, A r * z = A r * zc) ∧
      ∃ v b, z = assemble zc v b ∧ WindowSolution a R L T e zc W A δ v b := by
  have cost : lossExt F (obstacles n R (star T*T) zc) ≤ extraLoss F n e zc := by
    classical
    by_cases h : zc = 0
    · rw [h, obstacle_zero, extraLoss_zero]
    · rw [extraLoss, if_neg h]
      exact obstacle_cost F he hce
  obtain ⟨v,b,h⟩ := from_windows a F hp hr hl hrl hlt htr he hs hrc hce hsmall W hw hcomm
    ho hd hδ A (fun i => (add_le_add (add_le_add cost le_rfl) le_rfl).trans (hm i))
  exact ⟨_,h.solution.input,h.solution.isometry,h.preserve,v,b,rfl,h⟩

/-- General nonzero budget without a case split on the particular solution. -/
theorem exists_columns_and_solve (hp : IsAllPos a.w)
    (hr : Projection R) (hl : Projection L) (hrl : R * L = 0)
    (hlt : L * T = T) (htr : T * R = T) (he : Projection e) (hs : ‖star T*T‖ ≤ 1)
    (hrc : R * zc = zc) (hce : zc * e = zc) (hsmall : ‖zc‖ ≤ tolZc a)
    (W : Idx n → M) (hw : ∀ i, Piece (W i) R)
    (hcomm : ∀ i, W i * (star T*T) = (star T*T) * W i)
    (ho : Pairwise fun i l => W i * W l = 0)
    {δ : ℝ} (hd : ∀ i, ‖(star T*T - a.d i ^ 2 • R) * W i‖ ≤ δ)
    (hδ : windowError n δ ≤ tolEps a) (A : Fin k → M)
    (hm : ∀ i, 2 * (n : ℝ) * F.tr e + lossExt F A + F.tr e ≤ F.tr (W i)) :
    ∃ v b, WindowSolution a R L T e zc W A δ v b :=
  from_windows a F hp hr hl hrl hlt htr he hs hrc hce hsmall W hw hcomm ho hd hδ A
    (fun i => (add_le_add (add_le_add (obstacle_cost F he hce) le_rfl) le_rfl).trans (hm i))

/-- Budget for the upper volume, including the ordinary group in U46. -/
theorem exists_columns_and_solve_zero (hp : IsAllPos a.w)
    (hr : Projection R) (hl : Projection L) (hrl : R * L = 0)
    (hlt : L * T = T) (htr : T * R = T) (he : Projection e) (hs : ‖star T*T‖ ≤ 1)
    (W : Idx n → M) (hw : ∀ i, Piece (W i) R)
    (hcomm : ∀ i, W i * (star T*T) = (star T*T) * W i)
    (ho : Pairwise fun i l => W i * W l = 0)
    {δ : ℝ} (hd : ∀ i, ‖(star T*T - a.d i ^ 2 • R) * W i‖ ≤ δ)
    (hδ : windowError n δ ≤ tolEps a) (A : Fin k → M)
    (hm : ∀ i, lossExt F A + F.tr e ≤ F.tr (W i)) :
    ∃ v b, WindowSolution a R L T e 0 W A δ v b := by
  refine from_windows a F hp hr hl hrl hlt htr he hs (mul_zero _) (zero_mul _)
    (by rw [norm_zero]; exact (tolZc_pos a).le) W hw hcomm ho hd hδ A ?_
  simpa only [obstacle_zero, zero_add] using hm

/-- Bridge for U35. Given an assembly ac and usable windows hu, pass
`ac.rows hu.window hu.orth hu.estimate hu.mass` in that order. The factor
two in the budget converts the ambient trace to the mass used by U35. -/
theorem of_rows (hp : IsAllPos a.w) {Y Q : M} {w loss mass δ : ℝ}
    {P W : Idx n → M} (rows : U35.Rows F Y Q R L w loss)
    (win : ∀ i, U35.Window F Y Q R L (P i) (W i))
    (orth : Pairwise fun i l => W i * W l = 0)
    (est : ∀ i, ‖(U35.S R L Y - a.d i ^ 2 • R) * W i‖ ≤ δ)
    (massW : ∀ i, mass < 2 * F.tr (W i))
    (he : Projection e) (hrc : R * zc = zc) (hce : zc * e = zc)
    (hsmall : ‖zc‖ ≤ tolZc a) (hδ : windowError n δ ≤ tolEps a)
    (A : Fin k → M) (hm : 2 * (extraLoss F n e zc + lossExt F A + F.tr e) ≤ mass) :
    ∃ z, U37.Input a R L (U35.T R L Y) e z ∧ star z * z = e ∧ ∀ r, A r * z = A r * zc := by
  obtain ⟨z,hz,hi,hA,_⟩ := result a F hp rows.projR rows.projL rows.orth rows.rangeT
    rows.sourceT he rows.normS hrc hce hsmall W (fun i => (win i).pieceR)
    (fun i => (win i).commS) orth est hδ A (fun i => by linarith only [hm, massW i])
  exact ⟨z,hz,hi,hA⟩

end Windows
end
end Compression.Work.U40
