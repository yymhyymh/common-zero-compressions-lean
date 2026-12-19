import Approved
import Nodes.U37
import Mathlib.Topology.Instances.Matrix
import Mathlib.Data.Fin.Tuple.Sort

open Filter Topology
open scoped Matrix
open Matrix (diagonal transpose_mul mul_eq_one_comm mulVec_mulVec)
namespace Compression.Work.U39
open Compression.Work.U37
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {n : ℕ}

/-! §11.8. 在参考点直接用前 n 行的加权取值矩阵。 -/

theorem sum_split (f : Fin (2*n) → ℝ) :
    ∑ i, f i = ∑ i : Fin n, f (front i) + ∑ i : Fin n, f (back i) := by
  rw [← Equiv.sum_comp (finCongr (two_mul n).symm) f, Fin.sum_univ_add]
  rfl

theorem cases_split {P : Fin (2*n) → Prop} (hf : ∀ i : Fin n, P (front i))
    (hb : ∀ i : Fin n, P (back i)) (k : Fin (2*n)) : P k := by
  obtain ⟨j,rfl⟩ := (finCongr (two_mul n).symm).surjective k
  exact Fin.addCases (motive := fun j => P (Fin.cast (two_mul n).symm j)) hf hb j

variable (a : MomentData n)

def d₀ (i : Fin n) := a.d (front i)
def w₀ (i : Fin n) := a.w (front i)
def V₀ : Mat n := Matrix.of fun i j => Real.sqrt (w₀ a i) * (d₀ a i ^ 2) ^ j.val

theorem w₀_pos (i) : 0 < w₀ a i := a.positive i
theorem d₀_pos (i) : 0 < d₀ a i := (a.bounds _).1

variable (hz : IsZeroTail a.w)
include hz in
theorem moment_ref (j : ℕ) : moment a.d a.w j = ∑ i, w₀ a i * (d₀ a i ^ 2) ^ j := by
  unfold IsZeroTail at hz
  rw [moment, sum_split]
  simp only [hz, zero_mul, Finset.sum_const_zero, add_zero, w₀, d₀, pow_mul]

include hz in
theorem V₀_gram : (V₀ a)ᵀ * V₀ a = G0 a.d a.w := by
  ext i j
  rw [Matrix.mul_apply, G0, Matrix.of_apply, moment_ref a hz]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.transpose_apply, V₀, Matrix.of_apply, pow_add]
  rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (w₀_pos a k).le]

include hz in
theorem V₀_shift : (V₀ a)ᵀ * diagonal (fun i => d₀ a i ^ 2) * V₀ a = G1 a.d a.w := by
  ext i j
  rw [Matrix.mul_apply, G1, Matrix.of_apply, moment_ref a hz]
  apply Finset.sum_congr rfl
  intro k _
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, V₀, Matrix.of_apply, pow_succ, pow_add]
  generalize h : Real.sqrt (w₀ a k) = x
  have hx := Real.sq_sqrt (w₀_pos a k).le
  rw [h] at hx
  rw [← hx]
  ring

include hz in
theorem V₀_unit : IsUnit (V₀ a) := by
  have h := (G0_posDef a).isUnit
  rw [← V₀_gram a hz] at h
  obtain ⟨B,hB⟩ := h.exists_left_inv
  exact Matrix.isUnit_of_left_inverse (show B * (V₀ a)ᵀ * V₀ a = 1 by rwa [mul_assoc])

include hz in
theorem V₀_cancel : V₀ a * (V₀ a)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (V₀_unit a hz))

def refModel (hz : IsZeroTail a.w) : ScalarModel a where
  O_R := G0_sqrt a * (V₀ a)⁻¹
  δ := d₀ a
  pos := d₀_pos a
  orth := by
    rw [transpose_mul, G0_symm, ← mul_assoc, mul_assoc _ (G0_sqrt a) (G0_sqrt a), G0_sq,
      ← V₀_gram a hz, ← mul_assoc, ← transpose_mul, V₀_cancel a hz,
      Matrix.transpose_one, one_mul, V₀_cancel a hz]
  spectral := by
    rw [K_square, transpose_mul, G0_symm, ← mul_assoc, ← mul_assoc, ← mul_assoc,
      mul_assoc _ (G0_sqrt a) (G0_invSqrt a), G0_cancel, mul_one,
      mul_assoc _ (G0_invSqrt a) (G0_sqrt a),
      mul_eq_one_comm.mp (G0_cancel a), mul_one, ← V₀_shift a hz,
      ← mul_assoc, ← mul_assoc, ← transpose_mul, V₀_cancel a hz, Matrix.transpose_one,
      one_mul, mul_assoc, V₀_cancel a hz, mul_one]

theorem ref_δ : (refModel a hz).δ = d₀ a := rfl

theorem ref_C_R : (refModel a hz).C_R = (V₀ a)⁻¹ := by
  change G0_invSqrt a * (G0_sqrt a * _) = _
  rw [← mul_assoc, mul_eq_one_comm.mp (G0_cancel a), one_mul]

theorem ref_C_L : (refModel a hz).C_L =
    (V₀ a)⁻¹ * diagonal (fun i => (d₀ a i)⁻¹) := by
  rw [ScalarModel.left_coeff, ref_C_R]
  rfl

theorem ref_z_f : (refModel a hz).z_f = fun i => Real.sqrt (w₀ a i) := by
  have h := congrArg (V₀ a *ᵥ ·) (refModel a hz).z_f_eq
  dsimp only at h
  rw [ref_C_R, mulVec_mulVec, V₀_cancel a hz, Matrix.one_mulVec, Matrix.mulVec_single_one] at h
  rw [h]
  funext i
  simp [V₀, firstIdx]

def pCoeff {a : MomentData n} (s : ScalarModel a) (u : Fin n → ℝ) := s.C_R *ᵥ u
def qCoeff {a : MomentData n} (s : ScalarModel a) (v : Fin n → ℝ) := s.C_L *ᵥ v

private theorem V₀_apply (x : Fin n → ℝ) (i : Fin n) :
    (V₀ a *ᵥ x) i = (∑ j : Fin n, x j * (d₀ a i ^ 2) ^ j.val) * Real.sqrt (w₀ a i) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [V₀, Matrix.of_apply]
  ring

/-- (11.6) 只在零尾权参考点使用原节点取样。 -/
theorem sampling (u v : Fin n → ℝ) (i : Fin n) :
    (∑ j : Fin n, pCoeff (refModel a hz) u j * (d₀ a i ^ 2) ^ j.val) =
        u i / Real.sqrt (w₀ a i) ∧
    d₀ a i * (∑ j : Fin n, qCoeff (refModel a hz) v j * (d₀ a i ^ 2) ^ j.val) =
        v i / Real.sqrt (w₀ a i) := by
  have h := (Real.sqrt_pos.mpr (w₀_pos a i)).ne'
  rw [eq_div_iff h, eq_div_iff h, mul_assoc (d₀ a i), ← V₀_apply, ← V₀_apply,
    pCoeff, qCoeff, ref_C_R, ref_C_L, mulVec_mulVec, mulVec_mulVec, V₀_cancel a hz,
    Matrix.one_mulVec, ← mul_assoc, V₀_cancel a hz, one_mul, Matrix.mulVec_diagonal,
    ← mul_assoc, mul_inv_cancel₀ (d₀_pos a i).ne', one_mul]
  exact ⟨rfl,rfl⟩

section Boundary
variable {a} (s : ScalarModel a)

/-- 对首一多项式 X^j ∏ (X - δ_h²)，只有最高次项可能有贡献。 -/
private theorem boundary_prod (S : Finset (Fin n)) (j : ℕ) (hj : j + S.card < n) :
    (∑ i, s.b_coord i * s.δ i * (s.δ i ^ 2) ^ j * s.z_f i *
      ∏ h ∈ S, (s.δ i ^ 2 - s.δ h ^ 2)) =
    ∑ i, s.b_coord i * s.δ i * (s.δ i ^ 2) ^ (j + S.card) * s.z_f i := by
  induction S using Finset.induction_on generalizing j with
  | empty => simp
  | @insert k S hk ih =>
    rw [Finset.card_insert_of_not_mem hk] at hj ⊢
    simp only [Finset.prod_insert hk]
    have h₁ := ih (j+1) (by omega)
    have h₂ := (ih j (by omega)).trans (s.boundary_zero _ (by omega))
    rw [show j + (S.card + 1) = j+1+S.card by omega, ← h₁]
    conv_rhs => rw [← sub_zero (∑ i, _), ← zero_mul (s.δ k ^ 2), ← h₂, Finset.sum_mul,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

/-- 拉格朗日分子在其余节点均为零。该公式适用于任意权模型。 -/
theorem boundary_formula (r : Fin n) :
    s.b_coord r * s.δ r * s.z_f r *
      (∏ h ∈ Finset.univ.erase r, (s.δ r ^ 2 - s.δ h ^ 2)) =
        (Real.sqrt (α a))⁻¹ := by
  have h := boundary_prod s (Finset.univ.erase r) 0 (by simp; have := a.hn; omega)
  rw [Fintype.sum_eq_single r] at h
  · simpa using h.trans (by simpa using s.boundary_last)
  · intro i hi
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩)
      (by exact sub_self _), mul_zero]

theorem b_coord_ne (r : Fin n) : s.b_coord r ≠ 0 := by
  intro he
  have h := boundary_formula s r
  rw [he, zero_mul, zero_mul, zero_mul] at h
  exact (inv_pos.mpr (Real.sqrt_pos.mpr (α_pos a))).ne h
end Boundary

/-! §11.9. 用子类型同时记录参数及其取值范围。 -/

abbrev Tail (n : ℕ) := {v : Fin n → ℝ // (∀ i, 0 < v i) ∧ ∑ i, v i = 1}
abbrev Time := Set.Ico (0 : ℝ) 1
def origin : Time := ⟨0, le_rfl, zero_lt_one⟩

def uniformTail (n : ℕ) : Fin n → ℝ := fun _ => (n : ℝ)⁻¹

def equalTail : Tail n := by
  have hn : 0 < n := by have := a.hn; omega
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  exact ⟨uniformTail n, fun _ => inv_pos.mpr hp, by
    simp [uniformTail, nsmul_eq_mul, mul_inv_cancel₀ hp.ne']⟩

def wPert (tail : Fin n → ℝ) (t : ℝ) (k : Fin (2*n)) :=
  Fin.append (fun i => (1-t) * w₀ a i) (fun i => t * tail i) (Fin.cast (two_mul n) k)

theorem wPert_front (v : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    wPert a v t (front i) = (1-t) * w₀ a i := by simp [wPert, front]
theorem wPert_back (v : Fin n → ℝ) (t : ℝ) (i : Fin n) :
    wPert a v t (back i) = t * v i := by
  unfold wPert back
  exact Fin.append_right (fun j => (1-t) * w₀ a j) (fun j => t * v j) i

include hz in
theorem wPert_zero (v : Fin n → ℝ) : wPert a v 0 = a.w := by
  funext k
  refine cases_split (P := fun k => wPert a v 0 k = a.w k) ?_ ?_ k
  · intro i; rw [wPert_front, sub_zero, one_mul]; rfl
  · intro i; rw [wPert_back, zero_mul, hz i]

def aPert (hz : IsZeroTail a.w) (v : Tail n) (t : Time) : MomentData n where
  hn := a.hn
  d := a.d
  w := wPert a v.val t.val
  inj := a.inj
  bounds := a.bounds
  nonneg := by
    apply cases_split
    · intro i; rw [wPert_front]; exact mul_nonneg (sub_nonneg.mpr t.property.2.le) (a.nonneg _)
    · intro i; rw [wPert_back]; exact mul_nonneg t.property.1 (v.property.1 i).le
  total := by
    have h : ∑ i, w₀ a i = 1 := by
      have h0 := a.total
      unfold IsZeroTail at hz
      rw [sum_split] at h0
      simpa [hz, w₀] using h0
    rw [sum_split]
    simp only [wPert_front, wPert_back, ← Finset.mul_sum, h, v.property.2, mul_one,
      sub_add_cancel]
  positive i := by
    rw [wPert_front]
    exact mul_pos (sub_pos.mpr t.property.2) (a.positive i)

variable (v : Tail n)

theorem aPert_zero : aPert a hz v origin = a := by
  cases a
  unfold aPert
  simp only [origin, wPert_zero _ hz]

theorem aPert_allPos (t : Time) (ht : 0 < t.val) : IsAllPos (aPert a hz v t).w := by
  refine cases_split (P := fun i => 0 < (aPert a hz v t).w i) (aPert a hz v t).positive ?_
  intro i
  change 0 < wPert a v.val t.val (back i)
  rw [wPert_back]
  exact mul_pos ht (v.property.1 i)

section Limits
variable {ι : Type*} {l : Filter ι} {A : Mat n} {F : ι → Mat n}

private theorem entry (h : Tendsto F l (𝓝 A)) (i j : Fin n) :
    Tendsto (fun t => F t i j) l (𝓝 (A i j)) :=
  (continuous_id.matrix_elem i j).continuousAt.tendsto.comp h

private theorem trans_lim (h : Tendsto F l (𝓝 A)) :
    Tendsto (fun t => (F t)ᵀ) l (𝓝 Aᵀ) :=
  continuous_id.matrix_transpose.continuousAt.tendsto.comp h

private theorem inv_lim (hu : IsUnit A) (h : Tendsto F l (𝓝 A)) :
    Tendsto (fun t => (F t)⁻¹) l (𝓝 A⁻¹) := by
  apply (continuousAt_matrix_inv A _).tendsto.comp h
  simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

private theorem entry_sq_le (B : Mat n) (i j : Fin n) :
    B i j ^ 2 ≤ (Bᵀ * B) j j := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
  exact Finset.single_le_sum (f := fun k => B k j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- 有界坐标盒的紧性。这里矩阵拓扑就是两层乘积拓扑。 -/
private def box (b : Fin n → ℝ) : Set (Mat n) :=
  Set.Icc (α := Fin n → Fin n → ℝ) (fun _ j => -b j) (fun _ j => b j)

private theorem compact_box (b : Fin n → ℝ) : IsCompact (box b) :=
  (isCompact_Icc (α := Fin n → Fin n → ℝ))

private theorem mem_box (B : Mat n) (b : Fin n → ℝ)
    (h : ∀ j, (Bᵀ * B) j j ≤ b j ^ 2) (hb : ∀ j, 0 ≤ b j) : B ∈ box b := by
  have hh (i j) := abs_le.mp (abs_le_of_sq_le_sq ((entry_sq_le B i j).trans (h j)) (hb j))
  exact ⟨fun i j => (hh i j).1, fun i j => (hh i j).2⟩

/-- 正半定平方根极限。列范数平方是对角元，故根最终落在同一个紧盒中。
任一聚点仍正半定，平方根唯一性确定其值。 -/
theorem sqrt_lim (hp : ∀ t, (F t).PosSemidef) (ha : A.PosSemidef)
    (h : Tendsto F l (𝓝 A)) :
    Tendsto (fun t => (hp t).sqrt) l (𝓝 ha.sqrt) := by
  let b (j : Fin n) := Real.sqrt (A j j + 1)
  apply (compact_box b).tendsto_nhds_of_unique_mapClusterPt
  · have he : ∀ᶠ t in l, ∀ j, F t j j < A j j + 1 :=
      eventually_all.mpr fun j => (entry h j j).eventually (gt_mem_nhds (by linarith))
    filter_upwards [he] with t ht
    apply mem_box _ _ _ (fun _ => Real.sqrt_nonneg _)
    intro j
    have hs : (hp t).sqrtᵀ = (hp t).sqrt := by
      rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (hp t).posSemidef_sqrt.1
    rw [hs, (hp t).sqrt_mul_self]
    by_cases hp' : 0 ≤ A j j + 1
    · rw [Real.sq_sqrt hp']; exact (ht j).le
    · exact (ht j).le.trans ((le_of_not_ge hp').trans (sq_nonneg _))
  intro B _ hB
  obtain ⟨u,hu,hlim⟩ := mapClusterPt_iff_ultrafilter.mp hB
  have hps : B.PosSemidef := by
    constructor
    · exact tendsto_nhds_unique_of_eventuallyEq
        (continuous_id.matrix_conjTranspose.continuousAt.tendsto.comp hlim) hlim
        (Eventually.of_forall fun t => (hp t).posSemidef_sqrt.1)
    · intro x
      have hc : Continuous (fun M : Mat n => star x ⬝ᵥ (M *ᵥ x)) :=
        continuous_const.matrix_dotProduct (continuous_id.matrix_mulVec continuous_const)
      exact ge_of_tendsto (hc.continuousAt.tendsto.comp hlim)
        (Eventually.of_forall fun t => (hp t).posSemidef_sqrt.2 x)
  apply hps.eq_sqrt_of_sq_eq ha
  rw [sq]
  exact tendsto_nhds_unique_of_eventuallyEq (hlim.mul hlim) (h.mono_left hu)
    (Eventually.of_forall fun t => (hp t).sqrt_mul_self)

end Limits

/-- 以任意合法参数为基点的矩阵极限。 -/
structure GramLimits (f : Time → MomentData n) (x : Time) (c : MomentData n) : Prop where
  gram0 : Tendsto (fun t => G0 (f t).d (f t).w) (𝓝 x) (𝓝 (G0 c.d c.w))
  gram1 : Tendsto (fun t => G1 (f t).d (f t).w) (𝓝 x) (𝓝 (G1 c.d c.w))
  sqrt0 : Tendsto (fun t => G0_sqrt (f t)) (𝓝 x) (𝓝 (G0_sqrt c))
  sqrt1 : Tendsto (fun t => G1_sqrt (f t)) (𝓝 x) (𝓝 (G1_sqrt c))
  inv0 : Tendsto (fun t => G0_invSqrt (f t)) (𝓝 x) (𝓝 (G0_invSqrt c))
  inv1 : Tendsto (fun t => G1_invSqrt (f t)) (𝓝 x) (𝓝 (G1_invSqrt c))
  rect : Tendsto (fun t => K (f t)) (𝓝 x) (𝓝 (K c))
  square : Tendsto (fun t => (K (f t))ᵀ * K (f t)) (𝓝 x) (𝓝 ((K c)ᵀ * K c))
  inverse : Tendsto (fun t => (G1 (f t).d (f t).w)⁻¹) (𝓝 x) (𝓝 (G1 c.d c.w)⁻¹)
  alpha : Tendsto (fun t => α (f t)) (𝓝 x) (𝓝 (α c))

theorem continuous_moment (j : ℕ) :
    Continuous (fun t : Time => moment a.d (wPert a v.val t.val) j) := by
  apply continuous_finset_sum
  intro i _
  apply Continuous.mul _ continuous_const
  refine cases_split (P := fun i => Continuous (fun t : Time => wPert a v.val t.val i)) ?_ ?_ i
  · intro k; simp_rw [wPert_front]; fun_prop
  · intro k; simp_rw [wPert_back]; fun_prop

theorem gramLimitsAt (x : Time) :
    GramLimits (aPert a hz v) x (aPert a hz v x) := by
  let f := aPert a hz v
  have h0 : Continuous (fun t => G0 (f t).d (f t).w) :=
    continuous_matrix fun i j => continuous_moment a v (i.val+j.val)
  have h1 : Continuous (fun t => G1 (f t).d (f t).w) :=
    continuous_matrix fun i j => continuous_moment a v (i.val+j.val+1)
  have r0 := sqrt_lim (fun t => (G0_posDef (f t)).posSemidef)
    (G0_posDef (f x)).posSemidef (h0.tendsto x)
  have r1 := sqrt_lim (fun t => (G1_posDef (f t)).posSemidef)
    (G1_posDef (f x)).posSemidef (h1.tendsto x)
  have i0 := inv_lim (Matrix.isUnit_of_right_inverse (G0_cancel (f x))) r0
  have i1 := inv_lim (Matrix.isUnit_of_right_inverse (G1_cancel (f x))) r1
  have k := r1.mul i0
  have hi := inv_lim (G1_posDef (f x)).isUnit (h1.tendsto x)
  exact ⟨h0.tendsto x, h1.tendsto x, r0, r1, i0, i1, k, (trans_lim k).mul k,
    hi, entry hi (lastIdx a) (lastIdx a)⟩

theorem gramLimits : GramLimits (aPert a hz v) origin a := by
  have h := gramLimitsAt a hz v origin
  rwa [aPert_zero] at h

/-! 简单谱的编号由一个固定排列指定。以第一列在每个特征方向的投影为正
来定向，U37 的循环性保证这种定向始终有定义。 -/

section Orientation
variable {a} (s : ScalarModel a) (π : Equiv.Perm (Fin n))

def anchor (a : MomentData n) := G0_sqrt a *ᵥ Pi.single (firstIdx a) 1

theorem z_anchor : s.z_f = s.O_Rᵀ *ᵥ anchor a := by
  rw [ScalarModel.z_f, ScalarModel.C_R, transpose_mul, G0_invSymm, ← G0_sq,
    mulVec_mulVec, ← mul_assoc, mul_assoc _ (G0_invSqrt a) (G0_sqrt a),
    mul_eq_one_comm.mp (G0_cancel a), mul_one, anchor, mulVec_mulVec]

def Oriented : Prop := Monotone (s.δ ∘ π) ∧ ∀ i, 0 < s.z_f i

private def permute : ScalarModel a where
  O_R := s.O_R.submatrix id π
  δ := s.δ ∘ π
  pos i := s.pos _
  orth := by
    rw [Matrix.transpose_submatrix, ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      s.orth, Matrix.submatrix_one_equiv]
  spectral := by
    rw [Matrix.transpose_submatrix]
    have h := congrArg (fun B : Mat n => B.submatrix π π) s.spectral
    dsimp only at h
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_mul _ _ _ id _ Function.bijective_id, Matrix.submatrix_diagonal_equiv] at h
    simpa only [Matrix.submatrix_id_id] using h

private def signs (i : Fin n) : ℝ := if 0 < s.z_f i then 1 else -1

private theorem sign_sq (i) : signs s i * signs s i = 1 := by
  unfold signs
  split <;> norm_num

private def orient : ScalarModel a where
  O_R := s.O_R * diagonal (signs s)
  δ := s.δ
  pos := s.pos
  orth := by
    rw [transpose_mul, Matrix.diagonal_transpose, ← mul_assoc, mul_assoc _ s.O_Rᵀ,
      s.orth, mul_one, Matrix.diagonal_mul_diagonal]
    simp [sign_sq]
  spectral := by
    rw [transpose_mul, Matrix.diagonal_transpose, ← mul_assoc, mul_assoc _ s.O_Rᵀ,
      mul_assoc _ (s.O_Rᵀ * _), s.spectral, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    apply congrArg diagonal
    funext i
    rw [mul_right_comm, sign_sq, one_mul]

private theorem orient_pos (i) : 0 < (orient s).z_f i := by
  rw [z_anchor]
  change 0 < ((s.O_R * diagonal (signs s))ᵀ *ᵥ anchor a) i
  rw [transpose_mul, Matrix.diagonal_transpose, ← mulVec_mulVec, ← z_anchor,
    Matrix.mulVec_diagonal, signs]
  split
  · simpa
  · rename_i h
    simpa using lt_of_le_of_ne (le_of_not_gt h) (s.z_f_ne i)

def ordered (a : MomentData n) (π : Equiv.Perm (Fin n)) : ScalarModel a :=
  orient (permute (model a) (π.symm.trans (Tuple.sort (model a).δ)))

theorem ordered_spec (a : MomentData n) (π : Equiv.Perm (Fin n)) :
    Oriented (ordered a π) π := by
  refine ⟨?_, orient_pos _⟩
  change Monotone (((model a).δ ∘ ⇑(π.symm.trans (Tuple.sort (model a).δ))) ∘ π)
  simpa [Function.comp_def] using (Tuple.monotone_sort (model a).δ)


private theorem overlap_orth {B : Mat n} (ho : Bᵀ * B = 1) :
    (s.O_Rᵀ * B)ᵀ * (s.O_Rᵀ * B) = 1 := by
  rw [transpose_mul, Matrix.transpose_transpose, ← mul_assoc, mul_assoc _ s.O_R,
    mul_eq_one_comm.mp s.orth, mul_one, ho]

private theorem overlap_match {B : Mat n} {d : Fin n → ℝ}
    (ho : Bᵀ * B = 1) (hp : ∀ j, 0 ≤ d j)
    (he : Bᵀ * ((K a)ᵀ * K a) * B = diagonal fun i => d i ^ 2)
    (i j : Fin n) (hij : (s.O_Rᵀ * B) i j ≠ 0) : s.δ i = d j := by
  have h : diagonal (fun i => s.δ i ^ 2) * (s.O_Rᵀ * B) =
      (s.O_Rᵀ * B) * diagonal (fun i => d i ^ 2) := by
    rw [← s.spectral, ← he, ← mul_assoc, mul_assoc _ s.O_R s.O_Rᵀ,
      mul_eq_one_comm.mp s.orth, mul_one, ← mul_assoc (s.O_Rᵀ * B), ← mul_assoc (s.O_Rᵀ * B),
      mul_assoc _ B Bᵀ, mul_eq_one_comm.mp ho, mul_one]
  have hh := congrArg (fun M : Mat n => M i j) h
  dsimp only at hh
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm] at hh
  exact (sq_eq_sq₀ (s.pos i).le (hp j)).mp (mul_left_cancel₀ hij hh)

private theorem match_column {B : Mat n} {d : Fin n → ℝ}
    (ho : Bᵀ * B = 1) (hp : ∀ j, 0 ≤ d j)
    (he : Bᵀ * ((K a)ᵀ * K a) * B = diagonal fun i => d i ^ 2)
    (j : Fin n) : ∃ i, s.δ i = d j := by
  by_contra! hn
  have hz (i) : (s.O_Rᵀ * B) i j = 0 :=
    by_contra fun h => hn i (overlap_match s ho hp he i j h)
  have h := congrArg (fun M : Mat n => M j j) (overlap_orth s ho)
  simp [Matrix.mul_apply, hz] at h

theorem oriented_unique (q : ScalarModel a) (hs : Oriented s π) (hq : Oriented q π) :
    s = q := by
  choose f hf using match_column s q.orth (fun j => (q.pos j).le) q.spectral
  have fi : Function.Injective f := by
    intro i j hij
    exact q.δ_injective (by rw [← hf, ← hf, hij])
  let e := Equiv.ofBijective f ⟨fi, Finite.surjective_of_injective fi⟩
  have hm : s.δ ∘ ⇑(π.trans e) = q.δ ∘ π := funext fun i => hf (π i)
  have hd : s.δ = q.δ := by
    have he := Tuple.unique_monotone hs.1 (σ := π) (τ := π.trans e) (hm.symm ▸ hq.1)
    exact funext fun i => by
      obtain ⟨j,rfl⟩ := π.surjective i
      exact congrFun (he.trans hm) j
  let R := s.O_Rᵀ * q.O_R
  have off (i j : Fin n) (hne : i ≠ j) : R i j = 0 := by
    apply Classical.byContradiction
    intro h
    have h' := overlap_match s q.orth (fun k => (q.pos k).le) q.spectral i j h
    rw [hd] at h'
    exact hne (q.δ_injective h')
  have hz : R *ᵥ q.z_f = s.z_f := by
    rw [z_anchor, z_anchor, mulVec_mulVec]
    unfold R
    rw [mul_assoc, mul_eq_one_comm.mp q.orth, mul_one]
  have hr : R = 1 := by
    ext i j
    rw [Matrix.one_apply]
    split
    · rename_i he
      subst j
      have hsq : R i i * R i i = 1 := by
        have he : Rᵀ * R = 1 := overlap_orth s q.orth
        have h := congrArg (fun M : Mat n => M i i) he
        dsimp only at h
        rw [Matrix.mul_apply, Fintype.sum_eq_single i, Matrix.transpose_apply,
          Matrix.one_apply_eq] at h
        · exact h
        · intro k hk; rw [off k i hk, mul_zero]
      have hp : 0 < R i i * q.z_f i := by
        have h := hs.2 i
        rw [← hz, Matrix.mulVec, dotProduct, Fintype.sum_eq_single i] at h
        · exact h
        · intro k hk; rw [off i k (Ne.symm hk), zero_mul]
      have hi := pos_of_mul_pos_left hp (hq.2 i).le
      nlinarith
    · exact off i j ‹_›
  have ho : s.O_R = q.O_R := by
    have h := congrArg (s.O_R * ·) hr
    dsimp only [R] at h
    rwa [← mul_assoc, mul_eq_one_comm.mp s.orth, one_mul, mul_one, eq_comm] at h
  cases s
  cases q
  congr

end Orientation

section Selection
variable {f : Time → MomentData n} {x : Time} {c : MomentData n}
  (g : GramLimits f x c) (π : Equiv.Perm (Fin n))

private theorem mv_lim {ι : Type*} {l : Filter ι} {F : ι → Mat n} {A : Mat n}
    {u : ι → Fin n → ℝ} {z : Fin n → ℝ}
    (h : Tendsto F l (𝓝 A)) (hu : Tendsto u l (𝓝 z)) :
    Tendsto (fun t => F t *ᵥ u t) l (𝓝 (A *ᵥ z)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (h.prodMk_nhds hu)

include g in
private theorem anchor_lim : Tendsto (fun t => anchor (f t)) (𝓝 x) (𝓝 (anchor c)) :=
  mv_lim g.sqrt0 (u := fun _ => (Pi.single (firstIdx c) 1 : Fin n → ℝ)) tendsto_const_nhds

/- 任意聚点仍给出有序且定向的正交对角化，故必为指定模型。 -/
include g in
theorem basis_lim (s : ∀ t, ScalarModel (f t)) (q : ScalarModel c)
    (hs : ∀ t, Oriented (s t) π) (hq : Oriented q π) :
    Tendsto (fun t => ((s t).O_R, (s t).δ)) (𝓝 x) (𝓝 (q.O_R, q.δ)) := by
  have hc := (compact_box (n := n) (fun _ => 1)).prod
    (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1))
  apply hc.tendsto_nhds_of_unique_mapClusterPt
  · apply Eventually.of_forall
    intro t
    constructor
    · apply mem_box
      · intro j; rw [(s t).orth, Matrix.one_apply_eq, one_pow]
      · intro j; exact zero_le_one
    · exact ⟨fun j => ((s t).pos j).le, fun j => ((s t).δ_bounds j).2.le⟩
  rintro ⟨B,d⟩ ⟨_,hd⟩ h
  obtain ⟨u,hu,hl⟩ := mapClusterPt_iff_ultrafilter.mp h
  have hB : Tendsto (fun t => (s t).O_R) (↑u) (𝓝 B) := hl.fst_nhds
  have hd' : Tendsto (fun t => (s t).δ) (↑u) (𝓝 d) := hl.snd_nhds
  have ho : Bᵀ * B = 1 :=
    tendsto_nhds_unique_of_eventuallyEq ((trans_lim hB).mul hB) tendsto_const_nhds
      (Eventually.of_forall fun t => (s t).orth)
  have hsq : Tendsto (fun t => fun i => (s t).δ i ^ 2) (↑u) (𝓝 fun i => d i ^ 2) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hd' i).pow 2
  have he : Bᵀ * ((K c)ᵀ * K c) * B = diagonal fun i => d i ^ 2 :=
    tendsto_nhds_unique_of_eventuallyEq (((trans_lim hB).mul (g.square.mono_left hu)).mul hB)
      (continuous_id.matrix_diagonal.continuousAt.tendsto.comp hsq)
      (Eventually.of_forall fun t => (s t).spectral)
  have hp (j) : 0 < d j := by
    obtain ⟨i,hi⟩ := match_column q ho hd.1 he j
    exact lt_of_lt_of_eq (q.pos i) hi
  let r : ScalarModel c := ⟨B,d,ho,hp,he⟩
  have hr : Oriented r π := by
    constructor
    · intro i j hij
      exact le_of_tendsto_of_tendsto (tendsto_pi_nhds.mp hd' (π i))
        (tendsto_pi_nhds.mp hd' (π j)) (Eventually.of_forall fun t => (hs t).1 hij)
    · intro i
      apply lt_of_le_of_ne _ (r.z_f_ne i).symm
      rw [z_anchor]
      apply ge_of_tendsto (tendsto_pi_nhds.mp
        (mv_lim (trans_lim hB) ((anchor_lim g).mono_left hu)) i)
      apply Eventually.of_forall
      intro t
      simpa only [z_anchor] using ((hs t).2 i).le
  exact congrArg (fun m : ScalarModel c => (m.O_R, m.δ)) (oriented_unique r π q hr hq)

end Selection

/-- 连续实值条件的自变量，依次为 δ、O_R、O_L、C_R、C_L、z_f、b。 -/
abbrev Coordinates (n : ℕ) :=
  (Fin n → ℝ) × Mat n × Mat n × Mat n × Mat n × (Fin n → ℝ) × (Fin n → ℝ)

def coords {a : MomentData n} (s : ScalarModel a) : Coordinates n :=
  (s.δ, s.O_R, s.O_L, s.C_R, s.C_L, s.z_f, s.b_coord)

structure ModelLimits {f : Time → MomentData n} (s : ∀ t, ScalarModel (f t))
    (x : Time) {c : MomentData n} (q : ScalarModel c) : Prop where
  delta : Tendsto (fun t => (s t).δ) (𝓝 x) (𝓝 q.δ)
  right : Tendsto (fun t => (s t).O_R) (𝓝 x) (𝓝 q.O_R)
  left : Tendsto (fun t => (s t).O_L) (𝓝 x) (𝓝 q.O_L)
  coeffR : Tendsto (fun t => (s t).C_R) (𝓝 x) (𝓝 q.C_R)
  coeffL : Tendsto (fun t => (s t).C_L) (𝓝 x) (𝓝 q.C_L)
  first : Tendsto (fun t => (s t).z_f) (𝓝 x) (𝓝 q.z_f)
  boundary : Tendsto (fun t => (s t).b_coord) (𝓝 x) (𝓝 q.b_coord)

theorem ModelLimits.joint {f : Time → MomentData n} {s : ∀ t, ScalarModel (f t)}
    {x : Time} {c : MomentData n} {q : ScalarModel c} (h : ModelLimits s x q) :
    Tendsto (fun t => coords (s t)) (𝓝 x) (𝓝 (coords q)) :=
  h.delta.prodMk_nhds (h.right.prodMk_nhds (h.left.prodMk_nhds
    (h.coeffR.prodMk_nhds (h.coeffL.prodMk_nhds (h.first.prodMk_nhds h.boundary)))))

theorem oriented_limits {f : Time → MomentData n} {x : Time} {c : MomentData n}
    (g : GramLimits f x c) (π : Equiv.Perm (Fin n))
    (s : ∀ t, ScalarModel (f t)) (q : ScalarModel c)
    (hs : ∀ t, Oriented (s t) π) (hq : Oriented q π) : ModelLimits s x q := by
  have h := basis_lim g π s q hs hq
  have hO : Tendsto (fun t => (s t).O_R) (𝓝 x) (𝓝 q.O_R) := h.fst_nhds
  have hd : Tendsto (fun t => (s t).δ) (𝓝 x) (𝓝 q.δ) := h.snd_nhds
  have hi : Tendsto (fun t => fun i => ((s t).δ i)⁻¹) (𝓝 x) (𝓝 fun i => (q.δ i)⁻¹) :=
    tendsto_pi_nhds.mpr fun i => (tendsto_pi_nhds.mp hd i).inv₀ (q.pos i).ne'
  have hD : Tendsto (fun t => (s t).Dinv) (𝓝 x) (𝓝 q.Dinv) :=
    continuous_id.matrix_diagonal.continuousAt.tendsto.comp hi
  have hL := (g.rect.mul hO).mul hD
  have hc := g.inv1.mul hL
  refine ⟨hd, hO, hL, g.inv0.mul hO, hc, ?_, ?_⟩
  · simp_rw [z_anchor]
    exact mv_lim (trans_lim hO) (anchor_lim g)
  · have hb := (g.alpha.sqrt).inv₀ (Real.sqrt_pos.mpr (α_pos c)).ne'
    exact hb.smul (mv_lim (trans_lim hc)
      (u := fun _ => (Pi.single (lastIdx c) 1 : Fin n → ℝ)) tendsto_const_nhds)

/-- 全区间可取 t_* = 1，以参考节点的排序固定编号。 -/
def pertModel (t : Time) : ScalarModel (aPert a hz v t) :=
  ordered (aPert a hz v t) (Tuple.sort (d₀ a))

theorem ref_oriented : Oriented (refModel a hz) (Tuple.sort (d₀ a)) := by
  refine ⟨Tuple.monotone_sort _, fun i => ?_⟩
  rw [ref_z_f]
  exact Real.sqrt_pos.mpr (w₀_pos a i)

theorem pertModel_zero :
    (pertModel a hz v origin).O_R = (refModel a hz).O_R ∧
    (pertModel a hz v origin).δ = (refModel a hz).δ := by
  unfold pertModel
  rw [aPert_zero, oriented_unique _ _ _ (ordered_spec _ _) (ref_oriented a hz)]
  exact ⟨rfl, rfl⟩

theorem modelLimits : ModelLimits (pertModel a hz v) origin (refModel a hz) :=
  oriented_limits (gramLimits a hz v) _ _ _ (fun _ => ordered_spec _ _) (ref_oriented a hz)

theorem continuous_coords : Continuous (fun t => coords (pertModel a hz v t)) := by
  rw [continuous_iff_continuousAt]
  intro x
  exact (oriented_limits (gramLimitsAt a hz v x) (Tuple.sort (d₀ a))
    (pertModel a hz v) (pertModel a hz v x) (fun _ => ordered_spec _ _) (ordered_spec _ _)).joint


/-- 供使用实数参数的调用者使用，区间外的延拓值不参与极限。 -/
def coordsAt (t : ℝ) : Coordinates n :=
  if h : t ∈ Set.Ico (0 : ℝ) 1 then coords (pertModel a hz v ⟨t,h⟩)
  else coords (refModel a hz)

theorem coordsWithin :
    Tendsto (coordsAt a hz v) (𝓝[Set.Ico 0 1] 0) (𝓝 (coords (refModel a hz))) := by
  rw [tendsto_nhdsWithin_iff_subtype (show (0 : ℝ) ∈ Set.Ico 0 1 from origin.property)]
  apply (modelLimits a hz v).joint.congr'
  exact Eventually.of_forall fun t => by simp [coordsAt, t.property]

/-- 在固定原节点上的取样只传递极限。 -/
theorem sampling_limits (u y : Fin n → ℝ) (i : Fin n) :
    Tendsto (fun t => ∑ j : Fin n,
      pCoeff (pertModel a hz v t) u j * (d₀ a i ^ 2) ^ j.val)
      (𝓝 origin) (𝓝 (u i / Real.sqrt (w₀ a i))) ∧
    Tendsto (fun t => d₀ a i * ∑ j : Fin n,
      qCoeff (pertModel a hz v t) y j * (d₀ a i ^ 2) ^ j.val)
      (𝓝 origin) (𝓝 (y i / Real.sqrt (w₀ a i))) := by
  have h := modelLimits a hz v
  rw [← (sampling a hz u y i).1, ← (sampling a hz u y i).2]
  constructor
  · exact tendsto_finset_sum _ fun j _ =>
      (tendsto_pi_nhds.mp (mv_lim h.coeffR (tendsto_const_nhds (x := u))) j).mul
        tendsto_const_nhds
  · exact tendsto_const_nhds.mul (tendsto_finset_sum _ fun j _ =>
      (tendsto_pi_nhds.mp (mv_lim h.coeffL (tendsto_const_nhds (x := y))) j).mul
        tendsto_const_nhds)

/-- 同时保持有限多个严格不等式。只需在参考点连续。 -/
theorem stable {ι : Type*} [Finite ι] (φ : ι → Coordinates n → ℝ)
    (hc : ∀ i, ContinuousAt (φ i) (coords (refModel a hz)))
    (hp : ∀ i, 0 < φ i (coords (refModel a hz))) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∀ t : Time, 0 < t.val → t.val < t₀ →
      IsAllPos (aPert a hz v t).w ∧ ∀ i, 0 < φ i (coords (pertModel a hz v t)) := by
  have he : ∀ᶠ t in 𝓝 origin, ∀ i, 0 < φ i (coords (pertModel a hz v t)) :=
    eventually_all.mpr fun i => ((hc i).tendsto.comp (modelLimits a hz v).joint).eventually
      (lt_mem_nhds (hp i))
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min ε (1/2), lt_min hε (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num),
    fun t ht ht' => ⟨aPert_allPos a hz v t ht, h ?_⟩⟩
  change dist t.val (0 : ℝ) < ε
  rw [Real.dist_0_eq_abs, abs_of_pos ht]
  exact (lt_min_iff.mp ht').1

/-! 交付接口。边界结论不需要零尾权，参考点的精确等式单独列出。 -/

structure BoundaryFacts {a : MomentData n} (s : ScalarModel a) : Prop where
  formula : ∀ r, s.b_coord r * s.δ r * s.z_f r *
    (∏ h ∈ Finset.univ.erase r, (s.δ r ^ 2 - s.δ h ^ 2)) = (Real.sqrt (α a))⁻¹
  nonzero : ∀ r, s.b_coord r ≠ 0

structure ReferenceFacts (a : MomentData n) (hz : IsZeroTail a.w) : Prop where
  unit : IsUnit (V₀ a)
  gram : (V₀ a)ᵀ * V₀ a = G0 a.d a.w
  shift : (V₀ a)ᵀ * diagonal (fun i => d₀ a i ^ 2) * V₀ a = G1 a.d a.w
  right : (refModel a hz).O_R = G0_sqrt a * (V₀ a)⁻¹
  delta : (refModel a hz).δ = d₀ a
  first : (refModel a hz).z_f = fun i => Real.sqrt (w₀ a i)
  coeffR : (refModel a hz).C_R = (V₀ a)⁻¹
  coeffL : (refModel a hz).C_L = (V₀ a)⁻¹ * diagonal (fun i => (d₀ a i)⁻¹)
  sample : ∀ (u y : Fin n → ℝ) (i : Fin n),
    (∑ j : Fin n, pCoeff (refModel a hz) u j * (d₀ a i ^ 2) ^ j.val) =
        u i / Real.sqrt (w₀ a i) ∧
    d₀ a i * (∑ j : Fin n, qCoeff (refModel a hz) y j * (d₀ a i ^ 2) ^ j.val) =
        y i / Real.sqrt (w₀ a i)

structure PerturbationFacts (a : MomentData n) (hz : IsZeroTail a.w) (v : Tail n) : Prop where
  initial : wPert a v.val 0 = a.w
  positive : ∀ t : Time, 0 < t.val → IsAllPos (aPert a hz v t).w
  atZero : (pertModel a hz v origin).O_R = (refModel a hz).O_R ∧
    (pertModel a hz v origin).δ = (refModel a hz).δ
  matrices : GramLimits (aPert a hz v) origin a
  limits : ModelLimits (pertModel a hz v) origin (refModel a hz)
  continuous : Continuous (fun t => coords (pertModel a hz v t))
  withinLimit : Tendsto (coordsAt a hz v) (𝓝[Set.Ico 0 1] 0) (𝓝 (coords (refModel a hz)))
  strict : ∀ {ι : Type*} [Finite ι] (φ : ι → Coordinates n → ℝ),
    (∀ i, ContinuousAt (φ i) (coords (refModel a hz))) →
    (∀ i, 0 < φ i (coords (refModel a hz))) →
    ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ∀ t : Time, 0 < t.val → t.val < t₀ →
      IsAllPos (aPert a hz v t).w ∧ ∀ i, 0 < φ i (coords (pertModel a hz v t))

theorem perturbationFacts : PerturbationFacts a hz v :=
  ⟨wPert_zero a hz _, aPert_allPos a hz v, pertModel_zero a hz v, gramLimits a hz v,
    modelLimits a hz v, continuous_coords a hz v, coordsWithin a hz v,
    fun φ => stable a hz v φ⟩

theorem uniformPerturbation : PerturbationFacts a hz (equalTail a) :=
  perturbationFacts a hz (equalTail a)

/-- U39。任意模型的边界公式、零尾权的 (11.6) 以及全正权连续选择。 -/
theorem result (a : MomentData n) :
    (∀ s : ScalarModel a, BoundaryFacts s) ∧
    ∀ hz : IsZeroTail a.w, ReferenceFacts a hz ∧ ∀ v : Tail n, PerturbationFacts a hz v :=
  ⟨fun s => ⟨boundary_formula s, b_coord_ne s⟩, fun hz =>
    ⟨⟨V₀_unit a hz, V₀_gram a hz, V₀_shift a hz, rfl, ref_δ a hz,
      ref_z_f a hz, ref_C_R a hz, ref_C_L a hz, sampling a hz⟩, perturbationFacts a hz⟩⟩

end
end Compression.Work.U39

