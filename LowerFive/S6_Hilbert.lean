import LowerFive.S6_Nets
import LowerFive.S6_Lifting

/-! Hilbert–Schmidt coordinates, with the factor √n kept in the radius. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm InnerProductSpace
open Module
abbrev Vec (n : ℕ) := EuclideanSpace ℂ (Fin n)

def flat (A : Mat n) : EuclideanSpace ℂ (Idx n) :=
  (EuclideanSpace.equiv _ _).symm (fun p => A p.1 p.2)
@[simp] theorem flat_apply (A : Mat n) (a b : Fin n) : flat A (a,b) = A a b := rfl
theorem flat_add (A B : Mat n) : flat (A+B) = flat A + flat B := rfl
theorem flat_sub (A B : Mat n) : flat (A-B) = flat A - flat B := rfl
theorem flat_smul (c : ℂ) (A : Mat n) : flat (c • A) = c • flat A := rfl

theorem flat_sq (A : Mat n) : ‖flat A‖^2 = ∑ i, ∑ j, ‖A i j‖^2 := by
  rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_prod_type]; rfl

theorem flat_star (A : Mat n) : ‖flat (star A)‖ = ‖flat A‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [flat_sq,flat_sq,Finset.sum_comm]
  simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,norm_star]

theorem flat_energy (A : Mat n) : energy A = ‖flat A‖^2 / n := by
  rw [energy,trn,← Complex.ofReal_natCast,Complex.div_ofReal_re,flat_sq,Finset.sum_comm]
  simp only [Matrix.trace,Matrix.diag_apply, Matrix.mul_apply,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,Complex.re_sum,Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow,Complex.ofReal_re]

theorem energy_small {α : Type*} {L : Filter α} {s : α → ℕ} {A : ∀ i, Mat (s i)}
    (h : Tendsto (fun i => energy (A i)) L (𝓝 0)) (hn : ∀ᶠ i in L, 0 < s i)
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ i in L, ‖flat (A i)‖ ≤ t * Real.sqrt (s i) := by
  filter_upwards [h.eventually_lt_const (pow_pos ht 2),hn] with i hi hi'
  rw [flat_energy,div_lt_iff₀ (by positivity : 0 < (s i:ℝ))] at hi
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact hi.le

theorem flat_op (A : Mat n) : ‖flat A‖ ≤ ‖A‖ * Real.sqrt n := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [flat_sq,Finset.sum_comm,mul_pow,Real.sq_sqrt (by positivity)]
  have h (j : Fin n) : ∑ i, ‖A i j‖^2 ≤ ‖A‖^2 := by
    have hh := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j 1)
    rw [EuclideanSpace.norm_single,norm_one,mul_one] at hh
    have hk := pow_le_pow_left₀ (norm_nonneg _) hh 2
    rw [PiLp.norm_sq_eq_of_L2] at hk
    change ∑ i, ‖(A.mulVec (Pi.single j 1)) i‖^2 ≤ ‖A‖^2 at hk
    rw [Matrix.mulVec_single_one] at hk
    exact hk
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_comm]
    using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)

def dyad (u v : Vec n) : Mat n := Matrix.of fun i j => u i * star (v j)

theorem dyad_le {u v : Vec n} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖flat (dyad u v)‖ ≤ 1 := by
  apply (sq_le_one_iff₀ (norm_nonneg _)).mp
  have h : ‖flat (dyad u v)‖^2 = ‖u‖^2 * ‖v‖^2 := by
    rw [flat_sq, PiLp.norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2, Finset.sum_mul]
    simp only [dyad,Matrix.of_apply,norm_mul,norm_star,mul_pow,Finset.mul_sum]
  rw [h]
  exact mul_le_one₀ (pow_le_one₀ (norm_nonneg _) hu) (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hv)

def applyMat (A : Mat n) : Vec n →L[ℂ] Vec n :=
  (Matrix.toEuclideanLin A).toContinuousLinearMap

theorem dyad_inner (A : Mat n) (u v : Vec n) :
    ⟪flat (dyad u v),flat A⟫_ℝ = ⟪u,applyMat A v⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Complex.inner]
  change (∑ j, (A i j * star (u i * star (v j))).re) =
    ((∑ j, A i j * v j) * star (u i)).re
  simp only [star_mul,star_star,Finset.sum_mul,mul_assoc,Complex.re_sum]

theorem vector_large (A : Mat n) (h : 0 < ‖A‖) :
    ∃ v : Vec n, ‖v‖ ≤ 1 ∧ 3*‖A‖/4 < ‖applyMat A v‖ := by
  let f := applyMat A
  by_contra! hn
  have he : ‖A‖ ≤ 3*‖A‖/4 := by
    change ‖f‖ ≤ _
    apply f.opNorm_le_bound (by positivity)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hh := hn (‖x‖⁻¹ • x) (by rw [norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])
    change ‖f _‖ ≤ _ at hh
    rw [← Complex.coe_smul,map_smul,norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
      inv_mul_le_iff₀ (norm_pos_iff.mpr hx),mul_comm] at hh
    exact hh
  linarith

theorem net_detect {S : Finset (Vec n)} (hb : ∀ x ∈ S, ‖x‖ ≤ 1)
    (hs : Net (1/8) {x : Vec n | ‖x‖ ≤ 1} S) (A : Mat n) (h : 0 < ‖A‖) :
    ∃ u ∈ S, ∃ v ∈ S, ‖A‖/2 < ⟪flat (dyad u v),flat A⟫_ℝ := by
  let f := applyMat A
  obtain ⟨v,hv,hv'⟩ := vector_large A h
  change 3*‖A‖/4 < ‖f v‖ at hv'
  have hpos : 0 < ‖f v‖ := by linarith
  let u := ‖f v‖⁻¹ • f v
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hpos.ne']
  have he : ⟪u,f v⟫_ℝ = ‖f v‖ := by
    unfold u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq,sq,
      ← mul_assoc,inv_mul_cancel₀ hpos.ne',one_mul]
  obtain ⟨a,ha,ha'⟩ := hs u hu.le
  obtain ⟨b,hb',hb''⟩ := hs v hv
  refine ⟨a,ha,b,hb',?_⟩
  have h₁ := (le_abs_self _).trans ((abs_real_inner_le_norm (u-a) (f v)).trans
    (mul_le_mul ha' (f.unit_le_opNorm v hv) (norm_nonneg _) (by norm_num)))
  have h₂ := (le_abs_self _).trans ((abs_real_inner_le_norm a (f (v-b))).trans
    (mul_le_mul (hb a ha) ((f.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hb'' (norm_nonneg f))) (norm_nonneg _) zero_le_one))
  rw [inner_sub_left,he] at h₁
  rw [map_sub, inner_sub_right] at h₂
  rw [dyad_inner]
  change ‖A‖/2 < ⟪a,f b⟫_ℝ
  have hnorm : ‖f‖ = ‖A‖ := rfl
  linarith

end Compression.LowerFive.Ch06
