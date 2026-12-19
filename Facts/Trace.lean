import Facts.Projections
import Mathlib.Analysis.SpecialFunctions.Complex.Log

noncomputable section
namespace Compression.Library.II1
open Compression.Book
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable (F : II1 M)

def n1 (x : M) : ℝ := F.tr (F.modulus x)
def n2sq (x : M) : ℝ := F.tr (star x*x)
def n2 (x : M) : ℝ := Real.sqrt (F.n2sq x)

theorem n1_nonneg (x : M) : 0 ≤ F.n1 x := by
  obtain ⟨a,ha⟩ := (F.pol x).pos
  rw [n1,modulus,ha]
  exact F.positive a

theorem n2sq_nonneg (x : M) : 0 ≤ F.n2sq x := F.positive x

theorem n2_sq (x : M) : F.n2 x ^ 2 = F.n2sq x :=
  Real.sq_sqrt (F.n2sq_nonneg x)

theorem n2_zero {x : M} (h : F.n2 x = 0) : x = 0 := by
  apply F.faithful
  change F.n2sq x = 0
  rw [← F.n2_sq,h]
  norm_num

/-- T01. Trace Cauchy-Schwarz. The two factors are squared L² norms. -/
axiom traceCS (F : II1 M) (x y : M) :
    ‖F.tau (star x*y)‖ ^ 2 ≤ F.n2sq x * F.n2sq y

/-- T02. Finite trace duality; the polar partial isometry attains the bound. -/
axiom traceDual (F : II1 M) (x : M) :
    (∀ a : M, ‖F.tau (a*x)‖ ≤ ‖a‖ * F.n1 x) ∧
      ∃ a : M, ‖a‖ ≤ 1 ∧ ‖F.tau (a*x)‖ = F.n1 x

theorem holder (a x : M) : ‖F.tau (a*x)‖ ≤ ‖a‖ * F.n1 x := (F.traceDual x).1 a

theorem unit_bound {a : M} (ha : ‖a‖ ≤ 1) (x : M) : ‖F.tau (a*x)‖ ≤ F.n1 x := by
  exact (F.holder a x).trans ((mul_le_mul_of_nonneg_right ha (F.n1_nonneg x)).trans
    (one_mul _).le)

theorem n1_add (x y : M) : F.n1 (x+y) ≤ F.n1 x + F.n1 y := by
  obtain ⟨a,ha,h⟩ := (F.traceDual (x+y)).2
  rw [← h,mul_add,map_add]
  exact (norm_add_le _ _).trans (add_le_add (F.unit_bound ha x) (F.unit_bound ha y))

theorem n1_weighted {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → M)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    F.n1 (∑ i ∈ s, w i • x i) ≤ ∑ i ∈ s, w i * F.n1 (x i) := by
  obtain ⟨a,ha,h⟩ := (F.traceDual (∑ i ∈ s, w i • x i)).2
  rw [← h, Finset.mul_sum, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  rw [mul_smul_comm]
  change ‖(F.tau.restrictScalars ℝ) (w i • (a * x i))‖ ≤ _
  rw [map_smul, norm_smul, Real.norm_of_nonneg (hw i hi)]
  exact mul_le_mul_of_nonneg_left (F.unit_bound ha (x i)) (hw i hi)

theorem n2sq_bound (x : M) : F.n2sq x ≤ ‖x‖ * F.n1 x := by
  have h := F.holder (star x) x
  rw [norm_star] at h
  exact (Complex.re_le_norm _).trans h

theorem n1_sq_bound (x : M) : F.n1 x ^ 2 ≤ F.rk x * F.n2sq x := by
  let r := F.rs x
  let a := F.modulus x
  have hr : Projection r := (F.rs_spec x).proj
  have ha : r*a = a := (F.pol x).absSupport.fix
  have haa : star a*a = star x*x := by
    dsimp only [a,modulus]
    rw [(F.pol x).sa,(F.pol x).sq]
  have h := F.traceCS r a
  rw [n2sq,n2sq,hr.sa,hr.sq,ha,haa] at h
  have h0 : F.n1 x ≤ ‖F.tau a‖ := Complex.re_le_norm _
  rw [F.rk_right]
  exact (pow_le_pow_left₀ (F.n1_nonneg x) h0 2).trans h

theorem n1_bound (x : M) : F.n1 x ≤ Real.sqrt (F.rk x) * F.n2 x := by
  have h := Real.sqrt_le_sqrt (F.n1_sq_bound x)
  rw [Real.sqrt_sq (F.n1_nonneg x),Real.sqrt_mul (F.rk_nonneg x)] at h
  exact h

theorem n1_rank (x : M) : F.n1 x ≤ ‖x‖ * F.rk x := by
  by_cases h : F.n1 x = 0
  · rw [h]; exact mul_nonneg (norm_nonneg _) (F.rk_nonneg x)
  have hpos := lt_of_le_of_ne (F.n1_nonneg x) (Ne.symm h)
  apply le_of_mul_le_mul_right _ hpos
  calc
    F.n1 x * F.n1 x = F.n1 x ^ 2 := (sq _).symm
    _ ≤ F.rk x * F.n2sq x := F.n1_sq_bound x
    _ ≤ F.rk x * (‖x‖ * F.n1 x) :=
      mul_le_mul_of_nonneg_left (F.n2sq_bound x) (F.rk_nonneg x)
    _ = ‖x‖ * F.rk x * F.n1 x := by rw [← mul_assoc,mul_comm (F.rk x)]

theorem tau_rank (x : M) : ‖F.tau x‖ ≤ ‖x‖ * F.rk x := by
  haveI : Nontrivial M := ⟨0, 1, fun h => zero_ne_one (by
    simpa only [map_zero,F.one] using congrArg F.tau h : (0:ℂ) = 1)⟩
  have hu : ‖(1:M)‖ ≤ 1 := (norm_one).le
  have h := F.unit_bound hu x
  rw [one_mul] at h
  exact h.trans (F.n1_rank x)

end Compression.Library.II1
end
