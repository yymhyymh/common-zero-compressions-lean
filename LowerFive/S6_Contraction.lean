import LowerFive.S6_Shift

/-! Complexification and contraction of the first variation against
matrix units. Each insertion splits one normalized trace into two. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
open MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
variable {ι : Type u} {n : ℕ}

abbrev Variation (ι : Type u) (n : ℕ) := Mat n →ₗ[ℂ] Obs ι n

def insertion (A B : Obs ι n) : Variation ι n where
  toFun H := A * fixed ι H * B
  map_add' H K := by rw [map_add,mul_add,add_mul]
  map_smul' c H := by rw [map_smul,mul_smul_comm,smul_mul_assoc]; rfl

def testLinear (i j : Fin n) (X : Obs ι n) : Obs ι n →ₗ[ℂ] Func ι n where
  toFun := diffTest i j X
  map_add' D E := by
    simp only [diffTest,map_add,add_mul,mul_add]
    abel
  map_smul' c D := by
    simp only [diffTest,map_smul,mul_smul_comm,smul_mul_assoc,smul_sub,RingHom.id_apply]

def basisM (i j : Fin n) : Mat n := Matrix.stdBasisMatrix i j 1

def contraction (X : Obs ι n) : Variation ι n →ₗ[ℂ] ℂ where
  toFun D := (∑ i, ∑ j, expect ι n (testLinear i j X (D (basisM i j)))) / (n:ℂ)^2
  map_add' D E := by simp [Finset.sum_add_distrib,add_div]
  map_smul' c D := by simp [← Finset.mul_sum, mul_div_assoc]

theorem complexify_zero (f : Mat n →ₗ[ℂ] ℂ) (h : ∀ H, star H = -H → f H = 0) (H : Mat n) :
    f H = 0 := by
  have a := h (H-star H) (by simp)
  have b := h (Complex.I • (H+star H)) (by simp [star_smul,add_comm])
  rw [map_sub,sub_eq_zero] at a
  rw [map_smul,map_add,smul_eq_mul,mul_eq_zero] at b
  have e := b.resolve_left Complex.I_ne_zero
  linear_combination (e + a) / 2

theorem contraction_zero {X : Obs ι n} (hx : X ∈ unitary (Obs ι n)) (D : Variation ι n)
    (hd : ∀ H, star H = -H → ∃ s : Shift ι n, Moves s X (D H)) :
    contraction X D = 0 := by
  have hh (i j) : expect ι n (testLinear i j X (D (basisM i j))) = 0 := by
    apply complexify_zero ((expect ι n).toLinearMap.comp ((testLinear i j X).comp D)) _ (basisM i j)
    intro H hH
    obtain ⟨s,hs⟩ := hd H hH
    exact hs.cancel hx.1 hx.2 i j
  change (∑ i, ∑ j, expect ι n (testLinear i j X (D (basisM i j)))) / (n:ℂ)^2 = 0
  simp only [hh, Finset.sum_const_zero,zero_div]

theorem basisM_mul (A B : Mat n) (i j : Fin n) : (A * basisM i j * B) i j = A i i * B j j := by
  simp [Matrix.mul_apply,basisM, Matrix.stdBasisMatrix, ite_and]

theorem sum_basisM (X : Mat n) : ∑ i, ∑ j, X i j • basisM i j = X := by
  ext a b
  simp [Matrix.sum_apply,basisM,Matrix.stdBasisMatrix,ite_and]

theorem cut_formula (X A B : Mat n) :
    (∑ i, ∑ j, ((A * basisM i j * B) i j * trn (star X) -
      X i j * trn (star X * (A * basisM i j * B) * star X))) / (n:ℂ)^2 =
    trn A * trn B * trn (star X) - trn (star X * (A * X * B) * star X) / (n:ℂ)^2 := by
  let L : Mat n →ₗ[ℂ] ℂ :=
    { toFun H := nt (star X * (A * H * B) * star X)
      map_add' H K := by simp only [mul_add,add_mul,map_add]
      map_smul' c H := by simp only [mul_smul_comm,smul_mul_assoc,map_smul,RingHom.id_apply] }
  have hh : ∑ i, ∑ j, X i j * trn (star X * (A * basisM i j * B) * star X) =
      trn (star X * (A * X * B) * star X) := by
    have e := congrArg L (sum_basisM X)
    simp only [map_sum,map_smul,smul_eq_mul] at e
    exact e
  simp only [Finset.sum_sub_distrib,hh,sub_div,basisM_mul,← Finset.sum_mul,← Finset.mul_sum]
  simp only [trn,Matrix.trace,Matrix.diag_apply]
  ring

theorem contraction_insert (X A B : Obs ι n) :
    contraction X (insertion A B) =
    expect ι n (obsTrace A * obsTrace B * obsTrace (star X) -
      ((n:ℂ)^2)⁻¹ • obsTrace (star X * (A * X * B) * star X)) := by
  change (∑ i, ∑ j, expect ι n (testLinear i j X (insertion A B (basisM i j)))) / (n:ℂ)^2 = _
  simp only [← map_sum, div_eq_inv_mul, ← smul_eq_mul, ← map_smul (expect ι n)]
  congr 1
  ext q
  simp only [ContinuousMap.smul_apply,ContinuousMap.sum_apply,ContinuousMap.sub_apply,
    ContinuousMap.mul_apply,ContinuousMap.star_apply,obsTrace_eval, smul_eq_mul, ← div_eq_inv_mul]
  exact cut_formula (X q) (A q) (B q)


end Compression.LowerFive.Ch06
