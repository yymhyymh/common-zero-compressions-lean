import LowerFive.S7_Flow

/-! Matrix-unit contraction of the first variation of W[a,b] tr(W*). -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {n : ℕ}

def trN (n : ℕ) (A : M n) := (n : ℂ)⁻¹ * A.trace

def τ (u : U n) := trN n u

lemma ctr {Ω : Type} [TopologicalSpace Ω] {w : Ω → U n} (h : Continuous w) :
    Continuous (fun x => τ (w x)) :=
  continuous_const.mul (continuous_subtype_val.comp h).matrix_trace

@[simp] theorem tr_one [NeZero n] : τ (1 : U n) = 1 := by
  simp [τ, trN, Nat.cast_ne_zero.mpr (NeZero.ne n)]

lemma tr_mul (A B : U n) : τ (A * B) = τ (B * A) := by
  simp only [τ, trN, val_mul, trace_mul_comm (A : M n) (B : M n)]

@[simp] lemma tr_inv (u : U n) : τ u⁻¹ = conj (τ u) := by
  simp [τ, trN, Matrix.star_eq_conjTranspose]

lemma tr_sq (u : U n) : τ u * τ u⁻¹ = (↑(‖τ u‖ ^ 2) : ℂ) := by
  rw [tr_inv, Complex.mul_conj, Complex.normSq_eq_norm_sq]

theorem tr_bound (u : U n) : ‖τ u‖ ≤ 1 := by
  rw [τ, trN, norm_mul, norm_inv, Complex.norm_natCast]
  rcases eq_zero_or_pos n with h|h
  · simp [h]
  rw [inv_mul_le_iff₀ (by positivity : 0 < (n : ℝ)), mul_one]
  calc
    _ ≤ ∑ i : Fin n, ‖(u : M n) i i‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
      entry_norm_bound_of_unitary u.prop i i
    _ = _ := by simp

lemma entry_E (A B : M n) (a b : Fin n) :
    (A * E a b * B) a b = A a a * B b b := by
  simp [E, Matrix.mul_apply, Matrix.stdBasisMatrix, ite_and]

lemma trace_E (A : M n) (a b : Fin n) :
    (E a b * A).trace = A b a := by
  simp [E, Matrix.trace, Matrix.mul_apply, Matrix.stdBasisMatrix, ite_and]

lemma trace_pair (A B : M n) : (∑ a, ∑ b, A a b * B b a) = (A * B).trace := by
  simp [Matrix.trace, Matrix.mul_apply]

/-- Negative variation of the inverse, written without taking the adjoint of D.
This expression remains complex linear in D. -/
def entryVar (w : U n) (a b : Fin n) (D : M n) : ℂ :=
  D a b * τ w⁻¹ - (w : M n) a b *
    trN n (star (w : M n) * D * star (w : M n))

lemma entryVar_add (w : U n) (a b : Fin n) (D F : M n) :
    entryVar w a b (D + F) = entryVar w a b D + entryVar w a b F := by
  simp only [entryVar, trN, Matrix.add_apply, mul_add, add_mul, trace_add]
  ring

lemma entryVar_sub (w : U n) (a b : Fin n) (D F : M n) :
    entryVar w a b (D - F) = entryVar w a b D - entryVar w a b F := by
  simp only [entryVar, trN, Matrix.sub_apply, mul_sub, sub_mul, trace_sub]
  ring

lemma entryVar_smul (w : U n) (a b : Fin n) (z : ℂ) (D : M n) :
    entryVar w a b (z • D) = z * entryVar w a b D := by
  simp only [entryVar, trN, Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, trace_smul,
    smul_eq_mul]
  ring

def loop (w : U n) (D : M n → M n) :=
  scaledSum n fun a b => entryVar w a b (D (E a b))

lemma loop_add (w : U n) (D F : M n → M n) :
    loop w (fun H => D H + F H) = loop w D + loop w F := by
  simp only [loop, scaledSum, entryVar_add, Finset.sum_add_distrib, mul_add]

lemma loop_sub (w : U n) (D F : M n → M n) :
    loop w (fun H => D H - F H) = loop w D - loop w F := by
  simp only [loop, scaledSum, entryVar_sub, Finset.sum_sub_distrib, mul_sub]

@[simp] lemma loop_zero (w : U n) : loop w (fun _ => 0) = 0 := by
  simp [loop, scaledSum, entryVar, trN]

/-- No relation among the unitary matrices is needed to bound the last trace. -/
theorem loop_insert (w A B : U n) :
    loop w (fun H => (A : M n) * H * (B : M n)) =
      τ A * τ B * τ w⁻¹ - ((n : ℂ)^2)⁻¹ * τ (w * (B * w⁻¹ * w⁻¹ * A)) := by
  have ht (a b : Fin n) :
      (star (w : M n) * ((A : M n) * E a b * (B : M n)) * star (w : M n)).trace =
      (↑(B * w⁻¹ * w⁻¹ * A) : M n) b a := by
    rw [← trace_E (↑(B * w⁻¹ * w⁻¹ * A) : M n) a b]
    simp only [val_mul, val_inv]
    simp only [mul_assoc]
    rw [← mul_assoc, trace_mul_comm (star (w : M n) * (A : M n))]
    simp only [mul_assoc]
  simp only [loop, scaledSum, entryVar, trN, ht, entry_E, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]
  have hp := trace_pair (w : M n) (↑(B * w⁻¹ * w⁻¹ * A) : M n)
  simp only [τ, trN, val_mul, val_inv] at hp ⊢
  rw [← hp]
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [mul_left_comm ((w : M n) _ _) (n : ℂ)⁻¹, ← Finset.mul_sum]
  ring

lemma cin_entryVar {Ω : Type} [TopologicalSpace Ω] {w : Ω → U n} {D : Ω → M n}
    (hw : Continuous w) (hd : Continuous D) (a b : Fin n) :
    Continuous (fun x => entryVar (w x) a b (D x)) := by
  have hu := continuous_subtype_val.comp hw
  exact ((hd.matrix_elem a b).mul (ctr hw.inv)).sub
    ((hu.matrix_elem a b).mul (continuous_const.mul
      (((hu.star.mul hd).mul hu.star).matrix_trace)))

lemma cin_loop {Ω : Type} [TopologicalSpace Ω] {w : Ω → U n} {D : Ω → M n → M n}
    (hw : Continuous w) (hd : ∀ H, Continuous fun x => D x H) :
    Continuous (fun x => loop (w x) (D x)) := by
  exact continuous_const.mul (continuous_finset_sum _ fun a _ =>
    continuous_finset_sum _ fun b _ => cin_entryVar hw (hd _) a b)

end Compression.LowerFive.S7
