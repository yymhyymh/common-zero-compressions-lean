import LowerFive.S7_Reduced

/-! The even-dimensional reflection orbit and its alternating words. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate


def J₀ (j : ℕ) : M (2 * (j + 1)) :=
  diagonal fun i => if i.val < j + 1 then (1 : ℂ) else -1

@[simp] theorem J₀_adjoint (j : ℕ) : (J₀ j)ᴴ = J₀ j := by
  rw [J₀, diagonal_conjTranspose]
  apply congrArg diagonal
  funext i
  rw [Pi.star_apply]
  split_ifs <;> simp

@[simp] theorem J₀_square (j : ℕ) : J₀ j * J₀ j = 1 := by
  rw [J₀, diagonal_mul_diagonal, ← diagonal_one]
  apply congrArg diagonal
  funext i
  split_ifs <;> simp

lemma sum_sign (m n : ℕ) (he : n = m + m) :
    (∑ i : Fin n, if i.val < m then (1 : ℂ) else -1) = 0 := by
  subst n
  rw [Fin.sum_univ_add]
  simp [Fin.castAdd, Fin.natAdd, Fin.isLt]

@[simp] theorem J₀_trace (j : ℕ) : trN (2 * (j + 1)) (J₀ j) = 0 := by
  rw [trN, J₀, trace_diagonal, sum_sign _ _ (two_mul _), mul_zero]

def Junit (j : ℕ) : U (2 * (j + 1)) :=
  ⟨J₀ j, unitary.mem_iff.mpr (by simp [Matrix.star_eq_conjTranspose])⟩

lemma Junit_square (j : ℕ) : Junit j * Junit j = 1 :=
  Subtype.ext (J₀_square j)

def reflection {j : ℕ} (x : samples 3 (2 * (j + 1))) (a : Fin 3) :=
  act (x a) (Junit j)

lemma reflection_formula {j : ℕ} (x : samples 3 (2 * (j + 1))) (a : Fin 3) :
    (reflection x a : M (2 * (j + 1))) =
      (x a : M (2 * (j + 1))) * J₀ j * (x a : M (2 * (j + 1)))ᴴ := rfl

def evalReflections {j : ℕ} (x : Fin 3 → unitaryGroup (Fin (2 * (j + 1))) ℂ)
    (w : List (Fin 3)) : M (2 * (j + 1)) := ↑(word (reflection x) w)

@[simp] lemma evalReflections_nil {j : ℕ} (x : samples 3 (2 * (j + 1))) :
    evalReflections x [] = 1 := rfl

lemma evalReflections_cons {j : ℕ} (x : samples 3 (2 * (j + 1))) (a : Fin 3)
    (w : List (Fin 3)) :
    evalReflections x (a :: w) =
      (x a : M (2 * (j + 1))) * J₀ j * (x a : M (2 * (j + 1)))ᴴ * evalReflections x w := rfl

lemma reflection_cont {j : ℕ} (a : Fin 3) :
    Continuous (fun x : samples 3 (2 * (j + 1)) => reflection x a) :=
  ((continuous_apply a).mul continuous_const).mul (continuous_apply a).inv

lemma reflection_covariant {j : ℕ} :
    Covariant false id (reflection (j := j)) := by
  intro i v x a
  by_cases h : a = i <;> simp [reflection, move_false, act, h, mul_assoc]

@[simp] theorem reflection_square {j : ℕ} (x : samples 3 (2 * (j + 1))) (a : Fin 3) :
    reflection x a * reflection x a = 1 := by
  change (MulAut.conj (x a)) (Junit j) * (MulAut.conj (x a)) (Junit j) = 1
  rw [← map_mul, Junit_square, map_one]

@[simp] theorem reflection_trace {j : ℕ} (x : samples 3 (2 * (j + 1))) (a : Fin 3) :
    τ (reflection x a) = 0 := by
  rw [reflection, act, tr_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  exact J₀_trace j

theorem haarReflections_word_trace_tendsto
    (w : List (Fin 3)) (hne : w ≠ []) (hred : w.Chain' (· ≠ ·)) :
    Tendsto (fun j : ℕ =>
      ∫ x : Fin 3 → unitaryGroup (Fin (2 * (j + 1))) ℂ,
        ‖trN (2 * (j + 1)) (evalReflections x w)‖ ^ 2 ∂(Measure.pi fun _ => μU (2 * (j + 1))))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun j : ℕ => 2 * (j + 1)) atTop atTop :=
    tendsto_atTop_mono (fun _ => by omega) (tendsto_add_atTop_nat 1)
  refine reduced_induction (F := fun _ => reflection) ht
    (fun _ => reflection_cont) (fun _ => reflection_covariant) (fun _ => True)
    ?_ ?_ w hne (by simp) hred
  · intro a _
    simp [Vanish]
  · intro a b _ _ h
    change b = a at h
    subst b
    exact Or.inl fun _ x => reflection_square x a

end Compression.LowerFive.S7
