import LowerFive.S6_Balls

/-! Projection to any distinct unitary coordinates, and the product of
independent conjugations of one balanced symmetry. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm
open Module

variable {ι : Type v}

def select (g : Fin m → ι) (w : Ensemble ι n) : Tuple m n := fun i => (w (g i)).val
def signs (X : Mat n) (w : Ensemble (Fin m) n) : Tuple m n := fun i => orbit X (w i)

theorem norm_tuple_eq (x y : Tuple m n) (h : ∀ i, ‖x i‖ = ‖y i‖) : ‖x‖ = ‖y‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i => (h i).trans_le (norm_le_pi_norm _ i)
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun i => (h i).symm.trans_le (norm_le_pi_norm _ i)

abbrev ChartBall (m : ℕ) (X : Mat n) :=
  {x : Fin m → skewOff X // ‖x‖ ≤ 1/4}

theorem tuple_chart (m : ℕ) (X : Mat n) :
    ∃ g : ChartBall m X → Ensemble (Fin m) n, ∀ x i, Chart (x.val i).val (g x i) := by
  choose g hg using fun (x : ChartBall m X) (i : Fin m) =>
    cayley (x.val i).property.2 ((norm_le_pi_norm x.val i).trans x.property)
  exact ⟨g,hg⟩

theorem signs_continuous (X : Mat n) : Continuous (signs (m := m) X) := by
  apply continuous_pi
  intro i
  have h : Continuous (fun w : Ensemble (Fin m) n => (w i).val) :=
    continuous_subtype_val.comp (continuous_apply i)
  exact (h.mul continuous_const).mul h.star

theorem signs_isometry (X : Mat n) (q u v : Ensemble (Fin m) n) :
    ‖signs X (q*u) - signs X (q*v)‖ = ‖signs X u - signs X v‖ := by
  apply norm_tuple_eq
  intro i
  have h (a : Ensemble (Fin m) n) :
      signs X (q*a) i = (q i).val * signs X a i * star (q i).val := by
    change ((q i).val * (a i).val) * X * star ((q i).val * (a i).val) = _
    simp only [signs,orbit,star_mul,mul_assoc]
  simp only [Pi.sub_apply,h,← sub_mul,← mul_sub]
  exact (norm_unit_right (star (q i)) _).trans (norm_unit_left (q i) _)

theorem orbit_ball_bound (m : ℕ) {X : Mat n} (hx : Half X) :
    BallBound (signs (m := m) X) (m/2*(n:ℝ)^2) := by
  obtain ⟨g,hg⟩ := tuple_chart m X
  apply chart_mass _ (signs_continuous _) (signs_isometry _) g
  · intro x y
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    refine le_trans ?_ (norm_le_pi_norm _ i)
    exact orbit_expand hx (hg x i) (hg y i) ((norm_le_pi_norm x.val i).trans x.property)
      ((norm_le_pi_norm y.val i).trans y.property) (x.val i).property (y.val i).property
  · positivity
  · have hh : (n:ℝ)^2 ≤ 2 * (finrank ℝ (skewOff X):ℝ) := by exact_mod_cast half_rank hx
    rw [finrank_pi_fintype, Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      Nat.cast_mul]
    linarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m)]

theorem unitary_ball_bound {g : Fin m → ι} (hg : Function.Injective g) (n : ℕ) :
    BallBound (select (n := n) g) (m*(n:ℝ)^2) := by
  classical
  obtain ⟨v,hv⟩ := tuple_chart m (0:Mat n)
  let z := fun x => Function.extend g (v x) (fun _ => (1:U n))
  have hz (x) (i) : z x (g i) = v x i := hg.extend_apply _ _ _
  apply chart_mass _ _ _ z
  · intro x y
    rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    refine le_trans ?_ (norm_le_pi_norm _ i)
    simp only [Pi.sub_apply,select,hz]
    exact chart_expand (hv x i) (hv y i) ((norm_le_pi_norm x.val i).trans x.property)
      ((norm_le_pi_norm y.val i).trans y.property)
  · positivity
  · rw [finrank_pi_fintype, Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,
      Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast skew_rank n) (Nat.cast_nonneg _)
  · exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply _)
  · intro q a b
    apply norm_tuple_eq
    intro i
    change ‖(q (g i)).val*(a (g i)).val - (q (g i)).val*(b (g i)).val‖ = _
    rw [← mul_sub,norm_unit_left]
    rfl

def symSample (p : Sample (Fin 3)) : Tuple 3 (order p) := signs (reflection p.1) p.2

theorem signs_wide : Wide (s := order) (likely (Fin 3)) symSample (3/2) := by
  apply wide_of_balls (b := 3/2) (fun j => signs (reflection j))
  intro j _
  simpa using orbit_ball_bound 3 (reflection_half j)

theorem pair_wide (a b : ι) (hab : a ≠ b) :
    Wide (s := order) (likely ι) (fun p => select ![a,b] p.2) 2 := by
  have hg : Function.Injective ![a,b] := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hab,hab.symm]
  apply wide_of_balls (b := 2) (fun _ => select ![a,b])
  intro j _
  simpa using unitary_ball_bound hg (j+j)

end Compression.LowerFive.Ch06
