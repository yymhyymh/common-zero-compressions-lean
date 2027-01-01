import LowerFive.S6_OrbitBalls

/-! Small balls for the normalized Hilbert–Schmidt metric. The change
of metric costs only a fixed exponential per matrix coordinate. -/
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
open MeasureTheory

variable {ι : Type v}

def hsBall (f : Ensemble ι n → Tuple m n) (c : Tuple m n) (t : ℝ) :=
  {q | ∀ i, ‖flat (f q i - c i)‖ ≤ t * Real.sqrt n}

def ballConstant := Real.exp 200 * 16

theorem hs_ball_bound {f : Ensemble ι n → Tuple m n} {d : ℝ} (h : BallBound f d)
    (hn : 0 < n) (hd : m / 2 * (n:ℝ)^2 ≤ d) (c : Tuple m n) (t : ℝ) (ht : 0 < t) :
    (haar ι n).real (hsBall f c t) ≤ Real.exp (d * Real.log (ballConstant*t)) := by
  classical
  obtain ⟨A,hA,hcov⟩ := hs_to_op n hn ht
  let B := fun y : Fin m → ↥A => {q | ‖f q - (fun i => (y i).val + c i)‖ ≤ t}
  have hs : hsBall f c t ⊆ ⋃ y, B y := by
    intro q hq
    choose y hy hdist using fun i => hcov _ (hq i)
    refine Set.mem_iUnion.mpr ⟨fun i => ⟨y i,hy i⟩,?_⟩
    apply (pi_norm_le_iff_of_nonneg ht.le).mpr
    intro i
    change ‖f q i - (y i + c i)‖ ≤ t
    rw [add_comm, ← sub_sub]
    exact hdist i
  refine ((measureReal_mono hs).trans (measureReal_iUnion_fintype_le B)).trans ?_
  apply (Finset.sum_le_sum (fun y _ => h (fun i => (y i).val+c i) t ht)).trans
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    nsmul_eq_mul,Nat.cast_pow]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hA m)
    (Real.exp_pos _).le).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp,ballConstant,mul_assoc,
    Real.log_mul (Real.exp_pos _).ne' (by positivity), Real.log_exp]
  linarith only [hd]

theorem hs_half_cover {f : Ensemble ι n → Tuple m n} {d : ℝ} (h : BallBound f d)
    (hn : 0 < n) (hd : m / 2 * (n:ℝ)^2 ≤ d) {t : ℝ} (ht : 0 < t)
    {V : Set (Ensemble ι n)} (hv : 1/2 ≤ (haar ι n).real V)
    (A : Finset (Tuple m n)) (ha : ∀ q ∈ V, ∃ c ∈ A, q ∈ hsBall f c t) :
    1/2 * Real.exp (-(d * Real.log (ballConstant*t))) ≤ A.card := by
  have hs : V ⊆ ⋃ c ∈ A, hsBall f c t :=
    by
      intro q hq
      obtain ⟨c,hc,hw⟩ := ha q hq
      exact Set.mem_iUnion₂.mpr ⟨c,hc,hw⟩
  have hh := ((hv.trans (measureReal_mono hs)).trans
    (measureReal_biUnion_finset_le _ (fun c => hsBall f c t))).trans
    (Finset.sum_le_sum (fun c _ => hs_ball_bound h hn hd c t ht))
  rw [Finset.sum_const,nsmul_eq_mul] at hh
  rwa [Real.exp_neg, ← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]


/-- Apply with m = 1 for a single Haar unitary, or m = 2 for the
two distinguished coordinates. The ambient family may be larger. -/
theorem hs_unitaries {g : Fin m → ι} (hg : Function.Injective g) (hn : 0 < n)
    (c : Tuple m n) (t : ℝ) (ht : 0 < t) :
    (haar ι n).real (hsBall (select g) c t) ≤
      Real.exp (m * (n:ℝ)^2 * Real.log (ballConstant*t)) := by
  apply hs_ball_bound (unitary_ball_bound hg n) hn _ c t ht
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- Apply with m = 1 or m = 3. The same estimate holds for any fixed
balanced reflection and arbitrary ambient matrix centers. -/
theorem hs_reflections {X : Mat n} (hx : Half X) (hn : 0 < n)
    (c : Tuple m n) (t : ℝ) (ht : 0 < t) :
    (haar (Fin m) n).real (hsBall (signs X) c t) ≤
      Real.exp (m / 2 * (n:ℝ)^2 * Real.log (ballConstant*t)) :=
  hs_ball_bound (orbit_ball_bound m hx) hn le_rfl c t ht

end Compression.LowerFive.Ch06
