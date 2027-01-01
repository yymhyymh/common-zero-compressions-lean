import LowerFive.S6_Matrix

/-! Volumetric estimates for arbitrary finite-dimensional real norms. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open MeasureTheory Metric Module

section Packing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def Separated (t : ℝ) (A : Finset E) := ∀ x ∈ A, ∀ y ∈ A, x ≠ y → t < ‖x-y‖

def Net (t : ℝ) (S : Set E) (A : Finset E) := ∀ x ∈ S, ∃ y ∈ A, ‖x-y‖ ≤ t

def Covers (t : ℝ) (S : Set E) (b : ℝ) := ∃ A : Finset E, Net t S A ∧ (A.card : ℝ) ≤ b

theorem volume_bound {r t : ℝ} (hr : 0 < r) (ht : 0 ≤ t)
    {A : Finset E} (ha : ∀ x ∈ A, ‖x‖ ≤ t) (hsep : Separated (2*r) A) :
    (A.card:ℝ) ≤ ((t+r)/r)^finrank ℝ E := by
  letI := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let μ := Measure.addHaar (G := E)
  have hd : (A : Set E).PairwiseDisjoint (fun x => closedBall x r) := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro z hzx hzy
    have hh := hsep x hx y hy hne
    rw [← dist_eq_norm] at hh
    have hi := mem_closedBall.mp hzx
    rw [dist_comm] at hi
    linarith [mem_closedBall.mp hzy,dist_triangle x z y]
  have sub : (⋃ x ∈ A, closedBall x r) ⊆ closedBall 0 (t+r) := by
    intro z hz
    obtain ⟨x,hx,hz⟩ := Set.mem_iUnion₂.mp hz
    rw [mem_closedBall]
    have he := ha x hx
    rw [← dist_zero_right] at he
    linarith [mem_closedBall.mp hz,dist_triangle z x 0]
  have hh := measureReal_mono (μ := μ) sub measure_closedBall_lt_top.ne
  rw [measureReal_biUnion_finset hd (fun _ _ => measurableSet_closedBall)
      (fun _ _ => measure_closedBall_lt_top.ne), μ.addHaar_real_closedBall' 0 (by positivity)] at hh
  simp only [μ.addHaar_real_closedBall' _ hr.le, Finset.sum_const, nsmul_eq_mul] at hh
  have hu : 0 < μ.real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  rw [div_pow,le_div_iff₀ (pow_pos hr _)]
  exact le_of_mul_le_mul_right (by rwa [mul_assoc]) hu

theorem maximal_net {S : Set E} {b t : ℝ} (ht : 0 < t)
    (bound : ∀ A : Finset E, (∀ x ∈ A, x ∈ S) → Separated t A → (A.card:ℝ) ≤ b) :
    ∃ A : Finset E, (∀ x ∈ A, x ∈ S) ∧ Separated t A ∧ Net t S A ∧ (A.card:ℝ) ≤ b := by
  classical
  let P := fun k : ℕ => ∃ A : Finset E, (∀ x ∈ A, x ∈ S) ∧ Separated t A ∧ A.card = k
  have hb {k : ℕ} (hk : P k) : k ≤ ⌈b⌉₊ := by
    obtain ⟨A,hA,hs,rfl⟩ := hk
    exact_mod_cast (bound A hA hs).trans (Nat.le_ceil b)
  have h0 : P 0 := ⟨∅,by simp,by simp [Separated],rfl⟩
  obtain ⟨A,hA,hs,he⟩ := Nat.findGreatest_spec (hb h0) h0
  refine ⟨A,hA,hs,?_,bound A hA hs⟩
  intro x hx
  by_contra! hn
  have hn' : x ∉ A := by
    intro h
    simpa using (lt_trans ht (hn x h))
  have hP : P (A.card+1) := by
    refine ⟨insert x A,?_,?_,Finset.card_insert_of_not_mem hn'⟩
    · simpa only [Finset.forall_mem_insert] using And.intro hx hA
    · intro y hy z hz hyz
      rcases Finset.mem_insert.mp hy with hxy|hy' <;> rcases Finset.mem_insert.mp hz with hxz|hz'
      · exact (hyz (hxy.trans hxz.symm)).elim
      · rw [hxy]; exact hn _ hz'
      · rw [hxz,norm_sub_rev]; exact hn _ hy'
      · exact hs _ hy' _ hz' hyz
  exact Nat.findGreatest_is_greatest (P := P) (by omega) (hb hP) hP

theorem ball_net (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    ∃ A : Finset E, (∀ x ∈ A, ‖x‖ ≤ r) ∧ Net t {x : E | ‖x‖ ≤ r} A ∧
      (A.card:ℝ) ≤ (1 + 2*r/t)^finrank ℝ E := by
  have eq : 1 + 2*r/t = (r+t/2)/(t/2) := by field_simp; ring
  rw [eq]
  obtain ⟨A,hA,_,hn,hb⟩ := maximal_net (S := {x : E | ‖x‖ ≤ r}) (b := _) ht
    (fun B hh hs => volume_bound (half_pos ht) hr hh (by rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]))
  exact ⟨A,hA,hn,hb⟩

theorem ball_lower {A : Finset E} {t r : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hn : Net t {x : E | ‖x‖ ≤ r} A) :
    (r/t)^finrank ℝ E ≤ (A.card:ℝ) := by
  letI := borel E
  haveI : BorelSpace E := ⟨rfl⟩
  let μ := Measure.addHaar (G := E)
  have sub : closedBall (0:E) r ⊆ ⋃ x ∈ A, closedBall x t := by
    intro z hz
    obtain ⟨x,hx,hh⟩ := hn z (by simpa [mem_closedBall] using hz)
    exact Set.mem_iUnion₂.mpr ⟨x,hx,mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
  have fin : μ (⋃ x ∈ A, closedBall x t) ≠ ⊤ :=
    (A.finite_toSet.isCompact_biUnion (fun _ _ => isCompact_closedBall _ _)).measure_lt_top.ne
  have h := (measureReal_mono sub fin).trans (measureReal_biUnion_finset_le (μ := μ) A _)
  rw [μ.addHaar_real_closedBall' 0 hr.le] at h
  simp only [μ.addHaar_real_closedBall' _ ht.le,Finset.sum_const,nsmul_eq_mul] at h
  have hu : 0 < μ.real (closedBall (0:E) 1) :=
    ENNReal.toReal_pos (measure_closedBall_pos μ _ zero_lt_one).ne' measure_closedBall_lt_top.ne
  rw [div_pow,div_le_iff₀ (pow_pos ht _)]
  exact le_of_mul_le_mul_right (by rwa [mul_assoc (A.card:ℝ)]) hu

end Packing

theorem crk : finrank ℝ ℂ = 2 := by
  simpa using finrank_eq_card_basis Complex.basisOneI

theorem erk (ι : Type*) [Fintype ι] : finrank ℝ (EuclideanSpace ℂ ι) = 2 * Fintype.card ι := by
  rw [← finrank_mul_finrank ℝ ℂ, crk, finrank_euclideanSpace]

end Compression.LowerFive.Ch06
