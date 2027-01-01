import LowerFive.S6_Truncation
import LowerFive.S6_Taylor

/-! Rank bounds for changing the endpoint in a polynomial and its
linearization. The constants depend only on the polynomial. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm ComplexOrder
open Module

theorem sum_rank (A B : Mat n) : ((A+B).rank:ℝ) ≤ A.rank + (B.rank:ℝ) := by
  suffices h : (A+B).rank ≤ A.rank + B.rank by exact_mod_cast h
  unfold Matrix.rank
  refine le_trans (Submodule.finrank_mono ?_)
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x,rfl⟩
  exact Submodule.mem_sup.mpr ⟨A.mulVecLin x,⟨x,rfl⟩,B.mulVecLin x,⟨x,rfl⟩,
    (Matrix.add_mulVec A B x).symm⟩

theorem minus_rank (A : Mat n) : ((-A).rank:ℝ) ≤ A.rank := by
  rw [← neg_one_mul]
  exact Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)

theorem diff_rank (A B : Mat n) : ((A-B).rank:ℝ) ≤ A.rank + (B.rank:ℝ) := by
  rw [sub_eq_add_neg]
  exact (sum_rank _ _).trans (add_le_add le_rfl (minus_rank _))

theorem eval_rank (p : StarPoly m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {n : ℕ} (x y z : Tuple m n) (t : ℝ),
    (∀ i, ((y i - z i).rank:ℝ) ≤ t) →
    ((eval y p - eval z p).rank:ℝ) ≤ c*t ∧
    ((linearPart x (y-x) p - linearPart x (z-x) p).rank:ℝ) ≤ c*t := by
  induction p with
  | const a =>
    refine ⟨0,le_rfl,?_⟩
    intro n x y z t _
    simp [eval,linearPart]
  | var i =>
    refine ⟨1,zero_le_one,?_⟩
    intro n x y z t h
    simp only [eval,linearPart,Pi.sub_apply,sub_sub_sub_cancel_right,one_mul]
    exact ⟨h i,h i⟩
  | varStar i =>
    refine ⟨1,zero_le_one,?_⟩
    intro n x y z t h
    simp only [eval,linearPart,Pi.sub_apply,← star_sub,sub_sub_sub_cancel_right,one_mul]
    simp only [Matrix.star_eq_conjTranspose,Matrix.rank_conjTranspose]
    exact ⟨h i,h i⟩
  | neg p ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨c,hc,?_⟩
    intro n x y z t ht
    obtain ⟨a,b⟩ := h x y z t ht
    have hn (u v : Mat n) : -u - -v = -(u-v) := by abel
    rw [eval,eval,linearPart,linearPart,hn,hn]
    exact ⟨(minus_rank _).trans a,(minus_rank _).trans b⟩
  | add p q ih jh =>
    obtain ⟨a,ha,h⟩ := ih
    obtain ⟨b,hb,g⟩ := jh
    refine ⟨a+b,add_nonneg ha hb,?_⟩
    intro n x y z t ht
    obtain ⟨h₁,h₂⟩ := h x y z t ht
    obtain ⟨g₁,g₂⟩ := g x y z t ht
    simp only [eval,linearPart,add_sub_add_comm,add_mul]
    exact ⟨(sum_rank _ _).trans (add_le_add h₁ g₁),(sum_rank _ _).trans (add_le_add h₂ g₂)⟩
  | mul p q ih jh =>
    obtain ⟨a,ha,h⟩ := ih
    obtain ⟨b,hb,g⟩ := jh
    refine ⟨a+b,add_nonneg ha hb,?_⟩
    intro n x y z t ht
    obtain ⟨h₁,h₂⟩ := h x y z t ht
    obtain ⟨g₁,g₂⟩ := g x y z t ht
    have hr (u v : Mat n) : ((u*v).rank:ℝ) ≤ u.rank :=
      Nat.cast_le.mpr (Matrix.rank_mul_le_left _ _)
    have hl (u v : Mat n) : ((u*v).rank:ℝ) ≤ v.rank :=
      Nat.cast_le.mpr (Matrix.rank_mul_le_right _ _)
    have hm (A B C D : Mat n) : A*B-C*D = (A-C)*B+C*(B-D) := by
      rw [sub_mul,mul_sub]; abel
    rw [eval,eval,hm,linearPart,linearPart,add_sub_add_comm,← sub_mul,← mul_sub,add_mul]
    exact ⟨(sum_rank _ _).trans (add_le_add ((hr _ _).trans h₁) ((hl _ _).trans g₁)),
      (sum_rank _ _).trans (add_le_add ((hr _ _).trans h₂) ((hl _ _).trans g₂))⟩

theorem remainder_rank (p : StarPoly m) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ {n : ℕ} (x y z : Tuple m n) (t : ℝ),
    (∀ i, ((y i - z i).rank:ℝ) ≤ t) →
    ((remainder x y p - remainder x z p).rank:ℝ) ≤ c*t := by
  obtain ⟨c,hc,h⟩ := eval_rank p
  refine ⟨c+c,add_nonneg hc hc,?_⟩
  intro n x y z t ht
  have e : remainder x y p - remainder x z p =
      (eval y p - eval z p) -
        (linearPart x (y-x) p - linearPart x (z-x) p) := by
    unfold remainder changeAt
    abel
  rw [e,add_mul]
  exact (diff_rank _ _).trans (add_le_add (h x y z t ht).1 (h x y z t ht).2)


end Compression.LowerFive.Ch06
