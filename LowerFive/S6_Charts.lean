import LowerFive.S6_Ensembles
import LowerFive.S6_Nets

/-! A Cayley chart for unitaries and its restriction to the off-diagonal
skew-adjoints for the reflection orbit. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm Matrix
open Module

abbrev U (n : ℕ) := ↥(unitary (Mat n))

def Half (X : Mat n) : Prop :=
  star X = X ∧ X*X = 1 ∧ ∃ J : Mat n, J*J = 1 ∧ J*X = -(X*J)

def reflection (j : ℕ) : Mat (j+j) :=
  Matrix.reindexAlgEquiv ℂ ℂ finSumFinEquiv
    (Matrix.fromBlocks (1 : Mat j) 0 0 (-1 : Mat j))

theorem reflection_half (j : ℕ) : Half (reflection j) := by
  let e := Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := j) (n := j))
  let X := Matrix.fromBlocks (1 : Mat j) 0 0 (-1 : Mat j)
  let J := Matrix.fromBlocks (0 : Mat j) 1 1 (0 : Mat j)
  change Half (e X)
  refine ⟨?_,?_,e J,?_,?_⟩
  · have h : star X = X := by
      simp [X,Matrix.star_eq_conjTranspose,Matrix.fromBlocks_conjTranspose]
    have hs : star (e X) = e (star X) := by ext; rfl
    rw [hs,h]
  · rw [← map_mul]
    simp [X,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  · rw [← map_mul]
    simp [J,Matrix.fromBlocks_multiply,Matrix.fromBlocks_one]
  · rw [← map_mul,← map_mul,← map_neg]
    simp [J,X,Matrix.fromBlocks_multiply,Matrix.fromBlocks_neg]

def off (X : Mat n) : Submodule ℝ (Mat n) where
  carrier := {a | a*X = -(X*a)}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    change a*X = -(X*a) at ha
    change b*X = -(X*b) at hb
    change (a+b)*X = -(X*(a+b))
    rw [add_mul,mul_add,ha,hb]; abel
  smul_mem' := by
    intro c a ha
    change a*X = -(X*a) at ha
    change (c • a)*X = -(X*(c • a))
    rw [smul_mul_assoc,mul_smul_comm,ha,smul_neg]

def skewOff (X : Mat n) : Submodule ℝ (Mat n) where
  carrier := {a | a ∈ off X ∧ star a = -a}
  zero_mem' := ⟨(off X).zero_mem,by simp⟩
  add_mem' := by
    rintro a b ⟨ha,sa⟩ ⟨hb,sb⟩
    exact ⟨(off X).add_mem ha hb,by rw [star_add,sa,sb]; abel⟩
  smul_mem' := by
    rintro c a ⟨ha,sa⟩
    exact ⟨(off X).smul_mem c ha, by rw [star_smul,star_trivial,sa,smul_neg]⟩

theorem off_rank {X : Mat n} (hs : star X = X) :
    finrank ℝ (off X) ≤ 2 * finrank ℝ (skewOff X) := by
  let S := skewOff X
  let f : S × S →ₗ[ℝ] Mat n :=
    { toFun := fun p => p.1.val + Complex.I • p.2.val
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,smul_add]; abel
      map_smul' := by
        intro r p
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,RingHom.id_apply,smul_add]
        rw [smul_comm Complex.I r] }
  have sub : off X ≤ LinearMap.range f := by
    intro a ha
    have h : a*X = -(X*a) := ha
    have hstar : star a ∈ off X := by
      have := congrArg star h
      rw [star_mul,star_neg,star_mul,hs] at this
      change star a * X = -(X*star a)
      rw [this,neg_neg]
    have hI : Complex.I • (a + star a) ∈ off X := by
      have he : (a + star a)*X = -(X*(a + star a)) := (off X).add_mem ha hstar
      change _ * X = -(X * _)
      rw [smul_mul_assoc,mul_smul_comm,he,smul_neg]
    have hu : a-star a ∈ S := ⟨(off X).sub_mem ha hstar,
      by rw [star_sub,star_star,neg_sub]⟩
    have hv : Complex.I • (a+star a) ∈ S := ⟨hI,
      by rw [star_smul,Complex.star_def,Complex.conj_I,star_add,star_star,add_comm (star a),neg_smul]⟩
    refine ⟨((1/2:ℝ) • (⟨_,hu⟩ : S),(-1/2:ℝ) • (⟨_,hv⟩ : S)),?_⟩
    change (1/2:ℝ) • (a - star a) + Complex.I • ((-1/2:ℝ) • (Complex.I • (a+star a))) = a
    rw [smul_comm Complex.I (-1/2:ℝ), smul_smul,Complex.I_mul_I,neg_one_smul]
    module
  have h := (Submodule.finrank_mono sub).trans (LinearMap.finrank_range_le f)
  rw [finrank_prod,← two_mul] at h
  exact h

theorem mat_rank (n : ℕ) : finrank ℝ (Mat n) = n*n*2 := by
  rw [Module.finrank_matrix, crk, Fintype.card_fin]

theorem skew_rank (n : ℕ) : n^2 ≤ finrank ℝ (skewOff (0 : Mat n)) := by
  have h := off_rank (star_zero (Mat n))
  have ht : off (0 : Mat n) = ⊤ := by ext; simp [off]
  rw [ht,finrank_top,mat_rank] at h
  rw [sq]; omega

theorem half_rank {X : Mat n} (hx : Half X) : n^2 ≤ 2 * finrank ℝ (skewOff X) := by
  obtain ⟨hs,hx,J,hj,hj'⟩ := hx
  let S := off X
  let f : S × S →ₗ[ℝ] Mat n :=
    { toFun := fun p => p.1.val + J*p.2.val
      map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Submodule.coe_add,mul_add]; abel
      map_smul' := by
        intro r p
        simp only [Prod.smul_fst,Prod.smul_snd,Submodule.coe_smul,RingHom.id_apply,
          smul_add,mul_smul_comm] }
  have hf : Function.Surjective f := by
    intro a
    let b := X*a*X
    have he : b*X = X*a := by unfold b; rw [mul_assoc,hx,mul_one]
    have he' : X*b = a*X := by unfold b; rw [← mul_assoc,← mul_assoc,hx,one_mul]
    have hu : a-b ∈ S := by
      change (a-b)*X = -(X*(a-b))
      rw [sub_mul,mul_sub,he,he',neg_sub]
    have hv : J*(a+b) ∈ S := by
      change J*(a+b)*X = -(X*(J*(a+b)))
      rw [mul_assoc,← mul_assoc X,← (neg_eq_iff_eq_neg.mpr hj'),neg_mul,neg_neg,mul_assoc,
        add_mul,mul_add X,he,he',add_comm (a*X)]
    refine ⟨((1/2:ℝ) • (⟨_,hu⟩ : S),(1/2:ℝ) • (⟨_,hv⟩ : S)),?_⟩
    change (1/2:ℝ) • (a-b) + J*((1/2:ℝ) • (J*(a+b))) = a
    rw [mul_smul_comm, ← mul_assoc J,hj,one_mul]
    module
  have h := LinearMap.finrank_range_le f
  rw [LinearMap.range_eq_top.mpr hf,finrank_top,mat_rank,finrank_prod] at h
  have hh : finrank ℝ S ≤ 2 * finrank ℝ (skewOff X) := off_rank hs
  rw [sq]; omega

end Compression.LowerFive.Ch06
