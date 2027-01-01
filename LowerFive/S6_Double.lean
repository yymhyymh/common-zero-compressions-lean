import LowerFive.S6_Taylor
import LowerFive.S6_Inverse

/-! Two independent real displacements give one complex displacement.
This permits a complex spectral net of real dimension twice its complex
dimension even when the equation list omits some formal adjoints. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m : ℕ}

open scoped Matrix.L2OpNorm
open Complex

def entry (x : Tuple m n) (k : Fin (2*m)) :=
  let a := x ⟨k.val / 2, by omega⟩
  if k.val % 2 = 0 then a else star a

def stack (x : Tuple m n) : Eu (Block m n) :=
  (EuclideanSpace.equiv _ _).symm (fun p => flat (x p.1) p.2)

def tangent (x : Tuple m n) := stack (entry x)

def pairV (x y : Tuple m n) := tangent x + I • tangent y

theorem stack_sq (x : Tuple m n) :
    ‖stack x‖^2 = ∑ j, ‖flat (x j)‖^2 := by
  simp only [PiLp.norm_sq_eq_of_L2,Block]
  rw [Fintype.sum_prod_type]
  rfl

theorem stack_le {x : Tuple m n} {t : ℝ} (ht : 0 ≤ t) (h : ∀ j, ‖flat (x j)‖ ≤ t) :
    ‖stack x‖ ≤ (m+1:ℝ)*t := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [stack_sq,mul_pow]
  have hh := Finset.sum_le_card_nsmul Finset.univ _ (t^2)
    (fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h j) 2)
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (by nlinarith [Nat.cast_nonneg (α := ℝ) m])
    (sq_nonneg _))

theorem flat_le_stack (x : Tuple m n) (i : Fin m) : ‖flat (x i)‖ ≤ ‖stack x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [stack_sq]
  exact Finset.single_le_sum (f := fun j => ‖flat (x j)‖^2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i)

theorem tangent_sub (x y : Tuple m n) : tangent (x-y) = tangent x - tangent y := by
  have he : entry (x-y) = entry x - entry y := by
    funext i
    simp only [entry,Pi.sub_apply,star_sub]
    split <;> rfl
  rw [tangent,he]; rfl

theorem pair_sub (x y z w : Tuple m n) :
    pairV (x-z) (y-w) = pairV x y - pairV z w := by
  rw [pairV,pairV,pairV,tangent_sub,tangent_sub,smul_sub]
  abel

theorem pair_le {x y : Tuple m n} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖pairV x y‖ ≤ (4*m+2:ℝ) * r * Real.sqrt n := by
  have hr := (norm_nonneg x).trans hx
  have h (v : Tuple m n) (hv : ‖v‖ ≤ r) :
      ‖tangent v‖ ≤ (((2*m:ℕ):ℝ)+1) * (r * Real.sqrt n) := by
    apply stack_le (x := entry v) (by positivity)
    intro i
    refine (flat_op _).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    unfold entry
    dsimp only
    split <;> try rw [norm_star]
    all_goals exact (norm_le_pi_norm v _).trans hv
  unfold pairV
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Complex.norm_I,one_mul]
  have h₁ := h x hx
  have h₂ := h y hy
  push_cast at h₁ h₂
  linarith

theorem unpair (x y : Tuple m n) (i : Fin m) :
    ‖flat (x i)‖ ≤ ‖pairV x y‖ ∧ ‖flat (y i)‖ ≤ ‖pairV x y‖ := by
  let a : Fin (2*m) := ⟨2*i.val,by omega⟩
  let b : Fin (2*m) := ⟨2*i.val+1,by omega⟩
  let z := entry x + I • entry y
  have za : z a = x i + I • y i := by
    have he : (⟨a.val/2,by omega⟩ : Fin m) = i := Fin.ext (by simp [a])
    simp only [z,Pi.add_apply,Pi.smul_apply,entry,he,if_pos (show a.val%2 = 0 by simp [a])]
  have zb : star (z b) = x i - I • y i := by
    have he : (⟨b.val/2,by omega⟩ : Fin m) = i := Fin.ext (by dsimp [b]; omega)
    simp only [z,Pi.add_apply,Pi.smul_apply,entry,he,
      if_neg (show b.val%2 ≠ 0 by unfold b; dsimp; omega),star_add,star_smul,
      star_star,Complex.star_def,Complex.conj_I,neg_smul,sub_eq_add_neg]
  have h₁ := flat_le_stack z a
  have h₂ := flat_le_stack z b
  rw [za,flat_add,flat_smul] at h₁
  rw [← flat_star,zb,flat_sub,flat_smul] at h₂
  have e : stack z = pairV x y := rfl
  have h₃ := norm_add_le (flat (x i) + I • flat (y i)) (flat (x i) - I • flat (y i))
  have h₄ := norm_sub_le (flat (x i) + I • flat (y i)) (flat (x i) - I • flat (y i))
  rw [show flat (x i) + I • flat (y i) + (flat (x i) - I • flat (y i)) =
    (2:ℂ) • flat (x i) by rw [two_smul]; abel,norm_smul,Complex.norm_ofNat] at h₃
  rw [show flat (x i) + I • flat (y i) - (flat (x i) - I • flat (y i)) =
    (2:ℂ) • (I • flat (y i)) by rw [two_smul]; abel,norm_smul,Complex.norm_ofNat,
    norm_smul,Complex.norm_I,one_mul] at h₄
  rw [← e]
  constructor <;> linarith

theorem jac_apply (x v : Tuple m n) (p : StarPoly m) :
    (∑ k, (jac x p k).mulVec (fun i => (entry v k) i.1 i.2)) =
      fun i => linearPart x v p i.1 i.2 := by
  induction p with
  | const c => simp [jac,linearPart]; rfl
  | var i =>
    let j : Fin (2*m) := ⟨2*i.val,by omega⟩
    have he (l : Fin (2*m)) : l.val = 2*i.val ↔ l = j := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    have h : entry v j = v i := by
      simp [entry,j]
    simp only [jac,he,linearPart]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl,Matrix.one_mulVec,h]
    · intro l _ hl
      rw [if_neg hl,Matrix.zero_mulVec]
    · simp
  | varStar i =>
    let j : Fin (2*m) := ⟨2*i.val+1,by omega⟩
    have he (l : Fin (2*m)) : l.val = 2*i.val+1 ↔ l = j := ⟨fun h => Fin.ext h, fun h => by rw [h]⟩
    have h : entry v j = star (v i) := by
      have he' : (⟨j.val/2,by omega⟩ : Fin m) = i := Fin.ext (by dsimp [j]; omega)
      simp only [entry,he',if_neg (show j.val%2 ≠ 0 by unfold j; dsimp; omega)]
    simp only [jac,he,linearPart]
    rw [Finset.sum_eq_single j]
    · rw [if_pos rfl,Matrix.one_mulVec,h]
    · intro l _ hl
      rw [if_neg hl,Matrix.zero_mulVec]
    · simp
  | add p q hp hq =>
    simp only [jac,Matrix.add_mulVec,Finset.sum_add_distrib,hp,hq,linearPart]
    rfl
  | neg p hp => simp only [jac,Matrix.neg_mulVec,Finset.sum_neg_distrib,hp,linearPart]; rfl
  | mul p q hp hq =>
    have hsum (A : Op n) (f : Fin (2*m) → Idx n → ℂ) :
        (∑ i, A.mulVec (f i)) = A.mulVec (∑ i, f i) :=
      (map_sum A.mulVecLin f Finset.univ).symm
    simp only [jac,Matrix.add_mulVec,← Matrix.mulVec_mulVec,Finset.sum_add_distrib,
      hsum,hp,hq,lr_apply,one_mul,mul_one,linearPart]
    rfl

theorem system_apply (x v : Tuple m n) (ps : List (StarPoly m)) :
    Matrix.toEuclideanLin (system x ps) (tangent v) =
      stack (fun i => linearPart x v (ps.get i)) := by
  ext ⟨i,a⟩
  change (∑ k : Block (2*m) n, (system x ps) (i,a) k * tangent v k) = _
  rw [Fintype.sum_prod_type]
  have h := congrFun (jac_apply x v (ps.get i)) a
  rw [Finset.sum_apply] at h
  exact h

end Compression.LowerFive.Ch06
