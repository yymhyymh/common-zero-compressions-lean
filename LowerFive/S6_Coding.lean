import LowerFive.S6_RankNet
import LowerFive.S6_Taylor

/-! Coding a separated family once its Hilbert–Schmidt diameter is small
on each fiber of a finite map. -/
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

theorem near_sub {E : Type*} [NormedAddCommGroup E] {x y z : E} {t : ℝ}
    (hx : ‖x-z‖ ≤ t) (hy : ‖y-z‖ ≤ t) : ‖x-y‖ ≤ 2*t := by
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub x z y).trans
    (add_le_add hx (by rwa [norm_sub_rev]))

theorem code_tuple {α : Type*} (x y : α → Tuple m n) {B : Finset (Mat n)} {t : ℝ}
    (ht : 0 < t) (hb : ∀ z : Mat n, ‖flat z‖ ≤ t * Real.sqrt n → ∃ b ∈ B, ‖z-b‖ ≤ t)
    (hxy : ∀ a j, ‖flat (x a j - y a j)‖ ≤ t * Real.sqrt n) :
    ∃ g : α → Fin m → B, ∀ a b, y a = y b → g a = g b → ‖x a - x b‖ ≤ 2*t := by
  have he (a : α) (j : Fin m) : ∃ z : B, ‖(x a j-y a j)-z.val‖ ≤ t := by
    obtain ⟨z,hz,hz'⟩ := hb _ (hxy a j)
    exact ⟨⟨z,hz⟩,hz'⟩
  choose g hg using he
  refine ⟨g,fun a b hy hg' => ?_⟩
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro j
  have ha := hg a j
  rw [hy,hg'] at ha
  simpa only [sub_sub_sub_cancel_right,Pi.sub_apply] using near_sub ha (hg b j)

theorem pair_code {A : Finset (Tuple m n)} {ι : Type*} [Fintype ι] {t : ℝ}
    (hn : 0 < n) (ht : 0 < t) (hA : Separated t A) (c : (↥A × ↥A) → ι)
    (hc : ∀ x y, c x = c y → ∀ j,
      ‖flat (x.1.val j - y.1.val j)‖ ≤ (t/2)*Real.sqrt n ∧
      ‖flat (x.2.val j - y.2.val j)‖ ≤ (t/2)*Real.sqrt n) :
    (A.card:ℝ)^2 ≤ (Fintype.card ι:ℝ) * (Real.exp (100*n^2:ℝ)^m)^2 := by
  classical
  rcases isEmpty_or_nonempty (↥A × ↥A) with he|he
  · have hz : A = ∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      exact fun x hx => he.false (⟨x,hx⟩,⟨x,hx⟩)
    simp only [hz,Finset.card_empty,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  obtain ⟨B,hB,hB'⟩ := hs_to_op n hn (half_pos ht)
  let f := fun x => Function.invFun c (c x)
  have hr (x) : c x = c (f x) := (Function.invFun_eq (f := c) ⟨x,rfl⟩).symm
  obtain ⟨g,hg⟩ := code_tuple (fun x : ↥A × ↥A => x.1.val) (fun x => (f x).1.val)
    (half_pos ht) hB' (fun x j => (hc x _ (hr x) j).1)
  obtain ⟨q,hq⟩ := code_tuple (fun x : ↥A × ↥A => x.2.val) (fun x => (f x).2.val)
    (half_pos ht) hB' (fun x j => (hc x _ (hr x) j).2)
  have hu (x y : A) (h : ‖x.val-y.val‖ ≤ 2*(t/2)) : x = y := by
    apply Subtype.ext
    by_contra he
    linarith [hA _ x.property _ y.property he]
  have hi : Function.Injective (fun x => (c x,g x,q x)) := by
    intro a b hab
    obtain ⟨h₁,h₂,h₃⟩ := Prod.mk.inj hab |>.imp_right Prod.mk.inj
    have h : f a = f b := congrArg (Function.invFun c) h₁
    exact Prod.ext (hu _ _ (hg a b (congrArg (fun x => x.1.val) h) h₂))
      (hu _ _ (hq a b (congrArg (fun x => x.2.val) h) h₃))
  have hh := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at hh
  calc
    _ ≤ (Fintype.card ι:ℝ) * ((B.card:ℝ)^m)^2 := by
      rw [sq,sq]; exact_mod_cast hh
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hB m) _) (by positivity)

end Compression.LowerFive.Ch06
