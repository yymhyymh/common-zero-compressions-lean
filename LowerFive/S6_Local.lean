import LowerFive.S6_Double
import LowerFive.S6_Coding

/-! One step of the upper cover. The count is a real dimension after
taking the square root of the bound for the product of two copies. -/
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

def Good (ps : List (StarPoly m)) (R a d ρ : ℝ) (x : Tuple m n) : Prop :=
  ‖x‖ ≤ R ∧
  ((low (system x ps) a).card : ℝ) ≤ d*n^2 ∧
  ∀ i, ‖flat (eval x (ps.get i))‖ ≤ ρ^2 * Real.sqrt n

def TaylorCap (ps : List (StarPoly m)) (C R : ℝ) : Prop :=
  ∀ {n} (x y : Tuple m n) (r : ℝ), 0 ≤ r → ‖x‖ ≤ R → ‖y‖ ≤ R →
    ‖y-x‖ ≤ r → ∀ i, ‖remainder x y (ps.get i)‖ ≤ C*r^2

def cost (m : ℕ) (d : ℝ) := 100*m + d*Real.log (1+16*(4*m+2))

variable {ps : List (StarPoly m)} {R a d ρ r C t : ℝ} {x y : Tuple m n}

theorem deriv_small (hc : TaylorCap ps C R) (hc' : 0 < C) (hρ : 0 < ρ) (hr : ρ ≤ r)
    (hx : Good ps R a d ρ x) (hy : Good ps R a d ρ y) (hxy : ‖y-x‖ ≤ r) :
    ‖Matrix.toEuclideanLin (system x ps) (tangent (y-x))‖ ≤
      (ps.length+1:ℝ) * ((C+2)*r^2*Real.sqrt n) := by
  rw [system_apply]
  apply stack_le (by positivity)
  intro i
  let p := ps.get i
  have h := flat_op (remainder x y p)
  have hh := h.trans (mul_le_mul_of_nonneg_right
    (hc x y r (hρ.le.trans hr) hx.1 hy.1 hxy i) (Real.sqrt_nonneg _))
  have hb : ρ^2 * Real.sqrt n ≤ r^2 * Real.sqrt n :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ.le hr 2) (Real.sqrt_nonneg _)
  have hv : ‖flat (changeAt x y p)‖ ≤ r^2 * Real.sqrt n + r^2 * Real.sqrt n := by
    rw [changeAt,flat_sub]
    exact (norm_sub_le _ _).trans (add_le_add ((hy.2.2 i).trans hb) ((hx.2.2 i).trans hb))
  have he : linearPart x (y-x) p = changeAt x y p - remainder x y p := by
    rw [remainder,sub_sub_cancel]
  change ‖flat (linearPart x (y-x) p)‖ ≤ _
  rw [he,flat_sub]
  exact (norm_sub_le _ _).trans (by linarith)

theorem fiber_close {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (D : Matrix κ ι ℂ) {w : ℝ} (ha : 0 < a) (hw : 0 < w)
    {u v : Eu ι} {c : Eu (low D a)}
    (hu : ‖lowMap D a u - c‖ ≤ w) (hv : ‖lowMap D a v - c‖ ≤ w)
    (hu' : ‖Matrix.toEuclideanLin D u‖ ≤ a*w) (hv' : ‖Matrix.toEuclideanLin D v‖ ≤ a*w) :
    ‖u-v‖ ≤ 4*w := by
  have h₁ := near_sub hu hv
  rw [← lowMap_sub] at h₁
  have h₂ : ‖Matrix.toEuclideanLin D (u-v)‖ ≤ 2*(a*w) := by
    rw [map_sub,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hu' hv')
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos ha 2)
  have h₃ := (lowMap_bounds D a (u-v)).2
  have h₄ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h₁ 2) (sq_nonneg a)
  linarith [pow_le_pow_left₀ (norm_nonneg _) h₂ 2,
    show 0 ≤ a^2*w^2 by positivity]

theorem local_pack (hn : 0 < n) (hc : TaylorCap ps C R) (hc' : 0 < C)
    (ha : 0 < a) (hρ : 0 < ρ) (hr : ρ ≤ r) (ht : 0 < t)
    (hscale : 2*(ps.length+1:ℝ)*(C+2)*r^2 ≤ a*(t/8))
    (hx : Good ps R a d ρ x) (A : Finset (Tuple m n))
    (hA : ∀ y ∈ A, Good ps R a d ρ y ∧ ‖y-x‖ ≤ r) (hsep : Separated t A) :
    (A.card:ℝ)^2 ≤ (1+16*(4*m+2)*r/t:ℝ)^(2*(low (system x ps) a).card) *
      (Real.exp (100*n^2:ℝ)^m)^2 := by
  let D := system x ps
  let w := (t/8)*Real.sqrt n
  have hw : 0 < w := by unfold w; positivity
  let b := (4*m+2:ℝ)*r*Real.sqrt n
  have hr' := hρ.trans_le hr
  have hb : 0 ≤ b := by unfold b; positivity
  obtain ⟨U,_,hu,hu'⟩ := ball_net (Eu (low D a)) hb hw
  let V := fun z : ↥A × ↥A => pairV (z.1.val-x) (z.2.val-x)
  have hV (z : ↥A × ↥A) : ‖V z‖ ≤ b :=
    pair_le (hA _ z.1.property).2 (hA _ z.2.property).2
  have hD (z : ↥A × ↥A) : ‖Matrix.toEuclideanLin D (V z)‖ ≤ a*w := by
    have he (u : A) := deriv_small hc hc' hρ hr hx (hA _ u.property).1 (hA _ u.property).2
    unfold V pairV
    rw [map_add,map_smul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Complex.norm_I,one_mul]
    unfold D w
    linarith only [he z.1,he z.2,mul_le_mul_of_nonneg_right hscale (Real.sqrt_nonneg n)]
  have he (z : ↥A × ↥A) : ∃ c : U, ‖lowMap D a (V z) - c.val‖ ≤ w := by
    obtain ⟨c,hc₁,hc₂⟩ := hu _ ((lowMap_bounds D a (V z)).1.trans (hV z))
    exact ⟨⟨c,hc₁⟩,hc₂⟩
  choose c hcod using he
  have hcl (p q : ↥A × ↥A) (hpq : c p = c q) : ∀ j,
      ‖flat (p.1.val j - q.1.val j)‖ ≤ (t/2)*Real.sqrt n ∧
      ‖flat (p.2.val j - q.2.val j)‖ ≤ (t/2)*Real.sqrt n := by
    have hh := hcod p
    rw [hpq] at hh
    have h := fiber_close D ha hw hh (hcod q) (hD p) (hD q)
    unfold V at h
    rw [← pair_sub,sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,
      show 4*w = t/2*Real.sqrt n by unfold w; ring] at h
    intro j
    have hj := unpair (p.1.val-q.1.val) (p.2.val-q.2.val) j
    exact ⟨hj.1.trans h,hj.2.trans h⟩
  have h := pair_code hn ht hsep c hcl
  rw [Fintype.card_coe] at h
  rw [erk,Fintype.card_coe,show 1+2*b/w = (1+16*(4*m+2)*r/t:ℝ) by
    unfold b w
    have hsn : 0 < Real.sqrt n := by positivity
    field_simp
    ring] at hu'
  exact h.trans (mul_le_mul_of_nonneg_right hu' (sq_nonneg _))

end Compression.LowerFive.Ch06
