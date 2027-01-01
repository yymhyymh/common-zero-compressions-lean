import LowerFive.S6_Hilbert

/-! A deterministic alternative to a Gaussian volume comparison. A pair
of vector nets detects a large singular direction. Each selected rank-one
update removes at least t²/4 from the squared Hilbert–Schmidt error. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm InnerProductSpace
open Module

def steps (S : Finset (Vec n)) (t : ℝ) : ℕ → Finset (Mat n)
  | 0 => {0}
  | k+1 => by
    classical
    exact (steps S t k) ∪ (((S ×ˢ S) ×ˢ (steps S t k)).image
      (fun u => (t/2 : ℝ) • dyad u.1.1 u.1.2 + u.2))

theorem steps_card (S : Finset (Vec n)) (t : ℝ) (l : ℕ) :
    (steps S t l).card ≤ (1 + S.card * S.card)^l := by
  classical
  induction l with
  | zero => simp [steps]
  | succ l ih =>
    rw [steps,pow_succ']
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add_left Finset.card_image_le _).trans
    rw [Finset.card_product,Finset.card_product,← one_add_mul]
    exact Nat.mul_le_mul_left _ ih

theorem steps_net {S : Finset (Vec n)} (hb : ∀ x ∈ S, ‖x‖ ≤ 1)
    (hs : Net (1/8) {x : Vec n | ‖x‖ ≤ 1} S) {t : ℝ} (ht : 0 < t) (l : ℕ)
    (A : Mat n) (ha : ‖flat A‖^2 ≤ l * (t^2/4)) : ∃ y ∈ steps S t l, ‖A-y‖ ≤ t := by
  classical
  induction l generalizing A with
  | zero =>
    have hz : flat A = 0 := by
      simp only [Nat.cast_zero,zero_mul] at ha
      exact norm_eq_zero.mp (by nlinarith [norm_nonneg (flat A)])
    have h0 : A = 0 := by
      ext i j
      exact congrArg (fun v : EuclideanSpace ℂ (Idx n) => v (i,j)) hz
    exact ⟨0,by simp [steps], by rw [h0,sub_zero,norm_zero]; exact ht.le⟩
  | succ l ih =>
    rw [steps]
    by_cases h : ‖A‖ ≤ t
    · have hz (m : ℕ) : (0 : Mat n) ∈ steps S t m := by
        induction m with
        | zero => simp [steps]
        | succ _ h => rw [steps]; exact Finset.mem_union_left _ h
      exact ⟨0,Finset.mem_union_left _ (hz l), by rwa [sub_zero]⟩
    obtain ⟨u,hu,v,hv,hd⟩ := net_detect hb hs A (ht.trans (lt_of_not_ge h))
    let B : Mat n := (t/2 : ℝ) • dyad u v
    have hB : ‖flat (A-B)‖^2 ≤ l * (t^2/4) := by
      have hn : ‖flat B‖ ≤ t/2 := by
        change ‖(t/2 : ℝ) • flat (dyad u v)‖ ≤ _
        rw [norm_smul,Real.norm_of_nonneg (by positivity)]
        exact mul_le_of_le_one_right (by positivity) (dyad_le (hb u hu) (hb v hv))
      have hei : ⟪flat B,flat A⟫_ℝ = t/2 * ⟪flat (dyad u v),flat A⟫_ℝ :=
        real_inner_smul_left _ _ _
      rw [flat_sub,norm_sub_sq_real,real_inner_comm,hei]
      rw [Nat.cast_succ] at ha
      have hk : t/2 < ⟪flat (dyad u v),flat A⟫_ℝ := by linarith
      nlinarith only [ha,pow_le_pow_left₀ (norm_nonneg _) hn 2,mul_lt_mul_of_pos_left hk ht]
    obtain ⟨C,hC,hC'⟩ := ih (A-B) hB
    exact ⟨B+C,Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨((u,v),C),Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩,hC⟩,rfl⟩),
      by rwa [← sub_sub]⟩

theorem hs_to_op (n : ℕ) (hn : 0 < n) {t : ℝ} (ht : 0 < t) :
    ∃ A : Finset (Mat n), (A.card:ℝ) ≤ Real.exp (100*n^2 : ℝ) ∧
      ∀ x : Mat n, ‖flat x‖ ≤ t * Real.sqrt n → ∃ y ∈ A, ‖x-y‖ ≤ t := by
  obtain ⟨S,hb,hs,hc⟩ := ball_net (Vec n) (r := 1) (t := 1/8) zero_le_one (by norm_num)
  rw [show (1:ℝ)+2*1/(1/8) = 17 by norm_num,erk,Fintype.card_fin] at hc
  refine ⟨steps S t (4*n),?_,?_⟩
  · have h₁ : (1:ℝ) + S.card * (S.card:ℝ) ≤ Real.exp (25*n) := by
      have h₂ : (17:ℝ) ≤ Real.exp 6 := by
        have hh := Real.add_one_le_exp 3
        rw [show (6:ℝ) = 3+3 by norm_num,Real.exp_add]
        have := Real.add_one_le_exp 1
        rw [show (3:ℝ) = 1+1+1 by norm_num,Real.exp_add,Real.exp_add]
        nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (by linarith : 2 ≤ Real.exp 1) 6]
      have h₃ := hc.trans (pow_le_pow_left₀ (by norm_num) h₂ _)
      rw [← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat] at h₃
      calc
        _ ≤ 2 * (Real.exp (2*n*6) * Real.exp (2*n*6)) := by
          have h₄ : 1 ≤ Real.exp (2*(n:ℝ)*6) := Real.one_le_exp (by positivity)
          nlinarith
        _ ≤ Real.exp (n:ℝ) * (Real.exp (2*n*6) * Real.exp (2*n*6)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have ho : 1 ≤ (n:ℝ) := by exact_mod_cast hn
          linarith [Real.add_one_le_exp (n:ℝ)]
        _ = _ := by rw [← Real.exp_add,← Real.exp_add]; congr 1; ring
    have hc' : ((steps S t (4*n)).card:ℝ) ≤ (1 + (S.card:ℝ)*S.card)^(4*n) := by
      exact_mod_cast steps_card S t (4*n)
    refine (hc'.trans (pow_le_pow_left₀ (by positivity) h₁ _)).trans_eq ?_
    rw [← Real.exp_nat_mul,Nat.cast_mul,Nat.cast_ofNat]; congr 1; ring
  · intro x hx
    apply steps_net hb hs ht
    have he := pow_le_pow_left₀ (norm_nonneg _) hx 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at he
    push_cast
    linarith

end Compression.LowerFive.Ch06
