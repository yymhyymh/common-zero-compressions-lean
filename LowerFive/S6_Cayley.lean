import LowerFive.S6_Charts

/-! Explicit norm estimates in a single chart radius for every order n. -/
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

variable {X H K : Mat n} {q w : U n}

theorem norm_unit_left (q : U n) (x : Mat n) : ‖(q : Mat n)*x‖ = ‖x‖ := by
  have bd (p : U n) (a : Mat n) : ‖(p : Mat n)*a‖ ≤ ‖a‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) (unit_bound p.property.1))
  apply le_antisymm (bd _ _)
  have h := bd (star q) ((q : Mat n)*x)
  change ‖star (q:Mat n) * _‖ ≤ _ at h
  rwa [← mul_assoc,q.property.1,one_mul] at h

theorem norm_unit_right (q : U n) (x : Mat n) : ‖x*(q : Mat n)‖ = ‖x‖ := by
  rw [← norm_star,star_mul]
  exact (norm_unit_left (star q) (star x)).trans (norm_star _)

def Chart (H : Mat n) (q : U n) := (1-H)*(q : Mat n) = 1+H

theorem cayley {H : Mat n} (hs : star H = -H) (hh : ‖H‖ ≤ 1/4) :
    ∃ q : U n, Chart H q := by
  have h := isUnit_one_sub_of_norm_lt_one (show ‖H‖ < 1 by linarith)
  let v := h.unit
  let q := (↑v⁻¹ : Mat n) * (1+H)
  have hl : (1-H) * q = 1+H := by
    change (v : Mat n) * ((↑v⁻¹ : Mat n) * (1+H)) = _
    rw [← mul_assoc,Units.mul_inv,one_mul]
  have hr : q * (1-H) = 1+H := by
    apply h.mul_left_cancel
    rw [← mul_assoc,hl,add_mul,one_mul,mul_sub,mul_one,sub_mul,one_mul,mul_add,mul_one]
    abel
  have h₁ := congrArg star hl
  have h₂ := congrArg star hr
  simp only [star_mul,star_add,star_sub,star_one,hs,sub_neg_eq_add,← sub_eq_add_neg] at h₁ h₂
  refine ⟨⟨q,?_,?_⟩,hl⟩
  · apply h.mul_right_cancel
    rw [mul_assoc,hr,h₁,one_mul]
  · apply h.mul_left_cancel
    rw [← mul_assoc,hl,h₂,mul_one]

theorem chart_right (h : Chart H q) :
    (1+H)*star (q:Mat n) = 1-H := by
  unfold Chart at h
  rw [← h,mul_assoc,q.property.2,mul_one]

theorem chart_near (h : Chart H q) (hh : ‖H‖ ≤ 1/4) : ‖(q:Mat n)-1‖ ≤ 1/2 := by
  unfold Chart at h
  rw [sub_mul,one_mul] at h
  have he : (q:Mat n)-1 = H*q.val+H := by
    rw [sub_eq_iff_eq_add] at h
    conv_lhs => rw [h]
    abel
  rw [he]
  exact (norm_add_le _ _).trans (by rw [norm_unit_right]; linarith)

theorem chart_expand (hq : Chart H q) (hw : Chart K w)
    (hh : ‖H‖ ≤ 1/4) (hk : ‖K‖ ≤ 1/4) : ‖H-K‖ ≤ ‖(q:Mat n)-w.val‖ := by
  have hnear := chart_near hw hk
  unfold Chart at hq hw
  rw [sub_mul,one_mul,sub_eq_iff_eq_add] at hq hw
  have he : (2:ℝ) • (H-K) = (q.val-w.val) - H*(q.val-w.val) - (H-K)*(w.val-1) := by
    rw [two_smul,mul_sub,sub_mul,mul_sub,mul_sub,mul_one,mul_one]
    have t : q.val-w.val = (1+H + H*q.val) - (1+K + K*w.val) := congrArg₂ (·-·) hq hw
    rw [t]; abel
  have hb := (norm_sub_le (q.val-w.val-H*(q.val-w.val)) ((H-K)*(w.val-1))).trans
    (add_le_add (norm_sub_le _ _) le_rfl)
  rw [← he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hb
  have h₁ := (norm_mul_le H (q.val-w.val)).trans (mul_le_mul_of_nonneg_right hh (norm_nonneg _))
  have h₂ := (norm_mul_le (H-K) (w.val-1)).trans (mul_le_mul_of_nonneg_left hnear (norm_nonneg _))
  linarith [norm_nonneg (q.val-w.val)]

def orbit (X : Mat n) (q : U n) := q.val*X*star q.val

theorem chart_orbit (hq : Chart H q) (hh : ‖H‖ ≤ 1/4)
    (he : H*X = -(X*H)) : orbit X q = q.val*q.val*X := by
  have h : q.val*X = X*star q.val := by
    apply (isUnit_one_sub_of_norm_lt_one (show ‖H‖ < 1 by linarith)).mul_left_cancel
    rw [← mul_assoc,hq,← mul_assoc (1-H),sub_mul,one_mul,he,sub_neg_eq_add,
      show X + X*H = X*(1+H) by rw [mul_add,mul_one], mul_assoc X, chart_right hq]
    rw [add_mul,mul_sub,one_mul,mul_one,he,sub_eq_add_neg]
  rw [orbit,mul_assoc,← h,mul_assoc]

theorem orbit_expand (hx : Half X) (hq : Chart H q) (hw : Chart K w)
    (hh : ‖H‖ ≤ 1/4) (hk : ‖K‖ ≤ 1/4) (hH : H ∈ skewOff X) (hK : K ∈ skewOff X) :
    ‖H-K‖ ≤ ‖orbit X q - orbit X w‖ := by
  rw [chart_orbit hq hh hH.1,chart_orbit hw hk hK.1,← sub_mul]
  let u : U n := ⟨X, by rw [hx.1,hx.2.1], by rw [hx.1,hx.2.1]⟩
  rw [show ‖(q.val*q.val-w.val*w.val)*X‖ = _ from norm_unit_right u _]
  refine (chart_expand hq hw hh hk).trans ?_
  let z := q.val-w.val
  have he : (2:ℝ) • z = (q.val*q.val-w.val*w.val) - (q.val-1)*z - z*(w.val-1) := by
    unfold z
    rw [two_smul,sub_mul,one_mul,mul_sub,mul_sub,mul_one,sub_mul]
    abel
  have h₁ := (norm_mul_le (q.val-1) z).trans
    (mul_le_mul_of_nonneg_right (chart_near hq hh) (norm_nonneg _))
  have h₂ := (norm_mul_le z (w.val-1)).trans
    (mul_le_mul_of_nonneg_left (chart_near hw hk) (norm_nonneg _))
  have h₃ := norm_sub_le (q.val*q.val-w.val*w.val-(q.val-1)*z) (z*(w.val-1))
  rw [← he,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h₃
  change ‖z‖ ≤ _
  linarith [norm_sub_le (q.val*q.val-w.val*w.val) ((q.val-1)*z)]

end Compression.LowerFive.Ch06
