import LowerFive.S4_Cubic

/-! Denominator estimates, the imaginary-part identity and the strict angle. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Complex Metric
open scoped ComplexConjugate
variable {s t : ℝ} {z b : ℂ}

def p (s : ℝ) := (1-s)/2

/-- This includes both boundary values. -/
structure Point (s t : ℝ) where
  z : ℂ
  b : ℂ
  ht : t = 1/2 ∨ t = -1/2
  hs : 0 < s
  hu : s < (10:ℝ)⁻¹ ^ 11
  hz : ‖z-t‖ ≤ 1/1024
  eq : cubic z s b = 0
  hb : ‖b‖ ≤ 9/8
  lo : 7/10 < |b.im|
  hi : |b.im| < 1
  sign : z.im * b.im ≤ 0

namespace Point

theorem exists_at (ht : t = 1/2 ∨ t = -1/2)
    (hs : 0 < s) (hu : s < (10:ℝ)⁻¹ ^ 11) (hz : ‖z-t‖ ≤ 1/1024) :
    ∃ U : Point s t, U.z = z := by
  have up (w : ℂ) (hw : ‖w-t‖ ≤ 1/1024) :
      ∃ b, cubic w s b = 0 ∧ ‖b‖ ≤ 9/8 ∧ -1 < b.im ∧ b.im < -7/10 := by
    obtain ⟨b,⟨h,he⟩,_⟩ := cubic_unique ht hs hu hw
    refine ⟨b,he,?_,root_im h⟩
    rw [mem_closedBall,dist_eq_norm] at h
    linarith [norm_sub_norm_le b (center t), (center_info ht).2.1]
  rcases le_total 0 z.im with h|h
  · obtain ⟨b,eq,hb,lo,hi⟩ := up z hz
    exact ⟨⟨z,b,ht,hs,hu,hz,eq,hb,by rw [abs_of_neg (by linarith : b.im < 0)]; linarith,
      by rw [abs_lt]; constructor <;> linarith, mul_nonpos_of_nonneg_of_nonpos h (by linarith)⟩,rfl⟩
  · obtain ⟨b,eq,hb,lo,hi⟩ := up (conj z) (by simpa using
      (show ‖conj (z-t)‖ ≤ 1/1024 by rwa [norm_conj]))
    refine ⟨⟨z,conj b,ht,hs,hu,hz,by simpa using cubic_conj eq,by rwa [norm_conj],?_,?_,?_⟩,rfl⟩
    · rw [conj_im, abs_of_pos (by linarith : 0 < -b.im)]
      linarith
    · rw [conj_im, abs_lt]; constructor <;> linarith
    · exact mul_nonpos_of_nonpos_of_nonneg h (by rw [conj_im]; linarith)

variable (U : Point s t)
def A := 2*U.z-1-U.b
def K := U.z-U.b
def Bf := U.A⁻¹
def Br := U.K⁻¹
def m := (s:ℂ)*U.Bf + (p s : ℂ)*U.Br
def v := (1-U.b^2)/(1-(s:ℂ)^2)
def v2 := ‖1-U.b^2‖^2/(1-s^2)
def d2 := s*‖U.Bf‖^2+p s*‖U.Br‖^2-‖U.m‖^2
def L := 2*s*‖U.Bf‖^2+p s*‖U.Br‖^2

include U in
theorem s_lt : s < 1 := by
  have h := U.hu
  norm_num at h
  linarith
include U in
theorem p_pos : 0 < p s := by unfold p; linarith [U.s_lt]
include U in
theorem den_pos : 0 < 1-s^2 := by nlinarith [U.s_lt,U.hs]
theorem b_ne : U.b.im ≠ 0 := abs_pos.mp (by linarith [U.lo])
theorem bden : 1-U.b^2 ≠ 0 := by
  rw [show 1-U.b^2 = (1+U.b)*(1-U.b) by ring]
  apply mul_ne_zero <;> intro h <;> have k := congrArg Complex.im h <;>
    simp at k <;> exact U.b_ne k

theorem zre : |U.z.re-t| ≤ 1/1024 := by
  simpa using (abs_re_le_norm _).trans U.hz
theorem zim : |U.z.im| ≤ 1/1024 := by
  simpa using (abs_im_le_norm _).trans U.hz

theorem z_norm : ‖U.z‖ ≤ 51/100 := by
  have ht' : ‖(t:ℂ)‖ = 1/2 := by rcases U.ht with h|h <;> rw [h] <;> norm_num
  linarith [norm_sub_norm_le U.z (t:ℂ), U.hz]

theorem A_norm : 7/10 < ‖U.A‖ ∧ ‖U.A‖ ≤ 4 := by
  constructor
  · have h : U.A.im = 2*U.z.im-U.b.im := by simp [A,two_mul]
    apply lt_of_lt_of_le _ (abs_im_le_norm _)
    rw [h, lt_abs]
    rcases lt_abs.mp U.lo with l|l
    · right
      by_cases he : 0 < U.z.im
      · nlinarith [U.sign]
      · linarith
    · left
      by_cases he : U.z.im < 0
      · nlinarith [U.sign]
      · linarith
  · exact (Newton.minus (Newton.minus (Newton.times (by norm_num : ‖(2:ℂ)‖ ≤ 2)
      U.z_norm) norm_one.le) U.hb).trans (by norm_num)

theorem K_norm : 7/10 < ‖U.K‖ ∧ ‖U.K‖ ≤ 2 := by
  constructor
  · apply lt_of_lt_of_le _ (abs_im_le_norm _)
    rw [K, sub_im, lt_abs]
    rcases lt_abs.mp U.lo with l|l
    · right
      by_cases he : 0 < U.z.im
      · nlinarith [U.sign]
      · linarith
    · left
      by_cases he : U.z.im < 0
      · nlinarith [U.sign]
      · linarith
  · exact (Newton.minus U.z_norm U.hb).trans (by norm_num)

theorem A_ne : U.A ≠ 0 := norm_pos_iff.mp (by linarith [U.A_norm.1])
theorem K_ne : U.K ≠ 0 := norm_pos_iff.mp (by linarith [U.K_norm.1])
theorem mean : U.m = (U.b+s)/(1-U.b^2) := by
  have h : (U.b+s)*U.A*U.K - (1-U.b^2)*((s:ℂ)*U.K+(p s:ℂ)*U.A) = 0 := by
    simpa only [p,ofReal_div,ofReal_sub,ofReal_one,ofReal_ofNat] using
      (show (U.b+s)*U.A*U.K - (1-U.b^2)*((s:ℂ)*U.K+(1-(s:ℂ))/2*U.A) = 0 from U.eq)
  unfold m Bf Br
  field_simp [U.bden,U.A_ne,U.K_ne]
  linear_combination -h

theorem V_lower : 1/5 < U.v2 := by
  have hn : (7/10:ℝ)*(7/10) < ‖1-U.b^2‖ := by
    rw [show 1-U.b^2 = (1+U.b)*(1-U.b) by ring,norm_mul]
    have h : 7/10 < ‖1+U.b‖ := lt_of_lt_of_le (by simpa using U.lo) (abs_im_le_norm _)
    have k : 7/10 < ‖1-U.b‖ := lt_of_lt_of_le (by simpa using U.lo) (abs_im_le_norm _)
    exact mul_lt_mul h k.le (by norm_num) (norm_nonneg _)
  rw [v2,lt_div_iff₀ U.den_pos]
  nlinarith [sq_nonneg s]

theorem V_eq : ‖U.v‖^2 * (1-s^2) = U.v2 := by
  have h : ‖1-(s:ℂ)^2‖ = 1-s^2 := by
    rw [show 1-(s:ℂ)^2 = ((1-s^2:ℝ):ℂ) by push_cast; rfl, norm_real, Real.norm_of_nonneg U.den_pos.le]
  rw [v, norm_div, h, v2, div_pow]
  field_simp [U.den_pos.ne']
  ring

theorem im_mean :
    -U.m.im = -U.b.im * (s*‖U.Bf‖^2+p s*‖U.Br‖^2) + U.z.im*U.L := by
  have h : U.A.im = 2*U.z.im-U.b.im := by simp [A,two_mul]
  have k : U.K.im = U.z.im-U.b.im := rfl
  simp only [m, add_im,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,L,Bf,Br,
    inv_im,h,k,Complex.sq_norm, normSq_inv]
  ring

theorem im_second :
    U.m.im*U.v2 = U.b.im*(1+‖U.m‖^2*U.v2) := by
  have hn := (normSq_pos.mpr U.bden).ne'
  rw [U.mean,div_im,Complex.sq_norm,normSq_div,v2,Complex.sq_norm]
  field_simp [U.den_pos.ne']
  simp only [normSq_apply, add_im,add_re,ofReal_im,ofReal_re, sub_re, sub_im,
    one_re,one_im, sq, mul_re,mul_im]
  ring

theorem L_pos : 0 < U.L := by
  have h := norm_pos_iff.mpr (inv_ne_zero U.A_ne)
  have hs := U.hs
  have hp := U.p_pos
  unfold L Bf
  positivity

/-- (13.3), including its limiting equality on both real diameters. -/
theorem gap : 1-U.d2*U.v2 = U.z.im*U.L*U.v2/(-U.b.im) := by
  rw [eq_div_iff (neg_ne_zero.mpr U.b_ne)]
  unfold d2
  linear_combination U.im_mean * U.v2 + U.im_second

theorem strict (hy : U.z.im ≠ 0) : U.d2*U.v2 < 1 := by
  apply sub_pos.mp
  rw [U.gap]
  have h : U.z.im*U.b.im < 0 := lt_of_le_of_ne U.sign (mul_ne_zero hy U.b_ne)
  have hv : 0 < U.v2 := by linarith [U.V_lower]
  rw [div_pos_iff]
  rcases mul_neg_iff.mp h with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨mul_pos (mul_pos a U.L_pos) hv,neg_pos.mpr b⟩
  · exact Or.inr ⟨mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos a U.L_pos) hv,neg_neg_of_pos b⟩
end Point
end Compression.LowerFive.Ch12_14
