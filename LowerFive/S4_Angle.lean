import LowerFive.S4_Scalar

/-! The separation estimate holds throughout the closed windows,
even when the two heights are chosen independently. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Complex
open scoped ComplexConjugate
namespace Point
variable {s t t' : ℝ} (U : Point s t) (W : Point s t')

def ratio := U.K / U.A
def det := U.Bf * W.Br - U.Br * W.Bf
def crossD := (s:ℂ)*conj U.Bf*W.Bf + (p s:ℂ)*conj U.Br*W.Br - conj U.m*W.m
def crossV := (1-(s:ℂ)^2)*conj U.v*W.v

theorem re_bound : |1-U.b.re| ≤ 3 := by
  have h := (abs_re_le_norm _).trans U.hb
  rw [abs_le] at h ⊢
  constructor <;> linarith

theorem gram : U.d2*W.d2 - ‖U.crossD W‖^2 = s*(p s)^2*‖U.det W‖^2 := by
  apply Complex.ofReal_injective
  simp only [d2,ofReal_sub,ofReal_add,ofReal_mul,ofReal_pow,← Complex.conj_mul']
  simp only [crossD,m,det,map_add,map_mul,map_sub,conj_ofReal, starRingEnd_self_apply]
  unfold p
  push_cast
  ring

theorem crossV_sq : ‖U.crossV W‖^2 = U.v2*W.v2 := by
  have h : ‖1-(s:ℂ)^2‖ = 1-s^2 := by
    rw [show 1-(s:ℂ)^2 = ((1-s^2:ℝ):ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg U.den_pos.le]
  rw [← U.V_eq, ← W.V_eq,crossV,norm_mul,norm_mul,norm_conj,h]
  ring

theorem d_nonneg : 0 ≤ U.d2 := by
  have h : s+p s ≤ 1 := by unfold p; linarith [U.s_lt]
  have hs := U.hs
  have hp := U.p_pos
  have h1 : ‖U.m‖ ≤ s*‖U.Bf‖ + p s*‖U.Br‖ := by
    unfold m
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_real,norm_real,Real.norm_of_nonneg hs.le,Real.norm_of_nonneg hp.le]
  rw [d2,sub_nonneg]
  calc
    _ ≤ (s*‖U.Bf‖ + p s*‖U.Br‖)^2 := pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ ≤ (s+p s)*(s*‖U.Bf‖^2+p s*‖U.Br‖^2) := by
      nlinarith only [mul_nonneg (mul_pos hs hp).le (sq_nonneg (‖U.Bf‖-‖U.Br‖))]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) h

theorem Br_lower : 1/2 ≤ ‖U.Br‖ := by
  rw [Br,norm_inv]
  rw [← one_div ‖U.K‖]
  exact one_div_le_one_div_of_le (norm_pos_iff.mpr U.K_ne) U.K_norm.2

variable (X : Point s (1/2)) (Y : Point s (-1/2))

/-- The imaginary part of the cross-multiplied difference is separated from zero. -/
theorem numerator : 1/2 < ‖X.K*Y.A - Y.K*X.A‖ := by
  have hz := abs_le.mp X.zre
  have hw := abs_le.mp Y.zre
  have left : 104/100 < |(1-Y.z.re)*X.b.im| := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < 1-Y.z.re)]
    nlinarith [X.lo]
  have right : |(1-X.z.re)*Y.b.im| ≤ 51/100 := by
    rw [abs_mul,abs_of_pos (by linarith : 0 < 1-X.z.re)]
    nlinarith [Y.hi]
  have a := mul_le_mul X.zim Y.re_bound (abs_nonneg _) (by norm_num)
  have b := mul_le_mul Y.zim X.re_bound (abs_nonneg _) (by norm_num)
  rw [← abs_mul] at a b
  have val : (X.K*Y.A-Y.K*X.A).im = (1-Y.z.re)*X.b.im - (1-X.z.re)*Y.b.im +
      Y.z.im*(1-X.b.re) - X.z.im*(1-Y.b.re) := by
    simp [A,K,mul_im,mul_re]
    ring
  apply lt_of_lt_of_le _ (abs_im_le_norm _)
  rw [val,lt_abs]
  rcases lt_abs.mp left with l|l
  · left; linarith [abs_le.mp a,abs_le.mp b,abs_le.mp right]
  · right; linarith [abs_le.mp a,abs_le.mp b,abs_le.mp right]

theorem ratio_separated : 1/32 < ‖X.ratio - Y.ratio‖ := by
  rw [ratio,ratio,div_sub_div _ _ X.A_ne Y.A_ne,norm_div,norm_mul,
    lt_div_iff₀ (mul_pos (norm_pos_iff.mpr X.A_ne) (norm_pos_iff.mpr Y.A_ne))]
  have h := mul_le_mul X.A_norm.2 Y.A_norm.2 (norm_nonneg _) (by norm_num)
  rw [mul_comm X.A Y.K]
  linarith [numerator X Y]

theorem det_lower : 1/128 < ‖X.det Y‖ := by
  have k {a : ℝ} (Z : Point s a) : Z.ratio * Z.Br = Z.Bf := by
    unfold ratio Br Bf
    field_simp [Z.A_ne,Z.K_ne]
    ring
  rw [det, ← k X, ← k Y,
    show X.ratio * X.Br * Y.Br - X.Br * (Y.ratio * Y.Br) =
      (X.ratio-Y.ratio)*(X.Br*Y.Br) by ring, norm_mul,norm_mul]
  have hh := mul_le_mul X.Br_lower Y.Br_lower (by norm_num) (norm_nonneg _)
  nlinarith [ratio_separated X Y]

theorem gram_lower :
    s*(p s)^2/128^2 < X.d2*Y.d2 - ‖X.crossD Y‖^2 := by
  rw [gram, div_eq_mul_inv]
  apply mul_lt_mul_of_pos_left _ (mul_pos X.hs (pow_pos X.p_pos _))
  nlinarith [det_lower X Y]

def delta (s : ℝ) := s*(p s)^2/1000000

include U in
theorem delta_pos : 0 < delta s := by
  have := U.hs
  have := U.p_pos
  unfold delta
  positivity

/-- (13.4) with an explicit margin valid for all four choices of signs. -/
theorem strict_angle (hx : X.z.im ≠ 0) (hy : Y.z.im ≠ 0) :
    ‖X.crossD Y * X.crossV Y‖ ≤ 1 - delta s := by
  have vx : 0 < X.v2 := by linarith [X.V_lower]
  have vy : 0 < Y.v2 := by linarith [Y.V_lower]
  have h : (X.d2*X.v2)*(Y.d2*Y.v2) ≤ 1 := by
    simpa using mul_le_mul (X.strict hx).le (Y.strict hy).le
      (mul_nonneg Y.d_nonneg vy.le) zero_le_one
  have b : (1:ℝ)/25 ≤ X.v2*Y.v2 := by nlinarith [X.V_lower,Y.V_lower]
  have hs := X.hs
  have hp := X.p_pos
  have h' := mul_le_mul (gram_lower X Y).le b (by norm_num) (by
    exact le_trans (by positivity) (gram_lower X Y).le)
  have sq : ‖X.crossD Y * X.crossV Y‖^2 ≤ 1 - 2*delta s := by
    rw [norm_mul,mul_pow,crossV_sq,delta]
    nlinarith only [h,h',mul_pos hs (pow_pos hp 2)]
  nlinarith only [sq,sq_nonneg (1-‖X.crossD Y * X.crossV Y‖)]
end Point
end Compression.LowerFive.Ch12_14
