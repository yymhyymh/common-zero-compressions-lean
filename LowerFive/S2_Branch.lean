import LowerFive.S2_Cauchy

/-! The branch of the discriminant is specified by its positive imaginary
part, which follows from the resolvent identity and trace Cauchy-Schwarz. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b x H : M} {z : ℂ}

theorem cauchy_im (hb : Projection b) (hh : InCorner b H) (hs : star H = H)
    (hz : 0 < z.im) :
    (cornerC F b H z).im = -z.im * F.n2sq (cornerR F b H z) := by
  let R := cornerR F b H z
  have hr : InCorner b R := corner_comp hb _
  have hr' : b * star R = star R := by simpa [hb.sa] using congrArg star hr.2
  have he : R * (z • b - H) * star R = b * star R := by rw [cornerR_left F hb hh hs hz]
  rw [hr', mul_sub, mul_smul_comm, hr.2, sub_mul, smul_mul_assoc] at he
  have h1 : star (R * H * star R) = R * H * star R := by simp [hs,mul_assoc]
  have h2 : star (R * star R) = R * star R := by simp
  have ht := congrArg (fun y => (F.tau y).im) he
  dsimp only at ht
  rw [map_sub, map_smul, smul_eq_mul, tau_sa F h1, tau_sa F h2, F.star_eq,
    Complex.star_def, Complex.conj_im, Complex.sub_im, Complex.ofReal_im,
    Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, F.traceFacts.cyclic] at ht
  change (F.tau R).im = -z.im * F.tr (star R * R)
  linarith

theorem beta_im_nonpos (hb : Projection b) (hs : star x = x)
    (hz : 0 < z.im) (hn : cornerC F b (comp b x) z ≠ 0) :
    (beta F b x z).im ≤ 0 := by
  let R := cornerR F b (comp b x) z
  have hR : InCorner b R := corner_comp hb _
  have hc := F.traceCS b R
  rw [hb.sa, hR.1, II1.n2sq, hb.sa, hb.sq] at hc
  have hp : 0 < Complex.normSq (cornerC F b (comp b x) z) := Complex.normSq_pos.mpr hn
  rw [beta, cornerG, mul_inv_rev, inv_inv, tau_sa F hb.sa, Complex.sub_im, Complex.mul_im,
    Complex.ofReal_im, mul_zero, zero_add, Complex.ofReal_re, Complex.inv_im,
    cauchy_im F hb (corner_comp hb x) (sa_comp hb hs) hz, sub_nonpos]
  rw [div_mul_eq_mul_div, le_div_iff₀ hp, Complex.normSq_eq_norm_sq]
  change z.im * ‖F.tau R‖ ^ 2 ≤ _ * F.tr b
  change z.im * ‖F.tau R‖ ^ 2 ≤ -(-z.im * F.n2sq R) * F.tr b
  nlinarith [mul_le_mul_of_nonneg_left hc hz.le]

def zMinus (r σ : ℝ) := σ*(2*r-1) - 2*Real.sqrt (r*(1-r)*(1-σ^2))
def zPlus (r σ : ℝ) := σ*(2*r-1) + 2*Real.sqrt (r*(1-r)*(1-σ^2))

/-- On the upper half-plane the cut is the real interval between the two
branch points. This choice is the square root asymptotic to z. -/
def upperRoot (u : ℂ) :=
  let s := u ^ ((2:ℂ)⁻¹)
  if 0 < s.im then s else -s

theorem upperRoot_eq {u v : ℂ} (h : v^2 = u) (hv : 0 < v.im) : upperRoot u = v := by
  let s := u ^ ((2:ℂ)⁻¹)
  have he : s^2 = v^2 := by simp [s,h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp he with he | he
  · change (if 0 < s.im then s else -s) = v
    simp [he,hv]
  · change (if 0 < s.im then s else -s) = v
    simp [he,hv.le, not_lt.mpr hv.le]

theorem band_equal {σ : ℝ} (hs : 0 ≤ σ) (hu : σ < 1) :
    zMinus ((1-σ)/2) σ = -1 ∧ zPlus ((1-σ)/2) σ = 1-2*σ^2 := by
  have he : (1-σ)/2*(1-(1-σ)/2)*(1-σ^2) = ((1-σ^2)/2)^2 := by ring
  have hn : 0 ≤ (1-σ^2)/2 := by nlinarith
  unfold zMinus zPlus
  rw [he, Real.sqrt_sq hn]
  constructor <;> ring

theorem band_zero (e : ℝ) :
    zMinus e 0 = -(2*Real.sqrt (e*(1-e))) ∧ zPlus e 0 = 2*Real.sqrt (e*(1-e)) := by
  simp [zMinus,zPlus]

theorem branch_root {r σ : ℝ} (hb : Projection b) (hs : star x = x) (hx : x * x = 1)
    (hr : F.tr b = r) (hr0 : 0 < r) (hr1 : r < 1) (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (h : Alternating F b x r σ) (hz : 0 < z.im) :
    upperRoot ((z-zMinus r σ)*(z-zPlus r σ)) =
      z - σ - 2*(1-(r:ℂ))*beta F b x z := by
  have ht : F.tau b = (r:ℂ) := by rw [tau_sa F hb.sa,hr]
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hc := cauchy_transform F hb hs hx ht hr' (by exact_mod_cast hr1.ne) h hz
  have hn : cornerC F b (comp b x) z ≠ 0 := by
    have hp := cauchy_quadratic F hb hs hx ht hr' h hz
    intro he
    have hr'' : (1:ℂ) - r ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hr1.ne'
    simp [polynomial, he, hr', hr''] at hp
  apply upperRoot_eq
  · have hp : 0 ≤ r*(1-r)*(1-σ^2) :=
      mul_nonneg (mul_nonneg hr0.le (by linarith)) (by nlinarith)
    have he : (Real.sqrt (r*(1-r)*(1-σ^2)) : ℂ)^2 =
        (r:ℂ)*(1-r)*(1-(σ:ℂ)^2) := by exact_mod_cast Real.sq_sqrt hp
    unfold zMinus zPlus
    push_cast
    linear_combination 4*(1-(r:ℂ))*hc.2 + 4*he
  · have hi := beta_im_nonpos F hb hs hz hn
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.mul_im,
      Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re,Complex.one_im,
      Complex.re_ofNat,Complex.im_ofNat,zero_mul,mul_zero,zero_add,add_zero]
    nlinarith

theorem equal_cauchy {σ : ℝ} (hb : Projection b) (hs : star x = x) (hx : x * x = 1)
    (hr : F.tr b = (1-σ)/2) (hσ : 0 ≤ σ) (hσ' : σ < 1)
    (h : Alternating F b x (↑((1-σ)/2):ℂ) σ) (hz : 0 < z.im) :
    cornerG F b (comp b x) z =
      (1+(σ:ℂ)) / (σ*(z+1) + upperRoot ((z+1)*(z-1+2*(σ:ℂ)^2))) := by
  have hp : 0 < (1-σ)/2 := by linarith
  have hu : (1-σ)/2 < 1 := by linarith
  have he := branch_root F hb hs hx hr hp hu hσ hσ' h hz
  rw [(band_equal hσ hσ').1, (band_equal hσ hσ').2] at he
  push_cast at he
  rw [sub_neg_eq_add, sub_sub_eq_add_sub, add_sub_right_comm] at he
  have ht := (tau_sa F hb.sa).trans (congrArg Complex.ofReal hr)
  rw [(cauchy_transform F hb hs hx ht (by exact_mod_cast hp.ne')
    (by exact_mod_cast hu.ne) h hz).1, he]
  have hn : (1:ℂ)+σ ≠ 0 := by exact_mod_cast (show (1:ℝ)+σ ≠ 0 by linarith)
  rw [show (σ:ℂ)*(z+1) + (z-σ-2*(1-(1-(σ:ℂ))/2)*beta F b x z) =
    (1+σ)*(z-beta F b x z) by ring, div_eq_mul_inv, mul_inv_rev, mul_comm _ (1+(σ:ℂ))⁻¹,
    ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

end Compression.LowerFive.Ch02_03_04
