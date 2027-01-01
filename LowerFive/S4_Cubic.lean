import LowerFive.Spec
import Mathlib.Tactic.LinearCombination

/-! Quantitative scalar equation on the two windows. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Complex Metric
open scoped ComplexConjugate

theorem small_s (W : CommonPieceWitness F e) :
    0 < e / (1-e) ∧ e / (1-e) < (10:ℝ)⁻¹ ^ 11 := by
  have he := W.he_le
  norm_num at he
  have h : 0 < 1-e := by linarith
  refine ⟨div_pos W.he_pos h,(div_lt_iff₀ h).mpr ?_⟩
  norm_num
  linarith

def cubic (z s b : ℂ) : ℂ :=
  (b+s)*(2*z-1-b)*(z-b) - (1-b^2)*(s*(z-b)+(1-s)/2*(2*z-1-b))

def offset : ℂ := -(Real.sqrt 3 : ℂ) * I / 2
def center (t : ℝ) : ℂ := t + offset

theorem sqrt_bounds : 43/25 < Real.sqrt 3 ∧ Real.sqrt 3 < 7/4 := by
  constructor <;> nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]

theorem off_sq : offset ^ 2 = -(3/4 : ℂ) := by
  have h : (Real.sqrt 3 : ℂ)^2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  rw [offset, div_pow, mul_pow, neg_sq, h, I_sq]
  ring

theorem off_norm : 43/50 ≤ ‖offset‖ ∧ ‖offset‖ ≤ 1 := by
  rw [offset, norm_div, norm_mul, norm_neg, norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    norm_I, norm_ofNat]
  constructor <;> linarith [sqrt_bounds.1,sqrt_bounds.2]

theorem center_info {t : ℝ} (ht : t = 1/2 ∨ t = -1/2) :
    (center t)^2 - 2*t*center t + 1 = 0 ∧ ‖center t‖ = 1 ∧
    1 ≤ ‖2*(t:ℂ)-1-center t‖ ∧ ‖2*(t:ℂ)-1-center t‖ ≤ 3 := by
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  constructor
  · unfold center
    rcases ht with rfl|rfl <;> push_cast <;> linear_combination off_sq
  have h : ‖center t‖^2 = 1 := by
    rw [Complex.sq_norm, normSq_apply]
    rcases ht with rfl|rfl <;> norm_num [center, offset, div_ofNat_re, div_ofNat_im] <;>
      nlinarith
  have k : ‖2*(t:ℂ)-1-center t‖^2 = (t-1)^2 + 3/4 := by
    rw [Complex.sq_norm, normSq_apply]
    norm_num [center, offset, div_ofNat_re, div_ofNat_im]
    nlinarith
  refine ⟨by nlinarith [norm_nonneg (center t)], ?_⟩
  have hn := norm_nonneg (2*(t:ℂ)-1-center t)
  rcases ht with rfl|rfl <;> constructor <;> nlinarith

namespace Newton
variable {a b A d s L K x y : ℂ} {u v : ℝ}

theorem plus (h : ‖x‖ ≤ u) (k : ‖y‖ ≤ v) : ‖x+y‖ ≤ u+v :=
  (norm_add_le _ _).trans (add_le_add h k)
theorem minus (h : ‖x‖ ≤ u) (k : ‖y‖ ≤ v) : ‖x-y‖ ≤ u+v :=
  (norm_sub_le _ _).trans (add_le_add h k)
theorem times (h : ‖x‖ ≤ u) (k : ‖y‖ ≤ v) : ‖x*y‖ ≤ u*v :=
  (norm_mul_le _ _).trans (mul_le_mul h k (norm_nonneg _) ((norm_nonneg _).trans h))

def C₀ (s d L K b : ℂ) := 2*d*L*b + s*(2*L*K - (1-b*b)*(1-b))
def C₁ (s d L K b a : ℂ) := 2*d*(L-b-2*a) + s*((1-b*b)+2*b*(1-b)-2*(L+K))
def C₂ (s d A b a : ℂ) := 2*a-A-4*d+s*(3-3*b)
def poly (c₀ c₁ c₂ c₃ h : ℂ) := c₀ + c₁*h + c₂*h^2 + c₃*h^3

theorem identity (t z s b a h : ℂ) (rel : b = t+a) (q : b^2-2*t*b+1 = 0) :
    let A := 2*t-1-b
    let d := z-t
    let L := 2*z-1-b
    let K := z-b
    2*cubic z s (b+h) =
      poly (C₀ s d L K b) (C₁ s d L K b a) (C₂ s d A b a) (1-s) h - 2*a*A*h := by
  subst b
  dsimp only [poly,C₀,C₁,C₂,cubic]
  linear_combination -(2*z-1-(t+a)-h) * q

theorem coeff_bounds (hb : ‖b‖ ≤ 1) (ha : ‖a‖ ≤ 1)
    (hd : ‖d‖ ≤ 1/1024) (hs : ‖s‖ ≤ 1/100000) (hl : ‖L‖ ≤ 4) (hk : ‖K‖ ≤ 2) :
    ‖C₀ s d L K b‖ ≤ 1/32 ∧ ‖C₁ s d L K b a‖ ≤ 1/32 ∧
    ‖C₂ s d A b a‖ ≤ 2 + ‖A‖ + 1/16 ∧ ‖1-s‖ ≤ 17/16 := by
  have h1 : ‖(1:ℂ)‖ ≤ 1 := (norm_one).le
  have h2 : ‖(2:ℂ)‖ ≤ 2 := by norm_num
  have h3 : ‖(3:ℂ)‖ ≤ 3 := by norm_num
  have h4 : ‖(4:ℂ)‖ ≤ 4 := by norm_num
  refine ⟨?_,?_,?_,?_⟩
  · exact (plus (times (times (times h2 hd) hl) hb)
      (times hs (minus (times (times h2 hl) hk)
        (times (minus h1 (times hb hb)) (minus h1 hb))))).trans (by norm_num)
  · exact (plus (times (times h2 hd) (minus (minus hl hb) (times h2 ha)))
      (times hs (minus (plus (minus h1 (times hb hb)) (times (times h2 hb) (minus h1 hb)))
        (times h2 (plus hl hk))))).trans (by norm_num)
  · exact (plus (minus (minus (times h2 ha) (le_refl ‖A‖)) (times h4 hd))
      (times hs (minus h3 (times h3 hb)))).trans (by linarith)
  · exact (minus h1 hs).trans (by norm_num)

theorem contract {c₀ c₁ c₂ c₃ : ℂ}
    (hA : 1 ≤ ‖A‖) (ha : 43/50 ≤ ‖a‖)
    (h₀ : ‖c₀‖ ≤ 1/32) (h₁ : ‖c₁‖ ≤ 1/32) (h₂ : ‖c₂‖ ≤ 2 + ‖A‖ + 1/16)
    (h₃ : ‖c₃‖ ≤ 17/16) :
    ∃! h : ℂ, ‖h‖ ≤ 1/8 ∧ poly c₀ c₁ c₂ c₃ h = 2*a*A*h := by
  let D := 2*a*A
  have hd : (43/25)*‖A‖ ≤ ‖D‖ := by
    rw [show D = 2*a*A by rfl, norm_mul,norm_mul,norm_ofNat]
    gcongr
    linarith
  have hd' : 0 < ‖D‖ := by linarith
  let f := fun h => poly c₀ c₁ c₂ c₃ h / D
  have hf : ‖f 0‖ ≤ (1/8)/2 := by
    simp only [f, poly, zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
      mul_zero, add_zero, norm_div]
    apply (div_le_iff₀ hd').mpr
    linarith
  have lip (x : ℂ) (hx : x ∈ closedBall (0:ℂ) (1/8))
      (y : ℂ) (hy : y ∈ closedBall (0:ℂ) (1/8)) :
      ‖f x - f y‖ ≤ (1/2:ℝ)*‖x-y‖ := by
    rw [mem_closedBall,dist_zero_right] at hx hy
    let Q := c₁ + c₂*(x+y) + c₃*(x*x + x*y + y*y)
    have eq : f x - f y = Q / D * (x-y) := by
      unfold f poly Q
      ring
    rw [eq, norm_mul]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [norm_div, div_le_iff₀ hd']
    exact (plus (plus h₁ (times h₂ (plus hx hy)))
      (times h₃ (plus (plus (times hx hx) (times hx hy)) (times hy hy)))).trans
        (by linarith)
  obtain ⟨h,hh,fix,_⟩ := half_contract (by norm_num : (0:ℝ) ≤ 1/8) f hf lip
  have iff (x : ℂ) : f x = x ↔ poly c₀ c₁ c₂ c₃ x = 2*a*A*x := by
    unfold f
    rw [div_eq_iff (norm_pos_iff.mp hd'), mul_comm x D]
  refine ⟨h,⟨by simpa using hh,(iff h).mp fix⟩,?_⟩
  rintro x ⟨hx,he⟩
  have hle := lip x (by simpa using hx) h hh
  rw [(iff x).mpr he,fix] at hle
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))
end Newton

/-- The upper boundary branch, including the real diameter. -/
theorem cubic_unique {t s : ℝ} {z : ℂ} (ht : t = 1/2 ∨ t = -1/2)
    (hs : 0 < s) (hu : s < (10:ℝ)⁻¹ ^ 11) (hz : ‖z-t‖ ≤ 1/1024) :
    ∃! b : ℂ, b ∈ closedBall (center t) (1/8) ∧ cubic z s b = 0 := by
  let b := center t
  let A := 2*(t:ℂ)-1-b
  let d := z-t
  let L := 2*z-1-b
  let K := z-b
  obtain ⟨q,hb,hA,hA'⟩ := center_info ht
  have hl : ‖L‖ ≤ 4 := by
    rw [show L = A + 2*(z-t) by unfold L A; ring]
    exact (Newton.plus hA' (Newton.times (by norm_num : ‖(2:ℂ)‖ ≤ 2) hz)).trans (by norm_num)
  have hk : ‖K‖ ≤ 2 := by
    rw [show K = z-t-offset by unfold K b center; ring]
    exact (Newton.minus hz off_norm.2).trans (by norm_num)
  have hs' : ‖(s:ℂ)‖ ≤ 1/100000 := by
    rw [norm_real,Real.norm_of_nonneg hs.le]
    norm_num at hu
    linarith
  obtain ⟨h₀,h₁,h₂,h₃⟩ := Newton.coeff_bounds (A := A) hb.le off_norm.2 hz hs' hl hk
  obtain ⟨x,⟨hx,fx⟩,uniq⟩ := Newton.contract hA off_norm.1 h₀ h₁ h₂ h₃
  have eq (h : ℂ) : cubic z s (b+h) = 0 ↔
      Newton.poly (Newton.C₀ s d L K b) (Newton.C₁ s d L K b offset)
        (Newton.C₂ s d A b offset) (1-s) h = 2*offset*A*h := by
    rw [← sub_eq_zero (b := 2*offset*A*h), ← Newton.identity t z s b offset h rfl q, mul_eq_zero]
    simp
  refine ⟨b+x,⟨?_, (eq _).mpr fx⟩,?_⟩
  · rw [mem_closedBall,dist_eq_norm]
    simpa only [b, add_sub_cancel_left] using hx
  rintro y ⟨hy,fy⟩
  rw [mem_closedBall, dist_eq_norm] at hy
  have hy' : y-b = x := uniq _ ⟨hy,(eq _).mp (by rwa [add_sub_cancel])⟩
  rw [← hy', add_sub_cancel]

theorem root_im {t : ℝ} {b : ℂ} (h : b ∈ closedBall (center t) (1/8)) :
    -1 < b.im ∧ b.im < -7/10 := by
  rw [mem_closedBall, dist_eq_norm] at h
  have ha := abs_le.mp ((Complex.abs_im_le_norm _).trans h)
  norm_num [center, offset,div_ofNat_im] at ha
  constructor <;> linarith [sqrt_bounds.1, sqrt_bounds.2]

theorem cubic_conj {z b : ℂ} {s : ℝ} (h : cubic z s b = 0) :
    cubic (conj z) s (conj b) = 0 := by
  simpa [cubic, Complex.conj_ofNat] using congrArg conj h

open Filter
open scoped Topology

theorem branch {t s : ℝ} (ht : t = 1/2 ∨ t = -1/2)
    (hs : 0 < s) (hu : s < (10:ℝ)⁻¹ ^ 11) :
    ∃ β : ℂ → ℂ, ContinuousOn β (closedBall (t:ℂ) (1/1024)) ∧
      ∀ z ∈ closedBall (t:ℂ) (1/1024), cubic z s (β z) = 0 ∧
      β z ∈ closedBall (center t) (1/8) ∧ -1 < (β z).im ∧ (β z).im < -7/10 := by
  let Z := closedBall (t:ℂ) (1/1024)
  let B := closedBall (center t) (1/8)
  have uniq (z : ℂ) (hz : z ∈ Z) : ∃! b ∈ B, cubic z s b = 0 :=
    cubic_unique ht hs hu (by simpa only [Z,mem_closedBall,dist_eq_norm] using hz)
  classical
  let β := fun z => if h : z ∈ Z then (uniq z h).choose else 0
  have spec (z : ℂ) (hz : z ∈ Z) : β z ∈ B ∧ cubic z s (β z) = 0 := by
    unfold β
    rw [dif_pos hz]
    exact (uniq z hz).choose_spec.1
  refine ⟨β,?_,fun z hz => ⟨(spec z hz).2,(spec z hz).1,root_im (spec z hz).1⟩⟩
  intro z hz
  apply (isCompact_closedBall (center t) (1/8)).tendsto_nhds_of_unique_mapClusterPt
    (f := β) (l := 𝓝[Z] z) (by filter_upwards [self_mem_nhdsWithin] with w hw using (spec w hw).1)
  intro b hb hc
  refine (uniq z hz).unique ⟨hb,?_⟩ (spec z hz)
  by_contra hn
  have cts : Continuous (fun p : ℂ × ℂ => cubic p.1 s p.2) := by unfold cubic; fun_prop
  have av : {p : ℂ × ℂ | cubic p.1 s p.2 ≠ 0} ∈ 𝓝 (z,b) :=
    (isOpen_ne_fun cts (continuous_const (y := (0:ℂ)))).mem_nhds hn
  rw [nhds_prod_eq] at av
  obtain ⟨u,hu,v,hv,hsub⟩ := Filter.mem_prod_iff.mp av
  obtain ⟨w,hw,hw'⟩ := ((hc.frequently (p := fun x => x ∈ v) hv).and_eventually
    (show ∀ᶠ w in 𝓝[Z] z, w ∈ Z ∧ w ∈ u from
      (eventually_mem_set.mpr self_mem_nhdsWithin).and (mem_nhdsWithin_of_mem_nhds hu))).exists
  exact (show cubic w s (β w) ≠ 0 from hsub (show (w,β w) ∈ u ×ˢ v from ⟨hw'.2,hw⟩))
    (spec w hw'.1).2

end Compression.LowerFive.Ch12_14
