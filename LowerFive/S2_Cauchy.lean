import LowerFive.S2_Resolvent
import Mathlib.Tactic.LinearCombination

/-! Free compression. We write k for the reciprocal of the large root of
λ² - (z - (2r-1)σ)λ + r(1-r)(1-σ²) = 0. This puts all the dependence of
the geometric ratio on z in a single scalar. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b x : M}

omit [WStarAlgebra M] in
theorem factorization (B ℓ V : M) (m : ℂ) (hv : V * (1 - m • ℓ) = ℓ) :
    1 - B * ℓ = (1 - (B - m • (1 : M)) * V) * (1 - m • ℓ) := by
  rw [sub_mul, one_mul, mul_assoc, hv, sub_mul, smul_mul_assoc, one_mul]
  abel

/-- Two families of centered words used in the resolvent computation. -/
def Alternating (b x : M) (r σ : ℂ) : Prop :=
  let a := x + σ • (1 : M)
  let d := b - r • (1 : M)
  ∀ n : ℕ, F.tau ((d * a) ^ (n + 1)) = 0 ∧ F.tau (a * (d * a) ^ n) = 0

def ratio (b x : M) (r σ k : ℂ) := k • ((b - r • (1 : M)) * (x + σ • (1 : M)))
def shift (r σ k : ℂ) := -σ + k * r * (1 - σ ^ 2)
def RootEq (r σ z k : ℂ) : Prop :=
  k * (z - (2*r-1)*σ) - k^2 * (r*(1-r)*(1-σ^2)) = 1

variable {r σ z k : ℂ}

omit [WStarAlgebra M] in
theorem centered_square (hx : x * x = 1) (σ : ℂ) :
    let a := x + σ • (1 : M)
    a * a = (2*σ) • a + (1-σ^2) • (1 : M) := by
  dsimp only
  rw [add_mul, mul_add, hx, mul_smul_comm, mul_one, smul_mul_assoc, one_mul]
  module

omit [WStarAlgebra M] in
theorem ratio_identity (hb : Projection b) (hx : x * x = 1) (hk : RootEq r σ z k) :
    let a := x + σ • (1 : M)
    (z • b - comp b x) * (k • (b * a)) =
      (b * a - (k*r*(1-σ^2)) • b) * (1 - ratio b x r σ k) := by
  let a := x + σ • (1 : M)
  have hba : b * (b - r • (1 : M)) = (1-r) • b := by
    rw [mul_sub, hb.sq, mul_smul_comm, mul_one, sub_smul, one_smul]
  have ha : b * a * ((b - r • 1) * a) =
      b * x * b * a + (σ - 2*r*σ) • (b * a) - (r*(1-σ^2)) • b := by
    rw [← mul_assoc, mul_sub, mul_smul_comm, mul_one, sub_mul,
      smul_mul_assoc, mul_assoc b a a, show a*a = _ from centered_square hx σ,
      mul_add b ((2*σ) • _), mul_smul_comm (2*σ), mul_smul_comm (1-σ^2), mul_one]
    have hax : b * a * b = b*x*b + σ • b := by
      unfold a
      rw [mul_add, mul_smul_comm, mul_one, add_mul, smul_mul_assoc, hb.sq]
    rw [hax, add_mul, smul_mul_assoc]
    unfold a
    module
  dsimp only [ratio, comp]
  change (z • b - b*x*b) * (k • (b*a)) =
    (b*a - (k*r*(1-σ^2)) • b) * (1 - k • ((b - r • 1) * a))
  have he : k * (z - (2*r-1)*σ) - k^2 * (r*(1-r)*(1-σ^2)) = 1 := hk
  rw [mul_smul_comm, sub_mul, smul_mul_assoc, ← mul_assoc b b, hb.sq,
    ← mul_assoc (b*x*b), mul_assoc (b*x) b b, hb.sq, mul_sub, mul_one, mul_smul_comm,
    sub_mul, ha, smul_mul_assoc, ← mul_assoc b (b - _), hba, smul_mul_assoc]
  apply sub_eq_zero.mp
  calc
    _ = (k * (z - (2*r-1)*σ) - k^2 * (r*(1-r)*(1-σ^2)) - 1) • (b*a) := by module
    _ = _ := by rw [he, sub_self, zero_smul]

omit [WStarAlgebra M] in
theorem geometric_inverse (hb : Projection b) (hx : x * x = 1)
    (hk : RootEq r σ z k) (hn : ‖ratio b x r σ k‖ < 1) :
    let a := x + σ • (1 : M)
    let S := ∑' n : ℕ, (ratio b x r σ k) ^ n
    (z • b - comp b x) * (b + k • (b * a) * S * b) = (z - shift r σ k) • b := by
  dsimp only
  rw [mul_add, ← mul_assoc _ _ b, ← mul_assoc _ _ (∑' n : ℕ, (ratio b x r σ k)^n),
    ratio_identity hb hx hk, mul_assoc _ (1 - _), mul_neg_geom_series _ hn, mul_one,
    sub_mul, smul_mul_assoc, hb.sq, comp, mul_assoc (b*x), hb.sq, sub_mul, smul_mul_assoc,
    hb.sq, mul_add, mul_smul_comm, mul_one, add_mul, smul_mul_assoc, hb.sq, shift]
  module

theorem geometric_series (hb : Projection b) (hs : star x = x) (hx : x * x = 1)
    (hz : 0 < z.im) (hk : RootEq r σ z k) (hn : ‖ratio b x r σ k‖ < 1) :
    HasSum (fun n : ℕ => k • (b * (x + σ • (1:M))) * (ratio b x r σ k)^n * b)
      ((z - shift r σ k) • cornerR F b (comp b x) z - b) := by
  let a := x + σ • (1 : M)
  let S := ∑' n : ℕ, (ratio b x r σ k) ^ n
  have h := congrArg (fun y => cornerR F b (comp b x) z * y) (geometric_inverse hb hx hk hn)
  dsimp only at h
  have hr := corner_comp hb (F.fc (comp b x) (kernel z))
  change InCorner b (cornerR F b (comp b x) z) at hr
  rw [← mul_assoc, cornerR_left F hb (corner_comp hb x) (sa_comp hb hs) hz,
    mul_smul_comm, hr.2, mul_add, hb.sq, ← mul_assoc, ← mul_assoc, mul_smul_comm,
    ← mul_assoc, hb.sq] at h
  rw [← h, add_sub_cancel_left]
  exact (((summable_geometric_of_norm_lt_one hn).hasSum.mul_left _).mul_right _)

theorem trace_alternating (hb : Projection b) (h : Alternating F b x r σ)
    (k : ℂ) (n : ℕ) :
    F.tau (k • (b * (x + σ • (1:M))) * (ratio b x r σ k)^n * b) = 0 := by
  let a := x + σ • (1 : M)
  let d := b - r • (1 : M)
  have ht := (h n).1
  change F.tau ((d*a)^(n+1)) = 0 at ht
  rw [pow_succ', mul_assoc, show d = b - r • (1 : M) from rfl, sub_mul,
    smul_mul_assoc, one_mul, map_sub, map_smul, (h n).2, smul_zero, sub_zero] at ht
  rw [F.cyclic, ← mul_assoc, mul_smul_comm, ← mul_assoc, hb.sq, ratio, smul_pow,
    smul_mul_assoc, mul_smul_comm, mul_assoc, map_smul, map_smul, ht, smul_zero, smul_zero]

theorem large_cauchy (hb : Projection b) (hs : star x = x) (hx : x * x = 1)
    (h : Alternating F b x r σ) (hz : 0 < z.im)
    (hk : RootEq r σ z k) (hn : ‖ratio b x r σ k‖ < 1) :
    (z - shift r σ k) * cornerC F b (comp b x) z = F.tau b := by
  have he := (tauL F).hasSum (geometric_series F hb hs hx hz hk hn)
  have hz' := he.unique (hasSum_zero (α := ℂ) (β := ℕ) |>.congr_fun
    (fun n => trace_alternating F hb h k n))
  change F.tau _ = 0 at hz'
  rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hz'
  exact hz'

theorem shift_eq (hk : RootEq r σ z k) :
    (1-r) * shift r σ k ^ 2 + (σ-z) * shift r σ k + r - σ*z = 0 := by
  unfold RootEq at hk
  unfold shift
  linear_combination -r * (1-σ^2) * hk

theorem exists_large_root (w v : ℂ) (a : ℝ) (h : 2*a ≤ ‖w‖) :
    ∃ l : ℂ, a ≤ ‖l‖ ∧ l*w - v = l^2 := by
  let u := (w^2 - 4*v)^((2:ℂ)⁻¹)
  have hu : u^2 = w^2 - 4*v := by simp [u]
  have s : (w+u)/2 + (w-u)/2 = w := by ring
  have hn := norm_add_le ((w+u)/2) ((w-u)/2)
  rw [s] at hn
  by_cases hl : a ≤ ‖(w+u)/2‖
  · refine ⟨_,hl,?_⟩
    linear_combination -hu / 4
  · refine ⟨(w-u)/2,by linarith,?_⟩
    linear_combination -hu / 4

def radiusBound (b x : M) (r σ : ℂ) :=
  2 * ‖(b - r • (1 : M)) * (x + σ • (1 : M))‖ + ‖(2*r-1)*σ‖

omit [WStarAlgebra M] in
theorem exists_ratio (h : radiusBound b x r σ < ‖z‖) :
    ∃ k : ℂ, RootEq r σ z k ∧ ‖ratio b x r σ k‖ < 1 ∧
      ‖k‖ * (‖z‖ - ‖(2*r-1)*σ‖) ≤ 2 := by
  let N := ‖(b-r • (1:M))*(x+σ • (1:M))‖
  let d := (2*r-1)*σ
  change 2*N + ‖d‖ < ‖z‖ at h
  have hn : 0 ≤ N := norm_nonneg _
  have h' := norm_sub_norm_le z d
  obtain ⟨l, hl, he⟩ := exists_large_root (z-d) (r*(1-r)*(1-σ^2))
    (‖z-d‖/2) (by linarith)
  have hl' : N < ‖l‖ := by linarith
  have hp := hn.trans_lt hl'
  have h0 := norm_pos_iff.mp hp
  refine ⟨l⁻¹, ?_, ?_, ?_⟩
  · change l⁻¹ * (z-d) - _ = _
    field_simp
    linear_combination l * he
  · rw [ratio, norm_smul, norm_inv, inv_mul_lt_iff₀ hp, mul_one]
    exact hl'
  · rw [norm_inv, inv_mul_le_iff₀ hp]
    change ‖z‖ - ‖d‖ ≤ _
    linarith

def polynomial (r σ z C : ℂ) :=
  (z^2 - 1) * C^2 + ((1-2*r)*z + σ) * C - r*(1-r)

theorem polynomial_of_shift {C : ℂ} (hr0 : r ≠ 0) (hk : RootEq r σ z k)
    (hc : (z - shift r σ k) * C = r) : polynomial r σ z C = 0 := by
  have he := shift_eq hk
  generalize shift r σ k = y at hc he
  have hid : (z-y)^2 * polynomial r σ z C =
      ((z^2-1)*((z-y)*C+r) + ((1-2*r)*z+σ)*(z-y)) * ((z-y)*C-r) -
        r*((1-r)*y^2+(σ-z)*y+r-σ*z) := by unfold polynomial; ring
  rw [hc, sub_self, mul_zero, he, mul_zero, sub_zero] at hid
  by_cases h : z-y = 0
  · rw [h, zero_mul] at hc
    exact (hr0 hc.symm).elim
  exact (mul_eq_zero.mp hid).resolve_left (pow_ne_zero _ h)

def CornerWords (b x : M) (r σ : ℂ) : Prop :=
  let a := x + σ • (1:M)
  ∀ n : ℕ, F.tau (b * a * ((b - r • (1:M)) * a)^n) = 0

theorem cornerWords_of_alternating (h : Alternating F b x r σ) :
    CornerWords F b x r σ := by
  intro n
  have he := (h n).1
  rw [pow_succ',mul_assoc,sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,(h n).2,smul_zero,
    sub_zero,← mul_assoc] at he
  exact he

theorem scaled_quadratic (hb : Projection b) (hs : star x = x) (hx : x * x = 1)
    (d : ℂ) (hr : d * F.tau b = r) (hr0 : r ≠ 0)
    (h : CornerWords F b x r σ) {z : ℂ} (hz : 0 < z.im) :
    polynomial r σ z (d * cornerC F b (comp b x) z) = 0 := by
  let P := fun w => polynomial r σ w (d * cornerC F b (comp b x) w)
  have hp : AnalyticOnNhd ℂ P upper := by
    intro w hw
    have ha : AnalyticAt ℂ (fun w => d * cornerC F b (comp b x) w) w :=
      analyticAt_const.mul (analytic_cornerC F b (sa_comp hb hs) w hw)
    have hi : AnalyticAt ℂ (fun z : ℂ => z) w := analyticAt_id
    unfold P polynomial
    exact ((((hi.pow 2).sub analyticAt_const).mul (ha.pow 2)).add
      (((analyticAt_const.mul hi).add analyticAt_const).mul ha)).sub analyticAt_const
  let a := radiusBound b x r σ
  have ha : 0 ≤ a := by unfold a radiusBound; positivity
  let z₀ := vert 0 (a+1)
  have him : z₀.im = a+1 := im_vert _ _
  have h₀ : z₀ ∈ upper := show 0 < z₀.im by linarith
  have hn : a < ‖z₀‖ := by
    have hle := (le_abs_self _).trans (Complex.abs_im_le_norm z₀)
    linarith
  have hg : AnalyticOnNhd ℂ (fun _ : ℂ => (0 : ℂ)) upper := fun _ _ => analyticAt_const
  suffices hh : P =ᶠ[𝓝 z₀] fun _ => (0 : ℂ) from
    hp.eqOn_of_preconnected_of_eventuallyEq hg upper_preconnected h₀ hh hz
  filter_upwards [upper_open.mem_nhds h₀, (isOpen_lt continuous_const continuous_norm).mem_nhds hn]
    with w hw hw'
  obtain ⟨k, hk, hnorm, _⟩ := exists_ratio (b := b) (x := x) (r := r) (σ := σ) (z := w) hw'
  apply polynomial_of_shift hr0 hk
  have he := (tauL F).hasSum (geometric_series F hb hs hx hw hk hnorm)
  have hz' : F.tau ((w - shift r σ k) • cornerR F b (comp b x) w - b) = 0 := by
    apply he.unique
    apply (hasSum_zero (α := ℂ) (β := ℕ)).congr_fun
    intro n
    change F.tau _ = 0
    rw [F.cyclic, ← mul_assoc, mul_smul_comm, ← mul_assoc, hb.sq, ratio, smul_pow,
      smul_mul_assoc, mul_smul_comm, map_smul, map_smul, h n, smul_zero, smul_zero]
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at hz'
  rw [mul_left_comm,cornerC,hz', hr]

theorem cauchy_quadratic (hb : Projection b) (hs : star x = x) (hx : x * x = 1)
    (hr : F.tau b = r) (hr0 : r ≠ 0) (h : Alternating F b x r σ) (hz : 0 < z.im) :
    polynomial r σ z (cornerC F b (comp b x) z) = 0 := by
  simpa using scaled_quadratic F hb hs hx 1 (by rw [one_mul, hr]) hr0
    (cornerWords_of_alternating F h) hz

def beta (b x : M) (z : ℂ) := z - (cornerG F b (comp b x) z)⁻¹

theorem cauchy_transform (hb : Projection b) (hs : star x = x) (hx : x * x = 1)
    (hr : F.tau b = r) (hr0 : r ≠ 0) (hr1 : r ≠ 1) (h : Alternating F b x r σ)
    (hz : 0 < z.im) :
    cornerG F b (comp b x) z = (z - beta F b x z)⁻¹ ∧
    (1-r) * beta F b x z ^ 2 + (σ-z) * beta F b x z + r - σ*z = 0 := by
  have hp := cauchy_quadratic F hb hs hx hr hr0 h hz
  have hc : cornerC F b (comp b x) z ≠ 0 := by
    intro hc
    simp [polynomial, hc, hr0, sub_ne_zero.mpr (Ne.symm hr1)] at hp
  constructor
  · rw [beta, sub_sub_cancel, inv_inv]
  rw [beta, cornerG, hr, mul_inv_rev, inv_inv]
  unfold polynomial at hp
  generalize cornerC F b (comp b x) z = C at *
  field_simp
  linear_combination -r * C * hp

theorem beta_at_infinity (hb : Projection b) (hs : star x = x) (hx : x * x = 1)
    (hr : F.tau b = r) (hr0 : r ≠ 0) (h : Alternating F b x r σ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ z : ℂ, 0 < z.im → R < ‖z‖ →
      ‖beta F b x z - (-σ)‖ < ε := by
  intro ε he
  let d := (2*r-1)*σ
  let v := r*(1-σ^2)
  refine ⟨max (radiusBound b x r σ) (‖d‖ + 2*‖v‖ / ε), fun z hz hR => ?_⟩
  obtain ⟨ha,hd⟩ := max_lt_iff.mp hR
  obtain ⟨k,hk,hn,hk'⟩ := exists_ratio ha
  have hc := (large_cauchy F hb hs hx h hz hk hn).trans hr
  have hu : z - shift r σ k ≠ 0 := left_ne_zero_of_mul (hc.symm ▸ hr0)
  have hg : cornerG F b (comp b x) z = (z - shift r σ k)⁻¹ := by
    apply mul_left_cancel₀ hu
    rw [cornerG, hr, ← mul_assoc, mul_comm _ r⁻¹, mul_assoc,
      hc, inv_mul_cancel₀ hr0, mul_inv_cancel₀ hu]
  rw [beta, hg, inv_inv, sub_sub_cancel, shift, add_sub_cancel_left, mul_assoc, norm_mul]
  change ‖k‖ * ‖v‖ < ε
  have hv := (div_lt_iff₀ he).mp (lt_sub_iff_add_lt'.mpr hd)
  have hp : 0 < ‖z‖ - ‖d‖ := by nlinarith [norm_nonneg v]
  apply lt_of_mul_lt_mul_right _ hp.le
  calc
    _ = ‖k‖ * (‖z‖ - ‖d‖) * ‖v‖ := by ring
    _ ≤ 2 * ‖v‖ := mul_le_mul_of_nonneg_right hk' (norm_nonneg _)
    _ < _ := by rwa [mul_comm ε]

end Compression.LowerFive.Ch02_03_04
