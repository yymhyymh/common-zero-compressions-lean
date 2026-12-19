import Approved

/-! U08 · 上册 §§2.6–2.7。在同一有界代数内，分别使用全迹和固定角单位的归一迹。 -/

open Compression Compression.Book Compression.Library
noncomputable section
namespace Compression.Work.U08

set_option autoImplicit false
universe v
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {ι : Type*}

/-! ### 全迹。复迹取模，秩、一范数和二次矩取实值。 -/

omit [WStarAlgebra M] in
private theorem projection_bound {p : M} (hp : Projection p) : ‖p‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := p)
  rw [hp.sa, hp.sq] at e
  nlinarith

/-- 对偶上界由极分解的部分等距的伴随达到，包括零支撑。 -/
theorem polar_attains (x : M) :
    ‖star (F.pol x).v‖ ≤ 1 ∧ ‖F.tau (star (F.pol x).v * x)‖ = F.n1 x := by
  have hv : ‖star (F.pol x).v‖ ≤ 1 := by
    have h := projection_bound (F.pol x).right.proj
    rw [CStarRing.norm_star_mul_self] at h
    rw [norm_star]
    nlinarith
  refine ⟨hv, le_antisymm (F.unit_bound hv x) ?_⟩
  have he : star (F.pol x).v * x = F.modulus x := by
    calc
      _ = star (F.pol x).v * ((F.pol x).v * (F.pol x).a) :=
        congrArg (star (F.pol x).v * ·) (F.pol x).fac.symm
      _ = _ := by rw [← mul_assoc]; exact (F.pol x).absSupport.fix
  rw [he]
  exact Complex.re_le_norm _

private theorem dual_max (x : M) :
    IsGreatest {r : ℝ | ∃ u : M, ‖u‖ ≤ 1 ∧ r = ‖F.tau (u * x)‖} (F.n1 x) := by
  obtain ⟨hu, he⟩ := polar_attains F x
  refine ⟨⟨_, hu, he.symm⟩, ?_⟩
  rintro _ ⟨u, h, rfl⟩
  exact F.unit_bound h x

theorem n1_isLUB (x : M) :
    IsLUB {r : ℝ | ∃ u : M, ‖u‖ ≤ 1 ∧ r = ‖F.tau (u * x)‖} (F.n1 x) :=
  (dual_max F x).isLUB

theorem n1_eq_sSup (x : M) :
    F.n1 x = sSup {r : ℝ | ∃ u : M, ‖u‖ ≤ 1 ∧ r = ‖F.tau (u * x)‖} :=
  (dual_max F x).csSup_eq.symm

theorem norm_tau_le_n1 (x : M) : ‖F.tau x‖ ≤ F.n1 x := by
  have h : Projection (1 : M) := ⟨one_mul _, star_one _⟩
  simpa only [one_mul] using F.unit_bound (projection_bound h) x

theorem n1_le_sqrt_rk_mul_n2 (x : M) : F.n1 x ≤ √(F.rk x) * F.n2 x :=
  F.n1_bound x

theorem n2sq_le_norm_mul_n1 (x : M) : F.n2sq x ≤ ‖x‖ * F.n1 x :=
  F.n2sq_bound x

theorem n2sq_le_rk_mul_norm_sq (x : M) : F.n2sq x ≤ F.rk x * ‖x‖ ^ 2 := by
  calc
    _ ≤ ‖x‖ * (‖x‖ * F.rk x) := (F.n2sq_bound x).trans
      (mul_le_mul_of_nonneg_left (F.n1_rank x) (norm_nonneg x))
    _ = _ := by ring

theorem n2_le_sqrt_rk_mul_norm (x : M) : F.n2 x ≤ √(F.rk x) * ‖x‖ := by
  simpa only [II1.n2, Real.sqrt_mul (F.rk_nonneg x), Real.sqrt_sq (norm_nonneg x)]
    using Real.sqrt_le_sqrt (n2sq_le_rk_mul_norm_sq F x)

theorem tau_rank (x : M) : ‖F.tau x‖ ≤ ‖x‖ * F.rk x := F.tau_rank x

theorem n2sq_star (x : M) : F.n2sq (star x) = F.n2sq x := by
  rw [II1.n2sq, star_star, F.traceFacts.cyclic, II1.n2sq]

theorem n2_star (x : M) : F.n2 (star x) = F.n2 x :=
  congrArg Real.sqrt (n2sq_star F x)

section Order
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

-- 由正平方根把谱序下的非负元写成 z* z，接入 F.positive。
private theorem tr_mono {a b : M} (hab : a ≤ b) : F.tr a ≤ F.tr b := by
  have hz := F.n2sq_nonneg (CFC.sqrt (b - a))
  have sa : IsSelfAdjoint (CFC.sqrt (b - a)) := .of_nonneg CFC.sqrt_nonneg
  rw [II1.n2sq, sa, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr hab), map_sub] at hz
  exact sub_nonneg.mp hz

theorem n2sq_mul_left (a x : M) : F.n2sq (a * x) ≤ ‖a‖ ^ 2 * F.n2sq x := by
  have h := CStarAlgebra.conjugate_le_norm_smul (a := x) (b := star a * a)
    (.of_nonneg (star_mul_self_nonneg a))
  rw [CStarRing.norm_star_mul_self, ← sq] at h
  simpa only [II1.n2sq, star_mul, mul_assoc, map_smul, smul_eq_mul] using tr_mono F h
end Order

theorem n2_mul_left (a x : M) : F.n2 (a * x) ≤ ‖a‖ * F.n2 x := by
  simpa only [II1.n2, Real.sqrt_mul (sq_nonneg ‖a‖), Real.sqrt_sq (norm_nonneg a)]
    using Real.sqrt_le_sqrt (n2sq_mul_left F a x)

theorem n2_mul_right (x b : M) : F.n2 (x * b) ≤ F.n2 x * ‖b‖ := by
  rw [← n2_star F (x * b), star_mul]
  simpa only [norm_star, n2_star, mul_comm ‖b‖] using n2_mul_left F (star b) (star x)

theorem n2_mul_two_sided (a x b : M) : F.n2 (a * x * b) ≤ ‖a‖ * F.n2 x * ‖b‖ :=
  (n2_mul_right F _ b).trans (mul_le_mul_of_nonneg_right (n2_mul_left F a x) (norm_nonneg b))

theorem n1_add (x y : M) : F.n1 (x + y) ≤ F.n1 x + F.n1 y := F.n1_add x y

theorem n1_weighted (s : Finset ι) (w : ι → ℝ) (X : ι → M) (hw : ∀ i ∈ s, 0 ≤ w i) :
    F.n1 (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i * F.n1 (X i) :=
  F.n1_weighted s w X hw

theorem n1_convex (s : Finset ι) (w : ι → ℝ) (X : ι → M)
    (hw : ∀ i ∈ s, 0 ≤ w i) (_hs : ∑ i ∈ s, w i = 1) :
    F.n1 (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i * F.n1 (X i) :=
  n1_weighted F s w X hw

theorem sum_n1_le (s : Finset ι) (X : ι → M) :
    ∑ i ∈ s, F.n1 (X i) ≤ √(∑ i ∈ s, F.rk (X i)) * √(∑ i ∈ s, F.n2sq (X i)) :=
  (Finset.sum_le_sum fun i _ => F.n1_bound (X i)).trans
    (Real.sum_sqrt_mul_sqrt_le s (fun i => F.rk_nonneg (X i)) (fun i => F.n2sq_nonneg (X i)))

theorem rk_eq_zero_iff (x : M) : F.rk x = 0 ↔ x = 0 := by
  constructor
  · intro hz
    have he := F.proj_zero (F.ls_spec x).proj hz
    simpa only [he, zero_mul] using (F.ls_spec x).fix.symm
  · rintro rfl
    rw [F.rk_proj (show Projection (0 : M) from ⟨zero_mul _, star_zero _⟩), map_zero]

theorem n2sq_eq_zero_iff (x : M) : F.n2sq x = 0 ↔ x = 0 := by
  refine ⟨F.faithful x, ?_⟩
  rintro rfl
  simp [II1.n2sq]

theorem n2_eq_zero_iff (x : M) : F.n2 x = 0 ↔ x = 0 := by
  rw [II1.n2, Real.sqrt_eq_zero (F.n2sq_nonneg x), n2sq_eq_zero_iff]

theorem n1_eq_zero_iff (x : M) : F.n1 x = 0 ↔ x = 0 := by
  constructor
  · intro hz
    apply (n2sq_eq_zero_iff F x).mp
    exact le_antisymm (by simpa only [hz, mul_zero] using F.n2sq_bound x) (F.n2sq_nonneg x)
  · rintro rfl
    exact le_antisymm (by simpa only [norm_zero, zero_mul] using F.n1_rank 0) (F.n1_nonneg 0)

/-! ### 固定非零投影 h 的归一化

以下映射定义在整个 M 上。限制到 InCorner h 时，h 是单位，复迹归一。
任意矩形也可用同一分母作估计，乘法不改变分母。 -/

def cornerTau (h : M) : M →ₗ[ℂ] ℂ := (F.tr h : ℂ)⁻¹ • F.tau
def cornerRk (h x : M) : ℝ := F.cornerTr h (F.ls x)
def cornerN1 (h x : M) : ℝ := F.n1 x / F.tr h
def cornerN2sq (h x : M) : ℝ := F.n2sq x / F.tr h
def cornerN2 (h x : M) : ℝ := √(cornerN2sq F h x)

theorem cornerTau_apply (h x : M) :
    cornerTau F h x = (F.tr h : ℂ)⁻¹ * F.tau x := rfl

theorem cornerTau_re (h x : M) : (cornerTau F h x).re = F.cornerTr h x := by
  rw [cornerTau_apply, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, F.cornerTr_apply,
    F.tr_eq_re x, div_eq_mul_inv, mul_comm]

theorem cornerTau_half {h : M} (ht : F.tr h = 1 / 2) :
    cornerTau F h = (2 : ℂ) • F.tau := by
  unfold cornerTau
  norm_num [ht]

theorem cornerRk_eq (h x : M) : cornerRk F h x = F.rk x / F.tr h :=
  F.cornerTr_apply _ _

theorem cornerN2_eq (h x : M) : cornerN2 F h x = F.n2 x / √(F.tr h) :=
  Real.sqrt_div (F.n2sq_nonneg x) _

variable {h : M} (hh : Projection h) (hne : h ≠ 0)
include hh hne

theorem cornerTau_unit : cornerTau F h h = 1 := by
  have he : (F.tr h : ℂ) = F.tau h :=
    Complex.conj_eq_iff_re.mp ((F.star_eq h).symm.trans (congrArg F.tau hh.sa))
  rw [cornerTau_apply, ← he, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (F.proj_pos hh hne).ne')]

theorem norm_cornerTau (x : M) : ‖cornerTau F h x‖ = ‖F.tau x‖ / F.tr h := by
  rw [cornerTau_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (F.proj_pos hh hne).le, div_eq_mul_inv, mul_comm]

private theorem corner_dual_max (x : M) :
    IsGreatest {r : ℝ | ∃ u : M, ‖u‖ ≤ 1 ∧ r = ‖cornerTau F h (u * x)‖}
      (cornerN1 F h x) := by
  obtain ⟨hu, he⟩ := polar_attains F x
  refine ⟨⟨_, hu, by rw [norm_cornerTau F hh hne, he]; rfl⟩, ?_⟩
  rintro _ ⟨u, h₁, rfl⟩
  rw [norm_cornerTau F hh hne]
  exact div_le_div_of_nonneg_right (F.unit_bound h₁ x) (F.proj_pos hh hne).le

theorem corner_n1_isLUB (x : M) :
    IsLUB {r : ℝ | ∃ u : M, ‖u‖ ≤ 1 ∧ r = ‖cornerTau F h (u * x)‖}
      (cornerN1 F h x) :=
  (corner_dual_max F hh hne x).isLUB

theorem corner_n1_eq_sSup (x : M) :
    cornerN1 F h x = sSup {r : ℝ | ∃ u : M, ‖u‖ ≤ 1 ∧ r = ‖cornerTau F h (u * x)‖} :=
  (corner_dual_max F hh hne x).csSup_eq.symm

/-- 角内对偶。把达到上界的收缩元压回 hMh，循环性保证配对不变。 -/
theorem corner_n1_eq_sSup_inCorner {x : M} (hx : InCorner h x) :
    cornerN1 F h x = sSup {r : ℝ | ∃ u : M, InCorner h u ∧ ‖u‖ ≤ 1 ∧
      r = ‖cornerTau F h (u * x)‖} := by
  apply Eq.symm
  apply IsGreatest.csSup_eq
  obtain ⟨⟨u, hu, e⟩, ub⟩ := corner_dual_max F hh hne x
  constructor
  · have bound (a b : M) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 :=
      (norm_mul_le a b).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
    have hp := projection_bound hh
    refine ⟨h * u * h, ⟨?_, ?_⟩, bound _ _ (bound _ _ hp hu) hp, ?_⟩
    · rw [← mul_assoc, ← mul_assoc, hh.sq]
    · rw [mul_assoc, hh.sq]
    · rw [e, cornerTau_apply, cornerTau_apply, mul_assoc (h * u), hx.1, mul_assoc h,
        F.cyclic h, mul_assoc, hx.2]
  · rintro r ⟨u, _, hu, he⟩
    exact ub ⟨u, hu, he⟩

theorem corner_norm_tau_le_n1 (x : M) : ‖cornerTau F h x‖ ≤ cornerN1 F h x := by
  rw [norm_cornerTau F hh hne]
  exact div_le_div_of_nonneg_right (norm_tau_le_n1 F x) (F.proj_pos hh hne).le

theorem corner_n1_le_sqrt_rk_mul_n2 (x : M) :
    cornerN1 F h x ≤ √(cornerRk F h x) * cornerN2 F h x := by
  rw [cornerRk_eq, Real.sqrt_div (F.rk_nonneg x), cornerN2_eq, div_mul_div_comm,
    Real.mul_self_sqrt (F.proj_pos hh hne).le]
  exact div_le_div_of_nonneg_right (F.n1_bound x) (F.proj_pos hh hne).le

theorem corner_n2sq_le_rk_mul_norm_sq (x : M) :
    cornerN2sq F h x ≤ cornerRk F h x * ‖x‖ ^ 2 := by
  rw [cornerRk_eq, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (n2sq_le_rk_mul_norm_sq F x) (F.proj_pos hh hne).le

theorem corner_n2_le_sqrt_rk_mul_norm (x : M) :
    cornerN2 F h x ≤ √(cornerRk F h x) * ‖x‖ := by
  have hr : 0 ≤ cornerRk F h x := by
    rw [cornerRk_eq]
    exact div_nonneg (F.rk_nonneg x) (F.proj_pos hh hne).le
  simpa only [cornerN2, Real.sqrt_mul hr, Real.sqrt_sq (norm_nonneg x)]
    using Real.sqrt_le_sqrt (corner_n2sq_le_rk_mul_norm_sq F hh hne x)

theorem corner_n2sq_le_norm_mul_n1 (x : M) :
    cornerN2sq F h x ≤ ‖x‖ * cornerN1 F h x := by
  rw [cornerN1, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (F.n2sq_bound x) (F.proj_pos hh hne).le

theorem corner_tau_rank (x : M) : ‖cornerTau F h x‖ ≤ ‖x‖ * cornerRk F h x := by
  rw [norm_cornerTau F hh hne, cornerRk_eq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (F.tau_rank x) (F.proj_pos hh hne).le

omit hh hne in
theorem corner_n2sq_star (h x : M) : cornerN2sq F h (star x) = cornerN2sq F h x := by
  rw [cornerN2sq, n2sq_star, cornerN2sq]

omit hh hne in
theorem corner_n2_star (h x : M) : cornerN2 F h (star x) = cornerN2 F h x :=
  congrArg Real.sqrt (corner_n2sq_star F h x)

theorem corner_n2sq_mul_left (a x : M) :
    cornerN2sq F h (a * x) ≤ ‖a‖ ^ 2 * cornerN2sq F h x := by
  rw [cornerN2sq, cornerN2sq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (n2sq_mul_left F a x) (F.proj_pos hh hne).le

theorem corner_n2_mul_left (a x : M) :
    cornerN2 F h (a * x) ≤ ‖a‖ * cornerN2 F h x := by
  simpa only [cornerN2, Real.sqrt_mul (sq_nonneg ‖a‖), Real.sqrt_sq (norm_nonneg a)]
    using Real.sqrt_le_sqrt (corner_n2sq_mul_left F hh hne a x)

theorem corner_n2_mul_right (x b : M) :
    cornerN2 F h (x * b) ≤ cornerN2 F h x * ‖b‖ := by
  rw [← corner_n2_star F h (x * b), star_mul]
  simpa only [norm_star, corner_n2_star, mul_comm ‖b‖]
    using corner_n2_mul_left F hh hne (star b) (star x)

theorem corner_n2_mul_two_sided (a x b : M) :
    cornerN2 F h (a * x * b) ≤ ‖a‖ * cornerN2 F h x * ‖b‖ :=
  (corner_n2_mul_right F hh hne _ b).trans
    (mul_le_mul_of_nonneg_right (corner_n2_mul_left F hh hne a x) (norm_nonneg b))

theorem corner_n1_add (x y : M) :
    cornerN1 F h (x + y) ≤ cornerN1 F h x + cornerN1 F h y := by
  simpa only [cornerN1, add_div] using
    div_le_div_of_nonneg_right (F.n1_add x y) (F.proj_pos hh hne).le

theorem corner_n1_weighted (s : Finset ι) (w : ι → ℝ) (X : ι → M)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    cornerN1 F h (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i * cornerN1 F h (X i) := by
  simpa only [cornerN1, Finset.sum_div, mul_div_assoc] using
    div_le_div_of_nonneg_right (F.n1_weighted s w X hw) (F.proj_pos hh hne).le

theorem corner_n1_convex (s : Finset ι) (w : ι → ℝ) (X : ι → M)
    (hw : ∀ i ∈ s, 0 ≤ w i) (_hs : ∑ i ∈ s, w i = 1) :
    cornerN1 F h (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i * cornerN1 F h (X i) :=
  corner_n1_weighted F hh hne s w X hw

theorem corner_sum_n1_le (s : Finset ι) (X : ι → M) :
    ∑ i ∈ s, cornerN1 F h (X i) ≤
      √(∑ i ∈ s, cornerRk F h (X i)) * √(∑ i ∈ s, cornerN2sq F h (X i)) := by
  have ht := (F.proj_pos hh hne).le
  refine (Finset.sum_le_sum fun i _ => corner_n1_le_sqrt_rk_mul_n2 F hh hne (X i)).trans ?_
  apply Real.sum_sqrt_mul_sqrt_le
  · intro i
    rw [cornerRk_eq]
    exact div_nonneg (F.rk_nonneg _) ht
  · intro i
    exact div_nonneg (F.n2sq_nonneg _) ht

theorem corner_rk_eq_zero_iff (x : M) : cornerRk F h x = 0 ↔ x = 0 := by
  rw [cornerRk_eq, div_eq_zero_iff]
  simp only [(F.proj_pos hh hne).ne', or_false, rk_eq_zero_iff]

theorem corner_n1_eq_zero_iff (x : M) : cornerN1 F h x = 0 ↔ x = 0 := by
  rw [cornerN1, div_eq_zero_iff]
  simp only [(F.proj_pos hh hne).ne', or_false, n1_eq_zero_iff]

theorem corner_n2sq_eq_zero_iff (x : M) : cornerN2sq F h x = 0 ↔ x = 0 := by
  rw [cornerN2sq, div_eq_zero_iff]
  simp only [(F.proj_pos hh hne).ne', or_false, n2sq_eq_zero_iff]

theorem corner_n2_eq_zero_iff (x : M) : cornerN2 F h x = 0 ↔ x = 0 := by
  have hq : 0 ≤ cornerN2sq F h x := div_nonneg (F.n2sq_nonneg x) (F.proj_pos hh hne).le
  rw [cornerN2, Real.sqrt_eq_zero hq, corner_n2sq_eq_zero_iff F hh hne]

omit hh hne

/-! ### 复迹与实数的对应，以及零支撑的等号情形 -/

private theorem tau_sa {z : M} (hz : star z = z) : F.tau z = (F.tr z : ℂ) :=
  (Complex.conj_eq_iff_re.mp ((F.star_eq z).symm.trans (congrArg F.tau hz))).symm

theorem tau_moments (x : M) :
    F.tau (F.modulus x) = (F.n1 x : ℂ) ∧ F.tau (star x * x) = (F.n2sq x : ℂ) :=
  ⟨tau_sa F (F.pol x).sa, tau_sa F (by rw [star_mul, star_star])⟩

theorem corner_tau_moments (h x : M) :
    cornerTau F h (F.modulus x) = (cornerN1 F h x : ℂ) ∧
    cornerTau F h (star x * x) = (cornerN2sq F h x : ℂ) := by
  obtain ⟨h₁, h₂⟩ := tau_moments F x
  simp only [cornerTau_apply, h₁, h₂, cornerN1, cornerN2sq, div_eq_inv_mul,
    Complex.ofReal_mul, Complex.ofReal_inv, and_self]

theorem zero_support {x : M} (hx : x = 0) :
    F.ls x = 0 ∧ F.rs x = 0 ∧ F.modulus x = 0 ∧ F.tr x = 0 := by
  subst x
  exact ⟨F.proj_zero (F.ls_spec 0).proj ((rk_eq_zero_iff F 0).mpr rfl),
    F.proj_zero (F.rs_spec 0).proj ((F.rk_right 0).symm.trans ((rk_eq_zero_iff F 0).mpr rfl)),
    norm_eq_zero.mp ((F.pol 0).norm_eq.trans norm_zero), map_zero _⟩

/-- r、p、q、n 依次为秩、一范数、二范数平方和二范数。
有限和只需在求和集合上逐项为零。 -/
def ZeroEqualities (σ : M →ₗ[ℂ] ℂ) (r p q n : M → ℝ) : Prop :=
  (∀ {x : M}, x = 0 →
    σ x = 0 ∧ (σ x).re = 0 ∧ ‖x‖ = 0 ∧ r x = 0 ∧ p x = 0 ∧ q x = 0 ∧ n x = 0 ∧
    ‖σ x‖ = p x ∧ p x = √(r x) * n x ∧ q x = r x * ‖x‖ ^ 2 ∧
    n x = √(r x) * ‖x‖ ∧ q x = ‖x‖ * p x ∧ ‖σ x‖ = ‖x‖ * r x ∧
    (∀ y, p (x + y) = p x + p y ∧ p (y + x) = p y + p x) ∧
    (∀ a b, ‖σ (a * x)‖ = p x ∧ q (a * x) = ‖a‖ ^ 2 * q x ∧
      n (a * x) = ‖a‖ * n x ∧ n (x * b) = n x * ‖b‖ ∧
      n (a * x * b) = ‖a‖ * n x * ‖b‖)) ∧
  (∀ {ι : Type v} (s : Finset ι) (w : ι → ℝ) (X : ι → M), (∀ i ∈ s, X i = 0) →
    p (∑ i ∈ s, w i • X i) = ∑ i ∈ s, w i * p (X i) ∧
    ∑ i ∈ s, p (X i) = √(∑ i ∈ s, r (X i)) * √(∑ i ∈ s, q (X i)))

omit [WStarAlgebra M] in
private theorem zero_cases (σ : M →ₗ[ℂ] ℂ) {r p q n : M → ℝ}
    (hr : r 0 = 0) (hp : p 0 = 0) (hq : q 0 = 0) (hn : n 0 = 0) :
    ZeroEqualities σ r p q n := by
  constructor
  · rintro x rfl
    simp [hr, hp, hq, hn]
  · intro ι s w X hz
    have hx : ∑ i ∈ s, w i • X i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi, smul_zero]
    have sum0 (f : ι → M → ℝ) (hf : ∀ i, f i 0 = 0) :
        ∑ i ∈ s, f i (X i) = 0 := Finset.sum_eq_zero fun i hi => by rw [hz i hi, hf]
    rw [hx, sum0 (fun i x => w i * p x) (by simp [hp]), sum0 (fun _ => p) (fun _ => hp),
      sum0 (fun _ => r) (fun _ => hr), sum0 (fun _ => q) (fun _ => hq)]
    simp [hp]

theorem zero_equalities : ZeroEqualities F.tau F.rk F.n1 F.n2sq F.n2 :=
  zero_cases _ ((rk_eq_zero_iff F 0).mpr rfl) ((n1_eq_zero_iff F 0).mpr rfl)
    ((n2sq_eq_zero_iff F 0).mpr rfl) ((n2_eq_zero_iff F 0).mpr rfl)

include hh hne in
theorem corner_zero_equalities :
    ZeroEqualities (cornerTau F h) (cornerRk F h) (cornerN1 F h) (cornerN2sq F h) (cornerN2 F h) :=
  zero_cases _ ((corner_rk_eq_zero_iff F hh hne 0).mpr rfl)
    ((corner_n1_eq_zero_iff F hh hne 0).mpr rfl) ((corner_n2sq_eq_zero_iff F hh hne 0).mpr rfl)
    ((corner_n2_eq_zero_iff F hh hne 0).mpr rfl)

/-! ### 两种迹共用的估计清单。有限和的指标宇宙与代数的宇宙独立。 -/

/-- σ 是复线性迹，r 是秩，p 是一范数，q 是二次矩，n 是二范数。 -/
def NormRankEstimates (σ : M →ₗ[ℂ] ℂ) (r p q n : M → ℝ) : Prop :=
  (∀ x, IsLUB {t : ℝ | ∃ u : M, ‖u‖ ≤ 1 ∧ t = ‖σ (u * x)‖} (p x)) ∧
  (∀ x, p x = sSup {t : ℝ | ∃ u : M, ‖u‖ ≤ 1 ∧ t = ‖σ (u * x)‖}) ∧
  (∀ x, ‖σ x‖ ≤ p x) ∧
  (∀ x, p x ≤ √(r x) * n x) ∧
  (∀ x, q x ≤ r x * ‖x‖ ^ 2) ∧
  (∀ x, n x ≤ √(r x) * ‖x‖) ∧
  (∀ x, q x ≤ ‖x‖ * p x) ∧
  (∀ x, ‖σ x‖ ≤ ‖x‖ * r x) ∧
  (∀ x, q (star x) = q x) ∧
  (∀ x, n (star x) = n x) ∧
  (∀ a x, q (a * x) ≤ ‖a‖ ^ 2 * q x) ∧
  (∀ a x, n (a * x) ≤ ‖a‖ * n x) ∧
  (∀ x b, n (x * b) ≤ n x * ‖b‖) ∧
  (∀ a x b, n (a * x * b) ≤ ‖a‖ * n x * ‖b‖) ∧
  (∀ x y, p (x + y) ≤ p x + p y) ∧
  (∀ {ι : Type v} (s : Finset ι) (w : ι → ℝ) (X : ι → M), (∀ i ∈ s, 0 ≤ w i) →
    p (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i * p (X i)) ∧
  (∀ {ι : Type v} (s : Finset ι) (w : ι → ℝ) (X : ι → M), (∀ i ∈ s, 0 ≤ w i) →
    ∑ i ∈ s, w i = 1 → p (∑ i ∈ s, w i • X i) ≤ ∑ i ∈ s, w i * p (X i)) ∧
  (∀ {ι : Type v} (s : Finset ι) (X : ι → M),
    ∑ i ∈ s, p (X i) ≤ √(∑ i ∈ s, r (X i)) * √(∑ i ∈ s, q (X i))) ∧
  (∀ x, r x = 0 ↔ x = 0) ∧
  (∀ x, p x = 0 ↔ x = 0) ∧
  (∀ x, q x = 0 ↔ x = 0) ∧
  (∀ x, n x = 0 ↔ x = 0) ∧
  ZeroEqualities.{v, _} σ r p q n

theorem full_estimates : NormRankEstimates F.tau F.rk F.n1 F.n2sq F.n2 :=
  ⟨n1_isLUB F, n1_eq_sSup F, norm_tau_le_n1 F, n1_le_sqrt_rk_mul_n2 F,
    n2sq_le_rk_mul_norm_sq F, n2_le_sqrt_rk_mul_norm F, n2sq_le_norm_mul_n1 F, tau_rank F,
    n2sq_star F, n2_star F, n2sq_mul_left F, n2_mul_left F, n2_mul_right F,
    n2_mul_two_sided F, n1_add F, n1_weighted F, n1_convex F, sum_n1_le F,
    rk_eq_zero_iff F, n1_eq_zero_iff F, n2sq_eq_zero_iff F, n2_eq_zero_iff F, zero_equalities F⟩

include hh hne in
theorem corner_estimates :
    NormRankEstimates (cornerTau F h) (cornerRk F h) (cornerN1 F h) (cornerN2sq F h)
      (cornerN2 F h) :=
  ⟨corner_n1_isLUB F hh hne, corner_n1_eq_sSup F hh hne, corner_norm_tau_le_n1 F hh hne,
    corner_n1_le_sqrt_rk_mul_n2 F hh hne, corner_n2sq_le_rk_mul_norm_sq F hh hne,
    corner_n2_le_sqrt_rk_mul_norm F hh hne, corner_n2sq_le_norm_mul_n1 F hh hne,
    corner_tau_rank F hh hne, corner_n2sq_star F h, corner_n2_star F h,
    corner_n2sq_mul_left F hh hne, corner_n2_mul_left F hh hne, corner_n2_mul_right F hh hne,
    corner_n2_mul_two_sided F hh hne, corner_n1_add F hh hne, corner_n1_weighted F hh hne,
    corner_n1_convex F hh hne, corner_sum_n1_le F hh hne, corner_rk_eq_zero_iff F hh hne,
    corner_n1_eq_zero_iff F hh hne, corner_n2sq_eq_zero_iff F hh hne,
    corner_n2_eq_zero_iff F hh hne, corner_zero_equalities F hh hne⟩

theorem result :
    NormRankEstimates.{v, _} F.tau F.rk F.n1 F.n2sq F.n2 ∧
    ∀ {h : M}, Projection h → h ≠ 0 →
      cornerTau F h h = 1 ∧
      NormRankEstimates.{v, _} (cornerTau F h) (cornerRk F h) (cornerN1 F h)
        (cornerN2sq F h) (cornerN2 F h) :=
  ⟨full_estimates F, fun hp hn => ⟨cornerTau_unit F hp hn, corner_estimates F hp hn⟩⟩

end Compression.Work.U08
end
