import Approved
import Nodes.U08
import Nodes.U11
import Nodes.U12
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! U30，上册第 59–61 页。只对实数读数取子列。 -/
open Compression Compression.Book Compression.Library Filter
open scoped Topology
namespace Compression.Work.U30
noncomputable section
set_option autoImplicit false

local notation "I" => Set.Icc (0 : ℝ) 1

/-! ### 区间上实正归一线性泛函的共用估计 -/

/-- 只在区间连续的输入上要求这些性质。下文逐次证明单个符号、平均及极限满足它们。 -/
structure IsState (ν : (ℝ → ℝ) → ℝ) : Prop where
  linear : ∀ {f g : ℝ → ℝ}, ContinuousOn f I → ContinuousOn g I → ∀ a b : ℝ,
    ν (fun t => a * f t + b * g t) = a * ν f + b * ν g
  nonneg : ∀ {f : ℝ → ℝ}, ContinuousOn f I → (∀ t ∈ I, 0 ≤ f t) → 0 ≤ ν f
  one : ν (fun _ => 1) = 1

variable {ν : (ℝ → ℝ) → ℝ} {f g v : ℝ → ℝ}

namespace IsState
variable (h : IsState ν)
include h

theorem const (c : ℝ) : ν (fun _ => c) = c := by
  simpa only [h.one, mul_one, zero_mul, add_zero] using
    h.linear (f := fun _ => 1) (g := fun _ => 1) continuousOn_const continuousOn_const c 0

theorem add (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    ν (fun t => f t + g t) = ν f + ν g := by
  simpa only [one_mul] using h.linear hf hg 1 1

theorem mul (hf : ContinuousOn f I) (a : ℝ) :
    ν (fun t => a * f t) = a * ν f := by
  simpa only [zero_mul, add_zero] using h.linear hf hf a 0

theorem mono (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hle : ∀ t ∈ I, f t ≤ g t) : ν f ≤ ν g := by
  have hn := h.nonneg (hg.sub hf) (fun t ht => sub_nonneg.mpr (hle t ht))
  have eq := h.linear hg hf 1 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at eq
  exact sub_nonneg.mp (eq ▸ hn : 0 ≤ ν g - ν f)

theorem bound (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    {B : ℝ} (hb : ∀ t ∈ I, |f t - g t| ≤ B) : |ν f - ν g| ≤ B := by
  have upper := h.mono hf (hg.add (continuousOn_const (c := B)))
    (fun t ht => by linarith [(abs_le.mp (hb t ht)).2])
  have lower := h.mono hg (hf.add (continuousOn_const (c := B)))
    (fun t ht => by linarith [(abs_le.mp (hb t ht)).1])
  rw [h.add hg continuousOn_const, h.const] at upper
  rw [h.add hf continuousOn_const, h.const] at lower
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem sup_bound (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    |ν f - ν g| ≤ sSup ((fun t => |f t - g t|) '' I) := by
  apply h.bound hf hg
  intro t ht
  exact le_csSup (isCompact_Icc.image_of_continuousOn (hf.sub hg).abs).bddAbove
    (Set.mem_image_of_mem _ ht)
end IsState

/-! ### 第 59 页。网格与单个符号的读数 -/

def gridSign (l : ℕ) (x : Fin (2 ^ l) → Bool) : ℝ → ℝ := U11.dyadicSign x

theorem gridSign_sign (l : ℕ) (x : Fin (2 ^ l) → Bool) : U11.SignFun (gridSign l x) :=
  U11.dyadicSign_sign x

theorem gridSign_on {l : ℕ} (x : Fin (2 ^ l) → Bool) {i : Fin (2 ^ l)} {t : ℝ}
    (ht : t ∈ U11.gridCell i) : gridSign l x t = if x i then 1 else -1 :=
  U11.dyadicSign_on x ht

def gridAvg (l : ℕ) (r : (ℝ → ℝ) → ℝ) : ℝ :=
  ((2 : ℝ) ^ (2 ^ l : ℕ))⁻¹ * ∑ x : Fin (2 ^ l) → Bool, r (gridSign l x)

theorem gridAvg_const (l : ℕ) (c : ℝ) : gridAvg l (fun _ => c) = c := by
  simp only [gridAvg, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact inv_mul_cancel_left₀ (by positivity) _

/-- S01 需要在全实轴上提供可测代表。偶延拓使偶次幂在负半轴也保留原公式。 -/
def extend (f : ℝ → ℝ) (t : ℝ) : ℂ := f (min |t| 1)

theorem extend_eq (f : ℝ → ℝ) {t : ℝ} (ht : t ∈ I) : extend f t = f t := by
  rw [extend, abs_of_nonneg ht.1, min_eq_left ht.2]

private theorem clamp_mem (t : ℝ) : min |t| 1 ∈ I :=
  ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩

section Operators
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

omit [WStarAlgebra M] in
theorem valid_extend (x : M) (hf : ContinuousOn f I) : ValidBorel x (extend f) := by
  have hc := hf.comp_continuous (continuous_id.abs.min continuous_const) clamp_mem
  obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  refine ⟨Complex.measurable_ofReal.comp hc.measurable, B, fun t _ => ?_⟩
  rw [extend, Complex.norm_real]
  exact hb _ (clamp_mem t)

def Z (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) : M :=
  U12.Z_of (X 2) (U11.J F p u cols v)

def D (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) : M :=
  CFC.sqrt (Z F X p u cols v)

def nuSign (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (v f : ℝ → ℝ) : ℝ := F.tr (F.fc (D F X p u cols v) (extend f))

variable {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {z : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}

private theorem D_sa : star (D F X p u cols v) = D F X p u cols v :=
  (IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq

private theorem scalar_mul_fc {x : M} (hs : star x = x) (a : ℝ) (hf : ContinuousOn f I) :
    F.fc x (extend (fun t => a * f t)) = a • F.fc x (extend f) := by
  have va : ValidBorel x (fun _ => (a : ℂ)) :=
    ⟨measurable_const, ‖(a : ℂ)‖, fun _ _ => le_rfl⟩
  unfold II1.fc
  rw [show extend (fun t => a * f t) = fun t => (a : ℂ) * extend f t by
        funext t; simp only [extend, Complex.ofReal_mul],
    F.borel.prod hs va (valid_extend x hf), F.borel.scalar hs,
    smul_mul_assoc, one_mul, Complex.coe_smul]

theorem nuSign_state (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (v : ℝ → ℝ) : IsState (nuSign F X p u cols v) := by
  let x := D F X p u cols v
  have hs : star x = x := D_sa
  constructor
  · intro f g hf hg a b
    have ha := (continuousOn_const (c := a)).mul hf
    have hb := (continuousOn_const (c := b)).mul hg
    have eq : extend (fun t => a * f t + b * g t) =
        fun t => extend (fun s => a * f s) t + extend (fun s => b * g s) t := by
      funext t; simp only [extend, Complex.ofReal_add]
    unfold nuSign
    rw [eq, show F.fc x _ = F.fc x (extend (fun t => a * f t)) +
        F.fc x (extend (fun t => b * g t)) from
          F.borel.sum hs (valid_extend x ha) (valid_extend x hb),
      scalar_mul_fc hs a hf, scalar_mul_fc hs b hg, map_add, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul]
  · intro f hf hn
    obtain ⟨y, hy⟩ := F.borel.pos hs (valid_extend x hf)
      (fun t _ => ⟨Complex.ofReal_im _, hn _ (clamp_mem t)⟩)
    change 0 ≤ F.tr (F.borel.val x (extend f))
    rw [hy]
    exact F.n2sq_nonneg y
  · change F.tr (F.borel.val x (fun _ => ((1 : ℝ) : ℂ))) = 1
    rw [Complex.ofReal_one, F.borel.scalar hs, one_smul, F.traceFacts.one]


variable (hX : SymInput F.tr X)
  (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u) (hv : U11.SignFun v)
include hX h hv

theorem sign_distribution :
    let P := U11.half F p u cols v
    U12.Distribution F P (comp P (X 2)) (comp (1-P) (X 2)) (Z F X p u cols v) := by
  obtain ⟨w, G, hw⟩ := (U12.forVaryingHalf F hX h hv).1
  exact hw.dist

theorem nuSign_corner (hf : ContinuousOn f I) :
    let P := U11.half F p u cols v
    nuSign F X p u cols v f =
      2 * F.tr (F.fcCorner P (F.modulus (comp P (X 2))) (extend f)) := by
  dsimp only
  rw [nuSign, D, F.tr_eq_re, F.tr_eq_re,
    (sign_distribution hX h hv).borel (valid_extend _ hf), two_mul, Complex.add_re, two_mul]

omit hX in
theorem nuSign_neg (f : ℝ → ℝ) :
    nuSign F X p u cols (-v) f = nuSign F X p u cols v f := by
  rw [nuSign, D, Z, (h.atSign hv).flipNeg, U12.Z_neg]
  rfl

omit hX h hv [WStarAlgebra M] in
private theorem symmetry_norm {a : M} (sa : star a = a) (sq : a * a = 1) : ‖a‖ ≤ 1 := by
  have eq := CStarRing.norm_star_mul_self (x := a)
  rw [sa, sq] at eq
  have h1 := CStarRing.norm_star_mul_self (x := (1 : M))
  rw [star_one, one_mul] at h1
  have : ‖(1:M)‖ ≤ 1 := by nlinarith
  nlinarith

theorem D_sq : D F X p u cols v * D F X p u cols v = Z F X p u cols v := by
  apply CFC.sqrt_mul_sqrt_self
  obtain ⟨a, ha⟩ := (sign_distribution hX h hv).pos
  rw [ha]
  exact star_mul_self_nonneg _

theorem D_norm : ‖D F X p u cols v‖ ≤ 1 := by
  let J := U11.J F p u cols v
  have hj : ‖J‖ ≤ 1 := symmetry_norm (h.atSign hv).flip.sa (h.atSign hv).flip.sq
  have hx := symmetry_norm (hX 2).1 (hX 2).2.1
  have ht : ‖(1/2 : ℝ) • (X 2 * J + J * X 2)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have a := (norm_mul_le (X 2) J).trans (mul_le_mul hx hj (norm_nonneg _) zero_le_one)
    have b := (norm_mul_le J (X 2)).trans (mul_le_mul hj hx (norm_nonneg _) zero_le_one)
    linarith [norm_add_le (X 2 * J) (J * X 2)]
  have hz : ‖Z F X p u cols v‖ ≤ 1 := by
    rw [Z, U12.Z_of, sq]
    exact (norm_mul_le _ _).trans ((mul_le_mul ht ht (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have eq := CStarRing.norm_star_mul_self (x := D F X p u cols v)
  rw [D_sa, D_sq hX h hv] at eq
  nlinarith

omit hX h hv in
private theorem fc_pow {x : M} (sx : star x = x) (n : ℕ) :
    F.fc x (fun t => (t : ℂ) ^ n) = x ^ n := by
  have vc : ValidBorel x (fun t => (t : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖x‖, fun t ht => by simpa using ht⟩
  unfold II1.fc
  induction n with
  | zero => simp only [pow_zero, F.borel.scalar sx, one_smul]
  | succ n ih =>
    have vp : ValidBorel x (fun t => (t : ℂ) ^ n) := by
      refine ⟨Complex.measurable_ofReal.pow_const n, ‖x‖ ^ n, fun t ht => ?_⟩
      rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ht _
    simp only [pow_succ, F.borel.prod sx vp vc, ih, F.borel.coord sx]

/-- 全角的偶次幂，右端包括 a = 0。 -/
theorem nuSign_even (a : ℕ) :
    nuSign F X p u cols v (fun t => t ^ (2*a)) =
      F.tr ((U12.Z_of (X 2) (U11.J F p u cols v)) ^ a) := by
  let x := D F X p u cols v
  have hs : star x = x := D_sa
  have vp : ValidBorel x (fun t => (t : ℂ) ^ (2*a)) := by
    refine ⟨Complex.measurable_ofReal.pow_const _, 1, fun t ht => ?_⟩
    rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact pow_le_one₀ (abs_nonneg _) (ht.trans (D_norm hX h hv))
  have he : F.fc x (extend (fun t => t ^ (2*a))) = F.fc x (fun t => (t : ℂ) ^ (2*a)) := by
    apply F.borel.agree hs (valid_extend _ (continuousOn_id.pow _)) vp
    intro t ht
    rw [extend, id_eq, min_eq_left (ht.trans (D_norm hX h hv)), pow_mul, sq_abs,
      ← pow_mul, Complex.ofReal_pow]
  change F.tr (F.fc x _) = _
  rw [he, fc_pow hs, pow_mul, sq, show x*x = _ from D_sq hX h hv]
  rfl

theorem nuSign_corner_moment (a : ℕ) :
    let P := U11.half F p u cols v
    let Y := comp P (X 2)
    nuSign F X p u cols v (fun t => t ^ (2*a)) =
      2 * F.tr (U05.cornerPow P (Y*Y) a) :=
  (nuSign_even hX h hv a).trans ((sign_distribution hX h hv).toMoments.tr a)

/- 一个正收缩元只读取 [0,1] 上的值。在正谱投影上用 S01 的乘法，
在其补投影上由交织律读取零点。 -/
omit hX h hv in
private theorem fc_eq_on_unit {x : M} {f g : ℝ → ℂ} (hp : Compression.Library.Pos x)
    (hn : ‖x‖ ≤ 1) (hf : ValidBorel x f) (hg : ValidBorel x g)
    (he : Set.EqOn f g I) : F.fc x f = F.fc x g := by
  obtain ⟨a, rfl⟩ := hp
  let x := star a * a
  let P := F.spectral x (Set.Ioi 0)
  have hs : star x = x := by simp [x]
  have hχ : ValidBorel x (chi (Set.Ioi 0)) := by
    refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const, 1, fun t _ => ?_⟩
    unfold chi
    split <;> simp
  have mask {u : ℝ → ℂ} (hu : ValidBorel x u) :
      ValidBorel x (fun t => u t * chi (Set.Ioi 0) t) := by
    obtain ⟨B, hb⟩ := hu.2
    refine ⟨hu.1.mul hχ.1, max B 0, fun t ht => ?_⟩
    simp only [chi]
    split
    · rw [mul_one]; exact (hb t ht).trans (le_max_left _ _)
    · rw [mul_zero, norm_zero]; exact le_max_right _ _
  have pos : F.fc x f * P = F.fc x g * P := by
    refine (F.borel.prod hs hf hχ).symm.trans
      ((F.borel.agree hs (mask hf) (mask hg) ?_).trans (F.borel.prod hs hg hχ))
    intro t ht
    by_cases ht' : 0 < t
    · rw [he ⟨ht'.le, (le_abs_self t).trans (ht.trans hn)⟩]
    · simp [chi, ht']
  have null : x * (1-P) = (1-P) * 0 := by
    have fix : x * P = x := by
      unfold P x
      rw [← U06.rs_spectral, mul_assoc, (F.rs_spec a).fix]
    rw [mul_sub, mul_one, fix, sub_self, mul_zero]
  have ker {u : ℝ → ℂ} (hu : ValidBorel x u) :
      F.fc x u * (1-P) = (1-P) * (u 0 • (1:M)) := by
    rw [← F.fc_zero hu.1]
    apply F.borel.intertwine hs (star_zero M) null hu
    exact ⟨hu.1, ‖u 0‖, fun t ht => by
      rw [abs_nonpos_iff.mp (by simpa only [norm_zero] using ht : |t| ≤ 0)]⟩
  calc
    F.fc x f = F.fc x f * P + F.fc x f * (1-P) := by rw [← mul_add, add_sub_cancel, mul_one]
    _ = F.fc x g := by
      rw [pos, ker hf, he (show (0 : ℝ) ∈ I from ⟨le_rfl, zero_le_one⟩),
        ← ker hg, ← mul_add, add_sub_cancel, mul_one]

/-- 当 f 已给出合法 Borel 代表，读数也可直接使用这个代表。 -/
theorem nuSign_fc (hf : ContinuousOn f I)
    (hb : ValidBorel (D F X p u cols v) (fun t => (f t : ℂ))) :
    nuSign F X p u cols v f = F.tr (F.fc (D F X p u cols v) (fun t => (f t : ℂ))) := by
  let x := D F X p u cols v
  have hx : 0 ≤ x := CFC.sqrt_nonneg
  have hp : Compression.Library.Pos x := by
    refine ⟨CFC.sqrt x, ?_⟩
    rw [(IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq, CFC.sqrt_mul_sqrt_self x hx]
  exact congrArg F.tr (fc_eq_on_unit hp (D_norm hX h hv) (valid_extend x hf) hb
    (fun _ ht => extend_eq f ht))

theorem nuSign_fcCorner (hf : ContinuousOn f I)
    (hb : ValidBorel (D F X p u cols v) (fun t => (f t : ℂ))) :
    let P := U11.half F p u cols v
    nuSign F X p u cols v f =
      2 * F.tr (F.fcCorner P (F.modulus (comp P (X 2))) (fun t => (f t : ℂ))) := by
  dsimp only
  rw [nuSign_fc hX h hv hf hb, F.tr_eq_re, F.tr_eq_re, D,
    (sign_distribution hX h hv).borel hb, two_mul, Complex.add_re, two_mul]

end Operators


/-! ### 第 60 页。嵌套子列和严格递增的对角线 -/

theorem exists_common_subseq (a : ℕ → ℕ → ℝ)
    (ha : ∀ k, ∃ B, ∀ n, |a k n| ≤ B) :
    ∃ (φ : ℕ → ℕ) (L : ℕ → ℝ), StrictMono φ ∧
      ∀ k, Tendsto (fun n => a k (φ n)) atTop (𝓝 (L k)) := by
  have step (k : ℕ) (s : ℕ → ℕ) :
      ∃ (r : ℕ → ℕ) (b : ℝ), StrictMono r ∧
        Tendsto (fun i => a k (s (r i))) atTop (𝓝 b) := by
    obtain ⟨B, hb⟩ := ha k
    obtain ⟨b, _, r, hr, ht⟩ := (isCompact_Icc (a := -B) (b := B)).tendsto_subseq
      (x := fun i => a k (s i)) (fun i => abs_le.mp (hb _))
    exact ⟨r, b, hr, ht⟩
  choose r b hr ht using step
  let sub : ℕ → ℕ → ℕ := Nat.rec id (fun k s => s ∘ r k s)
  have mono (k : ℕ) : StrictMono (sub k) := by
    induction k with
    | zero => exact strictMono_id
    | succ k ih => exact ih.comp (hr k (sub k))
  have nested (k n : ℕ) (hn : k ≤ n) (i : ℕ) :
      ∃ j ≥ i, sub n i = sub k j := by
    induction hn generalizing i with
    | refl => exact ⟨i, le_rfl, rfl⟩
    | @step n _ ih =>
      obtain ⟨j, hj, he⟩ := ih (r n (sub n) i)
      exact ⟨j, le_trans ((hr n (sub n)).id_le i) hj, he⟩
  refine ⟨fun n => sub n n, fun k => b k (sub k), strictMono_nat_of_lt_succ ?_, ?_⟩
  · intro n
    exact mono n ((Nat.lt_succ_self n).trans_le ((hr n (sub n)).id_le (n+1)))
  · intro k
    have hk : Tendsto (fun j => a k (sub (k+1) j)) atTop (𝓝 (b k (sub k))) := ht k (sub k)
    refine Metric.tendsto_atTop.mpr fun ε he => ?_
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hk ε he
    refine ⟨max (k+1) N, fun n hn => ?_⟩
    obtain ⟨j, hj, eq⟩ := nested (k+1) n (le_of_max_le_left hn) n
    dsimp only
    rw [eq]
    exact hN j ((le_of_max_le_right hn).trans hj)

/-- 对 f ∘ sqrt 应用 mathlib 以 Bernstein 多项式证明的 Weierstrass 定理。 -/
theorem exists_even_poly (hf : ContinuousOn f I) {ε : ℝ} (he : 0 < ε) :
    ∃ p : Polynomial ℝ, ∀ t ∈ I, |f t - p.eval (t ^ 2)| < ε := by
  have hc : ContinuousOn (f ∘ Real.sqrt) I := hf.comp Real.continuous_sqrt.continuousOn
    (fun t ht => ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt ht.2).trans_eq Real.sqrt_one⟩)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 _ hc ε he
  refine ⟨p, fun t ht => ?_⟩
  have h := hp (t^2) ⟨sq_nonneg _, pow_le_one₀ ht.1 ht.2⟩
  rwa [Function.comp_apply, Real.sqrt_sq ht.1, abs_sub_comm] at h

section Average
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
variable (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)

def avg (l : ℕ) (f : ℝ → ℝ) : ℝ :=
  gridAvg l (fun v => nuSign F X p u cols v f)

theorem avg_state (l : ℕ) : IsState (avg F X p u cols l) := by
  have H := nuSign_state F X p u cols
  constructor
  · intro f g hf hg a b
    simp only [avg, gridAvg, fun v => (H v).linear hf hg a b, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    ring
  · intro f hf hn
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (H _).nonneg hf hn)
  · simpa only [avg, fun v => (H v).one] using
      (show gridAvg l (fun _ => 1) = 1 from gridAvg_const l 1)

theorem avg_even_mem (l a : ℕ) :
    avg F X p u cols l (fun t => t ^ (2*a)) ∈ I := by
  have H := avg_state F X p u cols l
  have hc : ContinuousOn (fun t : ℝ => t ^ (2*a)) I := continuousOn_id.pow _
  refine ⟨H.nonneg hc (fun t ht => pow_nonneg ht.1 _), ?_⟩
  exact (H.mono hc (g := fun _ => 1) continuousOn_const
    (fun t ht => pow_le_one₀ ht.1 ht.2)).trans_eq H.one

def MomentLimits (φ : ℕ → ℕ) (L : ℕ → ℝ) : Prop :=
  ∀ a : ℕ, Tendsto (fun n => avg F X p u cols (φ n) (fun t => t ^ (2*a))) atTop (𝓝 (L a))

theorem exists_grid_subseq (extra : ℕ → ℕ → ℝ)
    (hb : ∀ k, ∃ B, ∀ l, |extra k l| ≤ B) :
    ∃ (φ : ℕ → ℕ) (E L : ℕ → ℝ), StrictMono φ ∧
      (∀ k, Tendsto (fun n => extra k (φ n)) atTop (𝓝 (E k))) ∧
      MomentLimits F X p u cols φ L := by
  let e := Equiv.natSumNatEquivNat
  let moments := fun (a l : ℕ) => avg F X p u cols l (fun t => t ^ (2*a))
  let family := Sum.elim extra moments
  have bd (k : ℕ ⊕ ℕ) : ∃ B, ∀ l, |family k l| ≤ B := by
    rcases k with k | a
    · exact hb k
    refine ⟨1, fun l => ?_⟩
    have ht := avg_even_mem F X p u cols l a
    exact (abs_of_nonneg ht.1).trans_le ht.2
  obtain ⟨φ, L, hm, ht⟩ := exists_common_subseq (family ∘ e.symm) (fun k => bd _)
  have h (k : ℕ ⊕ ℕ) : Tendsto (fun n => family k (φ n)) atTop (𝓝 (L (e k))) := by
    simpa only [Function.comp_apply, Equiv.symm_apply_apply] using ht (e k)
  exact ⟨φ, fun k => L (e (.inl k)), fun a => L (e (.inr a)), hm,
    fun k => h (.inl k), fun a => h (.inr a)⟩


variable {F X p u cols} {φ : ℕ → ℕ} {L : ℕ → ℝ}

theorem polynomial_tendsto (hm : MomentLimits F X p u cols φ L) (q : Polynomial ℝ) :
    ∃ b, Tendsto (fun n => avg F X p u cols (φ n) (fun t => q.eval (t ^ 2))) atTop (𝓝 b) := by
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    obtain ⟨a, ha⟩ := hq
    obtain ⟨b, hb⟩ := hr
    have cq : ContinuousOn (fun t : ℝ => q.eval (t ^ 2)) I :=
      (q.continuous.comp (continuous_id.pow 2)).continuousOn
    have cr : ContinuousOn (fun t : ℝ => r.eval (t ^ 2)) I :=
      (r.continuous.comp (continuous_id.pow 2)).continuousOn
    refine ⟨a+b, ?_⟩
    simp only [Polynomial.eval_add, fun l => (avg_state F X p u cols l).add cq cr]
    exact ha.add hb
  | monomial a c =>
    have hc : ContinuousOn (fun t : ℝ => t ^ (2*a)) I := continuousOn_id.pow _
    refine ⟨c * L a, ?_⟩
    simp only [Polynomial.eval_monomial, ← pow_mul,
      fun l => (avg_state F X p u cols l).mul hc c]
    exact (hm a).const_mul c

theorem avg_cauchy (hm : MomentLimits F X p u cols φ L) (hf : ContinuousOn f I) :
    CauchySeq (fun n => avg F X p u cols (φ n) f) := by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  have he' : 0 < ε / 3 := by positivity
  obtain ⟨q, hq⟩ := exists_even_poly hf he'
  obtain ⟨b, hb⟩ := polynomial_tendsto hm q
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff.mp hb.cauchySeq (ε/3) he'
  let g := fun t : ℝ => q.eval (t ^ 2)
  have hg : ContinuousOn g I := (q.continuous.comp (continuous_id.pow 2)).continuousOn
  let A := fun n => avg F X p u cols (φ n)
  have bound (n : ℕ) : dist (A n f) (A n g) ≤ ε/3 := by
    rw [Real.dist_eq]
    exact (avg_state F X p u cols _).bound hf hg (fun t ht => (hq t ht).le)
  refine ⟨N, fun m hm n hnn => ?_⟩
  calc
    dist (A m f) (A n f) ≤ dist (A m f) (A m g) + dist (A m g) (A n f) := dist_triangle _ _ _
    _ ≤ ε/3 + (dist (A m g) (A n g) + dist (A n g) (A n f)) :=
      add_le_add (bound m) (dist_triangle _ _ _)
    _ < ε := by
      rw [dist_comm (A n g)]
      have hmn : dist (A m g) (A n g) < ε/3 := hn m hm n hnn
      linarith [bound n]

def GridLimit (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (φ : ℕ → ℕ) (ν : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ {f : ℝ → ℝ}, ContinuousOn f I →
    Tendsto (fun n => avg F X p u cols (φ n) f) atTop (𝓝 (ν f))

theorem GridLimit.state (ht : GridLimit F X p u cols φ ν) : IsState ν := by
  let A := fun n => avg F X p u cols (φ n)
  have H (n) : IsState (A n) := avg_state F X p u cols (φ n)
  constructor
  · intro f g hf hg a b
    apply tendsto_nhds_unique (ht (((continuousOn_const (c := a)).mul hf).add
      ((continuousOn_const (c := b)).mul hg)))
    exact (((ht hf).const_mul a).add ((ht hg).const_mul b)).congr'
      (Eventually.of_forall fun n => ((H n).linear hf hg a b).symm)
  · intro f hf hn
    exact ge_of_tendsto (ht hf) (Eventually.of_forall fun n => (H n).nonneg hf hn)
  · apply tendsto_nhds_unique (ht (f := fun _ => 1) continuousOn_const)
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun n => (H n).one.symm)

theorem exists_grid_limit (hm : MomentLimits F X p u cols φ L) :
    ∃ ν, GridLimit F X p u cols φ ν ∧ IsState ν := by
  have conv (f : ℝ → ℝ) : ∃ b, ContinuousOn f I →
      Tendsto (fun n => avg F X p u cols (φ n) f) atTop (𝓝 b) := by
    by_cases hf : ContinuousOn f I
    · obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (avg_cauchy hm hf)
      exact ⟨b, fun _ => hb⟩
    exact ⟨0, fun h => (hf h).elim⟩
  choose ν ht using conv
  have lim : GridLimit F X p u cols φ ν := fun {f} hf => ht f hf
  exact ⟨ν, lim, lim.state⟩
end Average


/-! ### 第 61 页。支撑点和有限开覆盖 -/

/-- 用全实轴上的连续帽函数。支撑约束对整个非零集成立。 -/
def Hat (O : Set ℝ) (χ : ℝ → ℝ) : Prop :=
  Continuous χ ∧ (∀ t, χ t ∈ I) ∧ Function.support χ ⊆ O

def supportSet (ν : (ℝ → ℝ) → ℝ) : Set ℝ :=
  {x ∈ I | ∀ O : Set ℝ, IsOpen O → x ∈ O → ∃ χ, Hat O χ ∧ 0 < ν χ}

theorem supportSet_subset (ν : (ℝ → ℝ) → ℝ) : supportSet ν ⊆ I := fun _ hx => hx.1

private theorem bad_open {x : ℝ} (hx : x ∈ I) (hn : x ∉ supportSet ν) :
    ∃ O : Set ℝ, IsOpen O ∧ x ∈ O ∧ ¬ ∃ χ, Hat O χ ∧ 0 < ν χ := by
  by_contra h
  exact hn ⟨hx, fun O ho hxO => Classical.byContradiction fun he => h ⟨O, ho, hxO, he⟩⟩

theorem supportSet_closed (ν : (ℝ → ℝ) → ℝ) : IsClosed (supportSet ν) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hn
  by_cases hx : x ∈ I
  · obtain ⟨O, ho, hxO, hO⟩ := bad_open hx hn
    exact ⟨O, fun y hy hs => hO (hs.2 O ho hy), ho, hxO⟩
  exact ⟨Iᶜ, fun _ hy hs => hy hs.1, isClosed_Icc.isOpen_compl, hx⟩

/-- 半径 r/2 内等于一，至半径 r 线性降至零。 -/
private theorem plateau {x : ℝ} {O : Set ℝ} (ho : IsOpen O) (hx : x ∈ O) :
    ∃ (V : Set ℝ) (χ : ℝ → ℝ), IsOpen V ∧ x ∈ V ∧ Hat O χ ∧ ∀ t ∈ V, χ t = 1 := by
  obtain ⟨r, hr, sub⟩ := Metric.isOpen_iff.mp ho x hx
  let χ := fun t => max (0 : ℝ) (min 1 (2 - (2 * dist t x) / r))
  refine ⟨Metric.ball x (r/2), χ, Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
    ⟨?_, ?_, ?_⟩, ?_⟩
  · unfold χ
    fun_prop
  · intro t
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  · intro t ht
    apply sub
    rw [Metric.mem_ball]
    by_contra! hn
    have hle : 2 ≤ (2 * dist t x) / r := (le_div_iff₀ hr).mpr (by linarith)
    exact ht (max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hle)))
  · intro t ht
    rw [Metric.mem_ball] at ht
    have hle : (2 * dist t x) / r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
    unfold χ
    rw [min_eq_left (by linarith : 1 ≤ 2 - 2 * dist t x / r), max_eq_right zero_le_one]

/-- 以 L 自身为指标，先逐点选帽，再只对有限子覆盖求和。 -/
theorem finite_cover_zero (h : IsState ν) {L : Set ℝ} (hc : IsCompact L) (hi : L ⊆ I)
    (hd : ∀ t ∈ L, t ∉ supportSet ν) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∀ t ∈ L, 1 ≤ ψ t) ∧ ν ψ = 0 := by
  classical
  have localHat (x : L) : ∃ (V : Set ℝ) (χ : ℝ → ℝ), IsOpen V ∧ x.val ∈ V ∧
      Continuous χ ∧ (∀ t, 0 ≤ χ t) ∧ (∀ t ∈ V, χ t = 1) ∧ ν χ = 0 := by
    obtain ⟨O, ho, hx, hz⟩ := bad_open (hi x.property) (hd _ x.property)
    obtain ⟨V, χ, hv, hxv, hat, top⟩ := plateau ho hx
    have nn (t) := (hat.2.1 t).1
    exact ⟨V, χ, hv, hxv, hat.1, nn, top, le_antisymm
      (not_lt.mp (fun hp => hz ⟨χ, hat, hp⟩)) (h.nonneg hat.1.continuousOn (fun t _ => nn t))⟩
  choose V χ opn mem cont nn top zero using localHat
  obtain ⟨s, cover⟩ := hc.elim_finite_subcover V opn
    (fun t ht => Set.mem_iUnion.mpr ⟨⟨t,ht⟩, mem ⟨t,ht⟩⟩)
  have cs (s : Finset L) : Continuous (fun t => ∑ i ∈ s, χ i t) :=
    continuous_finset_sum _ (fun i _ => cont i)
  refine ⟨fun t => ∑ i ∈ s, χ i t, cs s, fun t => Finset.sum_nonneg (fun i _ => nn i t), ?_, ?_⟩
  · intro t ht
    obtain ⟨i, his, hit⟩ := Set.mem_iUnion₂.mp (cover ht)
    exact (top i t hit).symm.trans_le (Finset.single_le_sum (f := fun i => χ i t)
      (fun j _ => nn j t) his)
  · clear cover
    induction s using Finset.induction_on with
    | empty => simpa using h.const 0
    | @insert i s his ih =>
      simp only [Finset.sum_insert his, h.add (cont i).continuousOn (cs s).continuousOn,
        zero i, ih, add_zero]


theorem IsState.abs_le (h : IsState ν) (hf : ContinuousOn f I) :
    |ν f| ≤ ν (fun t => |f t|) := by
  have neg := h.mono ((continuousOn_const (c := (-1 : ℝ))).mul hf) hf.abs
    (fun t _ => by simpa only [neg_one_mul] using neg_le_abs (f t))
  rw [h.mul hf, neg_one_mul] at neg
  exact _root_.abs_le.mpr ⟨neg_le.mp neg, h.mono hf hf.abs (fun t _ => le_abs_self _)⟩

theorem nu_eq_zero_of_vanish_on_support (h : IsState ν) (hf : ContinuousOn f I)
    (hz : ∀ t ∈ supportSet ν, f t = 0) : ν f = 0 := by
  apply abs_nonpos_iff.mp
  refine le_of_forall_pos_le_add fun ε he => ?_
  let L := {t ∈ I | ε ≤ |f t|}
  have hi : L ⊆ I := fun _ ht => ht.1
  have hc : IsCompact L := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_le continuousOn_const hf.abs) hi
  have hd (t : ℝ) (ht : t ∈ L) (hs : t ∈ supportSet ν) : False := by
    have hle := ht.2
    rw [hz t hs, abs_zero] at hle
    exact (not_le.mpr he) hle
  obtain ⟨ψ, cp, nn, top, zero⟩ := finite_cover_zero h hc hi hd
  obtain ⟨B, hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0 ⟨le_rfl, zero_le_one⟩)
  have major (t : ℝ) (ht : t ∈ I) : |f t| ≤ ε + B * ψ t := by
    by_cases hle : ε ≤ |f t|
    · have hgt := mul_le_mul_of_nonneg_left (top t ⟨ht, hle⟩) hB
      have hb' := hb t ht
      rw [Real.norm_eq_abs] at hb'
      linarith
    exact (le_of_not_ge hle).trans (le_add_of_nonneg_right (mul_nonneg hB (nn t)))
  have cm := (continuousOn_const (c := B)).mul (cp.continuousOn (s := I))
  have upper := (h.abs_le hf).trans (h.mono hf.abs
    ((continuousOn_const (c := ε)).add cm) major)
  rwa [h.add continuousOn_const cm, h.const, h.mul cp.continuousOn, zero, mul_zero,
    add_zero, ← zero_add ε] at upper

theorem supportSet_nonempty (h : IsState ν) : (supportSet ν).Nonempty := by
  by_contra hn
  have he := nu_eq_zero_of_vanish_on_support h (f := fun _ => 1) continuousOn_const
    (fun t ht => (hn ⟨t, ht⟩).elim)
  exact one_ne_zero (h.one.symm.trans he)

def W (ν : (ℝ → ℝ) → ℝ) := supportSet ν ∪ {0, 1}

theorem finite_support (h : IsState ν) (hs : (supportSet ν).Finite) :
    (W ν).Finite ∧ 0 ∈ W ν ∧ 1 ∈ W ν ∧
      ∀ {f : ℝ → ℝ}, ContinuousOn f I → (∀ t ∈ W ν, f t = 0) → ν f = 0 := by
  refine ⟨hs.union ((Set.finite_singleton 1).insert 0), by simp [W], by simp [W], ?_⟩
  intro f hf hz
  exact nu_eq_zero_of_vanish_on_support h hf (fun t ht => hz t (.inl ht))

/-- 先选点再给窗口。禁集不必已经含有端点，k 也可为零。 -/
theorem infinite_support (hs : (supportSet ν).Infinite) {F_forbid : Set ℝ}
    (hf : F_forbid.Finite) (k : ℕ) :
    ∃ d : Fin k → ℝ, Function.Injective d ∧
      (∀ i, d i ∈ (supportSet ν ∩ Set.Ioo 0 1) \ F_forbid) ∧
      ∀ O : Fin k → Set ℝ, (∀ i, IsOpen (O i)) → (∀ i, d i ∈ O i) →
        ∃ χ : Fin k → ℝ → ℝ, ∀ i, Hat (O i) (χ i) ∧ 0 < ν (χ i) := by
  let T := supportSet ν \ (F_forbid ∪ {0, 1})
  have ht : T.Infinite := hs.diff (hf.union ((Set.finite_singleton 1).insert 0))
  let e := ht.natEmbedding T
  let d := fun i : Fin k => (e i.val).val
  have mem (i : Fin k) : d i ∈ T := (e i.val).property
  refine ⟨d, fun i j he => Fin.val_injective (e.injective (Subtype.ext he)), ?_, ?_⟩
  · intro i
    obtain ⟨hi, out⟩ := mem i
    have h0 : d i ≠ 0 := fun h0 => out (.inr (by simp [h0]))
    have h1 : d i ≠ 1 := fun h1 => out (.inr (by simp [h1]))
    exact ⟨⟨hi, hi.1.1.lt_of_ne h0.symm, hi.1.2.lt_of_ne h1⟩, fun h => out (.inl h)⟩
  · intro O ho hd
    choose χ hχ using fun i => (mem i).1.2 (O i) (ho i) (hd i)
    exact ⟨χ, hχ⟩

def Dichotomy (ν : (ℝ → ℝ) → ℝ) : Prop :=
  ((supportSet ν).Finite ∧ (W ν).Finite ∧ 0 ∈ W ν ∧ 1 ∈ W ν ∧
    ∀ {f : ℝ → ℝ}, ContinuousOn f I → (∀ t ∈ W ν, f t = 0) → ν f = 0) ∨
  ((supportSet ν).Infinite ∧ ∀ {F_forbid : Set ℝ}, F_forbid.Finite → ∀ k : ℕ,
    ∃ d : Fin k → ℝ, Function.Injective d ∧
      (∀ i, d i ∈ (supportSet ν ∩ Set.Ioo 0 1) \ F_forbid) ∧
      ∀ O : Fin k → Set ℝ, (∀ i, IsOpen (O i)) → (∀ i, d i ∈ O i) →
        ∃ χ : Fin k → ℝ → ℝ, ∀ i, Hat (O i) (χ i) ∧ 0 < ν (χ i))

theorem support_dichotomy (h : IsState ν) : Dichotomy ν := by
  rcases (supportSet ν).finite_or_infinite with hs | hs
  · exact .inl ⟨hs, finite_support h hs⟩
  · exact .inr ⟨hs, fun hf k => infinite_support hs hf k⟩


/-! ### 汇总。固定 U11 的坐标后可预列任意可数族，取一次子列。 -/
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {z : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}

theorem result (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u)
    (extra : ℕ → ℕ → ℝ) (hb : ∀ k, ∃ B, ∀ l, |extra k l| ≤ B) :
    ∃ (φ : ℕ → ℕ) (E : ℕ → ℝ) (ν : (ℝ → ℝ) → ℝ), StrictMono φ ∧
      (∀ k, Tendsto (fun n => extra k (φ n)) atTop (𝓝 (E k))) ∧
      (∀ a : ℕ, Tendsto (fun n => gridAvg (φ n) (fun v =>
        F.tr ((U12.Z_of (X 2) (U11.J F p u cols v)) ^ a))) atTop
          (𝓝 (ν (fun t => t ^ (2*a))))) ∧
      GridLimit F X p u cols φ ν ∧ IsState ν ∧
      IsClosed (supportSet ν) ∧ (supportSet ν).Nonempty ∧
      (∀ {f : ℝ → ℝ}, ContinuousOn f I → (∀ x ∈ supportSet ν, f x = 0) → ν f = 0) ∧
      Dichotomy ν := by
  obtain ⟨φ, E, L, hφ, he, hm⟩ := exists_grid_subseq F X p u cols extra hb
  obtain ⟨ν, hν, hn⟩ := exists_grid_limit hm
  refine ⟨φ, E, ν, hφ, he, ?_, hν, hn, supportSet_closed ν, supportSet_nonempty hn,
    fun hf => nu_eq_zero_of_vanish_on_support hn hf, support_dichotomy hn⟩
  intro a
  have hc : ContinuousOn (fun t : ℝ => t ^ (2*a)) I := continuousOn_id.pow _
  apply (hν hc).congr'
  refine Eventually.of_forall fun n => ?_
  unfold avg gridAvg
  dsimp only
  congr 1
  exact Finset.sum_congr rfl (fun x _ => nuSign_even hX h (gridSign_sign (φ n) x) a)

end
end Compression.Work.U30

