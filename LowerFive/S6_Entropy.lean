import LowerFive.S6_Upper

/-! The geometric sequence of logarithmic scales from §6.2. We express
the iterated upper entropy bound by eventual inequalities on explicit
finite nets. In particular, the residual tolerance may depend on k. -/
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

def level (s : ℝ) (k : ℕ) := s * (5/4)^k
def radius (s : ℝ) (k : ℕ) := Real.exp (-level s k)

theorem level_next (s : ℝ) (k : ℕ) : level s (k+1) = 5/4 * level s k := by
  rw [level,level,pow_succ]
  ring

theorem radius_next (s : ℝ) (k : ℕ) :
    radius s (k+1) = radius s k ^ (5/4:ℝ) := by
  rw [radius,radius,Real.rpow_def_of_pos (Real.exp_pos _),Real.log_exp,level_next]
  congr 1
  ring

def expense (m : ℕ) (R d s : ℝ) (k : ℕ) :=
  budget m R (radius s 0) + k * cost m d + d * (level s k - s)

theorem expense_rate (m : ℕ) (R d : ℝ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun k => expense m R d s k / level s k) atTop (𝓝 d) := by
  have ha := tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1:ℝ) < 5/4)
  have hb := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1:ℝ) < 5/4)
  have h := ((ha.const_mul ((budget m R (radius s 0) - d*s)/s)).add
    (hb.const_mul (cost m d/s))).add_const d
  rw [mul_zero,mul_zero,zero_add,zero_add] at h
  apply h.congr'
  filter_upwards with k
  unfold expense level
  rw [pow_zero,pow_one]
  field_simp
  ring

theorem geometric_cover (ps : List (StarPoly m)) {R a : ℝ} (d : ℝ) (hR : 1 ≤ R) (ha : 0 < a) :
    ∃ s : ℝ, 0 < s ∧ ∀ (k n : ℕ), 0 < n →
      Covered {x : Tuple m n | Good ps R a d (radius s k) x}
        (radius s k) (expense m R d s k) := by
  obtain ⟨C,hC,hc⟩ := taylor ps hR
  let b := 2*(ps.length+1:ℝ)*(C+2)
  have hb : 0 < b := by unfold b; positivity
  let s := max 1 (-(4/3) * Real.log (a/8/b))
  have hs : 0 < s := zero_lt_one.trans_le (le_max_left _ _)
  have hmin (j : ℕ) : s ≤ level s j := by
    exact le_mul_of_one_le_right hs.le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 5/4))
  have hr (j : ℕ) : 0 < radius s j := Real.exp_pos _
  have hm (j : ℕ) : radius s (j+1) ≤ radius s j := by
    rw [radius,radius,Real.exp_le_exp,level_next]
    linarith [hmin j]
  have he (j : ℕ) : radius s j = radius s (j+1) * Real.exp (level s j/4) := by
    rw [radius,radius,← Real.exp_add,level_next]
    congr 1
    ring
  have hsmall (j : ℕ) : b * (radius s j)^2 ≤ a * (radius s (j+1)/8) := by
    have h₁ : Real.exp (-(3/4) * level s j) ≤ a/8/b := by
      apply (Real.le_log_iff_exp_le (by positivity)).mp
      have h₂ := (le_max_right (1:ℝ) (-(4/3) * Real.log (a/8/b))).trans (hmin j)
      linarith
    rw [le_div_iff₀ hb] at h₁
    have hu := mul_le_mul_of_nonneg_right h₁ (hr (j+1)).le
    have hsq : radius s j ^ 2 = Real.exp (-(3/4) * level s j) * radius s (j+1) := by
      rw [radius, radius,sq,← Real.exp_add,← Real.exp_add,level_next]
      congr 1
      ring
    rw [hsq]
    linarith only [hu]
  refine ⟨s,hs,?_⟩
  intro k n hn
  have step (j : ℕ) (hj : radius s k ≤ radius s j) :
      Covered {x : Tuple m n | Good ps R a d (radius s k) x}
        (radius s j) (expense m R d s j) := by
    induction j with
    | zero =>
      rw [show expense m R d s 0 = budget m R (radius s 0) by simp [expense,level]]
      exact initial_cover ps n _ _ _ hR (hr 0)
    | succ j ih =>
      have hi := hj.trans (hm j)
      rw [show expense m R d s (j+1) =
        expense m R d s j + (cost m d + d * (level s j/4)) by
          rw [expense,expense,level_next,Nat.cast_succ]; ring]
      exact refine_cover hn hc hC ha (hr k) hi (hr (j+1))
        (div_nonneg (hs.le.trans (hmin j)) (by norm_num)) (he j) (hsmall j) (ih hi)
  exact step k le_rfl

/-- The n-limit is taken at each fixed radius. Every sufficiently
fine scale then works for any prescribed excess exponent ε. -/
theorem hs_upper_entropy (ps : List (StarPoly m)) {R a d : ℝ} (hR : 1 ≤ R) (ha : 0 < a)
    (Ω : ∀ n : ℕ, Set (Tuple m n))
    (hΩ : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ n in atTop, ∀ x ∈ Ω n, Good ps R a d ρ x) :
    ∃ s : ℝ, 0 < s ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ n in atTop,
      ∃ A : Finset (Tuple m n),
        (∀ x ∈ Ω n, ∃ y ∈ A, ∀ i, ‖flat (x i - y i)‖ ≤ radius s k * Real.sqrt n) ∧
        (A.card:ℝ) ≤ Real.exp ((d+ε) * (-Real.log (radius s k)) * n^2) := by
  obtain ⟨s,hs,h⟩ := geometric_cover ps d hR ha
  refine ⟨s,hs,?_⟩
  intro ε hε
  filter_upwards [(expense_rate m R d hs).eventually_lt_const (lt_add_of_pos_right d hε)] with k hk
  filter_upwards [eventually_gt_atTop (0:ℕ),hΩ (radius s k) (Real.exp_pos _)] with n hn ho
  obtain ⟨A,_,hnet,hcard⟩ := h k n hn
  have hp : 0 < level s k := by unfold level; positivity
  rw [div_lt_iff₀ hp] at hk
  refine ⟨A,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,he⟩ := hnet x (ho x hx)
    refine ⟨y,hy,?_⟩
    intro i
    apply (flat_op _).trans
    exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (x-y) i).trans he) (Real.sqrt_nonneg _)
  · rw [radius,Real.log_exp,neg_neg]
    exact hcard.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hk.le (sq_nonneg _)))


end Compression.LowerFive.Ch06
