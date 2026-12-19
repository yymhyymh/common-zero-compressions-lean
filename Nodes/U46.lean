import Approved
import Nodes.U38
import Nodes.U39
import Nodes.U40
import Mathlib.Analysis.Calculus.Deriv.Inv

open Compression Compression.Book Compression.Library Filter Topology
open scoped Matrix
namespace Compression.Work.U46
open U37
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

/-! §13.2–13.4. All choices through scalarResult precede the choice of a factor. -/
def equalMomentData (d : Fin 6 → ℝ) (hd : Function.Injective d)
    (hb : ∀ i, 0 < d i ∧ d i < 1) : MomentData 3 where
  hn := by decide
  d := d
  w := fun _ => 1/6
  inj := hd
  bounds := hb
  nonneg := by intro i; norm_num
  total := by norm_num
  positive := by intro i; norm_num

theorem equalPositive (d : Fin 6 → ℝ) (hd : Function.Injective d)
    (hb : ∀ i, 0 < d i ∧ d i < 1) : IsAllPos (equalMomentData d hd hb).w := by
  intro i
  norm_num [equalMomentData]

variable {a : MomentData 3} (s : ScalarModel a)
def σ := Tuple.sort s.δ
def δ := s.δ ∘ σ s
def b := s.b_coord ∘ σ s

theorem δ_strict : StrictMono (δ s) :=
  (Tuple.monotone_sort s.δ).strictMono_of_injective (s.δ_injective.comp (σ s).injective)
theorem δ_bounds (i) : 0 < δ s i ∧ δ s i < 1 := s.δ_bounds _
theorem b_unit : ∑ i, b s i ^ 2 = 1 :=
  (Equiv.sum_comp (σ s) (fun i => s.b_coord i ^ 2)).trans s.b_unit
theorem b_ne (i) : b s i ≠ 0 := U39.b_coord_ne s _

def secular (b δ : Fin 3 → ℝ) (t : ℝ) := ∑ i, b i ^ 2 / (δ i ^ 2 - t)
def pole (i : Fin 3) := δ s i ^ 2
def gap (j : Fin 2) := Set.Ioo (pole s j.castSucc) (pole s j.succ)
abbrev f := secular (b s) (δ s)

theorem pole_strict : StrictMono (pole s) :=
  fun i _ h => pow_lt_pow_left₀ (δ_strict s h) (δ_bounds s i).1.le (by decide)

theorem split_gap (j : Fin 2) {x : ℝ} (hx : x ∈ gap s j) (i : Fin 3) :
    pole s i < x ∨ x < pole s i := by
  by_cases h : i ≤ j.castSucc
  · exact Or.inl (((pole_strict s).monotone h).trans_lt hx.1)
  · exact Or.inr (hx.2.trans_le ((pole_strict s).monotone (show j.val + 1 ≤ i.val from Nat.lt_of_not_ge h)))

theorem secular_deriv (j : Fin 2) {x : ℝ} (hx : x ∈ gap s j) :
    0 < deriv (f s) x ∧ DifferentiableAt ℝ (f s) x := by
  have hn (i) : δ s i ^ 2 - x ≠ 0 := sub_ne_zero.mpr
    ((split_gap s j hx i).elim LT.lt.ne LT.lt.ne')
  have h : HasDerivAt (f s) (∑ i, b s i ^ 2 / (δ s i ^ 2 - x)^2) x := by
    apply HasDerivAt.sum (A := fun i y => b s i ^ 2 / (δ s i ^ 2 - y))
    intro i _
    simpa [div_eq_mul_inv] using
      ((((hasDerivAt_id' x).const_sub (δ s i ^ 2)).inv (hn i)).const_mul (b s i ^ 2))
  rw [h.deriv]
  exact ⟨Finset.sum_pos (fun i _ => div_pos (sq_pos_of_ne_zero (b_ne s i))
    (sq_pos_of_ne_zero (hn i))) Finset.univ_nonempty, h.differentiableAt⟩

theorem secular_continuous (j) : ContinuousOn (f s) (gap s j) :=
  fun _ hx => (secular_deriv s j hx).2.continuousAt.continuousWithinAt

theorem secular_strict (j) : StrictMonoOn (f s) (gap s j) := by
  intro x hx y hy hxy
  apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
  intro i _
  change b s i ^ 2 / (pole s i - x) < b s i ^ 2 / (pole s i - y)
  have hp : 0 < (pole s i - x) * (pole s i - y) := by
    by_cases h : i ≤ j.castSucc
    · have hl := ((pole_strict s).monotone h).trans_lt hx.1
      exact mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr (hl.trans hxy))
    · have hr := hy.2.trans_le ((pole_strict s).monotone (show j.val + 1 ≤ i.val from Nat.lt_of_not_ge h))
      exact mul_pos (sub_pos.mpr (hxy.trans hr)) (sub_pos.mpr hr)
  have h := mul_ne_zero_iff.mp hp.ne'
  apply sub_pos.mp
  rw [div_sub_div _ _ h.2 h.1, mul_comm (pole s i - y) (pole s i - x)]
  apply div_pos _ hp
  nlinarith only [mul_pos (sq_pos_of_ne_zero (b_ne s i)) (sub_pos.mpr hxy)]

theorem secular_limits (i : Fin 3) :
    Tendsto (f s) (𝓝[>] (pole s i)) atBot ∧ Tendsto (f s) (𝓝[<] (pole s i)) atTop := by
  let p := pole s i
  let g := fun t => ∑ k ∈ Finset.univ.erase i, b s k ^ 2 / (pole s k - t)
  have hg : ContinuousAt g p := by
    unfold g
    apply tendsto_finset_sum
    intro k hk
    exact continuousAt_const.div (continuousAt_const.sub continuousAt_id)
      (sub_ne_zero.mpr ((pole_strict s).injective.ne (Finset.mem_erase.mp hk).1))
  have eq : f s = fun t => b s i ^ 2 * (p - t)⁻¹ + g t := by
    funext t
    rw [← div_eq_mul_inv]
    exact (Finset.add_sum_erase _ (fun k => b s k ^ 2 / (pole s k - t))
      (Finset.mem_univ i)).symm
  rw [eq]
  have lim : Tendsto (fun x => p - x) (𝓝 p) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := p)).sub (show Tendsto (fun x => x) (𝓝 p) (𝓝 p) from tendsto_id)
  have h₁ : Tendsto (fun x => p - x) (𝓝[>] p) (𝓝[<] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t h => show p - t < 0 from sub_neg.mpr h⟩
  have h₂ : Tendsto (fun x => p - x) (𝓝[<] p) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim.mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t h => show 0 < p - t from sub_pos.mpr h⟩
  have hb := sq_pos_of_ne_zero (b_ne s i)
  exact ⟨(h₁.inv_tendsto_nhdsLT_zero.const_mul_atBot hb).atBot_add
    (hg.tendsto.mono_left nhdsWithin_le_nhds),
    (h₂.inv_tendsto_nhdsGT_zero.const_mul_atTop hb).atTop_add
    (hg.tendsto.mono_left nhdsWithin_le_nhds)⟩

theorem secular_root (j : Fin 2) : ∃! t, t ∈ gap s j ∧ f s t = 0 := by
  have lt := pole_strict s (show j.castSucc < j.succ from Fin.castSucc_lt_succ j)
  obtain ⟨x,hx,hneg⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT lt)).and
    ((secular_limits s j.castSucc).1.eventually (eventually_lt_atBot 0))).exists
  obtain ⟨y,hy,hpos⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT lt)).and
    ((secular_limits s j.succ).2.eventually (eventually_gt_atTop 0))).exists
  obtain ⟨t,ht,hz⟩ := isPreconnected_Ioo.intermediate_value hx hy
    (secular_continuous s j) (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hneg.le,hpos.le⟩)
  exact ⟨t, ⟨ht,hz⟩, fun _ h => (secular_strict s j).injOn h.1 ht (h.2.trans hz.symm)⟩


def t (j : Fin 2) := (secular_root s j).exists.choose
def lam (j) := Real.sqrt (t s j)
theorem t_spec (j) : t s j ∈ gap s j ∧ f s (t s j) = 0 :=
  (secular_root s j).exists.choose_spec
theorem t_pos (j) : 0 < t s j :=
  lt_trans (sq_pos_of_ne_zero (δ_bounds s j.castSucc).1.ne') (t_spec s j).1.1
theorem lam_sq (j) : lam s j ^ 2 = t s j := Real.sq_sqrt (t_pos s j).le
theorem lam_pos (j) : 0 < lam s j := Real.sqrt_pos.mpr (t_pos s j)
theorem lam_gap (j) : lam s j ^ 2 ∈ gap s j := by rw [lam_sq]; exact (t_spec s j).1
theorem lam_bounds : 0 < lam s 0 ∧ lam s 0 < lam s 1 ∧ lam s 1 < 1 := by
  have h : lam s 0 ^ 2 < lam s 1 ^ 2 := lt_trans (lam_gap s 0).2 (lam_gap s 1).1
  have k : lam s 1 ^ 2 < δ s 2 ^ 2 := (lam_gap s 1).2
  exact ⟨lam_pos s 0, by nlinarith [lam_pos s 1], by nlinarith [(δ_bounds s 2).1,(δ_bounds s 2).2]⟩
theorem lam_ne (j i) : lam s j ^ 2 ≠ δ s i ^ 2 :=
  (split_gap s j (lam_gap s j) i).elim LT.lt.ne' LT.lt.ne

def u_raw (j i) := b s i / (δ s i ^ 2 - lam s j ^ 2)
def scale (j) := (Real.sqrt (∑ i, u_raw s j i ^ 2))⁻¹
def u (j i) := scale s j * u_raw s j i
def v (j i) := δ s i * u s j i / lam s j

theorem raw_pos (j) : 0 < ∑ i, u_raw s j i ^ 2 :=
  Finset.sum_pos (fun i _ => sq_pos_of_ne_zero
    (div_ne_zero (b_ne s i) (sub_ne_zero.mpr (lam_ne s j i).symm))) Finset.univ_nonempty
theorem scale_pos (j) : 0 < scale s j := inv_pos.mpr (Real.sqrt_pos.mpr (raw_pos s j))
theorem u_unit (j) : u s j ⬝ᵥ u s j = 1 := by
  simp only [dotProduct, u, ← sq, mul_pow, ← Finset.mul_sum]
  rw [scale, inv_pow, Real.sq_sqrt (raw_pos s j).le, inv_mul_cancel₀ (raw_pos s j).ne']
theorem bu (j) : b s ⬝ᵥ u s j = 0 := by
  calc
    _ = scale s j * f s (lam s j ^ 2) := by
      rw [f, secular, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      unfold u u_raw
      ring
    _ = 0 := by rw [lam_sq, (t_spec s j).2, mul_zero]

theorem u_eq (j i) : (δ s i ^ 2 - lam s j ^ 2) * u s j i = scale s j * b s i := by
  unfold u u_raw
  have hn := sub_ne_zero.mpr (lam_ne s j i).symm
  field_simp

theorem weighted (j k) :
    ∑ i, δ s i ^ 2 * u s j i * u s k i = lam s j ^ 2 * (u s j ⬝ᵥ u s k) := by
  calc
    _ = scale s j * (b s ⬝ᵥ u s k) + lam s j ^ 2 * (u s j ⬝ᵥ u s k) := by
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      linear_combination u s k i * u_eq s j i
    _ = _ := by rw [bu, mul_zero, zero_add]

theorem u_orth : u s 0 ⬝ᵥ u s 1 = 0 := by
  have h : (lam s 1 ^ 2 - lam s 0 ^ 2) * (u s 0 ⬝ᵥ u s 1) = 0 := by
    rw [sub_mul, ← weighted, dotProduct_comm, ← weighted, sub_eq_zero]
    exact Finset.sum_congr rfl fun i _ => by ring
  exact (mul_eq_zero.mp h).resolve_left (sub_pos.mpr
    (pow_lt_pow_left₀ (lam_bounds s).2.1 (lam_pos s 0).le (by decide))).ne'

theorem u_gram (j k) : u s j ⬝ᵥ u s k = if j = k then 1 else 0 := by
  fin_cases j <;> fin_cases k <;> norm_num [u_unit, u_orth, dotProduct_comm (u s 1) (u s 0)]

theorem v_gram (j k) : v s j ⬝ᵥ v s k = if j = k then 1 else 0 := by
  calc
    _ = (∑ i, δ s i ^ 2 * u s j i * u s k i) / (lam s j * lam s k) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro i _
      rw [v, v, div_mul_div_comm]
      ring
    _ = _ := by
      rw [weighted, u_gram]
      split
      · subst k
        rw [mul_one, ← sq, div_self (pow_ne_zero _ (lam_pos s j).ne')]
      · rw [mul_zero, zero_div]

def v₀ : Fin 3 → ℝ :=
  ![v s 0 1 * v s 1 2 - v s 0 2 * v s 1 1,
    v s 0 2 * v s 1 0 - v s 0 0 * v s 1 2,
    v s 0 0 * v s 1 1 - v s 0 1 * v s 1 0]

theorem v₀_orth (j) : v₀ s ⬝ᵥ v s j = 0 := by
  fin_cases j <;> simp [dotProduct, Fin.sum_univ_succ, v₀] <;> ring

theorem v₀_unit : v₀ s ⬝ᵥ v₀ s = 1 := by
  calc
    _ = (v s 0 ⬝ᵥ v s 0) * (v s 1 ⬝ᵥ v s 1) - (v s 0 ⬝ᵥ v s 1)^2 := by
      simp [dotProduct, Fin.sum_univ_succ, v₀]
      ring
    _ = 1 := by norm_num [v_gram]

def c (j) := (∑ i, b s i * δ s i * v s j i) / Real.sqrt 2

theorem dv (j i) : δ s i * v s j i =
    lam s j * u s j i + scale s j / lam s j * b s i := by
  have h := (lam_pos s j).ne'
  rw [v]
  field_simp
  linear_combination u_eq s j i

theorem c_value (j) : c s j = scale s j / (Real.sqrt 2 * lam s j) := by
  have aux : ∑ i, b s i * δ s i * v s j i =
      lam s j * (b s ⬝ᵥ u s j) + scale s j / lam s j * ∑ i, b s i ^ 2 := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc, dv]; ring
  rw [c, aux, bu, b_unit]
  ring

theorem c_formula (j) : c s j =
    (∑ i, b s i * (δ s i ^ 2 - lam s j ^ 2) * u s j i) / (Real.sqrt 2 * lam s j) := by
  rw [c_value]
  congr 1
  conv_lhs => rw [← mul_one (scale s j), ← b_unit s, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_assoc (b s i), u_eq]; ring

theorem c_ne (j) : c s j ≠ 0 := by
  rw [c_value]
  exact (div_pos (scale_pos s j) (mul_pos (by positivity) (lam_pos s j))).ne'


/-- Real orthonormality, in the dot product coordinates of U37. -/
structure IsONB {I J : Type} [Fintype J] [DecidableEq I] (w : I → J → ℝ) : Prop where
  gram : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0
  independent : LinearIndependent ℝ w
  spans : Submodule.span ℝ (Set.range w) = ⊤

private theorem onb {I J : Type} [Fintype J] [Fintype I] [Nonempty I] [DecidableEq I]
    (w : I → J → ℝ) (hc : Fintype.card I = Fintype.card J)
    (hg : ∀ i j, w i ⬝ᵥ w j = if i = j then 1 else 0) : IsONB w := by
  have hi : LinearIndependent ℝ w := by
    apply Fintype.linearIndependent_iff.mpr
    intro g h i
    calc
      g i = ∑ k, g k * (w k ⬝ᵥ w i) := by simp [hg]
      _ = (∑ k, g k • w k) ⬝ᵥ w i := by
        simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Finset.sum_mul, Finset.mul_sum, mul_assoc]
        rw [Finset.sum_comm]
      _ = 0 := by rw [h, zero_dotProduct]
  exact ⟨hg, hi, hi.span_eq_top_of_card_eq_finrank (by rw [Module.finrank_pi, hc])⟩

theorem lower_basis : IsONB ![b s, u s 0, u s 1] := by
  have hb : b s ⬝ᵥ b s = 1 := by simpa [dotProduct, sq] using b_unit s
  have ub (j) : u s j ⬝ᵥ b s = 0 := by rw [dotProduct_comm, bu]
  apply onb _ rfl
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [hb, bu, ub, u_gram]

theorem upper_basis : IsONB ![v₀ s, v s 0, v s 1] := by
  have vv (j) : v s j ⬝ᵥ v₀ s = 0 := by rw [dotProduct_comm, v₀_orth]
  apply onb _ rfl
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [v₀_unit, v₀_orth, vv, v_gram]

abbrev Id6 := Fin 3 ⊕ Fin 3
abbrev V6 := Id6 → ℝ
def h_b : V6 := Sum.elim 0 (b s)
def h_N : V6 := Sum.elim (v₀ s) 0
def hPair (j : Fin 2) (q : ℝ) : V6 :=
  Sum.elim ((Real.sqrt 2)⁻¹ • v s j) ((q / Real.sqrt 2) • u s j)
def h_pos (j) := hPair s j 1
def h_neg (j) := hPair s j (-1)
def cols4Vec : Fin 4 → V6 := ![h_neg s 1, h_neg s 0, h_pos s 0, h_pos s 1]
def ev : Fin 4 → ℝ := ![-lam s 1, -lam s 0, lam s 0, lam s 1]
def pairIdx : Fin 4 → Fin 2 := ![1,0,0,1]
def X_scalar : Matrix Id6 Id6 ℝ :=
  Matrix.fromBlocks 0 (Matrix.diagonal (δ s)) (Matrix.diagonal (δ s)) 0

theorem ev_strict : StrictMono (ev s) := by
  intro i j h
  obtain ⟨h₀,h₁,_⟩ := lam_bounds s
  fin_cases i <;> fin_cases j <;> norm_num [ev] at h ⊢ <;> linarith

theorem pair_gram (j k : Fin 2) (q p : ℝ) :
    hPair s j q ⬝ᵥ hPair s k p = if j = k then (1 + q*p)/2 else 0 := by
  rw [hPair, hPair, sumElim_dotProduct_sumElim]
  simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, v_gram, u_gram]
  split
  · have h := Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
    have hn : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith
  · ring

theorem cols_gram (i j) : cols4Vec s i ⬝ᵥ cols4Vec s j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [cols4Vec, h_pos, h_neg, pair_gram]

theorem b_cols (i) : h_b s ⬝ᵥ cols4Vec s i = 0 := by
  fin_cases i <;> simp [cols4Vec, h_b, h_pos, h_neg, hPair, sumElim_dotProduct_sumElim,
    dotProduct_smul, bu]
theorem n_cols (i) : h_N s ⬝ᵥ cols4Vec s i = 0 := by
  fin_cases i <;> simp [cols4Vec, h_N, h_pos, h_neg, hPair, sumElim_dotProduct_sumElim,
    dotProduct_smul, v₀_orth]

abbrev Rows := Option (Option (Fin 4))
def sixVec : Rows → V6
  | none => h_b s
  | some none => h_N s
  | some (some i) => cols4Vec s i

theorem six_basis : IsONB (sixVec s) := by
  have bn : h_b s ⬝ᵥ h_N s = 0 := by simp [h_b,h_N,sumElim_dotProduct_sumElim]
  have bb : h_b s ⬝ᵥ h_b s = 1 := by
    simpa [h_b,sumElim_dotProduct_sumElim,dotProduct,sq,Fintype.sum_sum_type] using b_unit s
  have nn : h_N s ⬝ᵥ h_N s = 1 := by simp [h_N,sumElim_dotProduct_sumElim,v₀_unit]
  apply onb _ (by simp [Rows, Id6])
  rintro (_|_|i) (_|_|j) <;>
    simp [sixVec, bb, nn, bn, b_cols, n_cols, cols_gram,
      dotProduct_comm (h_N s) (h_b s), dotProduct_comm (cols4Vec s _) (h_b s),
      dotProduct_comm (cols4Vec s _) (h_N s)]

/-- Only the boundary component is left over in the uncompressed action. -/
theorem X_pair (j : Fin 2) {q : ℝ} (hq : q^2 = 1) :
    X_scalar s *ᵥ hPair s j q =
      (q * lam s j) • hPair s j q + c s j • h_b s := by
  have hn := (lam_pos s j).ne'
  have ht : Real.sqrt 2 ≠ 0 := by positivity
  rw [X_scalar, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    zero_add, add_zero]
  funext i
  cases i with
  | inl i =>
    simp only [hPair,h_b,Sum.elim_inl,Matrix.mulVec_diagonal,Function.comp_apply,
      Sum.elim_inr,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,v]
    field_simp
    ring
  | inr i =>
    simp only [hPair,h_b,Sum.elim_inr,Matrix.mulVec_diagonal,Function.comp_apply,
      Sum.elim_inl,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [mul_left_comm, dv, c_value]
    rw [show q * lam s j * (q / Real.sqrt 2 * u s j i) =
      lam s j / Real.sqrt 2 * u s j i by
        linear_combination (lam s j / Real.sqrt 2 * u s j i) * hq]
    ring

theorem X_cols (i) : X_scalar s *ᵥ cols4Vec s i =
    ev s i • cols4Vec s i + c s (pairIdx i) • h_b s := by
  fin_cases i <;> norm_num [cols4Vec, ev, pairIdx, h_neg, h_pos,
    X_pair s _ (show (-1:ℝ)^2 = 1 by norm_num), X_pair s _ (show (1:ℝ)^2 = 1 by norm_num)]

theorem X_BB : h_b s ⬝ᵥ (X_scalar s *ᵥ h_b s) = 0 := by
  rw [X_scalar, Matrix.fromBlocks_mulVec]
  simp [h_b, sumElim_dotProduct_sumElim, Function.comp_def, ← Pi.zero_def]

theorem X_NN : h_N s ⬝ᵥ (X_scalar s *ᵥ h_N s) = 0 := by
  rw [X_scalar, Matrix.fromBlocks_mulVec]
  simp [h_N, sumElim_dotProduct_sumElim, Function.comp_def, ← Pi.zero_def]
theorem X_N_cols (i) : h_N s ⬝ᵥ (X_scalar s *ᵥ cols4Vec s i) = 0 := by
  rw [X_cols, dotProduct_add, dotProduct_smul, dotProduct_smul, n_cols]
  simp [h_b, h_N, sumElim_dotProduct_sumElim]
theorem X_diag (i j) : cols4Vec s i ⬝ᵥ (X_scalar s *ᵥ cols4Vec s j) =
    if i = j then ev s i else 0 := by
  rw [X_cols, dotProduct_add, dotProduct_smul, dotProduct_smul, cols_gram,
    dotProduct_comm _ (h_b s), b_cols]
  split <;> simp_all
theorem X_boundary (j) :
    h_b s ⬝ᵥ (X_scalar s *ᵥ h_pos s j) = c s j ∧
    h_b s ⬝ᵥ (X_scalar s *ᵥ h_neg s j) = c s j := by
  have bb : h_b s ⬝ᵥ h_b s = 1 := (six_basis s).gram none none
  have bz (q) : h_b s ⬝ᵥ hPair s j q = 0 := by
    simp [h_b,hPair,sumElim_dotProduct_sumElim,dotProduct_smul,bu]
  simp [h_pos,h_neg,X_pair s _ (show (-1:ℝ)^2 = 1 by norm_num),
    X_pair s _ (show (1:ℝ)^2 = 1 by norm_num), dotProduct_add, dotProduct_smul, bb, bz]


structure ScalarSpectrum : Prop where
  ordered : StrictMono (δ s)
  bounds : ∀ i, 0 < δ s i ∧ δ s i < 1
  unit : ∑ i, b s i ^ 2 = 1
  nz : ∀ i, b s i ≠ 0
  continuous : ∀ j, ContinuousOn (f s) (gap s j)
  strict : ∀ j, StrictMonoOn (f s) (gap s j)
  limits : ∀ j : Fin 2, Tendsto (f s) (𝓝[>] (pole s j.castSucc)) atBot ∧
    Tendsto (f s) (𝓝[<] (pole s j.succ)) atTop
  roots : ∀ j, ∃! x, x ∈ gap s j ∧ f s x = 0
  simple : ∀ j, lam s j ^ 2 ∈ gap s j ∧ f s (lam s j ^ 2) = 0 ∧
    0 < deriv (f s) (lam s j ^ 2)
  interlace : ∀ j i, lam s j ^ 2 ≠ δ s i ^ 2
  increasing : 0 < lam s 0 ∧ lam s 0 < lam s 1 ∧ lam s 1 < 1
  ev_order : StrictMono (ev s)
  lower : IsONB ![b s, u s 0, u s 1]
  upper : IsONB ![v₀ s, v s 0, v s 1]
  basis : IsONB (sixVec s)
  kernel : h_N s ⬝ᵥ (X_scalar s *ᵥ h_N s) = 0
  cross : ∀ i, h_N s ⬝ᵥ (X_scalar s *ᵥ cols4Vec s i) = 0
  diagonal : ∀ i j, cols4Vec s i ⬝ᵥ (X_scalar s *ᵥ cols4Vec s j) =
    if i = j then ev s i else 0
  boundary : ∀ j, h_b s ⬝ᵥ (X_scalar s *ᵥ h_pos s j) = c s j ∧
    h_b s ⬝ᵥ (X_scalar s *ᵥ h_neg s j) = c s j
  formula : ∀ j, c s j =
    (∑ i, b s i * (δ s i ^ 2 - lam s j ^ 2) * u s j i) / (Real.sqrt 2 * lam s j)
  coupling : ∀ j, c s j ≠ 0

theorem scalarResult : ScalarSpectrum s :=
  ⟨δ_strict s, δ_bounds s, b_unit s, b_ne s, secular_continuous s, secular_strict s,
    fun j => ⟨(secular_limits s j.castSucc).1, (secular_limits s j.succ).2⟩,
    secular_root s, fun j => ⟨lam_gap s j, by rw [lam_sq]; exact (t_spec s j).2,
      (secular_deriv s j (lam_gap s j)).1⟩, lam_ne s, lam_bounds s, ev_strict s, lower_basis s,
    upper_basis s, six_basis s, X_NN s, X_N_cols s, X_diag s, X_boundary s, c_formula s, c_ne s⟩


/-! Transport of real coordinates. The permutation acts on both rows. -/
variable {M : Type*} [CStarAlgebra M] {R L T Y e z old ext : M}

def rows (R T z : M) : Id6 → M :=
  Sum.elim (s.upperCols R T z ∘ σ s) (s.lowerCols R T z ∘ σ s)
def liftCol (R T z : M) (x : V6) : M := ∑ i, x i • rows s R T z i

abbrev P_A (R T z : M) := U38.Pz s R T z
def b_A (R T z : M) := liftCol s R T z (h_b s)
def n_A (R T z : M) := liftCol s R T z (h_N s)
def sPos (R T z : M) (j) := liftCol s R T z (h_pos s j)
def sNeg (R T z : M) (j) := liftCol s R T z (h_neg s j)
def cols4 (R T z : M) (i) := liftCol s R T z (cols4Vec s i)
def B_A (R T z : M) := b_A s R T z * star (b_A s R T z)
def N_A (R T z : M) := n_A s R T z * star (n_A s R T z)
def S_A (R T z : M) := U07.frameProj (cols4 s R T z)

theorem cols4_order (R T z : M) : cols4 s R T z =
    ![sNeg s R T z 1, sNeg s R T z 0, sPos s R T z 0, sPos s R T z 1] := by
  funext i
  fin_cases i <;> rfl

theorem boundary_col (R T z : M) : b_A s R T z = s.b_col R T z := by
  rw [b_A, liftCol, Fintype.sum_sum_type]
  simp only [h_b, rows, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_smul,
    Finset.sum_const_zero, zero_add]
  exact Equiv.sum_comp (σ s) (fun i => s.b_coord i • s.lowerCols R T z i)

theorem boundary_proj (R T z : M) : B_A s R T z = U38.B s R T z := by
  rw [B_A, boundary_col]

private theorem move_pair (A : Matrix Id6 Id6 ℝ)
    (h : ∀ i j, star (rows s R T z i) * Y * rows s R T z j = A i j • e) (x y : V6) :
    star (liftCol s R T z x) * Y * liftCol s R T z y = (x ⬝ᵥ (A *ᵥ y)) • e := by
  unfold liftCol
  rw [star_sum, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    h, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  ring

section Transport
variable (g : U38.OrdinaryGroup s R L Y T e z)
include g

private theorem row_support (i) :
    P_A s R T z * rows s R T z i = rows s R T z i := by
  have w := g.realization
  have hu := w.pieceR.proj
  have hl := w.pieceL.proj
  have h := w.orthogonal
  cases i with
  | inl i =>
    have hf : s.R_z R T z * rows s R T z (.inl i) = rows s R T z (.inl i) :=
      w.upper.fix _
    rw [P_A,U38.Pz,add_mul,hf,← hf,← mul_assoc,rev_prod hu hl h,zero_mul,add_zero]
  | inr i =>
    have hf : s.L_z R T z * rows s R T z (.inr i) = rows s R T z (.inr i) :=
      w.lower.fix _
    rw [P_A,U38.Pz,add_mul,hf,← hf,← mul_assoc,h,zero_mul,zero_add]

theorem lift_support (x) : P_A s R T z * liftCol s R T z x = liftCol s R T z x := by
  simp only [liftCol, Finset.mul_sum, mul_smul_comm, row_support s g]

private theorem rows_cross (i j) :
    star (s.upperCols R T z i) * s.lowerCols R T z j = 0 := by
  have w := g.realization
  have hr : star (s.upperCols R T z i) * s.R_z R T z = star (s.upperCols R T z i) := by
    simpa only [star_mul, ScalarModel.R_z, w.upper.projection.sa] using
      congrArg star (w.upper.fix i)
  have hl : s.L_z R T z * s.lowerCols R T z j = s.lowerCols R T z j := w.lower.fix j
  rw [← hr, ← hl, mul_assoc, ← mul_assoc (s.R_z R T z), w.orthogonal, zero_mul, mul_zero]

theorem lift_gram (x y) :
    star (liftCol s R T z x) * liftCol s R T z y = (x ⬝ᵥ y) • e := by
  have base : ∀ i j, star (rows s R T z i) * (1:M) * rows s R T z j =
      (1 : Matrix Id6 Id6 ℝ) i j • e := by
    rintro (i|i) (j|j)
    · simp [rows, g.realization.upper.gram, Matrix.one_apply, apply_ite (· • e)]
    · simp [rows, rows_cross s g, Matrix.one_apply]
    · have h := congrArg star (rows_cross s g (σ s j) (σ s i))
      simpa [rows,Matrix.one_apply,star_mul] using h
    · simp [rows, g.realization.lower.gram, Matrix.one_apply, apply_ite (· • e)]
  simpa only [mul_one, Matrix.one_mulVec] using move_pair s 1 base x y

theorem lift_Y (x y) :
    star (liftCol s R T z x) * Y * liftCol s R T z y = (x ⬝ᵥ (X_scalar s *ᵥ y)) • e := by
  apply move_pair
  rintro (i|i) (j|j)
  · simpa [rows,X_scalar,U07.coords] using congrFun (congrFun g.upperUpper (σ s i)) (σ s j)
  · simpa [rows,X_scalar,U07.coords,Matrix.diagonal_apply,δ,apply_ite (· • e)] using
      congrFun (congrFun g.upperLower (σ s i)) (σ s j)
  · simpa [rows,X_scalar,U07.coords,Matrix.diagonal_apply,δ,apply_ite (· • e)] using
      congrFun (congrFun g.lowerUpper (σ s i)) (σ s j)
  · simpa [rows,X_scalar,U07.coords] using congrFun (congrFun g.lowerLower (σ s i)) (σ s j)

theorem six_gram (i j) :
    star (liftCol s R T z (sixVec s i)) * liftCol s R T z (sixVec s j) =
      if i = j then e else 0 := by
  rw [lift_gram s g, (six_basis s).gram]
  split <;> simp

theorem frame4 : U07.ColFrame e (cols4 s R T z) := by
  apply U07.ColFrame.of_gram g.realization.upper.proj
  intro i j
  rw [cols4, cols4, lift_gram s g, cols_gram]
  split <;> simp

theorem coords4 : U07.coords (cols4 s R T z) (cols4 s R T z) Y =
    Matrix.diagonal (fun i => ev s i • e) := by
  ext i j
  rw [U07.coords, Matrix.of_apply, cols4, cols4, lift_Y s g, X_diag, Matrix.diagonal_apply]
  split <;> simp

theorem boundary_pair (j) :
    star (b_A s R T z) * Y * sPos s R T z j = c s j • e ∧
    star (b_A s R T z) * Y * sNeg s R T z j = c s j • e := by
  simp only [b_A, sPos, sNeg, lift_Y s g, (X_boundary s j).1, (X_boundary s j).2, and_self]

end Transport


private theorem singlePiece {p x : M} (hp : Projection p) (he : Projection e)
    (hf : p*x = x) (h : star x * x = e) : Piece (x * star x) p := by
  have w : U07.ColFrame e (fun _ : Fin 1 => x) :=
    U07.ColFrame.of_gram he (by intro i j; rw [if_pos (Subsingleton.elim i j)]; exact h)
  simpa [U07.frameProj] using frame_piece w hp (fun _ => hf)

private theorem sumPiece {p q A : M} (hp : Piece p A) (hq : Piece q A)
    (h : p*q = 0) : Piece (p+q) A :=
  ⟨merge_proj hp.proj hq.proj h, by rw [add_mul,hp.right,hq.right],
    by rw [mul_add,hp.left,hq.left]⟩

private theorem reverseY {p q : M} (hp : Projection p) (hq : Projection q)
    (hy : star Y = Y) (h : p * Y * q = 0) : q * Y * p = 0 := by
  simpa only [star_mul, hp.sa, hq.sa, hy, star_zero, ← mul_assoc] using congrArg star h

private theorem rowZero {x y : M} (h : star x * y = 0) : x * star x * (y * star y) = 0 := by
  rw [← mul_assoc, mul_assoc x, h, mul_zero, zero_mul]

private theorem rowFrameZero {x : M} {w : Fin 4 → M} (h : ∀ i, star x * w i = 0) :
    x * star x * U07.frameProj w = 0 := by
  rw [mul_assoc, mul_frame_zero h, mul_zero]

variable [WStarAlgebra M] (F : II1 M) {r : ℝ}

/-- The six transported columns and their range projections. All column expressions
are functions of the original ordinary group, with no further choices. -/
structure AuxThreePairs (R L Y old ext : M) (r : ℝ) (e z : M) : Prop where
  source : Projection e
  traceSource : F.tr e = 3*r
  input : Input a R L (L*Y*R) e z
  group : U38.OrdinaryGroup s R L Y (L*Y*R) e z
  piece : Piece (P_A s R (L*Y*R) z) (R+L)
  boundary : B_A s R (L*Y*R) z = U38.B s R (L*Y*R) z
  bIso : star (b_A s R (L*Y*R) z) * b_A s R (L*Y*R) z = e
  nIso : star (n_A s R (L*Y*R) z) * n_A s R (L*Y*R) z = e
  bPiece : Piece (B_A s R (L*Y*R) z) (P_A s R (L*Y*R) z)
  nPiece : Piece (N_A s R (L*Y*R) z) (P_A s R (L*Y*R) z)
  sPiece : Piece (S_A s R (L*Y*R) z) (P_A s R (L*Y*R) z)
  bn : B_A s R (L*Y*R) z * N_A s R (L*Y*R) z = 0
  bs : B_A s R (L*Y*R) z * S_A s R (L*Y*R) z = 0
  ns : N_A s R (L*Y*R) z * S_A s R (L*Y*R) z = 0
  decomp : P_A s R (L*Y*R) z =
    B_A s R (L*Y*R) z + N_A s R (L*Y*R) z + S_A s R (L*Y*R) z
  traceB : F.tr (B_A s R (L*Y*R) z) = 3*r
  traceN : F.tr (N_A s R (L*Y*R) z) = 3*r
  traceS : F.tr (S_A s R (L*Y*R) z) = 12*r
  traceP : F.tr (P_A s R (L*Y*R) z) = 18*r
  frame : U07.ColFrame e (cols4 s R (L*Y*R) z)
  diag : U07.coords (cols4 s R (L*Y*R) z) (cols4 s R (L*Y*R) z) Y =
    Matrix.diagonal (fun i => ev s i • e)
  kernel : comp (N_A s R (L*Y*R) z) Y = 0
  nYs : N_A s R (L*Y*R) z * Y * S_A s R (L*Y*R) z = 0
  sYn : S_A s R (L*Y*R) z * Y * N_A s R (L*Y*R) z = 0
  coupling : ∀ j, star (b_A s R (L*Y*R) z) * Y * sPos s R (L*Y*R) z j = c s j • e ∧
    star (b_A s R (L*Y*R) z) * Y * sNeg s R (L*Y*R) z j = c s j • e
  extP : ext * P_A s R (L*Y*R) z = 0
  oldP : old * P_A s R (L*Y*R) z = 0
  pYold : P_A s R (L*Y*R) z * Y * old = 0
  oldYp : old * Y * P_A s R (L*Y*R) z = 0
  exit : (R+L-P_A s R (L*Y*R) z) * Y *
    (N_A s R (L*Y*R) z + S_A s R (L*Y*R) z) = 0

theorem ofOrdinary (hy : star Y = Y) (te : F.tr e = 3*r)
    (h : Input a R L (L*Y*R) e z) (g : U38.OrdinaryGroup s R L Y (L*Y*R) e z)
    (hext : ext * P_A s R (L*Y*R) z = 0) (ho : old * P_A s R (L*Y*R) z = 0)
    (hyo : P_A s R (L*Y*R) z * Y * old = 0) (hoy : old * Y * P_A s R (L*Y*R) z = 0) :
    AuxThreePairs s F R L Y old ext r e z := by
  let T := L*Y*R
  let B := B_A s R T z
  let N := N_A s R T z
  let S := S_A s R T z
  let P := P_A s R T z
  have bi : star (b_A s R T z) * b_A s R T z = e := by
    rw [boundary_col]; exact g.realization.boundaryIso
  have ni : star (n_A s R T z) * n_A s R T z = e :=
    six_gram s g (some none) (some none)
  have bp : Piece B P := singlePiece g.piece.proj h.proj (lift_support s g _) bi
  have np : Piece N P := singlePiece g.piece.proj h.proj (lift_support s g _) ni
  have fr := frame4 s g
  have sp : Piece S P := frame_piece fr g.piece.proj (fun _ => lift_support s g _)
  have bn : B*N = 0 := rowZero (show star (b_A s R T z) * n_A s R T z = 0 from
    six_gram s g none (some none))
  have bs : B*S = 0 := rowFrameZero (x := b_A s R T z) (w := cols4 s R T z)
    (fun i => six_gram s g none (some (some i)))
  have ns : N*S = 0 := rowFrameZero (x := n_A s R T z) (w := cols4 s R T z)
    (fun i => six_gram s g (some none) (some (some i)))
  have tb : F.tr B = 3*r := (F.traceFacts.cyclic _ _).trans ((congrArg F.tr bi).trans te)
  have tn : F.tr N = 3*r := (F.traceFacts.cyclic _ _).trans ((congrArg F.tr ni).trans te)
  have ts : F.tr S = 12*r := by
    change F.tr (U07.frameProj _) = _
    rw [fr.tr_frameProj F,te]
    norm_num
    ring
  have tp : F.tr P = 18*r := by
    obtain ⟨tr,tl,_⟩ := g.realization.traces F
    unfold P P_A U38.Pz T
    rw [map_add,tr,tl,te]
    push_cast
    ring
  have total := sumPiece (sumPiece bp np bn) sp (by rw [add_mul,bs,ns,add_zero])
  have decomp : P = B+N+S := (F.piece_eq total g.piece.proj
    (by rw [map_add,map_add,tb,tn,ts,tp]; ring)).symm
  have nn : star (n_A s R T z) * Y * n_A s R T z = 0 := by
    unfold n_A T
    rw [lift_Y s g,X_NN,zero_smul]
  have ny : N*Y*S = 0 := by
    apply mul_frame_zero
    intro i
    change n_A s R T z * star (n_A s R T z) * Y * cols4 s R T z i = 0
    rw [mul_assoc, mul_assoc, ← mul_assoc (star _)]
    unfold n_A cols4 T
    rw [lift_Y s g,X_N_cols,zero_smul,mul_zero]
  refine ⟨h.proj,te,h,g,g.piece,boundary_proj s _ _ _,bi,ni,bp,np,sp,bn,bs,ns,decomp,
    tb,tn,ts,tp,fr,coords4 s g,?_,ny,reverseY np.proj sp.proj hy ny,boundary_pair s g,
    hext,ho,hyo,hoy,?_⟩
  · change n_A s R T z * star (n_A s R T z) * Y *
      (n_A s R T z * star (n_A s R T z)) = 0
    rw [← mul_assoc, mul_assoc (n_A s R T z), mul_assoc (n_A s R T z),
      nn,mul_zero,zero_mul]
  · have out : (R+L-P)*Y*P = (R+L-P)*Y*B := by
      unfold B
      rw [boundary_proj]
      exact g.boundary
    change (R+L-P)*Y*(N+S) = 0
    rw [show N+S = P-B by rw [decomp]; abel, mul_sub, out, sub_self]


omit [WStarAlgebra M] in
private theorem subRight {p q X : M} (h : Piece q p) (k : X*p=0) : X*q=0 := by
  rw [← h.left, ← mul_assoc,k,zero_mul]

omit [WStarAlgebra M] in
private theorem subLeft {p q X : M} (h : Piece q p) (k : p*X=0) : q*X=0 := by
  rw [← h.right, mul_assoc,k,mul_zero]

omit [WStarAlgebra M] in
private theorem subY {p q X : M} (h : Piece q p) (k : p*Y*X=0) : q*Y*X=0 := by
  rw [mul_assoc] at k ⊢
  exact subLeft h k

namespace AuxThreePairs
variable {F s} (A : AuxThreePairs s F R L Y old ext r e z)
include A

theorem boundaryZero : star (b_A s R (L*Y*R) z) * Y * b_A s R (L*Y*R) z = 0 := by
  rw [b_A,lift_Y s A.group,X_BB,zero_smul]

theorem traceRow (i) :
    F.tr (cols4 s R (L*Y*R) z i * star (cols4 s R (L*Y*R) z i)) = 3*r :=
  (A.frame.tr_row F i).trans A.traceSource

theorem diagEntry (i j) :
    star (cols4 s R (L*Y*R) z i) * Y * cols4 s R (L*Y*R) z j =
    if i = j then ev s i • e else 0 :=
  (congrFun (congrFun A.diag i) j).trans (Matrix.diagonal_apply _ _ _)

theorem cross {i j} (h : i ≠ j) :
    star (cols4 s R (L*Y*R) z i) * Y * cols4 s R (L*Y*R) z j = 0 := by
  rw [A.diagEntry, if_neg h]

theorem signedDiag (j) :
    star (sPos s R (L*Y*R) z j) * Y * sPos s R (L*Y*R) z j = lam s j • e ∧
    star (sNeg s R (L*Y*R) z j) * Y * sNeg s R (L*Y*R) z j = (-lam s j) • e := by
  have d (i) := (A.diagEntry i i).trans (if_pos rfl)
  fin_cases j
  · exact ⟨d 2,d 1⟩
  · exact ⟨d 3,d 0⟩

theorem coupling_sum (wPos wNeg : Fin 2 → M)
    (hp : ∀ j, InCorner e (wPos j)) (hn : ∀ j, InCorner e (wNeg j)) :
    star (b_A s R (L*Y*R) z) * Y *
      (∑ j, (sPos s R (L*Y*R) z j * wPos j + sNeg s R (L*Y*R) z j * wNeg j)) =
    ∑ j, c s j • (wPos j + wNeg j) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add, ← mul_assoc _ (sPos ..), ← mul_assoc _ (sNeg ..),
    (A.coupling j).1, (A.coupling j).2, smul_mul_assoc, smul_mul_assoc,
    (hp j).1, (hn j).1, smul_add]

theorem outside :
    let O := R + L - old - P_A s R (L*Y*R) z
    O * Y * N_A s R (L*Y*R) z = 0 ∧ O * Y * S_A s R (L*Y*R) z = 0 ∧
    O * Y * (N_A s R (L*Y*R) z + S_A s R (L*Y*R) z) = 0 := by
  let N := N_A s R (L*Y*R) z
  let S := S_A s R (L*Y*R) z
  let P := P_A s R (L*Y*R) z
  have out : (R+L-old-P)*Y*(N+S) = 0 := by
    rw [sub_right_comm, sub_mul, sub_mul, A.exit, subRight (sumPiece A.nPiece A.sPiece A.ns)
      A.oldYp, sub_zero]
  have hn : Piece N (N+S) := ⟨A.nPiece.proj,
    by rw [mul_add, A.nPiece.proj.sq, A.ns,add_zero],
    by rw [add_mul, A.nPiece.proj.sq,rev_prod A.nPiece.proj A.sPiece.proj A.ns,add_zero]⟩
  have hs : Piece S (N+S) := ⟨A.sPiece.proj,
    by rw [mul_add,rev_prod A.nPiece.proj A.sPiece.proj A.ns,A.sPiece.proj.sq,zero_add],
    by rw [add_mul,A.ns,A.sPiece.proj.sq,zero_add]⟩
  exact ⟨subRight hn out,subRight hs out,out⟩

/-- Orthogonality and direct sum need only Z ≤ old, even if Z mixes the two rows. -/
theorem oldSlice {Z : M} (hz : Piece Z old) :
    let P := P_A s R (L*Y*R) z
    let B := B_A s R (L*Y*R) z
    let N := N_A s R (L*Y*R) z
    let S := S_A s R (L*Y*R) z
    P*Z=0 ∧ S*Z=0 ∧ N*Z=0 ∧ B*Z=0 ∧
    S*Y*Z=0 ∧ Z*Y*S=0 ∧ N*Y*Z=0 ∧ Z*Y*N=0 ∧ B*Y*Z=0 ∧ Z*Y*B=0 ∧
    comp (S+Z) Y = comp S Y + comp Z Y := by
  have zp := subLeft hz A.oldP
  have pz := rev_prod hz.proj A.piece.proj zp
  have pyz := subRight hz A.pYold
  have zyp := subY hz A.oldYp
  have syz := subY A.sPiece pyz
  have zys := subRight A.sPiece zyp
  refine ⟨pz, subLeft A.sPiece pz, subLeft A.nPiece pz, subLeft A.bPiece pz,
    syz,zys,subY A.nPiece pyz,subRight A.nPiece zyp,subY A.bPiece pyz,
    subRight A.bPiece zyp,?_⟩
  simp only [comp, add_mul, mul_add, syz,zys,zero_add,add_zero]

theorem exitSlice {Z : M} (hz : Piece Z old) (hout : (R+L-old)*Y*Z = 0) :
    let O := R+L-old-P_A s R (L*Y*R) z
    let S := S_A s R (L*Y*R) z
    let N := N_A s R (L*Y*R) z
    O*Y*Z = 0 ∧ O*Y*(S+Z) = 0 ∧ N*Y*(S+Z) = 0 ∧
    ∀ U, Piece U (S+Z) → O*Y*U = 0 ∧ N*Y*U = 0 := by
  have pyz := subRight hz A.pYold
  have oz : (R+L-old-P_A s R (L*Y*R) z)*Y*Z = 0 := by
    rw [sub_mul,sub_mul,hout,pyz,sub_zero]
  have os := A.outside.2.1
  have nz := subY A.nPiece pyz
  have h := (mul_add _ _ Z).trans ((congrArg₂ (· + ·) os oz).trans (zero_add _))
  have k := (mul_add _ _ Z).trans ((congrArg₂ (· + ·) A.nYs nz).trans (zero_add _))
  exact ⟨oz,h,k,fun _ hu => ⟨subRight hu h,subRight hu k⟩⟩

theorem avoidJ {J Z : M} (hj : Piece J old) (h : J*Y*Z=0) :
    J*Y*(S_A s R (L*Y*R) z + Z) = 0 ∧
    ∀ U, Piece U (S_A s R (L*Y*R) z + Z) → J*Y*U=0 := by
  have k : J*Y*(S_A s R (L*Y*R) z + Z) = 0 := by
    rw [mul_add,subRight A.sPiece (subY hj A.oldYp),h,add_zero]
  exact ⟨k, fun _ hu => subRight hu k⟩

end AuxThreePairs


/-! §13.2. Six windows, one forbidden projection, and a common source of trace 3r. -/
abbrev SOp (R L Y : M) := star (L*Y*R) * (L*Y*R)

structure Windows (a : MomentData 3) (R L Y old ext : M) (r ε : ℝ) (W : Fin 6 → M) : Prop where
  right : Projection R
  left : Projection L
  sep : R*L = 0
  sa : star Y = Y
  red : (R+L)*Y = Y*(R+L)
  zeroL : comp L Y = 0
  contract : ‖SOp R L Y‖ ≤ 1
  oldProj : Projection old
  cover : Piece (F.ls (comp R Y)) old
  extProj : Projection ext
  pos : 0 < r
  window : ∀ i, Piece (W i) R
  disjoint : Pairwise fun i j => W i * W j = 0
  reducing : ∀ i, SOp R L Y * W i = W i * SOp R L Y
  narrow : ∀ i, ‖(SOp R L Y - a.d i ^ 2 • R) * W i‖ ≤ ε
  tolerance : U40.windowError 3 ε ≤ U40.tolEps a
  mass : ∀ i, 6 * (2 * F.tr old + F.tr ext) + 3*r < F.tr (W i)

/-- Witnesses retained for reuse with a prescribed source. -/
structure MomentWitness (a : MomentData 3) (R L Y old ext : M) (r : ℝ)
    (W : Fin 6 → M) (e z P : M) (d v coeff : Fin 6 → M) : Prop where
  forbidden : Projection P
  cost : F.tr P ≤ 2 * F.tr old + F.tr ext
  usable : ∀ i, Piece (d i) (W i) ∧ 3*r < F.tr (d i) ∧
    ∀ x, d i*x=x → U38.Powers 3 R (L*Y*R) P P x
  columns : ∀ i, star (v i)*v i = e ∧ v i*e = v i ∧ d i*v i = v i ∧ W i*v i = v i
  excluded : ∀ i x, U38.Powers 3 R (L*Y*R) P P (v i*x)
  corner : ∀ i, InCorner e (coeff i) ∧ star (coeff i) = coeff i
  sum : z = ∑ i, v i * coeff i
  input : Input a R L (L*Y*R) e z
  powers : U38.Powers 3 R (L*Y*R) P P z

variable {ε : ℝ} {W : Fin 6 → M}

private theorem cutColumn {d : M} (hd : Projection d) (he : Projection e)
    (ht : F.tr e < F.tr d) :
    ∃ v, star v * v = e ∧ v * e = v ∧ d * v = v := by
  obtain ⟨p,hp,tp⟩ := F.cuts hd (F.tr e) (F.traceFacts.nonneg he) ht.le
  obtain ⟨x,hx⟩ := F.equivOfTrace he hp.proj tp.symm
  exact ⟨x,hx.initial,hx.onSrc,by rw [← hx.onDst, ← mul_assoc,hp.left]⟩

/-- The first usable window supplies a source if needed. Every source of that trace
works with the same exclusions. This also records the exact moment solution. -/
theorem prepare (hp : IsAllPos a.w) (H : Windows F a R L Y old ext r ε W) :
    (∃ e, Projection e ∧ F.tr e = 3*r) ∧
    ∀ e, Projection e → F.tr e = 3*r →
      ∃ z P d v coeff, MomentWitness F a R L Y old ext r W e z P d v coeff ∧
        AuxThreePairs s F R L Y old ext r e z := by
  obtain ⟨P,hP,cost,win,finish⟩ :=
    U38.windowsThree F H.oldProj H.extProj H.sa H.red H.zeroL H.cover
  choose d hd using fun i => win (r := r) (H.window i) (H.mass i)
  constructor
  · obtain ⟨e,he,te⟩ := F.cuts (hd 0).1.proj (3*r) (by have := H.pos; positivity)
      (hd 0).2.1.le
    exact ⟨e,he.proj,te⟩
  intro e he te
  choose v hv using fun i => cutColumn F (hd i).1.proj he (te.trans_lt (hd i).2.1)
  have wv (i) : W i * v i = v i := by
    rw [← (hv i).2.2, ← mul_assoc, (hd i).1.left]
  have rv (i) : R * v i = v i := by
    rw [← wv i, ← mul_assoc, (H.window i).left]
  have avoid (i) (x : M) : U38.Powers 3 R (L*Y*R) P P (v i*x) :=
    ((hd i).2.2 _ (hv i).2.2).mul x
  have diag (i) (j : U40.Idx 3) :
      ‖star (v i) * spow R (SOp R L Y) j.val * v i - a.d i ^ (2*j.val) • e‖ ≤
        U40.tolEps a :=
    (U40.spow_approx_fin H.contract he (H.window i) (a.bounds i).1.le
      (a.bounds i).2.le (H.narrow i) (wv i) (hv i).1 j).trans H.tolerance
  have cross (i k) (hik : i ≠ k) (j : U40.Idx 3) :=
    U40.window_cross (H.window i) (H.reducing i).symm (H.disjoint hik) (wv i) (wv k) j.val
  have lt : L*(L*Y*R) = L*Y*R := by rw [← mul_assoc,← mul_assoc,H.left.sq]
  have tr : L*Y*R*R = L*Y*R := by rw [mul_assoc,H.right.sq]
  obtain ⟨coeff, sol⟩ := U40.solve_moments a hp H.right H.left H.sep lt tr he H.contract
    (mul_zero R) (zero_mul e) (by rw [norm_zero]; exact (U40.tolZc_pos a).le)
    v (fun i => ⟨rv i,(hv i).2.1,(hv i).1⟩) cross (fun _ _ => mul_zero _) diag
  let z := ∑ i, v i * coeff i
  have input : Input a R L (L*Y*R) e z := by
    simpa only [U40.assemble,zero_add] using sol.input
  have powers : U38.Powers 3 R (L*Y*R) P P z :=
    U38.Powers.sum Finset.univ (fun i _ => avoid i (coeff i))
  obtain ⟨g,extP,oldP,pYold,oldYp⟩ := finish powers s input
  exact ⟨z,P,d,v,coeff,
    ⟨hP,cost,hd,fun i => ⟨(hv i).1,(hv i).2.1,(hv i).2.2,wv i⟩,
      avoid,sol.coeff,rfl,input,powers⟩,
    ofOrdinary s F H.sa te input g extP oldP pYold oldYp⟩

theorem withSource (hp : IsAllPos a.w) (H : Windows F a R L Y old ext r ε W)
    (he : Projection e) (te : F.tr e = 3*r) :
    ∃ z, AuxThreePairs s F R L Y old ext r e z := by
  obtain ⟨z,_,_,_,_,_,h⟩ := (prepare s F hp H).2 e he te
  exact ⟨z,h⟩

theorem threePairs (hp : IsAllPos a.w) (H : Windows F a R L Y old ext r ε W) :
    ∃ e z, AuxThreePairs s F R L Y old ext r e z := by
  obtain ⟨⟨e,he,te⟩,build⟩ := prepare s F hp H
  obtain ⟨z,_,_,_,_,_,h⟩ := build e he te
  exact ⟨e,z,h⟩

theorem equalThreePairs (d : Fin 6 → ℝ) (hd : Function.Injective d)
    (hb : ∀ i, 0 < d i ∧ d i < 1)
    (H : Windows F (equalMomentData d hd hb) R L Y old ext r ε W) :
    ∃ e z, AuxThreePairs (model (equalMomentData d hd hb)) F R L Y old ext r e z :=
  threePairs _ F (equalPositive d hd hb) H


/-- Both the general positive-weight version and the canonical equal-weight instance.
The spectral conclusions are available before any window or mass is specified. -/
theorem result :
    (∀ (a : MomentData 3) (s : ScalarModel a), ScalarSpectrum s ∧
      (IsAllPos a.w → ∀ (R L Y old ext : M) (r ε : ℝ) (W : Fin 6 → M),
        Windows F a R L Y old ext r ε W → ∃ e z, AuxThreePairs s F R L Y old ext r e z)) ∧
    (∀ (d : Fin 6 → ℝ) (hd : Function.Injective d) (hb : ∀ i, 0 < d i ∧ d i < 1),
      let a := equalMomentData d hd hb
      IsAllPos a.w ∧ ScalarSpectrum (model a) ∧
      ∀ (R L Y old ext : M) (r ε : ℝ) (W : Fin 6 → M),
        Windows F a R L Y old ext r ε W →
          ∃ e z, AuxThreePairs (model a) F R L Y old ext r e z) := by
  constructor
  · intro a s
    exact ⟨scalarResult s,fun hp _ _ _ _ _ _ _ _ H => threePairs s F hp H⟩
  · intro d hd hb
    exact ⟨equalPositive d hd hb,scalarResult _,
      fun _ _ _ _ _ _ _ _ H => equalThreePairs F d hd hb H⟩

end
end Compression.Work.U46

