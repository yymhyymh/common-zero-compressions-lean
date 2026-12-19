import Mathlib.LinearAlgebra.Lagrange
import Approved
import Nodes.U08
import Nodes.U26

open Compression Compression.Book Compression.Library
open Finset
noncomputable section
namespace Compression.Work.U27
open U26
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {N D : ℕ} {t : ℝ}
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

/-! ### §8.4 逐位替换与实系数插值 -/

def replCube (a x r : Cube N) : Cube N := fun i => if r i then a i else x i

def F_repl (a : Cube N) (f : Cube N → E) (t : ℝ) (x : Cube N) : E :=
  wExpect (fun _ => t) (fun r => f (replCube a x r))

private theorem wExpect_scalar (p : Fin N → ℝ) (g : Cube N → ℝ) (c : E) :
    wExpect p (fun y => g y • c) = wExpectR p g • c := by
  simp only [wExpectR, wExpect, average, sum_smul, smul_smul, smul_eq_mul]

private theorem prod_mean (p : Fin N → ℝ) (S : Finset (Fin N)) (g : Fin N → Bool → ℝ) :
    wExpectR p (fun y => ∏ i ∈ S, g i (y i)) =
      ∏ i ∈ S, ((1 - p i) * g i false + p i * g i true) := by
  let r := fun (i : Fin N) (b : Bool) =>
    (if b then p i else 1 - p i) * (if i ∈ S then g i b else 1)
  calc
    _ = ∑ x : Cube N, ∏ i, r i (x i) := by
      simp only [wExpectR, wExpect, average, smul_eq_mul, weight, r, prod_mul_distrib,
        prod_ite_mem, univ_inter]
    _ = ∏ i, ∑ b, r i b := (Fintype.prod_sum (κ := fun _ => Bool) r).symm
    _ = ∏ i, if i ∈ S then (1 - p i) * g i false + p i * g i true else 1 := by
      refine prod_congr rfl fun i _ => ?_
      by_cases h : i ∈ S <;> simp [r, Fintype.sum_bool, h, add_comm]
    _ = _ := by rw [prod_ite_mem, univ_inter]

private theorem repl_sum {ι : Type*} (a : Cube N) (s : Finset ι) (g : ι → Cube N → E)
    (t : ℝ) (x : Cube N) :
    F_repl a (fun y => ∑ i ∈ s, g i y) t x = ∑ i ∈ s, F_repl a (g i) t x :=
  wExpect_sum _ _ (fun i r => g i (replCube a x r))

theorem F_repl_walsh (a : Cube N) (S : Finset (Fin N)) (c : E) (t : ℝ) (x : Cube N) :
    F_repl a (fun y => walsh S y • c) t x =
      (∏ i ∈ S, ((1 - t) * signAt x i + t * signAt a i)) • c := by
  rw [F_repl, wExpect_scalar]
  exact congrArg (· • c) (prod_mean (fun _ => t) S
    (fun i b => if (if b then a i else x i) then 1 else -1))

private theorem repl_fourier (a : Cube N) (f : Cube N → E) (t : ℝ) (x : Cube N) :
    F_repl a f t x = ∑ S : Finset (Fin N),
      (∏ i ∈ S, ((1 - t) * signAt x i + t * signAt a i)) • fourierCoeff f S := by
  conv_lhs => rw [funext (fourier_inversion f)]
  rw [repl_sum a univ (fun S y => walsh S y • fourierCoeff f S)]
  simp only [F_repl_walsh]

@[simp] theorem F_repl_zero (a : Cube N) (f : Cube N → E) (x : Cube N) :
    F_repl a f 0 x = f x := by
  rw [repl_fourier]
  simpa [walsh] using (fourier_inversion f x).symm

@[simp] theorem F_repl_one (a : Cube N) (f : Cube N → E) (x : Cube N) :
    F_repl a f 1 x = f a := by
  rw [repl_fourier]
  simpa [walsh] using (fourier_inversion f a).symm

theorem norm_F_repl_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Cube N) {f : Cube N → V} {M₀ : ℝ} (hf : ∀ y, ‖f y‖ ≤ M₀)
    (ht : 0 ≤ t) (hu : t ≤ 1) (x : Cube N) : ‖F_repl a f t x‖ ≤ M₀ := by
  have hw := weight_nonneg (p := fun _ : Fin N => t) (fun _ => ⟨ht, hu⟩)
  unfold F_repl wExpect average
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ r : Cube N, weight (fun _ => t) r * M₀ := by
      refine sum_le_sum fun r _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (hw r)]
      exact mul_le_mul_of_nonneg_left (hf _) (hw r)
    _ = M₀ := by rw [← sum_mul, sum_weight, one_mul]

section Interpolation
open Polynomial

def walshReplPoly (a x : Cube N) (S : Finset (Fin N)) : ℝ[X] :=
  ∏ i ∈ S, (C (signAt x i) * (1 - X) + C (signAt a i) * X)

theorem walshReplPoly_degree (a x : Cube N) (S : Finset (Fin N)) :
    (walshReplPoly a x S).natDegree ≤ S.card := by
  refine (natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ S, 1 := by
      refine sum_le_sum fun i _ => (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_C, zero_add]
        exact (natDegree_sub_le _ _).trans (by simp)
      · exact natDegree_mul_le.trans (by simp)
    _ = _ := by simp

theorem walshReplPoly_eval (a x : Cube N) (S : Finset (Fin N)) (t : ℝ) :
    (walshReplPoly a x S).eval t =
      ∏ i ∈ S, ((1 - t) * signAt x i + t * signAt a i) := by
  rw [walshReplPoly, eval_prod]
  refine prod_congr rfl fun i _ => ?_
  simp only [eval_add, eval_mul, eval_C, eval_sub, eval_one, eval_X]
  ring

def coeffB (D : ℕ) (a : Cube N) (f : Cube N → E) (j : Fin (D + 1)) (x : Cube N) : E :=
  ∑ S : Finset (Fin N) with S.card ≤ D, (walshReplPoly a x S).coeff j.val • fourierCoeff f S

private theorem repl_poly (a : Cube N) {f : Cube N → E} (hf : HasDegreeLe f D)
    (t : ℝ) (x : Cube N) :
    F_repl a f t x = ∑ S : Finset (Fin N) with S.card ≤ D,
      (walshReplPoly a x S).eval t • fourierCoeff f S := by
  simp only [repl_fourier, walshReplPoly_eval]
  symm
  apply sum_subset (filter_subset _ _)
  intro S hS hn
  rw [hf S (lt_of_not_ge fun hl => hn (mem_filter.mpr ⟨hS, hl⟩)), smul_zero]

/-- (8.2) 对所有实数 t 成立，只有标量多项式使用环运算。 -/
theorem F_repl_expansion (a : Cube N) {f : Cube N → E} (hf : HasDegreeLe f D)
    (t : ℝ) (x : Cube N) :
    F_repl a f t x = ∑ j : Fin (D + 1), t ^ j.val • coeffB D a f j x := by
  rw [repl_poly a hf]
  simp only [coeffB, Finset.smul_sum, smul_smul]
  rw [sum_comm (s := (univ : Finset (Fin (D + 1))))]
  refine sum_congr rfl fun S hs => ?_
  have h := (walshReplPoly_degree a x S).trans (mem_filter.mp hs).2
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le h), ← Fin.sum_univ_eq_sum_range, sum_smul]
  exact sum_congr rfl fun j _ => by rw [mul_comm]

theorem coeffB_zero (a : Cube N) {f : Cube N → E} (hf : HasDegreeLe f D) (x : Cube N) :
    coeffB D a f ⟨0, Nat.succ_pos D⟩ x = f x := by
  have h := F_repl_expansion a hf 0 x
  rw [F_repl_zero, Fin.sum_univ_succ] at h
  simpa using h.symm

def interpNode (D : ℕ) (k : Fin (D + 1)) : ℝ := (k.val : ℝ) / D

private theorem node_mem (k : Fin (D + 1)) :
    0 ≤ interpNode D k ∧ interpNode D k ≤ 1 := by
  unfold interpNode
  by_cases h : D = 0
  · simp [h]
  exact ⟨by positivity, (div_le_one (by positivity : (0 : ℝ) < D)).mpr
    (Nat.cast_le.mpr (Nat.le_of_lt_succ k.isLt))⟩

private theorem node_inj (D : ℕ) : Function.Injective (interpNode D) := by
  intro j k h
  by_cases hd : D = 0
  · subst D
    exact Fin.ext (by omega)
  apply Fin.ext
  exact Nat.cast_injective (R := ℝ) ((div_left_inj' (by positivity : (D : ℝ) ≠ 0)).mp h)

def interpWeight (D : ℕ) (j k : Fin (D + 1)) : ℝ :=
  (Lagrange.basis univ (interpNode D) k).coeff j.val

theorem interp_coeff (P : ℝ[X]) (h : P.natDegree ≤ D) (j : Fin (D + 1)) :
    P.coeff j.val = ∑ k, interpWeight D j k * P.eval (interpNode D k) := by
  have hdeg : P.degree < ((univ : Finset (Fin (D + 1))).card : WithBot ℕ) := by
    rw [card_univ, Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le h)
  have e := Lagrange.eq_interpolate (node_inj D).injOn hdeg
  conv_lhs => rw [e]
  simp only [Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul, interpWeight]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem coeffB_interp (a : Cube N) {f : Cube N → E} (hf : HasDegreeLe f D)
    (j : Fin (D + 1)) (x : Cube N) :
    coeffB D a f j x = ∑ k, interpWeight D j k • F_repl a f (interpNode D k) x := by
  simp only [repl_poly a hf, Finset.smul_sum, smul_smul, coeffB]
  rw [sum_comm (s := (univ : Finset (Fin (D + 1))))]
  refine sum_congr rfl fun S hs => ?_
  rw [interp_coeff _ ((walshReplPoly_degree a x S).trans (mem_filter.mp hs).2), sum_smul]

def interpConst (D : ℕ) : ℝ :=
  if D = 0 then 1 else 1 + ∑ j, ∑ k, |interpWeight D j k|

theorem one_le_interpConst (D : ℕ) : 1 ≤ interpConst D := by
  unfold interpConst
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)

theorem coeffB_norm_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (a : Cube N) {f : Cube N → V} {M₀ : ℝ} (hM : 0 ≤ M₀) (hf : HasDegreeLe f D)
    (hb : ∀ y, ‖f y‖ ≤ M₀) (j : Fin (D + 1)) (x : Cube N) :
    ‖coeffB D a f j x‖ ≤ interpConst D * M₀ := by
  by_cases hd : D = 0
  · subst D
    rw [show j = ⟨0, Nat.succ_pos 0⟩ from Fin.ext (by simp), coeffB_zero a hf, interpConst, if_pos rfl,
      one_mul]
    exact hb x
  rw [coeffB_interp a hf]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ k, |interpWeight D j k| * M₀ := by
      refine sum_le_sum fun k _ => ?_
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left
        (norm_F_repl_le a hb (node_mem k).1 (node_mem k).2 x) (abs_nonneg _)
    _ ≤ _ := by
      rw [← sum_mul, interpConst, if_neg hd]
      exact mul_le_mul_of_nonneg_right
        ((single_le_sum (f := fun j => ∑ k, |interpWeight D j k|)
          (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ j)).trans
            (le_add_of_nonneg_left zero_le_one)) hM

end Interpolation

/-! ### §8.5 有偏乘积权 -/

def biasProb (a : Cube N) (t : ℝ) (i : Fin N) : ℝ := (1 + t * signAt a i) / 2

theorem biasProb_mem (a : Cube N) (ht : 0 ≤ t) (hu : t ≤ 1) (i : Fin N) :
    0 ≤ biasProb a t i ∧ biasProb a t i ≤ 1 := by
  cases h : a i <;> simp [biasProb, signAt, h] <;> constructor <;> linarith

private theorem mean_repl_walsh (a : Cube N) (t : ℝ) (S : Finset (Fin N)) :
    expectR (fun x => ∏ i ∈ S, ((1 - t) * signAt x i + t * signAt a i)) =
      wExpectR (biasProb a t) (walsh S) := by
  rw [wExpect_walsh, expectR, ← wExpect_half]
  refine (prod_mean (fun _ => (2 : ℝ)⁻¹) S
    (fun i b => (1 - t) * (if b then 1 else -1) + t * signAt a i)).trans ?_
  refine prod_congr rfl fun i _ => ?_
  simp [biasProb]
  ring

theorem expect_F_repl (a : Cube N) (f : Cube N → E) (t : ℝ) :
    expect (fun x => F_repl a f t x) = wExpect (biasProb a t) f := by
  conv_rhs => rw [funext (fourier_inversion f)]
  simp only [repl_fourier]
  rw [expect_sum univ (fun S x =>
        (∏ i ∈ S, ((1 - t) * signAt x i + t * signAt a i)) • fourierCoeff f S),
      wExpect_sum _ univ (fun S y => walsh S y • fourierCoeff f S)]
  simp only [expect_smul_const, mean_repl_walsh, wExpect_scalar]

def biasedVar (a : Cube N) (t : ℝ) (i : Fin N) (y : Cube N) : ℝ :=
  (signAt y i - t * signAt a i) / √(1 - t ^ 2)

def biasedProd (a : Cube N) (t : ℝ) (S : Finset (Fin N)) (y : Cube N) : ℝ :=
  ∏ i ∈ S, biasedVar a t i y

def biasedCoeff (a : Cube N) (t : ℝ) (f : Cube N → E) (S : Finset (Fin N)) : E :=
  wExpect (biasProb a t) (fun y => biasedProd a t S y • f y)

private theorem var_pos (ht : |t| < 1) : 0 < 1 - t ^ 2 := by
  obtain ⟨h, h'⟩ := abs_lt.mp ht
  nlinarith [mul_pos (sub_pos.mpr h') (show 0 < 1 + t by linarith)]

private def bitVar (a : Cube N) (t : ℝ) (i : Fin N) (b : Bool) : ℝ :=
  ((if b then 1 else -1) - t * signAt a i) / √(1 - t ^ 2)

private theorem centered (a : Cube N) (t : ℝ) (i : Fin N) :
    (1 - biasProb a t i) * bitVar a t i false +
      biasProb a t i * bitVar a t i true = 0 := by
  simp [bitVar, biasProb]
  ring

private theorem unit_var (a : Cube N) (ht : |t| < 1) (i : Fin N) :
    (1 - biasProb a t i) * (bitVar a t i false * bitVar a t i false) +
      biasProb a t i * (bitVar a t i true * bitVar a t i true) = 1 := by
  simp only [bitVar, Bool.false_eq_true, if_false, if_true, ← sq, div_pow,
    Real.sq_sqrt (var_pos ht).le]
  have h := (var_pos ht).ne'
  cases he : a i <;> simp [biasProb, signAt, he] <;> field_simp <;> ring

/-- 两个乘积可以涉及不同的坐标集。缺少的因子补 1。 -/
private theorem pair_mean (p : Fin N → ℝ) (S T : Finset (Fin N))
    (g h : Fin N → Bool → ℝ) :
    wExpectR p (fun y => (∏ i ∈ S, g i (y i)) * ∏ i ∈ T, h i (y i)) =
    ∏ i, ((1 - p i) * ((if i ∈ S then g i false else 1) * (if i ∈ T then h i false else 1)) +
      p i * ((if i ∈ S then g i true else 1) * (if i ∈ T then h i true else 1))) := by
  simpa only [prod_mul_distrib, prod_ite_mem, univ_inter] using
    prod_mean p univ (fun i b => (if i ∈ S then g i b else 1) * (if i ∈ T then h i b else 1))

theorem biased_orthonormal (a : Cube N) (ht : |t| < 1) (S T : Finset (Fin N)) :
    wExpectR (biasProb a t) (fun y => biasedProd a t S y * biasedProd a t T y) =
      if S = T then 1 else 0 := by
  refine (pair_mean (biasProb a t) S T (bitVar a t) (bitVar a t)).trans ?_
  split
  · next he =>
      subst T
      refine prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ S
      · simpa only [if_pos hi] using unit_var a ht i
      · simp [hi]
  · next he =>
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
        by_contra! hn
        exact he (Finset.ext hn)
      apply prod_eq_zero (mem_univ i)
      by_cases hs : i ∈ S
      · have hT : i ∉ T := fun hm => hi (iff_of_true hs hm)
        simpa only [if_pos hs, if_neg hT, mul_one] using centered a t i
      · have hT : i ∈ T := by by_contra hn; exact hi (iff_of_false hs hn)
        simpa only [if_neg hs, if_pos hT, one_mul] using centered a t i

private theorem kernel_bit (a : Cube N) (ht : |t| < 1) (x y : Cube N) (i : Fin N) :
    (if y i then biasProb a t i else 1 - biasProb a t i) *
      (1 + biasedVar a t i x * biasedVar a t i y) = if x i = y i then 1 else 0 := by
  rw [biasedVar, biasedVar, div_mul_div_comm, Real.mul_self_sqrt (var_pos ht).le]
  have hn := (var_pos ht).ne'
  cases hx : x i <;> cases hy : y i <;> cases ha : a i <;>
    simp [biasProb, signAt, hx, hy, ha] <;> field_simp <;> ring_nf <;> simp

private theorem kernel (a : Cube N) (ht : |t| < 1) (x y : Cube N) :
    weight (biasProb a t) y * (∑ S : Finset (Fin N), biasedProd a t S x * biasedProd a t S y) =
      if x = y then 1 else 0 := by
  have h := prod_one_add (f := fun i => biasedVar a t i x * biasedVar a t i y) univ
  rw [powerset_univ] at h
  simp only [biasedProd, ← prod_mul_distrib]
  rw [← h, weight, ← prod_mul_distrib]
  simp only [kernel_bit a ht]
  split
  · next he => subst y; simp
  · next he =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp he
      exact prod_eq_zero (mem_univ i) (if_neg hi)

theorem biased_inversion (a : Cube N) (ht : |t| < 1) (f : Cube N → E) (x : Cube N) :
    f x = ∑ S : Finset (Fin N), biasedProd a t S x • biasedCoeff a t f S := by
  have h (S) : biasedProd a t S x • biasedCoeff a t f S =
      wExpect (biasProb a t) (fun y => (biasedProd a t S x * biasedProd a t S y) • f y) := by
    simp only [biasedCoeff, mul_smul, wExpect_smul]
  simp only [h]
  rw [← wExpect_sum _ univ (fun S y => (biasedProd a t S x * biasedProd a t S y) • f y)]
  simp only [← sum_smul, wExpect, average, smul_smul, kernel a ht, ite_smul,
    one_smul, zero_smul, sum_ite_eq, mem_univ, if_true]

private theorem mixed_zero (a : Cube N) (t : ℝ) {S T : Finset (Fin N)} (h : ¬ S ⊆ T) :
    wExpectR (biasProb a t) (fun y => biasedProd a t S y * walsh T y) = 0 := by
  refine (pair_mean (biasProb a t) S T (bitVar a t) (fun _ b => if b then 1 else -1)).trans ?_
  obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp h
  apply prod_eq_zero (mem_univ i)
  simpa only [if_pos hi, if_neg hn, mul_one] using centered a t i

theorem biasedCoeff_zero (a : Cube N) (t : ℝ) {f : Cube N → E} (hf : HasDegreeLe f D)
    (S : Finset (Fin N)) (hs : D < S.card) : biasedCoeff a t f S = 0 := by
  obtain ⟨c, hc⟩ := (hasDegreeLe_iff f D).mp hf
  simp only [biasedCoeff, hc, Finset.smul_sum, smul_smul]
  rw [wExpect_sum _ _ (fun T y => (biasedProd a t S y * walsh T y) • c T)]
  refine sum_eq_zero fun T hT => ?_
  have hn : ¬ S ⊆ T := fun h => (not_le_of_gt hs)
    ((card_le_card h).trans (mem_filter.mp hT).2)
  rw [wExpect_scalar, mixed_zero a t hn, zero_smul]

/-- 在有限指标集上保持 star 和乘法的次序，供有偏基及删去一位后的基共用。 -/
private theorem orthogonal_energy {ι : Type*} [DecidableEq ι] (p : Fin N → ℝ)
    (s : Finset ι) (u : ι → Cube N → ℝ) (c : ι → M)
    (ho : ∀ i ∈ s, ∀ j ∈ s, wExpectR p (fun y => u i y * u j y) =
      if i = j then 1 else 0) :
    wExpectR p (fun y => F.n2sq (∑ i ∈ s, u i y • c i)) = ∑ i ∈ s, F.n2sq (c i) := by
  let g := fun y => ∑ i ∈ s, u i y • c i
  have hc (i) (hi : i ∈ s) : wExpect p (fun y => u i y • g y) = c i := by
    simp only [g, Finset.smul_sum, smul_smul]
    rw [wExpect_sum p s (fun j y => (u i y * u j y) • c j)]
    refine (sum_congr rfl (g := fun j => if i = j then c j else 0) fun j hj => ?_).trans
      (by rw [sum_ite_eq, if_pos hi])
    rw [wExpect_scalar, ho i hi j hj, ite_smul, one_smul, zero_smul]
  have he (y) : star (g y) * g y = ∑ i ∈ s, star (c i) * (u i y • g y) := by
    conv_lhs => lhs; rw [show g y = ∑ i ∈ s, u i y • c i from rfl]
    simp only [star_sum, star_smul, star_trivial, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
  have e : wExpect p (fun y => star (g y) * g y) = ∑ i ∈ s, star (c i) * c i := by
    simp only [he]
    rw [wExpect_sum p s (fun i y => star (c i) * (u i y • g y))]
    refine sum_congr rfl fun i hi => ?_
    conv_rhs => rhs; rw [← hc i hi]
    simp only [wExpect, average, mul_smul_comm, Finset.mul_sum]
  simpa only [g, wExpectR, wExpect, average, II1.n2sq, map_sum, map_smul] using congrArg F.tr e

theorem biased_parseval (a : Cube N) (ht : |t| < 1) (f : Cube N → M) :
    wExpectR (biasProb a t) (fun y => F.n2sq (f y)) =
      ∑ S, F.n2sq (biasedCoeff a t f S) := by
  conv_lhs => arg 2; ext y; rw [biased_inversion a ht f y]
  exact orthogonal_energy F _ _ _ _ fun S _ T _ => biased_orthonormal a ht S T

private theorem sqrt_ratio (ht : |t| < 1) :
    √((1 - t) / (1 + t)) = (1 - t) / √(1 - t ^ 2) := by
  obtain ⟨hl, hu⟩ := abs_lt.mp ht
  have hm : 0 < 1 - t := by linarith
  have hp : 0 < 1 + t := by linarith
  rw [show 1 - t ^ 2 = (1 - t) * (1 + t) by ring,
    Real.sqrt_mul hm.le, Real.sqrt_div hm.le]
  have hs := Real.sqrt_pos.mpr hm
  have hs' := Real.sqrt_pos.mpr hp
  field_simp
  nlinarith [Real.sq_sqrt hm.le]

private theorem repl_var (a x : Cube N) (ht : |t| < 1) (i : Fin N) :
    (1 - t) * biasedVar a t i x + t * biasedVar a t i a =
      √((1 - t) / (1 + t)) * signAt x i := by
  rw [sqrt_ratio ht, biasedVar, biasedVar]
  ring

theorem F_repl_biasedProd (a : Cube N) (ht : |t| < 1) (S : Finset (Fin N)) (c : E)
    (x : Cube N) :
    F_repl a (fun y => biasedProd a t S y • c) t x =
      (√((1 - t) / (1 + t)) ^ S.card * walsh S x) • c := by
  rw [F_repl, wExpect_scalar]
  apply congrArg (· • c)
  refine (prod_mean (fun _ => t) S (fun i b => bitVar a t i (if b then a i else x i))).trans ?_
  change (∏ i ∈ S, ((1 - t) * biasedVar a t i x + t * biasedVar a t i a)) = _
  simp only [repl_var a x ht, prod_mul_distrib, prod_const, walsh]

theorem F_repl_biased (a : Cube N) (ht : |t| < 1) (f : Cube N → E) (x : Cube N) :
    F_repl a f t x = ∑ S : Finset (Fin N),
      (√((1 - t) / (1 + t)) ^ S.card * walsh S x) • biasedCoeff a t f S := by
  conv_lhs => rw [funext (biased_inversion a ht f)]
  rw [repl_sum a _ (fun S y => biasedProd a t S y • biasedCoeff a t f S)]
  simp only [F_repl_biasedProd a ht]

theorem fourierCoeff_F_repl (a : Cube N) (ht : |t| < 1) (f : Cube N → E)
    (S : Finset (Fin N)) :
    fourierCoeff (F_repl a f t) S =
      √((1 - t) / (1 + t)) ^ S.card • biasedCoeff a t f S := by
  let c := fun T : Finset (Fin N) => √((1 - t) / (1 + t)) ^ T.card • biasedCoeff a t f T
  have he : F_repl a f t = fun x => ∑ T, walsh T x • c T := by
    funext x
    rw [F_repl_biased a ht]
    exact sum_congr rfl fun T _ => by rw [mul_comm, mul_smul]
  rw [he, fourierCoeff_sum univ (fun T x => walsh T x • c T)]
  simp only [fourierCoeff_term, sum_ite_eq, mem_univ, if_true, c]

private theorem n2sq_smul (r : ℝ) (z : M) : F.n2sq (r • z) = r ^ 2 * F.n2sq z := by
  simp only [II1.n2sq, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    map_smul, smul_eq_mul, sq, mul_assoc]

theorem F_repl_parseval (a : Cube N) (ht : |t| < 1) (f : Cube N → M) :
    expectR (fun x => F.n2sq (F_repl a f t x)) =
      ∑ S : Finset (Fin N), ((1 - t) / (1 + t)) ^ S.card * F.n2sq (biasedCoeff a t f S) := by
  have hn : 0 ≤ (1 - t) / (1 + t) :=
    div_nonneg (by linarith [(abs_lt.mp ht).2]) (by linarith [(abs_lt.mp ht).1])
  rw [parseval F (F_repl a f t)]
  refine sum_congr rfl fun S _ => ?_
  rw [fourierCoeff_F_repl a ht, n2sq_smul, ← pow_mul, mul_comm S.card, pow_mul, Real.sq_sqrt hn]

private theorem abs_half (ht : 0 ≤ t) (hu : t ≤ 1 / 2) : |t| < 1 := by
  rw [abs_of_nonneg ht]
  linarith

/-- (8.3) 每个非零系数至多衰减 3^D 倍（二次矩）。 -/
theorem biased_n2sq_le (a : Cube N) {f : Cube N → M} (hf : HasDegreeLe f D)
    (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    wExpectR (biasProb a t) (fun y => F.n2sq (f y)) ≤
      3 ^ D * expectR (fun x => F.n2sq (F_repl a f t x)) := by
  have h := abs_half ht hu
  rw [biased_parseval F a h, F_repl_parseval F a h, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rcases le_or_gt S.card D with hs | hs
  · rw [← mul_assoc]
    refine le_mul_of_one_le_left (F.n2sq_nonneg _) ?_
    have hr : 1 ≤ 3 * ((1 - t) / (1 + t)) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1 + t)]
      linarith
    have hp : 0 ≤ (1 - t) / (1 + t) := div_nonneg (by linarith) (by positivity)
    refine (one_le_pow₀ (n := S.card) hr).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs) (pow_nonneg hp _)
  · simp [biasedCoeff_zero a t hf S hs, II1.n2sq]

/-! ### §8.6 固定其余位的半差 -/

def coordDiff (i : Fin N) (f : Cube N → E) (y : Cube N) : E :=
  (2 : ℝ)⁻¹ • (f (Function.update y i true) - f (Function.update y i false))

@[simp] theorem coordDiff_update (i : Fin N) (f : Cube N → E) (y : Cube N) (b : Bool) :
    coordDiff i f (Function.update y i b) = coordDiff i f y := by
  simp only [coordDiff, Function.update_idem]

theorem coordDiff_eq (i : Fin N) (f : Cube N → E) (y : Cube N) :
    coordDiff i f y = signAt y i • U26.deriv i f y := by
  have e : flip y i = Function.update y i (!(y i)) := by
    funext j
    by_cases h : j = i
    · subst j
      simp [U26.flip]
    · simp [U26.flip, h]
  have hy : Function.update y i (y i) = y := Function.update_eq_self _ _
  cases h : y i <;> simp [coordDiff, U26.deriv, signAt, e, h, show Function.update y i _ = y
    from h ▸ hy, ← smul_neg, neg_sub]

theorem rk_coordDiff_le (i : Fin N) {f : Cube N → M} {r : ℝ}
    (hr : ∀ x, F.rk (f x - f (flip x i)) ≤ r) (y : Cube N) :
    F.rk (coordDiff i f y) ≤ r := by
  rw [coordDiff_eq, U26.deriv, smul_smul]
  refine le_trans ?_ (hr y)
  simpa only [smul_mul_assoc, one_mul] using F.rk_mul_right
    ((signAt y i * (2 : ℝ)⁻¹) • (1 : M)) (f y - f (flip y i))

private theorem diff_sum {ι : Type*} (i : Fin N) (s : Finset ι) (g : ι → Cube N → E)
    (y : Cube N) :
    coordDiff i (fun x => ∑ j ∈ s, g j x) y = ∑ j ∈ s, coordDiff i (g j) y := by
  simp only [coordDiff, ← sum_sub_distrib, Finset.smul_sum]

private theorem diff_biased_term (a : Cube N) (t : ℝ) (i : Fin N)
    (S : Finset (Fin N)) (c : E) (y : Cube N) :
    coordDiff i (fun z => biasedProd a t S z • c) y =
      if i ∈ S then biasedProd a t (S.erase i) y • ((√(1 - t ^ 2))⁻¹ • c) else 0 := by
  have he (T : Finset (Fin N)) (hi : i ∉ T) (b : Bool) :
      biasedProd a t T (Function.update y i b) = biasedProd a t T y := by
    refine prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := fun e => hi (e ▸ hj)
    simp [biasedVar, signAt, hji]
  rw [coordDiff]
  split
  · next hi =>
      have h (b : Bool) : biasedProd a t S (Function.update y i b) =
          biasedVar a t i (Function.update y i b) * biasedProd a t (S.erase i) y := by
        rw [← he _ (show i ∉ S.erase i by simp) b]
        exact (mul_prod_erase S (fun j => biasedVar a t j (Function.update y i b)) hi).symm
      rw [h, h, ← sub_smul, smul_smul, smul_smul]
      apply congrArg (· • c)
      simp [biasedVar, signAt]
      ring
  · next hi => rw [he S hi, he S hi, sub_self, smul_zero]

theorem coordDiff_expansion (a : Cube N) (ht : |t| < 1) (i : Fin N)
    (f : Cube N → E) (y : Cube N) :
    coordDiff i f y = (√(1 - t ^ 2))⁻¹ • ∑ S : Finset (Fin N) with i ∈ S,
      biasedProd a t (S.erase i) y • biasedCoeff a t f S := by
  conv_lhs => rw [funext (biased_inversion a ht f)]
  rw [diff_sum i _ (fun S z => biasedProd a t S z • biasedCoeff a t f S),
    Finset.smul_sum, sum_filter]
  simp only [diff_biased_term, smul_comm ((√(1 - t ^ 2))⁻¹ : ℝ)]

theorem coordDiff_parseval (a : Cube N) (ht : |t| < 1) (i : Fin N) (f : Cube N → M) :
    wExpectR (biasProb a t) (fun y => F.n2sq (coordDiff i f y)) =
      (1 - t ^ 2)⁻¹ * ∑ S : Finset (Fin N) with i ∈ S, F.n2sq (biasedCoeff a t f S) := by
  have ho := orthogonal_energy F (biasProb a t)
    (univ.filter (fun S : Finset (Fin N) => i ∈ S))
    (fun S => biasedProd a t (S.erase i)) (biasedCoeff a t f) (by
      intro S hS T hT
      rw [biased_orthonormal a ht]
      have eq : S.erase i = T.erase i ↔ S = T := by
        constructor
        · intro h
          simpa only [insert_erase (mem_filter.mp hS).2, insert_erase (mem_filter.mp hT).2]
            using congrArg (insert i) h
        · exact fun h => h ▸ rfl
      simp only [eq])
  simp only [coordDiff_expansion a ht, n2sq_smul, inv_pow, Real.sq_sqrt (var_pos ht).le]
  rw [← ho]
  exact wExpect_smul _ ((1 - t ^ 2)⁻¹ : ℝ) _

theorem coordDiff_energy (a : Cube N) (ht : |t| < 1) (f : Cube N → M) :
    (∑ i : Fin N, wExpectR (biasProb a t) (fun y => F.n2sq (coordDiff i f y))) =
      (1 - t ^ 2)⁻¹ * ∑ S : Finset (Fin N), (S.card : ℝ) * F.n2sq (biasedCoeff a t f S) := by
  simp only [coordDiff_parseval F a ht, ← mul_sum, sum_deriv_count, univ_inter]

theorem coordDiff_n2sq_le (a : Cube N) {f : Cube N → M} (hf : HasDegreeLe f D)
    (ht : 0 ≤ t) (hu : t < 1) :
    ∑ i : Fin N, wExpectR (biasProb a t) (fun y => F.n2sq (coordDiff i f y)) ≤
      (D : ℝ) / (1 - t ^ 2) * wExpectR (biasProb a t) (fun y => F.n2sq (f y)) := by
  have h : |t| < 1 := by rwa [abs_of_nonneg ht]
  rw [coordDiff_energy F a h, biased_parseval F a h, div_eq_inv_mul, mul_assoc, mul_sum (a := (D : ℝ))]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun S _ => ?_) (inv_nonneg.mpr (var_pos h).le)
  rcases le_or_gt S.card D with hs | hs
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (F.n2sq_nonneg _)
  · simp [biasedCoeff_zero a t hf S hs, II1.n2sq]

/-! ### 对角线上的导数。分别对 (8.2) 与 Walsh 乘积求导。 -/

def derivT (D : ℕ) (a : Cube N) (f : Cube N → E) (t : ℝ) (x : Cube N) : E :=
  ∑ j : Fin D, (((j.val + 1 : ℕ) : ℝ) * t ^ j.val) • coeffB D a f j.succ x

theorem coordDiff_walsh (i : Fin N) (S : Finset (Fin N)) (c : E) (x : Cube N) :
    coordDiff i (fun y => walsh S y • c) x =
      if i ∈ S then walsh (S.erase i) x • c else 0 := by
  rw [coordDiff_eq, U26.deriv, walsh_flip]
  split
  · next hi =>
      rw [neg_smul, sub_neg_eq_add, ← two_smul ℝ, smul_smul (2 : ℝ)⁻¹, inv_mul_cancel₀ (by norm_num),
        one_smul, smul_smul]
      unfold walsh
      rw [← mul_prod_erase S (signAt x) hi, ← mul_assoc, signAt_mul_self, one_mul]
  · simp

section Derivative
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem hasDerivAt_F_repl (a : Cube N) {f : Cube N → V} (hf : HasDegreeLe f D)
    (t : ℝ) (x : Cube N) :
    HasDerivAt (fun s => F_repl a f s x) (derivT D a f t x) t := by
  have h := HasDerivAt.sum (u := univ) (fun (j : Fin (D + 1)) _ =>
    (hasDerivAt_pow j.val t).smul_const (coeffB D a f j x))
  rw [Fin.sum_univ_succ (fun j : Fin (D + 1) =>
    ((j.val : ℝ) * t ^ (j.val - 1)) • coeffB D a f j x)] at h
  simpa only [F_repl_expansion a hf, derivT, Fin.val_zero, Nat.cast_zero, zero_mul, zero_smul,
    zero_add, Fin.val_succ, Nat.add_sub_cancel] using h

private theorem hasDerivAt_term (a : Cube N) (S : Finset (Fin N)) (c : V)
    (t : ℝ) (x : Cube N) :
    HasDerivAt (fun s => F_repl a (fun y => walsh S y • c) s x)
      (∑ i, (signAt a i - signAt x i) •
        F_repl a (coordDiff i (fun y => walsh S y • c)) t x) t := by
  let q := fun (i : Fin N) (s : ℝ) => (1 - s) * signAt x i + s * signAt a i
  have hq (i : Fin N) (_ : i ∈ S) :
      HasDerivAt (q i) (signAt a i - signAt x i) t := by
    have h := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).mul_const
      (signAt x i)).add ((hasDerivAt_id' t).mul_const (signAt a i))
    simpa only [q, add_zero, _root_.zero_sub, neg_one_mul, one_mul, sub_eq_neg_add] using h
  have h := (HasDerivAt.finset_prod hq).smul_const c
  have he : (∑ i, (signAt a i - signAt x i) •
      F_repl a (coordDiff i (fun y => walsh S y • c)) t x) =
      (∑ i ∈ S, (∏ j ∈ S.erase i, q j t) • (signAt a i - signAt x i)) • c := by
    rw [sum_smul]
    symm
    refine (sum_congr rfl (g := fun i => (signAt a i - signAt x i) •
      F_repl a (coordDiff i (fun y => walsh S y • c)) t x) fun i hi => ?_).trans
      (sum_subset (subset_univ S) fun i _ hi => ?_)
    · have hdiff : coordDiff i (fun y => walsh S y • c) =
          fun y => walsh (S.erase i) y • c := funext fun y => by rw [coordDiff_walsh, if_pos hi]
      dsimp only
      rw [hdiff, F_repl_walsh, smul_eq_mul, mul_comm, mul_smul]
    · have hdiff : coordDiff i (fun y => walsh S y • c) =
          fun _ => 0 := funext fun y => by rw [coordDiff_walsh, if_neg hi]
      rw [hdiff, F_repl, wExpect_const, smul_zero]
  rw [he]
  simpa only [F_repl_walsh, q] using h

theorem hasDerivAt_repl_chain (a : Cube N) (f : Cube N → V) (t : ℝ) (x : Cube N) :
    HasDerivAt (fun s => F_repl a f s x)
      (∑ i, (signAt a i - signAt x i) • F_repl a (coordDiff i f) t x) t := by
  let g := fun S y => walsh S y • fourierCoeff f S
  have e (i : Fin N) : coordDiff i f = fun y => ∑ S, coordDiff i (g S) y := by
    conv_lhs => rw [funext (fourier_inversion f)]
    exact funext (diff_sum i univ g)
  have h := HasDerivAt.sum (u := univ) (fun S _ => hasDerivAt_term a S (fourierCoeff f S) t x)
  rw [sum_comm] at h
  have hr (i) : F_repl a (coordDiff i f) t x =
      ∑ S, F_repl a (coordDiff i (g S)) t x := by
    rw [e i, repl_sum a _ (fun S => coordDiff i (g S))]
  have eh (s : ℝ) : F_repl a f s x = ∑ S, F_repl a (g S) s x := by
    conv_lhs => rw [funext (fourier_inversion f)]
    exact repl_sum a univ g s x
  simpa only [eh, hr, Finset.smul_sum, g] using h

theorem derivT_chain (a : Cube N) {f : Cube N → V} (hf : HasDegreeLe f D)
    (t : ℝ) (x : Cube N) :
    derivT D a f t x = ∑ i : Fin N, (signAt a i - signAt x i) •
      wExpect (fun _ => t) (fun r => coordDiff i f (replCube a x r)) :=
  (hasDerivAt_F_repl a hf t x).unique (hasDerivAt_repl_chain a f t x)

end Derivative

/-! ### (8.4) 先平均替换掩码，再平均起点，最后使用秩预算。 -/

private theorem n1_smul_le (r : ℝ) (z : M) : F.n1 (r • z) ≤ |r| * F.n1 z := by
  obtain ⟨u, hu, he⟩ := (F.traceDual (r • z)).2
  rw [← he, mul_smul_comm, LinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (F.unit_bound hu z) (abs_nonneg _)

private theorem n1_sum_le (g : Fin N → M) :
    F.n1 (∑ i, g i) ≤ ∑ i, F.n1 (g i) := by
  simpa only [one_smul, one_mul] using
    F.n1_weighted univ (fun _ : Fin N => 1) g (fun _ _ => zero_le_one)

private theorem derivT_pointwise (a : Cube N) {f : Cube N → M} (hf : HasDegreeLe f D)
    (ht : 0 ≤ t) (hu : t ≤ 1) (x : Cube N) :
    F.n1 (derivT D a f t x) ≤ 2 * ∑ i : Fin N,
      F_repl a (fun y => F.n1 (coordDiff i f y)) t x := by
  rw [derivT_chain a hf, mul_sum]
  refine (n1_sum_le F _).trans (sum_le_sum fun i _ => ?_)
  have hs : |signAt a i - signAt x i| ≤ 2 := by
    cases ha : a i <;> cases hx : x i <;> norm_num [signAt, ha, hx]
  refine (n1_smul_le F _ _).trans ?_
  exact mul_le_mul hs (n1_wExpect_le F (fun _ => ⟨ht, hu⟩) _)
    (F.n1_nonneg _) (by norm_num)

theorem derivT_n1_le_diff (a : Cube N) {f : Cube N → M} (hf : HasDegreeLe f D)
    (ht : 0 ≤ t) (hu : t ≤ 1) :
    expectR (fun x => F.n1 (derivT D a f t x)) ≤
      2 * ∑ i : Fin N, wExpectR (biasProb a t) (fun y => F.n1 (coordDiff i f y)) := by
  let g := fun (i : Fin N) y => F.n1 (coordDiff i f y)
  calc
    _ ≤ expectR (fun x => 2 * ∑ i, F_repl a (g i) t x) := by
      unfold expectR U26.expect
      rw [smul_eq_mul, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (sum_le_sum fun x _ => derivT_pointwise F a hf ht hu x) (by positivity)
    _ = _ := by
      change U26.expect (fun x => (2 : ℝ) • ∑ i, F_repl a (g i) t x) = _
      rw [expect_smul, expect_sum univ (fun i x => F_repl a (g i) t x)]
      simp only [expect_F_repl, smul_eq_mul, g, wExpectR]

/-- 概率权分给两个根号，各取一半。 -/
private theorem mean_n1_le {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1)
    (g : Cube N → M) {r : ℝ} (hr : ∀ y, F.rk (g y) ≤ r) :
    wExpectR p (fun y => F.n1 (g y)) ≤
      √r * √(wExpectR p (fun y => F.n2sq (g y))) := by
  have hw := weight_nonneg hp
  have hq (y) := F.n2sq_nonneg (g y)
  have h := Real.sum_sqrt_mul_sqrt_le univ hw
    (fun y => mul_nonneg (hw y) (hq y))
  rw [sum_weight, Real.sqrt_one, one_mul] at h
  simp only [wExpectR, wExpect, average, smul_eq_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg r))
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have hr' := (F.n1_bound (g y)).trans
    (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hr y))
      (show 0 ≤ F.n2 (g y) from Real.sqrt_nonneg _))
  refine (mul_le_mul_of_nonneg_left hr' (hw y)).trans_eq ?_
  rw [Real.sqrt_mul (hw y), ← mul_assoc (√(weight p y)), Real.mul_self_sqrt (hw y),
    II1.n2, mul_left_comm]

theorem sum_coordDiff_n1_le (a : Cube N) {f : Cube N → M} {ρ : Fin N → ℝ}
    (hr : ∀ i x, F.rk (f x - f (U26.flip x i)) ≤ ρ i) (ht : 0 ≤ t) (hu : t ≤ 1) :
    ∑ i, wExpectR (biasProb a t) (fun y => F.n1 (coordDiff i f y)) ≤
      √(∑ i, ρ i) * √(∑ i, wExpectR (biasProb a t) (fun y => F.n2sq (coordDiff i f y))) := by
  have hp := biasProb_mem a ht hu
  refine (sum_le_sum fun i _ => mean_n1_le F hp (coordDiff i f)
    (rk_coordDiff_le F i (hr i))).trans ?_
  apply Real.sum_sqrt_mul_sqrt_le
  · exact fun i => (F.rk_nonneg _).trans (hr i a)
  · intro i
    exact sum_nonneg fun y _ => mul_nonneg (weight_nonneg hp y) (F.n2sq_nonneg _)

def derivConst (D : ℕ) (L : ℝ) : ℝ := 2 * √(4 * L * (D : ℝ) * 3 ^ D / 3)

private theorem energy_bound (a : Cube N) {f : Cube N → M} (hf : HasDegreeLe f D)
    (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    ∑ i, wExpectR (biasProb a t) (fun y => F.n2sq (coordDiff i f y)) ≤
      (4 * (D : ℝ) / 3) * (3 ^ D * expectR (fun x => F.n2sq (F_repl a f t x))) := by
  have h : t < 1 := by linarith
  have hp := biasProb_mem a ht h.le
  have hq : 0 ≤ wExpectR (biasProb a t) (fun y => F.n2sq (f y)) :=
    sum_nonneg fun y _ => mul_nonneg (weight_nonneg hp y) (F.n2sq_nonneg _)
  refine (coordDiff_n2sq_le F a hf ht h).trans
    (mul_le_mul ?_ (biased_n2sq_le F a hf ht hu) hq (by positivity))
  have hv : 3 / 4 ≤ 1 - t ^ 2 := by nlinarith
  exact (div_le_div_of_nonneg_left (Nat.cast_nonneg D) (by norm_num) hv).trans_eq (by ring)

/-- (8.4) 常数仅含次数和总秩预算。 -/
theorem derivT_n1_bound (a : Cube N) {f : Cube N → M} {ρ : Fin N → ℝ} {L : ℝ}
    (hf : HasDegreeLe f D) (hL : 0 ≤ L)
    (hr : ∀ i x, F.rk (f x - f (U26.flip x i)) ≤ ρ i) (hs : ∑ i, ρ i ≤ L)
    (ht : 0 ≤ t) (hu : t ≤ 1 / 2) :
    expectR (fun x => F.n1 (derivT D a f t x)) ≤
      derivConst D L * √(expectR (fun x => F.n2sq (F_repl a f t x))) := by
  have h : t ≤ 1 := by linarith
  refine (derivT_n1_le_diff F a hf ht h).trans ?_
  rw [derivConst, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((sum_coordDiff_n1_le F a hr ht h).trans ?_) (by norm_num)
  refine (mul_le_mul (Real.sqrt_le_sqrt hs) (Real.sqrt_le_sqrt (energy_bound F a hf ht hu))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul hL, ← Real.sqrt_mul (by positivity : 0 ≤ 4 * L * (D : ℝ) * 3 ^ D / 3)]
  congr 1
  ring

/-- 上册第 53–55 页。两个估计共用同一顶点、替换参数和函数。 -/
theorem result (a : Cube N) {f : Cube N → M} {ρ : Fin N → ℝ} {M₀ L : ℝ}
    (hf : HasDegreeLe f D) (hM : 0 ≤ M₀) (hb : ∀ y, ‖f y‖ ≤ M₀)
    (hL : 0 ≤ L) (hr : ∀ i x, F.rk (f x - f (U26.flip x i)) ≤ ρ i)
    (hs : ∑ i, ρ i ≤ L) :
    (∀ t : ℝ, ∀ x : Cube N, F_repl a f t x =
      ∑ j : Fin (D + 1), t ^ j.val • coeffB D a f j x) ∧
    (∀ x, coeffB D a f ⟨0, Nat.succ_pos D⟩ x = f x) ∧
    1 ≤ interpConst D ∧
    (∀ j x, ‖coeffB D a f j x‖ ≤ interpConst D * M₀) ∧
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      wExpectR (biasProb a t) (fun y => F.n2sq (f y)) ≤
        3 ^ D * expectR (fun x => F.n2sq (F_repl a f t x)) ∧
      expectR (fun x => F.n1 (derivT D a f t x)) ≤
        derivConst D L * √(expectR (fun x => F.n2sq (F_repl a f t x)))) :=
  ⟨F_repl_expansion a hf, coeffB_zero a hf, one_le_interpConst D,
    coeffB_norm_le a hM hf hb, fun _ ht hu =>
      ⟨biased_n2sq_le F a hf ht hu, derivT_n1_bound F a hf hL hr hs ht hu⟩⟩

end Compression.Work.U27
end
