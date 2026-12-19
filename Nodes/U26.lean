import Nodes.U08

/-! U26 · 上册 §§8.2–8.3。所有期望均为有限和，正号概率允许随坐标变化。 -/
open Compression Compression.Book Compression.Library
open Finset
noncomputable section
namespace Compression.Work.U26
set_option autoImplicit false

abbrev Cube (N : ℕ) := Fin N → Bool
variable {N m D : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]

def signAt (x : Cube N) (i : Fin N) : ℝ := if x i then 1 else -1
def flip (x : Cube N) (i : Fin N) : Cube N := fun j => if j = i then !(x i) else x j

@[simp] theorem flip_flip (x : Cube N) (i : Fin N) : flip (flip x i) i = x := by
  funext j
  by_cases h : j = i <;> simp [flip, h]

@[simp] theorem signAt_flip (x : Cube N) (i : Fin N) :
    signAt (flip x i) i = -signAt x i := by
  cases h : x i <;> simp [signAt, flip, h]

theorem signAt_flip_ne (x : Cube N) {i j : Fin N} (h : j ≠ i) :
    signAt (flip x i) j = signAt x j := by simp [signAt, flip, h]

@[simp] theorem signAt_mul_self (x : Cube N) (i : Fin N) :
    signAt x i * signAt x i = 1 := by cases h : x i <;> simp [signAt, h]

def weight (p : Fin N → ℝ) (x : Cube N) : ℝ :=
  ∏ i, if x i then p i else 1 - p i

theorem weight_nonneg {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (x : Cube N) :
    0 ≤ weight p x :=
  prod_nonneg fun i _ => iteInduction (fun _ => (hp i).1) (fun _ => sub_nonneg.mpr (hp i).2)

theorem sum_weight (p : Fin N → ℝ) : ∑ x, weight p x = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (κ := fun _ => Bool) (fun i b => if b then p i else 1 - p i)]
  simp [Fintype.sum_bool]

def average (w : Cube N → ℝ) (f : Cube N → E) : E := ∑ x, w x • f x
def wExpect (p : Fin N → ℝ) (f : Cube N → E) : E := average (weight p) f
def expect (f : Cube N → E) : E := ((2 : ℝ) ^ N)⁻¹ • ∑ x, f x

abbrev wExpectR (p : Fin N → ℝ) (f : Cube N → ℝ) := wExpect p f
abbrev wExpectC (p : Fin N → ℝ) (f : Cube N → ℂ) := wExpect p f
abbrev expectR (f : Cube N → ℝ) := expect f
abbrev expectC (f : Cube N → ℂ) := expect f

def uniform (N : ℕ) : Cube N → ℝ := fun _ => ((2 : ℝ) ^ N)⁻¹

theorem weight_half : weight (fun _ : Fin N => (2 : ℝ)⁻¹) = uniform N := by
  funext x
  norm_num [weight, uniform, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, inv_pow]

theorem sum_uniform : ∑ x, uniform N x = 1 := by rw [← weight_half, sum_weight]

theorem uniform_nonneg (x : Cube N) : 0 ≤ uniform N x := by unfold uniform; positivity

@[simp] theorem average_uniform (f : Cube N → E) : average (uniform N) f = expect f := by
  simp only [uniform, average, expect, Finset.smul_sum]

@[simp] theorem wExpect_half (f : Cube N → E) :
    wExpect (fun _ => (2 : ℝ)⁻¹) f = expect f := by
  rw [wExpect, weight_half, average_uniform]

@[simp] theorem wExpect_const (p : Fin N → ℝ) (c : E) :
    wExpect p (fun _ => c) = c := by rw [wExpect, average, ← sum_smul, sum_weight, one_smul]

@[simp] theorem expect_const (c : E) : expect (fun _ : Cube N => c) = c := by
  rw [← wExpect_half, wExpect_const]

theorem wExpect_add (p : Fin N → ℝ) (f g : Cube N → E) :
    wExpect p (fun x => f x + g x) = wExpect p f + wExpect p g := by
  simp only [wExpect, average, smul_add, sum_add_distrib]

theorem wExpect_sub (p : Fin N → ℝ) (f g : Cube N → E) :
    wExpect p (fun x => f x - g x) = wExpect p f - wExpect p g := by
  simp only [wExpect, average, smul_sub, sum_sub_distrib]

theorem wExpect_sum {ι : Type*} (p : Fin N → ℝ) (s : Finset ι) (f : ι → Cube N → E) :
    wExpect p (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, wExpect p (f i) := by
  simp only [wExpect, average, Finset.smul_sum]
  rw [sum_comm]

theorem wExpect_smul {K : Type*} [Monoid K] [DistribMulAction K E] [SMulCommClass ℝ K E]
    (p : Fin N → ℝ) (c : K) (f : Cube N → E) :
    wExpect p (fun x => c • f x) = c • wExpect p f := by
  simp only [wExpect, average, Finset.smul_sum, smul_comm (weight p _) c]

theorem expect_add (f g : Cube N → E) :
    expect (fun x => f x + g x) = expect f + expect g := by
  simp only [expect, sum_add_distrib, smul_add]

theorem expect_sub (f g : Cube N → E) :
    expect (fun x => f x - g x) = expect f - expect g := by
  simp only [expect, sum_sub_distrib, smul_sub]

theorem expect_smul {K : Type*} [Monoid K] [DistribMulAction K E] [SMulCommClass ℝ K E]
    (c : K) (f : Cube N → E) : expect (fun x => c • f x) = c • expect f := by
  rw [← wExpect_half, wExpect_smul, wExpect_half]

theorem expect_smul_const (r : Cube N → ℝ) (v : E) :
    expect (fun x => r x • v) = expectR r • v := by
  rw [expect, ← sum_smul, expectR, expect, smul_eq_mul, mul_smul]

theorem expect_sum {ι : Type*} (s : Finset ι) (f : ι → Cube N → E) :
    expect (fun x => ∑ i ∈ s, f i x) = ∑ i ∈ s, expect (f i) := by
  unfold expect
  rw [sum_comm, Finset.smul_sum]

/-- 取 x 在 I 上的部分，余下坐标由 y 给定。 -/
def splice (I : Finset (Fin N)) (x y : Cube N) : Cube N :=
  fun i => if i ∈ I then x i else y i

def DependsOn {A : Type*} (I : Finset (Fin N)) (f : Cube N → A) : Prop :=
  ∀ x y, (∀ i ∈ I, x i = y i) → f x = f y

private def spliceEquiv (I : Finset (Fin N)) : Equiv.Perm (Cube N × Cube N) :=
  let e := fun z : Cube N × Cube N => (splice I z.1 z.2, splice I z.2 z.1)
  have he : Function.Involutive e := by
    intro z
    ext i <;> by_cases hi : i ∈ I <;> simp [e, splice, hi]
  ⟨e, e, he, he⟩

theorem wExpect_split (p : Fin N → ℝ) (I : Finset (Fin N)) (f : Cube N → E) :
    wExpect p f = wExpect p (fun x => wExpect p (fun y => f (splice I x y))) := by
  have hw (x y : Cube N) :
      weight p (splice I x y) * weight p (splice I y x) = weight p x * weight p y := by
    unfold weight
    rw [← prod_mul_distrib, ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    by_cases h : i ∈ I <;> simp [splice, h, mul_comm]
  have h := Equiv.sum_comp (spliceEquiv I)
    (fun z => (weight p z.1 * weight p z.2) • f z.1)
  simp only [Fintype.sum_prod_type, spliceEquiv, Equiv.coe_fn_mk, hw] at h
  conv_lhs => arg 2; ext x; rw [← wExpect_const p (f x)]
  simp only [wExpect, average, Finset.smul_sum, smul_smul]
  exact h.symm

theorem expect_split (I : Finset (Fin N)) (f : Cube N → E) :
    expect f = expect (fun x => expect (fun y => f (splice I x y))) := by
  simpa only [wExpect_half] using wExpect_split (fun _ => (2 : ℝ)⁻¹) I f

def wExpectOn (p : Fin N → ℝ) (I : Finset (Fin N)) (f : Cube N → E) (z : Cube N) :=
  wExpect p (fun x => f (splice I x z))

def expectOn (I : Finset (Fin N)) (f : Cube N → E) (z : Cube N) :=
  expect (fun x => f (splice I x z))

theorem wExpectOn_union (p : Fin N → ℝ) {I J : Finset (Fin N)} (h : Disjoint I J)
    (f : Cube N → E) (z : Cube N) :
    wExpectOn p (I ∪ J) f z = wExpectOn p I (wExpectOn p J f) z := by
  unfold wExpectOn
  rw [wExpect_split p I]
  congr 1
  funext x
  congr 1
  funext y
  apply congrArg f
  funext i
  by_cases hi : i ∈ I
  · simp [splice, hi, disjoint_left.mp h hi]
  · simp [splice, hi]

theorem expectOn_union {I J : Finset (Fin N)} (h : Disjoint I J)
    (f : Cube N → E) (z : Cube N) :
    expectOn (I ∪ J) f z = expectOn I (expectOn J f) z := by
  simpa only [wExpectOn, wExpect_half, expectOn] using
    wExpectOn_union (fun _ => (2 : ℝ)⁻¹) h f z

section Independence
variable {A : Type*} [Ring A] [Algebra ℝ A] {I J : Finset (Fin N)} {a b : Cube N → A}

theorem wExpect_mul_indep (p : Fin N → ℝ) (h : Disjoint I J)
    (ha : DependsOn I a) (hb : DependsOn J b) :
    wExpect p (fun x => a x * b x) = wExpect p a * wExpect p b := by
  have ea (x y) : a (splice I x y) = a x := ha _ _ fun i hi => by simp [splice, hi]
  have eb (x y) : b (splice I x y) = b y :=
    hb _ _ fun i hi => by simp [splice, disjoint_right.mp h hi]
  rw [wExpect_split p I]
  unfold wExpect average
  rw [Finset.sum_mul]
  simp only [ea, eb, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, Finset.smul_sum, smul_smul, mul_comm]

theorem expect_mul_indep (h : Disjoint I J) (ha : DependsOn I a) (hb : DependsOn J b) :
    expect (fun x => a x * b x) = expect a * expect b := by
  simpa only [wExpect_half] using wExpect_mul_indep (fun _ => (2 : ℝ)⁻¹) h ha hb
end Independence


/-! ### 有限加权概率。只有把总概率与 1 比较时才需要归一化。 -/

open scoped Classical in
def probOf (w : Cube N → ℝ) (B : Set (Cube N)) : ℝ :=
  ∑ x, if x ∈ B then w x else 0

def prob (B : Set (Cube N)) := probOf (uniform N) B

theorem probOf_iUnion_le {w : Cube N → ℝ} (hw : ∀ x, 0 ≤ w x)
    (B : Fin m → Set (Cube N)) : probOf w (⋃ k, B k) ≤ ∑ k, probOf w (B k) := by
  classical
  unfold probOf
  rw [sum_comm (s := (univ : Finset (Fin m)))]
  refine sum_le_sum fun x _ => ?_
  have nn (k : Fin m) (_ : k ∈ univ) : 0 ≤ if x ∈ B k then w x else 0 := by
    split <;> simp [hw]
  split
  · next h =>
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h
      simpa only [if_pos hk] using single_le_sum nn (mem_univ k)
  · exact sum_nonneg nn

theorem prob_iUnion_le (B : Fin m → Set (Cube N)) :
    prob (⋃ k, B k) ≤ ∑ k, prob (B k) := probOf_iUnion_le uniform_nonneg B

theorem exists_avoid_of_sum_lt {w : Cube N → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (B : Fin m → Set (Cube N)) (h : ∑ k, probOf w (B k) < 1) :
    ∃ x, ∀ k, x ∉ B k := by
  classical
  by_contra! hn
  have hu (x) : x ∈ ⋃ k, B k := Set.mem_iUnion.mpr (hn x)
  have lt := (probOf_iUnion_le hw B).trans_lt h
  simp [probOf, hu, hs] at lt

theorem exists_avoid (B : Fin m → Set (Cube N)) (h : ∑ k, prob (B k) < 1) :
    ∃ x, ∀ k, x ∉ B k := exists_avoid_of_sum_lt uniform_nonneg sum_uniform B h

section Variance
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def varianceOf (w : Cube N → ℝ) (a : Cube N → V) : ℝ :=
  average w (fun x => ‖a x - average w a‖ ^ 2)

def variance (a : Cube N → V) : ℝ := expectR (fun x => ‖a x - expect a‖ ^ 2)
abbrev varR (g : Cube N → ℝ) := variance g
abbrev varC (g : Cube N → ℂ) := variance g

theorem chebyshevOf {w : Cube N → ℝ} (hw : ∀ x, 0 ≤ w x) (a : Cube N → V)
    {t : ℝ} (ht : 0 < t) :
    t ^ 2 * probOf w {x | t ≤ ‖a x - average w a‖} ≤ varianceOf w a := by
  classical
  rw [probOf, mul_sum, varianceOf, average]
  refine sum_le_sum fun x _ => ?_
  rw [smul_eq_mul, mul_comm]
  split
  · next h => exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le h 2) (hw x)
  · rw [zero_mul]
    exact mul_nonneg (hw x) (sq_nonneg _)

theorem chebyshev (a : Cube N → V) {t : ℝ} (ht : 0 < t) :
    t ^ 2 * prob {x | t ≤ ‖a x - expect a‖} ≤ variance a := by
  simpa only [prob, varianceOf, average_uniform, variance, expectR] using
    chebyshevOf uniform_nonneg a ht

theorem probOf_bad_union_le {w : Cube N → ℝ} (hw : ∀ x, 0 ≤ w x)
    (a : Fin m → Cube N → V) {v t : ℝ} (ht : 0 < t) (hv : ∀ k, varianceOf w (a k) ≤ v) :
    probOf w (⋃ k, {x | t ≤ ‖a k x - average w (a k)‖}) ≤ (m : ℝ) * v / t ^ 2 := by
  refine (probOf_iUnion_le hw _).trans ?_
  rw [le_div_iff₀ (pow_pos ht 2), mul_comm, mul_sum]
  refine (sum_le_sum fun k _ => (chebyshevOf hw (a k) ht).trans (hv k)).trans ?_
  simp

theorem prob_bad_union_le (a : Fin m → Cube N → V) {v t : ℝ} (ht : 0 < t)
    (hv : ∀ k, variance (a k) ≤ v) :
    prob (⋃ k, {x | t ≤ ‖a k x - expect (a k)‖}) ≤ (m : ℝ) * v / t ^ 2 := by
  have hv' : ∀ k, varianceOf (uniform N) (a k) ≤ v := by
    simpa only [varianceOf, average_uniform, variance, expectR] using hv
  simpa only [average_uniform, prob] using probOf_bad_union_le uniform_nonneg a ht hv'

theorem exists_good_of_variance {w : Cube N → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hs : ∑ x, w x = 1) (a : Fin m → Cube N → V) {v t : ℝ} (ht : 0 < t)
    (hv : ∀ k, varianceOf w (a k) ≤ v) (hlt : (m : ℝ) * v < t ^ 2) :
    ∃ x, ∀ k, ‖a k x - average w (a k)‖ < t := by
  let B := fun k => {x | t ≤ ‖a k x - average w (a k)‖}
  have h : ∑ k, probOf w (B k) < 1 := by
    apply lt_of_mul_lt_mul_left _ (sq_nonneg t)
    rw [mul_one, mul_sum]
    refine lt_of_le_of_lt (sum_le_sum fun k _ => (chebyshevOf hw (a k) ht).trans (hv k)) ?_
    simpa using hlt
  obtain ⟨x, hx⟩ := exists_avoid_of_sum_lt hw hs B h
  exact ⟨x, fun k => lt_of_not_ge (hx k)⟩

theorem exists_good (a : Fin m → Cube N → V) {v t : ℝ} (ht : 0 < t)
    (hv : ∀ k, variance (a k) ≤ v) (hlt : (m : ℝ) * v < t ^ 2) :
    ∃ x, ∀ k, ‖a k x - expect (a k)‖ < t := by
  have hv' : ∀ k, varianceOf (uniform N) (a k) ≤ v := by
    simpa only [varianceOf, average_uniform, variance, expectR] using hv
  simpa only [average_uniform] using
    exists_good_of_variance uniform_nonneg sum_uniform a ht hv' hlt
end Variance


/-! ### Walsh 正交、对偶核和反演 -/

def walsh (S : Finset (Fin N)) (x : Cube N) : ℝ := ∏ i ∈ S, signAt x i

@[simp] theorem walsh_empty (x : Cube N) : walsh ∅ x = 1 := prod_empty

theorem wExpect_walsh (p : Fin N → ℝ) (S : Finset (Fin N)) :
    wExpectR p (walsh S) = ∏ i ∈ S, (p i - (1 - p i)) := by
  let r := fun (i : Fin N) (b : Bool) =>
    (if b then p i else 1 - p i) * (if i ∈ S then (if b then (1 : ℝ) else -1) else 1)
  calc
    _ = ∑ x : Cube N, ∏ i, r i (x i) := by
      simp only [wExpectR, wExpect, average, smul_eq_mul, r, prod_mul_distrib,
        prod_ite_mem, univ_inter, weight, walsh, signAt]
    _ = ∏ i, ∑ b, r i b := (Fintype.prod_sum (κ := fun _ => Bool) r).symm
    _ = ∏ i, if i ∈ S then p i - (1 - p i) else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases h : i ∈ S <;> simp [r, Fintype.sum_bool, h, sub_eq_add_neg]
    _ = _ := by rw [prod_ite_mem, univ_inter]

theorem wExpect_signAt (p : Fin N → ℝ) (i : Fin N) :
    wExpectR p (fun x => signAt x i) = p i - (1 - p i) := by
  have h : walsh {i} = fun x => signAt x i := by funext x; simp [walsh]
  simpa only [h, prod_singleton] using wExpect_walsh p {i}

theorem walsh_flip (S : Finset (Fin N)) (x : Cube N) (i : Fin N) :
    walsh S (flip x i) = if i ∈ S then -walsh S x else walsh S x := by
  have eq (T : Finset (Fin N)) (h : i ∉ T) : walsh T (flip x i) = walsh T x :=
    prod_congr rfl fun j hj => signAt_flip_ne x (fun e => h (e ▸ hj))
  split
  · next hi =>
      have he := eq (S.erase i) (by simp)
      unfold walsh at *
      rw [← prod_erase_mul _ _ hi, ← prod_erase_mul S (signAt x) hi, he, signAt_flip, mul_neg]
  · exact eq S ‹_›

theorem expect_flip (i : Fin N) (f : Cube N → E) :
    expect (fun x => f (flip x i)) = expect f := by
  let e : Equiv.Perm (Cube N) :=
    ⟨fun x => flip x i, fun x => flip x i, fun x => flip_flip x i, fun x => flip_flip x i⟩
  exact congrArg (((2 : ℝ) ^ N)⁻¹ • ·) (Equiv.sum_comp e f)

theorem expect_walsh_mul (S T : Finset (Fin N)) :
    expectR (fun x => walsh S x * walsh T x) = if S = T then 1 else 0 := by
  split
  · next h =>
      subst T
      have hs (x : Cube N) : walsh S x * walsh S x = 1 := by
        simp only [walsh, ← prod_mul_distrib, signAt_mul_self, prod_const_one]
      simp only [hs, expectR, expect_const]
  · next h =>
      obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
        by_contra! hn
        exact h (Finset.ext hn)
      let g := fun x => walsh S x * walsh T x
      have hg (x) : g (flip x i) = -g x := by
        by_cases hs : i ∈ S <;> by_cases ht : i ∈ T <;>
          simp_all only [g, walsh_flip, if_true, if_false, neg_mul, mul_neg, not_true_eq_false,
            iff_self, not_false_eq_true]
      have e := expect_flip i g
      simp only [hg, expect, sum_neg_distrib, smul_neg] at e
      change expect g = 0
      unfold expect
      linarith

theorem expect_walsh (S : Finset (Fin N)) :
    expectR (walsh S) = if S = ∅ then 1 else 0 := by
  simpa using expect_walsh_mul S ∅

theorem sum_walsh_mul (x y : Cube N) :
    ∑ S : Finset (Fin N), walsh S x * walsh S y = if x = y then (2 : ℝ) ^ N else 0 := by
  have hp := prod_one_add (f := fun i => signAt x i * signAt y i) univ
  rw [powerset_univ] at hp
  simp only [walsh, ← prod_mul_distrib]
  rw [← hp]
  split
  · next h => subst y; simp [one_add_one_eq_two]
  · next h =>
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      apply prod_eq_zero (mem_univ i)
      cases hx : x i <;> cases hy : y i <;> simp [signAt, hx, hy] at hi ⊢

def fourierCoeff (f : Cube N → E) (S : Finset (Fin N)) : E :=
  expect (fun x => walsh S x • f x)

abbrev fourierCoeffR (g : Cube N → ℝ) := fourierCoeff g
abbrev fourierCoeffC (g : Cube N → ℂ) := fourierCoeff g

@[simp] theorem fourierCoeff_empty (f : Cube N → E) : fourierCoeff f ∅ = expect f := by
  simp [fourierCoeff]

theorem fourier_inversion (f : Cube N → E) (x : Cube N) :
    f x = ∑ S : Finset (Fin N), walsh S x • fourierCoeff f S := by
  have h (S) : walsh S x • fourierCoeff f S =
      expect (fun y => (walsh S x * walsh S y) • f y) := by
    simp only [fourierCoeff, mul_smul, expect_smul]
  simp only [h]
  rw [← expect_sum univ (fun S y => (walsh S x * walsh S y) • f y)]
  simp only [← sum_smul, sum_walsh_mul, expect, ite_smul, zero_smul,
    sum_ite_eq, mem_univ, if_true, smul_smul, inv_mul_cancel₀ (by positivity : (2 : ℝ)^N ≠ 0),
    one_smul]

theorem fourierCoeff_term (T : Finset (Fin N)) (c : E) (S : Finset (Fin N)) :
    fourierCoeff (fun x => walsh T x • c) S = if S = T then c else 0 := by
  simp only [fourierCoeff, smul_smul, expect_smul_const, expect_walsh_mul,
    ite_smul, one_smul, zero_smul]

theorem fourierCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → Cube N → E)
    (S : Finset (Fin N)) :
    fourierCoeff (fun x => ∑ i ∈ s, f i x) S = ∑ i ∈ s, fourierCoeff (f i) S := by
  simp only [fourierCoeff, Finset.smul_sum]
  exact expect_sum s (fun i x => walsh S x • f i x)

/-- §8.3 的差分采用半差，与 U27–U29 一致。 -/
def deriv (i : Fin N) (f : Cube N → E) (x : Cube N) : E :=
  (2 : ℝ)⁻¹ • (f x - f (flip x i))
abbrev derivR (i : Fin N) (g : Cube N → ℝ) := deriv i g
abbrev derivC (i : Fin N) (g : Cube N → ℂ) := deriv i g

theorem fourierCoeff_deriv (i : Fin N) (f : Cube N → E) (S : Finset (Fin N)) :
    fourierCoeff (deriv i f) S = if i ∈ S then fourierCoeff f S else 0 := by
  have e := expect_flip i (fun x => walsh S x • f (flip x i))
  simp only [flip_flip, walsh_flip] at e
  have h (x) : walsh S x • deriv i f x =
      (2 : ℝ)⁻¹ • (walsh S x • f x - walsh S x • f (flip x i)) := by
    rw [deriv, smul_comm, smul_sub]
  simp only [fourierCoeff, h, expect_smul, expect_sub, ← e]
  split
  · next hi =>
      simp only [hi, if_true, neg_smul, expect, sum_neg_distrib, smul_neg, sub_neg_eq_add,
        ← two_smul ℝ, smul_smul, inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
  · next hi => simp [hi]

theorem deriv_expansion (i : Fin N) (f : Cube N → E) (x : Cube N) :
    deriv i f x = ∑ S : Finset (Fin N) with i ∈ S, walsh S x • fourierCoeff f S := by
  rw [fourier_inversion (deriv i f) x, sum_filter]
  simp only [fourierCoeff_deriv, smul_ite, smul_zero]


/-! ### 次数与固定坐标 -/

def HasDegreeLe (f : Cube N → E) (D : ℕ) : Prop :=
  ∀ S : Finset (Fin N), D < S.card → fourierCoeff f S = 0

theorem hasDegreeLe_sum {ι : Type*} (s : Finset ι) (T : ι → Finset (Fin N)) (c : ι → E)
    (h : ∀ j ∈ s, (T j).card ≤ D) :
    HasDegreeLe (fun x => ∑ j ∈ s, walsh (T j) x • c j) D := by
  intro S hs
  rw [fourierCoeff_sum s (fun j x => walsh (T j) x • c j)]
  refine sum_eq_zero fun j hj => ?_
  rw [fourierCoeff_term, if_neg (show S ≠ T j from fun e => (not_le_of_gt hs) (e.symm ▸ h j hj))]

theorem hasDegreeLe_iff (f : Cube N → E) (D : ℕ) :
    HasDegreeLe f D ↔ ∃ c : Finset (Fin N) → E, ∀ x,
      f x = ∑ S : Finset (Fin N) with S.card ≤ D, walsh S x • c S := by
  constructor
  · intro h
    refine ⟨fourierCoeff f, fun x => (fourier_inversion f x).trans ?_⟩
    symm
    apply sum_subset (filter_subset _ _)
    intro S hS hn
    rw [h S (lt_of_not_ge fun hl => hn (mem_filter.mpr ⟨hS, hl⟩)), smul_zero]
  · rintro ⟨c, hc⟩
    rw [funext hc]
    exact hasDegreeLe_sum _ id c fun _ h => (mem_filter.mp h).2

theorem walsh_splice (J S : Finset (Fin N)) (z x : Cube N) :
    walsh S (splice J z x) = walsh (S \ J) x * walsh (S ∩ J) z := by
  unfold walsh
  rw [← prod_filter_mul_prod_filter_not S (fun i => i ∈ J), mul_comm]
  have hd : S.filter (fun i => i ∉ J) = S \ J := by ext; simp
  rw [hd, filter_mem_eq_inter]
  congr 1
  · exact prod_congr rfl fun i hi => by simp [signAt, splice, (mem_sdiff.mp hi).2]
  · exact prod_congr rfl fun i hi => by simp [signAt, splice, (mem_inter.mp hi).2]

theorem HasDegreeLe.fix {f : Cube N → E} (h : HasDegreeLe f D)
    (J : Finset (Fin N)) (z : Cube N) : HasDegreeLe (fun x => f (splice J z x)) D := by
  obtain ⟨c, hc⟩ := (hasDegreeLe_iff f D).mp h
  simp only [hc, walsh_splice, mul_smul]
  exact hasDegreeLe_sum _ (fun S => S \ J) (fun S => walsh (S ∩ J) z • c S)
    fun _ hs => (card_le_card sdiff_subset).trans (mem_filter.mp hs).2

/-- e 枚举保留的坐标，像集之外以 z 填充。这里的自变量确实只有 m 位。 -/
def restrictCube (e : Fin m ↪ Fin N) (z : Cube N) (x : Cube m) : Cube N :=
  Function.extend e x z

theorem walsh_restrict (e : Fin m ↪ Fin N) (z : Cube N) (x : Cube m)
    (S : Finset (Fin N)) :
    walsh S (restrictCube e z x) =
      walsh (S.preimage e e.injective.injOn) x *
        walsh (S \ univ.map e) z := by
  have he : restrictCube e z x = splice (univ.map e) (restrictCube e z x) z := by
    funext i
    by_cases hi : i ∈ univ.map e
    · simp [splice, hi]
    · rw [splice, if_neg hi]
      exact Function.extend_apply' x z i (fun ⟨j, hj⟩ => hi (mem_map.mpr ⟨j, mem_univ _, hj⟩))
  have hm : S ∩ univ.map e = (S.preimage e e.injective.injOn).map e := by
    ext i
    simp only [mem_inter, mem_map, mem_univ, true_and, mem_preimage]
    constructor
    · rintro ⟨hi, j, rfl⟩
      exact ⟨j, hi, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨hj, j, rfl⟩
  rw [he, walsh_splice, mul_comm, hm]
  simp only [walsh, prod_map, signAt, restrictCube, e.injective.extend_apply]

theorem HasDegreeLe.restrict {f : Cube N → E} (h : HasDegreeLe f D)
    (e : Fin m ↪ Fin N) (z : Cube N) :
    HasDegreeLe (fun x => f (restrictCube e z x)) D := by
  classical
  obtain ⟨c, hc⟩ := (hasDegreeLe_iff f D).mp h
  simp only [hc, walsh_restrict, mul_smul]
  apply hasDegreeLe_sum _ (fun S => S.preimage e e.injective.injOn)
    (fun S => walsh (S \ univ.map e) z • c S)
  intro S hs
  rw [card_preimage]
  exact (card_filter_le _ _).trans (mem_filter.mp hs).2


/-! ### Parseval。只展开左因子，保持乘法的次序。 -/

section Parseval
variable {A : Type*} [Ring A] [StarRing A] [Algebra ℝ A] [StarModule ℝ A]

theorem expect_star_mul (f g : Cube N → A) :
    expect (fun x => star (f x) * g x) =
      ∑ S : Finset (Fin N), star (fourierCoeff f S) * fourierCoeff g S := by
  have h (x : Cube N) : star (f x) * g x =
      ∑ S : Finset (Fin N), star (fourierCoeff f S) * (walsh S x • g x) := by
    rw [fourier_inversion f x]
    simp only [star_sum, star_smul, star_trivial, Finset.sum_mul, smul_mul_assoc, mul_smul_comm]
  simp only [h]
  rw [expect_sum univ (fun S x => star (fourierCoeff f S) * (walsh S x • g x))]
  simp only [expect, fourierCoeff, mul_smul_comm, Finset.mul_sum]

theorem parseval_linear (L : A →ₗ[ℝ] ℝ) (f : Cube N → A) :
    expectR (fun x => L (star (f x) * f x)) =
      ∑ S : Finset (Fin N), L (star (fourierCoeff f S) * fourierCoeff f S) := by
  simpa only [expectR, expect, map_smul, map_sum] using congrArg L (expect_star_mul f f)

theorem parseval_deriv_linear (L : A →ₗ[ℝ] ℝ) (f : Cube N → A) (i : Fin N) :
    expectR (fun x => L (star (deriv i f x) * deriv i f x)) =
      ∑ S : Finset (Fin N) with i ∈ S, L (star (fourierCoeff f S) * fourierCoeff f S) := by
  rw [parseval_linear, sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases hi : i ∈ S <;> simp [fourierCoeff_deriv, hi]

end Parseval

/-- 交换两个有限和，系数的重数正好是交集的基数。 -/
theorem sum_deriv_count (I : Finset (Fin N)) (q : Finset (Fin N) → ℝ) :
    (∑ i ∈ I, ∑ S : Finset (Fin N) with i ∈ S, q S) =
      ∑ S : Finset (Fin N), ((I ∩ S).card : ℝ) * q S := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter (fun i => i ∈ S) (fun _ => q S), filter_mem_eq_inter, sum_const, nsmul_eq_mul]

private theorem count_degree_le (I : Finset (Fin N)) (q : Finset (Fin N) → ℝ)
    (hq : ∀ S, 0 ≤ q S) (hz : ∀ S, D < S.card → q S = 0) :
    (∑ i ∈ I, ∑ S : Finset (Fin N) with i ∈ S, q S) ≤ (D : ℝ) * ∑ S, q S := by
  rw [sum_deriv_count, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rcases le_or_gt S.card D with h | h
  · exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((card_le_card inter_subset_right).trans h)) (hq S)
  · simp [hz S h]

section Operator
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

theorem parseval (f : Cube N → M) :
    expectR (fun x => F.n2sq (f x)) = ∑ S : Finset (Fin N), F.n2sq (fourierCoeff f S) :=
  parseval_linear F.tr f

theorem parseval_deriv (f : Cube N → M) (i : Fin N) :
    expectR (fun x => F.n2sq (deriv i f x)) =
      ∑ S : Finset (Fin N) with i ∈ S, F.n2sq (fourierCoeff f S) :=
  parseval_deriv_linear F.tr f i

/-- 上册式 (8.1)。次数条件只用于这一方向。 -/
theorem degree_bound (I : Finset (Fin N)) {f : Cube N → M} (hf : HasDegreeLe f D) :
    ∑ i ∈ I, expectR (fun x => F.n2sq (deriv i f x)) ≤
      (D : ℝ) * expectR (fun x => F.n2sq (f x)) := by
  simp only [parseval_deriv, parseval F f]
  exact count_degree_le I (fun S => F.n2sq (fourierCoeff f S))
    (fun _ => F.n2sq_nonneg _) fun S hs => by simp [hf S hs, II1.n2sq]

omit [WStarAlgebra M] in
theorem fourierCoeff_inCorner {p : M} {f : Cube N → M} (hf : ∀ x, InCorner p (f x))
    (S : Finset (Fin N)) : InCorner p (fourierCoeff f S) := by
  constructor
  · simp only [fourierCoeff, expect, mul_smul_comm, Finset.mul_sum, (hf _).1]
  · simp only [fourierCoeff, expect, smul_mul_assoc, Finset.sum_mul, (hf _).2]

omit [WStarAlgebra M] in
theorem deriv_inCorner {p : M} {f : Cube N → M} (hf : ∀ x, InCorner p (f x))
    (i : Fin N) (x : Cube N) : InCorner p (deriv i f x) := by
  constructor
  · simp only [deriv, mul_smul_comm, mul_sub, (hf _).1]
  · simp only [deriv, smul_mul_assoc, sub_mul, (hf _).2]

/-- 代数恒等式对任意共同分母成立。非零投影 p 的角内函数使用归一角迹。 -/
theorem corner_parseval (p : M) (f : Cube N → M) :
    expectR (fun x => U08.cornerN2sq F p (f x)) =
      ∑ S : Finset (Fin N), U08.cornerN2sq F p (fourierCoeff f S) := by
  simpa only [II1.cornerTr_apply, U08.cornerN2sq, II1.n2sq] using parseval_linear (F.cornerTr p) f

theorem corner_parseval_deriv (p : M) (f : Cube N → M) (i : Fin N) :
    expectR (fun x => U08.cornerN2sq F p (deriv i f x)) =
      ∑ S : Finset (Fin N) with i ∈ S, U08.cornerN2sq F p (fourierCoeff f S) := by
  simpa only [II1.cornerTr_apply, U08.cornerN2sq, II1.n2sq] using
    parseval_deriv_linear (F.cornerTr p) f i

theorem corner_degree_bound {p : M} (hp : Projection p) (hne : p ≠ 0)
    (I : Finset (Fin N)) {f : Cube N → M} (hf : HasDegreeLe f D) :
    ∑ i ∈ I, expectR (fun x => U08.cornerN2sq F p (deriv i f x)) ≤
      (D : ℝ) * expectR (fun x => U08.cornerN2sq F p (f x)) := by
  simp only [corner_parseval_deriv, corner_parseval F p f]
  exact count_degree_le I (fun S => U08.cornerN2sq F p (fourierCoeff f S))
    (fun _ => div_nonneg (F.n2sq_nonneg _) (F.proj_pos hp hne).le)
    fun S hs => by simp [hf S hs, U08.cornerN2sq, II1.n2sq]

theorem n1_wExpect_le {p : Fin N → ℝ} (hp : ∀ i, 0 ≤ p i ∧ p i ≤ 1) (f : Cube N → M) :
    F.n1 (wExpect p f) ≤ wExpectR p (fun x => F.n1 (f x)) :=
  U08.n1_convex F univ (weight p) f (fun x _ => weight_nonneg hp x) (sum_weight p)

end Operator


/-! ### 标量方差。中心化消去空集系数，非空集的重数至少为一。 -/

theorem fourierCoeff_center (g : Cube N → E) (S : Finset (Fin N)) :
    fourierCoeff (fun x => g x - expect g) S = if S ≠ ∅ then fourierCoeff g S else 0 := by
  simp only [fourierCoeff, smul_sub, expect_sub, expect_smul_const, expect_walsh]
  by_cases h : S = ∅
  · subst S
    simp
  · simp [h]

theorem parsevalR (g : Cube N → ℝ) :
    expectR (fun x => (g x) ^ 2) = ∑ S : Finset (Fin N), (fourierCoeffR g S) ^ 2 := by
  simpa only [LinearMap.id_apply, star_trivial, fourierCoeffR, sq] using
    parseval_linear (LinearMap.id : ℝ →ₗ[ℝ] ℝ) g

private theorem re_star_mul (z : ℂ) : Complex.reLm (star z * z) = ‖z‖ ^ 2 := by
  change Complex.re (starRingEnd ℂ z * z) = _
  rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.sq_norm]

theorem parsevalC (g : Cube N → ℂ) :
    expectR (fun x => ‖g x‖ ^ 2) = ∑ S : Finset (Fin N), ‖fourierCoeffC g S‖ ^ 2 := by
  simpa only [re_star_mul, fourierCoeffC] using
    parseval_linear Complex.reLm g

theorem parseval_derivR (g : Cube N → ℝ) (i : Fin N) :
    expectR (fun x => (derivR i g x) ^ 2) =
      ∑ S : Finset (Fin N) with i ∈ S, (fourierCoeffR g S) ^ 2 := by
  simpa only [LinearMap.id_apply, star_trivial, fourierCoeffR, derivR, sq] using
    parseval_deriv_linear (LinearMap.id : ℝ →ₗ[ℝ] ℝ) g i

theorem parseval_derivC (g : Cube N → ℂ) (i : Fin N) :
    expectR (fun x => ‖derivC i g x‖ ^ 2) =
      ∑ S : Finset (Fin N) with i ∈ S, ‖fourierCoeffC g S‖ ^ 2 := by
  simpa only [re_star_mul, fourierCoeffC, derivC] using
    parseval_deriv_linear Complex.reLm g i

theorem varR_parseval (g : Cube N → ℝ) :
    varR g = ∑ S : Finset (Fin N) with S ≠ ∅, (fourierCoeffR g S) ^ 2 := by
  simp only [varR, variance, Real.norm_eq_abs, sq_abs]
  rw [parsevalR (fun x => g x - expect g), sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases h : S = ∅ <;> simp [fourierCoeffR, fourierCoeff_center, h, expect_sub]

theorem varC_parseval (g : Cube N → ℂ) :
    varC g = ∑ S : Finset (Fin N) with S ≠ ∅, ‖fourierCoeffC g S‖ ^ 2 := by
  rw [varC, variance, parsevalC (fun x => g x - expect g), sum_filter]
  apply sum_congr rfl
  intro S _
  by_cases h : S = ∅ <;> simp [fourierCoeffC, fourierCoeff_center, h, expect_sub]

private theorem count_nonempty_le (q : Finset (Fin N) → ℝ) (hq : ∀ S, 0 ≤ q S) :
    (∑ S : Finset (Fin N) with S ≠ ∅, q S) ≤
      ∑ i : Fin N, ∑ S : Finset (Fin N) with i ∈ S, q S := by
  rw [sum_deriv_count, sum_filter]
  refine sum_le_sum fun S _ => ?_
  rw [univ_inter]
  split
  · next h =>
      have hc : 1 ≤ S.card := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      exact le_mul_of_one_le_left (hq S) (by exact_mod_cast hc)
  · exact mul_nonneg (Nat.cast_nonneg _) (hq S)

theorem poincareR (g : Cube N → ℝ) :
    varR g ≤ ∑ i : Fin N, expectR (fun x => (derivR i g x) ^ 2) := by
  simp only [varR_parseval, parseval_derivR]
  exact count_nonempty_le _ fun _ => sq_nonneg _

theorem poincareC (g : Cube N → ℂ) :
    varC g ≤ ∑ i : Fin N, expectR (fun x => ‖derivC i g x‖ ^ 2) := by
  simp only [varC_parseval, parseval_derivC]
  exact count_nonempty_le _ fun _ => sq_nonneg _


/-- §§8.2–8.3 的汇总入口。标量测试和算子多项式分别量化。 -/
theorem result {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) (N : ℕ) :
    (∀ {I J : Finset (Fin N)} {a b : Cube N → M},
      Disjoint I J → DependsOn I a → DependsOn J b →
      (∀ p, wExpect p (fun x => a x * b x) = wExpect p a * wExpect p b) ∧
      expect (fun x => a x * b x) = expect a * expect b) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (a : Cube N → V) {t : ℝ},
      0 < t → t ^ 2 * prob {x | t ≤ ‖a x - expect a‖} ≤ variance a) ∧
    (∀ {m : ℕ} (B : Fin m → Set (Cube N)),
      prob (⋃ k, B k) ≤ ∑ k, prob (B k) ∧
      (∑ k, prob (B k) < 1 → ∃ x, ∀ k, x ∉ B k)) ∧
    (∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {m : ℕ}
      (a : Fin m → Cube N → V) {v t : ℝ}, 0 < t → (∀ k, variance (a k) ≤ v) →
      (m : ℝ) * v < t ^ 2 → ∃ x, ∀ k, ‖a k x - expect (a k)‖ < t) ∧
    (∀ f : Cube N → M,
      expectR (fun x => F.n2sq (f x)) = ∑ S : Finset (Fin N), F.n2sq (fourierCoeff f S)) ∧
    (∀ (I : Finset (Fin N)) {f : Cube N → M} {D : ℕ}, HasDegreeLe f D →
      ∑ i ∈ I, expectR (fun x => F.n2sq (deriv i f x)) ≤
        (D : ℝ) * expectR (fun x => F.n2sq (f x))) ∧
    (∀ g : Cube N → ℝ, varR g ≤ ∑ i : Fin N, expectR (fun x => (derivR i g x) ^ 2)) ∧
    (∀ g : Cube N → ℂ, varC g ≤ ∑ i : Fin N, expectR (fun x => ‖derivC i g x‖ ^ 2)) :=
  ⟨fun h ha hb => ⟨fun p => wExpect_mul_indep p h ha hb, expect_mul_indep h ha hb⟩,
    by intro V _ _ a t ht; exact chebyshev a ht, fun B => ⟨prob_iUnion_le B, exists_avoid B⟩,
    by intro V _ _ m a v t ht hv hlt; exact exists_good a ht hv hlt,
    parseval F, by intro I f D hf; exact degree_bound F I hf,
    poincareR, poincareC⟩

end Compression.Work.U26
end
