import Approved
import Nodes.U06
import Nodes.U08
import Nodes.U11
import Nodes.U12
import Nodes.U26
import Nodes.U28
import Nodes.U30

open Compression Compression.Book Compression.Library MeasureTheory Filter
open scoped Topology
namespace Compression.Work.U29
noncomputable section
set_option autoImplicit false
open U11 U26

/-! §8.9. A step prefixes a coefficient and one occurrence of the variable.
The last coefficient is retained even for words of degree zero. -/
inductive OpWord (M : Type*) where
  | last (c : M)
  | step (c : M) (w : OpWord M)

abbrev OpPoly (M : Type*) := List (OpWord M)

variable {M : Type*}

def wordDeg : OpWord M → ℕ
  | .last _ => 0
  | .step _ w => wordDeg w + 1

def totalDeg : OpPoly M → ℕ
  | [] => 0
  | w :: P => wordDeg w + totalDeg P

def maxDeg : OpPoly M → ℕ
  | [] => 0
  | w :: P => max (wordDeg w) (maxDeg P)

def constPoly (c : M) : OpPoly M := [.last c]
def varPoly [One M] : OpPoly M := [.step 1 (.last 1)]
def addPoly (P Q : OpPoly M) := P ++ Q

section Algebra
variable [Ring M] [Algebra ℝ M]

def evalWord : OpWord M → M → M
  | .last c, _ => c
  | .step c w, x => c * x * evalWord w x

def evalPoly : OpPoly M → M → M
  | [], _ => 0
  | w :: P, x => evalWord w x + evalPoly P x

/-- Join adjacent coefficients at the boundary of two words. -/
def mulWord : OpWord M → OpWord M → OpWord M
  | .last a, .last b => .last (a*b)
  | .last a, .step b w => .step (a*b) w
  | .step a w, v => .step a (mulWord w v)

def mulPoly (P Q : OpPoly M) : OpPoly M :=
  P.flatMap fun w => Q.map (mulWord w)

def smulPoly (r : ℝ) (P : OpPoly M) := mulPoly (constPoly (r • (1 : M))) P

def powPoly (P : OpPoly M) : ℕ → OpPoly M
  | 0 => constPoly 1
  | n+1 => mulPoly (powPoly P n) P

def sumPoly (f : ℕ → OpPoly M) : ℕ → OpPoly M
  | 0 => []
  | n+1 => addPoly (sumPoly f n) (f n)

def compRealPoly (q : Polynomial ℝ) (P : OpPoly M) :=
  sumPoly (fun i => smulPoly (q.coeff i) (powPoly P i)) (q.natDegree + 1)

def halfPoly : OpPoly M := smulPoly (1/2) (addPoly (constPoly 1) varPoly)

def ZPoly (C : M) : OpPoly M :=
  powPoly (smulPoly (1/2) (addPoly (mulPoly (constPoly C) varPoly)
    (mulPoly varPoly (constPoly C)))) 2

omit [Algebra ℝ M] in
@[simp] theorem eval_constPoly (c x : M) : evalPoly (constPoly c) x = c := by
  simp [constPoly, evalPoly, evalWord]

omit [Algebra ℝ M] in
@[simp] theorem eval_varPoly (x : M) : evalPoly varPoly x = x := by
  simp [varPoly, evalPoly, evalWord]

omit [Algebra ℝ M] in
@[simp] theorem eval_addPoly (P Q : OpPoly M) (x : M) :
    evalPoly (addPoly P Q) x = evalPoly P x + evalPoly Q x := by
  unfold addPoly
  induction P with
  | nil => simp [evalPoly]
  | cons w P ih => simp [evalPoly, ih, add_assoc]

omit [Algebra ℝ M] in
theorem eval_mulWord (w v : OpWord M) (x : M) :
    evalWord (mulWord w v) x = evalWord w x * evalWord v x := by
  induction w with
  | last a => cases v <;> simp [evalWord, mulWord, mul_assoc]
  | step a w ih => simp [mulWord, evalWord, ih, mul_assoc]

omit [Algebra ℝ M] in
@[simp] theorem eval_mulPoly (P Q : OpPoly M) (x : M) :
    evalPoly (mulPoly P Q) x = evalPoly P x * evalPoly Q x := by
  have row (w : OpWord M) : evalPoly (Q.map (mulWord w)) x = evalWord w x * evalPoly Q x := by
    induction Q with
    | nil => simp [evalPoly]
    | cons v Q ih => simp [evalPoly, ih, eval_mulWord, mul_add]
  induction P with
  | nil => simp [mulPoly, evalPoly]
  | cons w P ih =>
    change evalPoly (addPoly (Q.map (mulWord w)) (mulPoly P Q)) x = _
    rw [eval_addPoly, row, ih, evalPoly, add_mul]

@[simp] theorem eval_smulPoly (r : ℝ) (P : OpPoly M) (x : M) :
    evalPoly (smulPoly r P) x = r • evalPoly P x := by
  simp [smulPoly, smul_mul_assoc]

omit [Algebra ℝ M] in
@[simp] theorem eval_powPoly (P : OpPoly M) (n : ℕ) (x : M) :
    evalPoly (powPoly P n) x = evalPoly P x ^ n := by
  induction n with
  | zero => simp [powPoly]
  | succ n ih => rw [powPoly, eval_mulPoly, ih, pow_succ]

omit [Algebra ℝ M] in
theorem eval_sumPoly (f : ℕ → OpPoly M) (n : ℕ) (x : M) :
    evalPoly (sumPoly f n) x = ∑ i ∈ Finset.range n, evalPoly (f i) x := by
  induction n with
  | zero => simp [sumPoly, evalPoly]
  | succ n ih => rw [sumPoly, eval_addPoly, ih, Finset.sum_range_succ]

@[simp] theorem eval_compRealPoly (q : Polynomial ℝ) (P : OpPoly M) (x : M) :
    evalPoly (compRealPoly q P) x = Polynomial.aeval (evalPoly P x) q := by
  simp only [compRealPoly, eval_sumPoly, eval_smulPoly, eval_powPoly, Polynomial.aeval_eq_sum_range]

end Algebra

variable [CStarAlgebra M]

@[simp] theorem eval_halfPoly (x : M) : evalPoly halfPoly x = U10.half x := by
  simp [halfPoly, U10.half]

@[simp] theorem eval_ZPoly (C x : M) : evalPoly (ZPoly C) x = U12.Z_of C x := by
  simp only [ZPoly, eval_powPoly, eval_smulPoly, eval_addPoly, eval_mulPoly,
    eval_constPoly, eval_varPoly, U12.Z_of]

def wordNorm : OpWord M → ℝ
  | .last c => ‖c‖
  | .step c w => ‖c‖ * wordNorm w

def normBound : OpPoly M → ℝ
  | [] => 0
  | w :: P => wordNorm w + normBound P

theorem norm_evalWord_le (w : OpWord M) {x : M} (hx : ‖x‖ ≤ 1) :
    ‖evalWord w x‖ ≤ wordNorm w := by
  induction w with
  | last c => exact le_rfl
  | step c w ih =>
    rw [evalWord, wordNorm]
    have hc := (norm_mul_le c x).trans (mul_le_of_le_one_right (norm_nonneg c) hx)
    exact (norm_mul_le _ _).trans (mul_le_mul hc ih (norm_nonneg _) (norm_nonneg _))

theorem norm_evalPoly_le (P : OpPoly M) {x : M} (hx : ‖x‖ ≤ 1) :
    ‖evalPoly P x‖ ≤ normBound P := by
  induction P with
  | nil => simp [evalPoly, normBound]
  | cons w P ih =>
    rw [evalPoly, normBound]
    exact (norm_add_le _ _).trans (add_le_add (norm_evalWord_le w hx) ih)

theorem normBound_nonneg (P : OpPoly M) : 0 ≤ normBound P :=
  (norm_nonneg _).trans (norm_evalPoly_le P (x := 0) (by simp))

variable [WStarAlgebra M]

/-- Replace the first variable, then replace the variables of the remaining word. -/
theorem rk_evalWord_sub (F : II1 M) (w : OpWord M) (x y : M) :
    F.rk (evalWord w x - evalWord w y) ≤ (wordDeg w : ℝ) * F.rk (x-y) := by
  induction w with
  | last c => simp [evalWord, wordDeg, (U08.rk_eq_zero_iff F 0).mpr rfl]
  | step c w ih =>
    rw [evalWord, evalWord, wordDeg, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm,
      show c*x*evalWord w x - c*y*evalWord w y =
        c*(x-y)*evalWord w x + c*y*(evalWord w x - evalWord w y) by
          rw [mul_sub, sub_mul, mul_sub, sub_add_sub_cancel]]
    exact (F.rk_add _ _).trans (add_le_add
      ((F.rk_mul_left _ _).trans (F.rk_mul_right _ _)) ((F.rk_mul_right _ _).trans ih))

theorem rk_evalPoly_sub (F : II1 M) (P : OpPoly M) (x y : M) :
    F.rk (evalPoly P x - evalPoly P y) ≤ (totalDeg P : ℝ) * F.rk (x-y) := by
  induction P with
  | nil => simp [evalPoly, totalDeg, (U08.rk_eq_zero_iff F 0).mpr rfl]
  | cons w P ih =>
    rw [evalPoly, evalPoly, totalDeg, Nat.cast_add, add_mul, add_sub_add_comm]
    exact (F.rk_add _ _).trans (add_le_add (rk_evalWord_sub F w x y) ih)


variable {F : II1 M} {A B J₀ p U u : M} {cols : Fin 2 → M}
  {z : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M} {v w : ℝ → ℝ}
  {N : ℕ}

section Estimates
variable (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
include base hc

theorem norm_J_le (hv : SignFun v) : ‖J F p u cols v‖ ≤ 1 := by
  have h := commonFlip base hc hv
  have e := CStarRing.norm_star_mul_self (x := J F p u cols v)
  rw [h.sa, h.sq] at e
  have e1 := CStarRing.norm_star_mul_self (x := (1 : M))
  rw [star_one, one_mul] at e1
  have : ‖(1 : M)‖ ≤ 1 := by nlinarith
  nlinarith

theorem rk_J_poly_sub (P : OpPoly M) (hv : SignFun v) (hw : SignFun w) :
    F.rk (evalPoly P (J F p u cols v) - evalPoly P (J F p u cols w)) ≤
      (totalDeg P : ℝ) * (volume (diffSet v w)).toReal := by
  rw [← rk_J_sub base hc hv hw]
  exact rk_evalPoly_sub F P _ _

theorem norm_J_poly_sub (P : OpPoly M) (hv : SignFun v) (hw : SignFun w) :
    ‖evalPoly P (J F p u cols v) - evalPoly P (J F p u cols w)‖ ≤ 2 * normBound P := by
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (norm_evalPoly_le P (norm_J_le base hc hv))
    (norm_evalPoly_le P (norm_J_le base hc hw)))

theorem n2_J_poly_sub (P : OpPoly M) (hv : SignFun v) (hw : SignFun w) :
    F.n2 (evalPoly P (J F p u cols v) - evalPoly P (J F p u cols w)) ≤
      2 * normBound P * √((totalDeg P : ℝ) * (volume (diffSet v w)).toReal) := by
  refine (U08.n2_le_sqrt_rk_mul_norm F _).trans ?_
  rw [mul_comm]
  exact mul_le_mul (norm_J_poly_sub base hc P hv hw)
    (Real.sqrt_le_sqrt (rk_J_poly_sub base hc P hv hw)) (Real.sqrt_nonneg _)
    (mul_nonneg (by norm_num) (normBound_nonneg P))

theorem tau_lipschitz (P : OpPoly M) (hv : SignFun v) (hw : SignFun w) :
    ‖F.tau (evalPoly P (J F p u cols v)) - F.tau (evalPoly P (J F p u cols w))‖ ≤
      2 * normBound P * (totalDeg P : ℝ) * (volume (diffSet v w)).toReal := by
  rw [← map_sub, mul_assoc (2 * normBound P)]
  exact (F.tau_rank _).trans (mul_le_mul (norm_J_poly_sub base hc P hv hw)
    (rk_J_poly_sub base hc P hv hw) (F.rk_nonneg _) (mul_nonneg (by norm_num) (normBound_nonneg P)))

theorem tr_lipschitz (P : OpPoly M) (hv : SignFun v) (hw : SignFun w) :
    |F.tr (evalPoly P (J F p u cols v)) - F.tr (evalPoly P (J F p u cols w))| ≤
      2 * normBound P * (totalDeg P : ℝ) * (volume (diffSet v w)).toReal := by
  rw [F.tr_eq_re, F.tr_eq_re, ← Complex.sub_re]
  exact (Complex.abs_re_le_norm _).trans (tau_lipschitz base hc P hv hw)

theorem im_lipschitz (P : OpPoly M) (hv : SignFun v) (hw : SignFun w) :
    |(F.tau (evalPoly P (J F p u cols v))).im - (F.tau (evalPoly P (J F p u cols w))).im| ≤
      2 * normBound P * (totalDeg P : ℝ) * (volume (diffSet v w)).toReal := by
  rw [← Complex.sub_im]
  exact (Complex.abs_im_le_norm _).trans (tau_lipschitz base hc P hv hw)

end Estimates

/-! Walsh degrees. Multiplication cancels the repeated indices in the intersection,
keeping the original order of the operator coefficients. -/
section Degree
omit [WStarAlgebra M]
open Finset
variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d e : ℕ}

theorem degree_const (c : E) : HasDegreeLe (fun _ : Cube N => c) d := by
  intro S hS
  have h : S ≠ ∅ := by intro he; simp [he] at hS
  simpa [h] using fourierCoeff_term ∅ c S

theorem degree_add {f g : Cube N → E} (hf : HasDegreeLe f d) (hg : HasDegreeLe g e) :
    HasDegreeLe (fun x => f x + g x) (max d e) := by
  intro S hS
  have a := hf S (lt_of_le_of_lt (le_max_left _ _) hS)
  have b := hg S (lt_of_le_of_lt (le_max_right _ _) hS)
  simp only [fourierCoeff, smul_add, expect_add] at a b ⊢
  rw [a, b, add_zero]

theorem walsh_mul (S T : Finset (Fin N)) (x : Cube N) :
    walsh S x * walsh T x = walsh ((S \ T) ∪ (T \ S)) x := by
  have part (I K : Finset (Fin N)) :
      walsh I x = walsh (I \ K) x * walsh (I ∩ K) x := by
    have eq : I \ K = I \ (I ∩ K) := by ext i; simp
    rw [eq]
    exact (prod_sdiff inter_subset_left).symm
  have disj : Disjoint (S \ T) (T \ S) :=
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp h).2 (mem_sdiff.mp k).1
  have sq : walsh (S ∩ T) x * walsh (S ∩ T) x = 1 := by
    simp [walsh, ← prod_mul_distrib]
  rw [part S T, part T S, inter_comm T S, mul_mul_mul_comm, sq, mul_one]
  exact (prod_union disj).symm

theorem degree_sum {ι : Type*} (s : Finset ι) (f : ι → Cube N → E)
    (h : ∀ i ∈ s, HasDegreeLe (f i) d) : HasDegreeLe (fun x => ∑ i ∈ s, f i x) d := by
  intro S hS
  rw [fourierCoeff_sum s f]
  exact sum_eq_zero fun i hi => h i hi S hS

theorem degree_mul {R : Type*} [Ring R] [Algebra ℝ R] {f g : Cube N → R}
    (hf : HasDegreeLe f d) (hg : HasDegreeLe g e) :
    HasDegreeLe (fun x => f x * g x) (d + e) := by
  obtain ⟨a, ha⟩ := (hasDegreeLe_iff f d).mp hf
  obtain ⟨b, hb⟩ := (hasDegreeLe_iff g e).mp hg
  rw [funext ha, funext hb]
  simp only [sum_mul]
  apply degree_sum
  intro i hi
  simp only [mul_sum]
  apply degree_sum
  intro j hj
  have bound : ((i \ j) ∪ (j \ i)).card ≤ d + e :=
    (card_union_le _ _).trans (Nat.add_le_add
      ((card_le_card sdiff_subset).trans (mem_filter.mp hi).2)
      ((card_le_card sdiff_subset).trans (mem_filter.mp hj).2))
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, walsh_mul]
  intro S hS
  rw [fourierCoeff_term, if_neg (show S ≠ _ from fun eq => by
    subst S
    rw [union_comm] at bound
    exact (not_le_of_gt hS) bound)]

theorem degree_evalWord {f : Cube N → M} (hf : HasDegreeLe f 1) (w : OpWord M) :
    HasDegreeLe (fun x => evalWord w (f x)) (wordDeg w) := by
  induction w with
  | last c => exact degree_const c
  | step c w ih =>
    simpa only [evalWord, wordDeg, zero_add, Nat.add_comm 1] using
      degree_mul (degree_mul (degree_const (d := 0) c) hf) ih

theorem degree_evalPoly {f : Cube N → M} (hf : HasDegreeLe f 1) (P : OpPoly M) :
    HasDegreeLe (fun x => evalPoly P (f x)) (maxDeg P) := by
  induction P with
  | nil => exact degree_const 0
  | cons w P ih => exact degree_add (degree_evalWord hf w) ih

end Degree


/-! On a nonempty grid the spectral projections telescope to the corner unit.
The value of a sign off (0,1] never enters this expansion. -/
section Grid
variable (hp : Projection p) (hc : U04.Coordinate z Alg u)
include hp hc

theorem sum_grid_spectral (hN : 0 < N) :
    ∑ i : Fin N, F.spectral u (gridCell i) = p := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  let g := fun k : ℕ => z.e ((k : ℝ) / N * F.tr p)
  calc
    _ = ∑ i : Fin N, (g (i.val+1) - g i.val) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
      simp only [g, Nat.cast_add, Nat.cast_one]
      exact (U04.interval z hp hc (by positivity)
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hn.le)
        ((div_le_one hn).mpr hi)).1
    _ = g N - g 0 := (Fin.sum_univ_eq_sum_range (fun k => g (k+1) - g k) N).trans
      (Finset.sum_range_sub g N)
    _ = p := by simp [g, div_self hn.ne', z.top, z.zero]

theorem signOp_cell (x : Cube N) (i : Fin N) :
    signOp F p u (dyadicSign x) * F.spectral u (gridCell i) =
      signAt x i • F.spectral u (gridCell i) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
  have sub : gridCell i ⊆ Set.Ioc (0 : ℝ) 1 := fun _ ht =>
    ⟨lt_of_le_of_lt (by positivity) ht.1, ht.2.trans ((div_le_one hn).mpr hi)⟩
  have hu := hc.2.2.1
  have hm : MeasurableSet (gridCell i) := measurableSet_Ioc
  have piece : Piece (F.spectral u (gridCell i)) p := by
    rw [← spectral_unit hp hc]
    exact F.borel.mono hu hm measurableSet_Ioc sub
  let f := fun t => (dyadicSign x t : ℂ)
  have hf : ValidBorel u f := by
    have hs := dyadicSign_sign x
    refine ⟨Complex.measurable_ofReal.comp hs.1, 1, fun t _ => ?_⟩
    rcases hs.2 t with h | h <;> simp [f, h]
  have hχ : ValidBorel u (chi (gridCell i)) := by
    classical
    refine ⟨Measurable.ite hm measurable_const measurable_const, 1, fun t _ => ?_⟩
    unfold chi
    split <;> simp
  let r := (signAt x i : ℂ)
  have hr : ValidBorel u (fun _ => r) := ⟨measurable_const, ‖r‖, fun _ _ => le_rfl⟩
  have eq : (fun t => f t * chi (gridCell i) t) = fun t => r * chi (gridCell i) t := by
    funext t
    by_cases ht : t ∈ gridCell i
    · simp [f, dyadicSign_on x ht, r, signAt]
    · simp [chi, ht]
  have he : p * F.borel.val u (chi (gridCell i)) = F.borel.val u (chi (gridCell i)) := piece.left
  change p * F.borel.val u f * p * F.borel.val u (chi (gridCell i)) = _
  rw [mul_assoc, he, mul_assoc, ← F.borel.prod hu hf hχ, eq,
    F.borel.prod hu hr hχ, F.borel.scalar hu, smul_mul_assoc, one_mul,
    mul_smul_comm, he]
  unfold r
  rw [Complex.coe_smul]
  rfl

theorem signOp_grid_sum (hN : 0 < N) (x : Cube N) :
    signOp F p u (dyadicSign x) = ∑ i, signAt x i • F.spectral u (gridCell i) := by
  simp_rw [← signOp_cell hp hc x]
  rw [← Finset.mul_sum, sum_grid_spectral hp hc hN, (signOp_corner hp _ _ _).2]

omit hp hc in
theorem J_explicit (F : II1 M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) :
    J F p u cols v =
      cols 0 * signOp F p u v * star (cols 0) - cols 1 * signOp F p u v * star (cols 1) := by
  change U07.assemble cols cols ![![signOp F p u v, 0], ![0, -signOp F p u v]] = _
  simp [U07.assemble, Fin.sum_univ_two, sub_eq_add_neg]

theorem J_grid_sum (cols : Fin 2 → M) (hN : 0 < N) (x : Cube N) :
    J F p u cols (dyadicSign x) = ∑ i, signAt x i •
      (cols 0 * F.spectral u (gridCell i) * star (cols 0) -
       cols 1 * F.spectral u (gridCell i) * star (cols 1)) := by
  rw [J_explicit, signOp_grid_sum hp hc hN]
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, smul_sub,
    Finset.sum_sub_distrib]

theorem degree_J_grid (cols : Fin 2 → M) (N : ℕ) :
    HasDegreeLe (fun x : Cube N => J F p u cols (dyadicSign x)) 1 := by
  by_cases hN : 0 < N
  · simp_rw [J_grid_sum hp hc cols hN]
    simpa only [walsh, Finset.prod_singleton] using
      (hasDegreeLe_sum (D := 1) Finset.univ (fun i : Fin N => {i})
        (fun i => cols 0 * F.spectral u (gridCell i) * star (cols 0) -
          cols 1 * F.spectral u (gridCell i) * star (cols 1)) (by simp))
  · intro S hS
    have := Finset.card_le_univ S
    rw [Fintype.card_fin] at this
    omega

end Grid

def gridEval (F : II1 M) (p u : M) (cols : Fin 2 → M) (P : OpPoly M) (N : ℕ) (x : Cube N) : M :=
  evalPoly P (J F p u cols (dyadicSign x))

theorem degree_gridEval (hp : Projection p) (hc : U04.Coordinate z Alg u)
    (cols : Fin 2 → M) (P : OpPoly M) (N : ℕ) :
    HasDegreeLe (gridEval F p u cols P N) (maxDeg P) :=
  degree_evalPoly (degree_J_grid hp hc cols N) P

theorem rk_flip (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
    (P : OpPoly M) (i : Fin N) (x : Cube N) :
    F.rk (gridEval F p u cols P N x - gridEval F p u cols P N (U26.flip x i)) ≤
      (totalDeg P : ℝ) / N := by
  refine (rk_evalPoly_sub F P _ _).trans ?_
  have h := dyadic_rank base hc (σ := x) (τ := U26.flip x i) i
    (by cases h : x i <;> simp [U26.flip, h]) (fun j hj => by simp [U26.flip, hj])
  rw [h.2, ← mul_div_assoc, mul_one]

omit [CStarAlgebra M] [WStarAlgebra M] in
theorem sum_flip_eq (P : OpPoly M) (hN : 0 < N) :
    ∑ _ : Fin N, (totalDeg P : ℝ) / N = (totalDeg P : ℝ) := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by positivity)

omit [CStarAlgebra M] [WStarAlgebra M] in
theorem sum_flip_le (P : OpPoly M) (N : ℕ) :
    ∑ _ : Fin N, (totalDeg P : ℝ) / N ≤ (totalDeg P : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (sum_flip_eq P hN).le


/-! Approximation in measure for all measurable signs, on every sufficiently fine
equal grid. Mark exactly the cells meeting an inner compact approximation. -/
theorem exists_gridCell (hN : 0 < N) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∃ i : Fin N, t ∈ gridCell i := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hpos := mul_pos ht.1 hn
  have hceil := Nat.ceil_pos.mpr hpos
  have hle : ⌈t * N⌉₊ ≤ N := Nat.ceil_le.mpr (mul_le_of_le_one_left hn.le ht.2)
  let i : Fin N := ⟨⌈t * N⌉₊ - 1, by omega⟩
  have eq : (i.val : ℝ) + 1 = (⌈t * N⌉₊ : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel hceil
  refine ⟨i, (div_lt_iff₀ hn).mpr ?_, (le_div_iff₀ hn).mpr ?_⟩
  · linarith [Nat.ceil_lt_add_one hpos.le]
  · rw [eq]
    exact Nat.le_ceil _

theorem gridCell_dist {i : Fin N} {s t : ℝ} (hs : s ∈ gridCell i) (ht : t ∈ gridCell i) :
    dist s t < 1 / (N : ℝ) := by
  have eq : ((i.val : ℝ) + 1) / N = i.val / (N : ℝ) + 1 / N := add_div _ _ _
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]


theorem grid_approx (hv : SignFun v) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x : Cube N, (volume (diffSet v (dyadicSign x))).toReal < ε := by
  classical
  let S := {t ∈ Set.Ioc (0 : ℝ) 1 | v t = 1}
  have hm : MeasurableSet S :=
    measurableSet_Ioc.inter (measurableSet_eq_fun hv.1 measurable_const)
  have hf : volume S ≠ ⊤ :=
    (measure_mono (show S ⊆ Set.Ioc 0 1 from fun _ h => h.1)).trans_lt measure_Ioc_lt_top |>.ne
  have he : ENNReal.ofReal (ε/2) ≠ 0 := by positivity
  obtain ⟨K, hKS, hK, hk⟩ := hm.exists_isCompact_diff_lt hf he
  obtain ⟨O, hSO, hO, _, ho⟩ := hm.exists_isOpen_diff_lt hf he
  obtain ⟨δ, hδ, hKO⟩ := hK.exists_thickening_subset_open hO (hKS.trans hSO)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  refine ⟨n+1, fun N hN => ?_⟩
  have small : 1 / (N : ℝ) < δ :=
    lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hN)) hn
  let x : Cube N := fun i => decide ((gridCell i ∩ K).Nonempty)
  refine ⟨x, ENNReal.toReal_lt_of_lt_ofReal ?_⟩
  have sub : diffSet v (dyadicSign x) ⊆ (S \ K) ∪ (O \ S) := by
    intro t ht
    obtain ⟨i, hi⟩ := exists_gridCell (by omega : 0 < N) ht.1
    have ne := ht.2
    rw [dyadicSign_on x hi] at ne
    by_cases h : (gridCell i ∩ K).Nonempty
    · have hx : x i = true := decide_eq_true h
      rw [if_pos hx] at ne
      obtain ⟨s, hs, hsk⟩ := h
      exact Or.inr ⟨hKO (Metric.mem_thickening_iff.mpr
        ⟨s, hsk, (gridCell_dist hi hs).trans small⟩), fun he => ne he.2⟩
    · rw [if_neg (show x i ≠ true by simp [x, h])] at ne
      exact Or.inl ⟨⟨ht.1, (hv.2 t).resolve_right ne⟩, fun htk => h ⟨t, hi, htk⟩⟩
  refine (measure_mono sub).trans_lt ((measure_union_le _ _).trans_lt ?_)
  have h := ENNReal.add_lt_add hk ho
  rwa [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves] at h


/-! Transfer in the original factor. -/
theorem n2_le_sub_add (F : II1 M) (a b : M) : F.n2 a ≤ F.n2 (a-b) + F.n2 b := by
  simpa only [sub_add_cancel, U28.avgN2_const] using
    U28.avgN2_add_le F (fun _ : Cube 0 => a-b) (fun _ => b)

section Transfer
variable (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
  (P : OpPoly M) {sizes : ℕ → ℕ}
include base hc

/-- Step 1. The maximum is controlled even without a growth condition on the sizes. -/
theorem uniform_vanishing
    (hmean : Tendsto (fun m => expectR (fun x => F.n2sq (gridEval F p u cols P (sizes m) x)))
      atTop (𝓝 0)) :
    Tendsto (fun m => U28.maxN2 F (gridEval F p u cols P (sizes m))) atTop (𝓝 0) :=
  U28.uniform_vanishing F (f := fun m => gridEval F p u cols P (sizes m))
    (ρ := fun m _ => (totalDeg P : ℝ) / sizes m)
    (fun m => degree_gridEval base.proj hc cols P (sizes m)) (normBound_nonneg P)
    (fun _ x => norm_evalPoly_le P (norm_J_le base hc (dyadicSign_sign x)))
    (Nat.cast_nonneg (totalDeg P)) (fun _ => rk_flip base hc P)
    (fun m => sum_flip_le P (sizes m)) hmean

/-- Approximate a fixed operator in the same factor, uniformly in the mesh size
once the mesh is fine enough. -/
theorem n2_grid_approx (hv : SignFun v) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ x : Cube N,
      F.n2 (evalPoly P (J F p u cols v) - gridEval F p u cols P N x) < ε := by
  let g := fun t : ℝ => 2 * normBound P * √((totalDeg P : ℝ) * t)
  have cg : ContinuousAt g 0 := by
    unfold g
    exact continuousAt_const.mul (continuousAt_const.mul continuousAt_id).sqrt
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp cg ε hε
  obtain ⟨n, hn⟩ := grid_approx hv hδ
  refine ⟨n, fun N hN => ?_⟩
  obtain ⟨x, hx⟩ := hn N hN
  refine ⟨x, (n2_J_poly_sub base hc P hv (dyadicSign_sign x)).trans_lt ?_⟩
  have hg := h (x := (volume (diffSet v (dyadicSign x))).toReal)
    (by rwa [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg])
  rw [Real.dist_eq, show g 0 = 0 by simp [g], sub_zero] at hg
  exact (le_abs_self _).trans_lt hg

/-- Step 2. Apply uniform vanishing to one approximant at a sufficiently late level. -/
theorem n2_eq_zero_of_uniform (hs : Tendsto sizes atTop atTop)
    (hu : Tendsto (fun m => U28.maxN2 F (gridEval F p u cols P (sizes m))) atTop (𝓝 0))
    (hv : SignFun v) : F.n2 (evalPoly P (J F p u cols v)) = 0 := by
  let a := evalPoly P (J F p u cols v)
  by_contra h
  have ha : 0 < F.n2 a := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h)
  obtain ⟨n, hn⟩ := n2_grid_approx base hc P hv (half_pos ha)
  obtain ⟨m, hm, hmax⟩ := ((hs.eventually (eventually_ge_atTop n)).and
    (hu.eventually_lt_const (half_pos ha))).exists
  obtain ⟨x, hx⟩ := hn (sizes m) hm
  have small := (U28.n2_le_maxN2 F (gridEval F p u cols P (sizes m)) x).trans_lt hmax
  have bad := (n2_le_sub_add F a _).trans_lt (add_lt_add hx small)
  rw [add_halves] at bad
  exact (lt_irrefl _ bad)

/-- Step 3. Faithfulness converts the exact two-norm equality to operator equality. -/
theorem exact_zero (hs : Tendsto sizes atTop atTop)
    (hmean : Tendsto (fun m => expectR (fun x => F.n2sq (gridEval F p u cols P (sizes m) x)))
      atTop (𝓝 0)) (hv : SignFun v) : evalPoly P (J F p u cols v) = 0 :=
  F.n2_zero (n2_eq_zero_of_uniform base hc P hs (uniform_vanishing base hc P hmean) hv)

variable {φ : ℕ → ℕ}

omit base hc in
theorem dyadic_sizes (hφ : StrictMono φ) :
    Tendsto (fun m => 2 ^ φ m : ℕ → ℕ) atTop atTop :=
  (Nat.tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < 2)).comp hφ.tendsto_atTop

omit base hc in
theorem gridAvg_eq_expect (l : ℕ) (r : (ℝ → ℝ) → ℝ) :
    U30.gridAvg l r = expectR (fun x : Cube (2^l) => r (dyadicSign x)) := rfl

theorem exact_zero_gridAvg (hφ : StrictMono φ)
    (hmean : Tendsto (fun m => U30.gridAvg (φ m)
      (fun w => F.n2sq (evalPoly P (J F p u cols w)))) atTop (𝓝 0))
    (hv : SignFun v) : evalPoly P (J F p u cols v) = 0 :=
  exact_zero base hc P (dyadic_sizes hφ) hmean hv

/-- U31 can supply its polynomial after the limiting support has been fixed. -/
theorem aeval_Z_eq_zero (X : Fin 3 → M) (q : Polynomial ℝ) (hφ : StrictMono φ)
    (hmean : Tendsto (fun m => U30.gridAvg (φ m) (fun w =>
      F.n2sq (Polynomial.aeval (U12.Z_of (X 2) (J F p u cols w)) q))) atTop (𝓝 0))
    (hv : SignFun v) : Polynomial.aeval (U12.Z_of (X 2) (J F p u cols v)) q = 0 := by
  have h := exact_zero_gridAvg (v := v) base hc (compRealPoly q (ZPoly (X 2))) hφ
  simp only [eval_compRealPoly, eval_ZPoly] at h
  exact h hmean hv


theorem n2sq_aeval_Z (X : Fin 3 → M) (hX : star (X 2) = X 2) (q : Polynomial ℝ)
    (hv : SignFun v) :
    F.n2sq (Polynomial.aeval (U30.Z F X p u cols v) q) =
      F.tr ((Polynomial.aeval (U30.Z F X p u cols v) q) ^ 2) := by
  have hs : star (U30.Z F X p u cols v) = U30.Z F X p u cols v := by
    simp only [U30.Z, U12.Z_of, star_pow, star_smul, star_trivial, star_add, star_mul,
      hX, (commonFlip base hc hv).sa, add_comm]
  have hq : star (Polynomial.aeval (U30.Z F X p u cols v) q) =
      Polynomial.aeval (U30.Z F X p u cols v) q := by
    simp only [Polynomial.aeval_eq_sum_range, star_sum, star_smul, star_trivial, star_pow, hs]
  rw [II1.n2sq, hq, sq]

theorem aeval_Z_eq_zero_of_tr (X : Fin 3 → M) (hX : star (X 2) = X 2)
    (q : Polynomial ℝ) (hφ : StrictMono φ)
    (hmean : Tendsto (fun m => U30.gridAvg (φ m) (fun w =>
      F.tr ((Polynomial.aeval (U30.Z F X p u cols w) q) ^ 2))) atTop (𝓝 0))
    (hv : SignFun v) : Polynomial.aeval (U30.Z F X p u cols v) q = 0 := by
  refine aeval_Z_eq_zero base hc X q hφ ?_ hv
  refine hmean.congr' (Eventually.of_forall fun m => ?_)
  unfold U30.gridAvg
  apply congrArg (fun t : ℝ => ((2 : ℝ) ^ (2 ^ φ m : ℕ))⁻¹ * t)
  exact Finset.sum_congr rfl fun x _ =>
    (n2sq_aeval_Z base hc X hX q (U30.gridSign_sign (φ m) x)).symm

/-- §8.9. Fix the polynomial before taking the grid limit. The two estimates
hold independently of any convergence hypothesis. -/
theorem result :
    (∀ x y : M, F.rk (evalPoly P x - evalPoly P y) ≤ (totalDeg P : ℝ) * F.rk (x-y)) ∧
    (∀ {v w : ℝ → ℝ}, SignFun v → SignFun w →
      ‖F.tau (evalPoly P (J F p u cols v)) - F.tau (evalPoly P (J F p u cols w))‖ ≤
        2 * normBound P * (totalDeg P : ℝ) * (volume (diffSet v w)).toReal) ∧
    (∀ {sizes : ℕ → ℕ}, Tendsto sizes atTop atTop →
      Tendsto (fun m => expectR (fun x => F.n2sq (gridEval F p u cols P (sizes m) x)))
        atTop (𝓝 0) →
      Tendsto (fun m => U28.maxN2 F (gridEval F p u cols P (sizes m))) atTop (𝓝 0) ∧
      ∀ {v : ℝ → ℝ}, SignFun v → evalPoly P (J F p u cols v) = 0) := by
  refine ⟨rk_evalPoly_sub F P, fun hv hw => tau_lipschitz base hc P hv hw, ?_⟩
  intro sizes hs hmean
  exact ⟨uniform_vanishing base hc P hmean, fun hv => exact_zero base hc P hs hmean hv⟩

end Transfer
end
end Compression.Work.U29
