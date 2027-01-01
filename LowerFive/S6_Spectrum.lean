import LowerFive.S6_Moments

/-! Lower-tail counts are normalized by n². The N − 2m columns of
padding are explicitly removed from the dimension on the left. -/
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

section Finite
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem trace_test_formula {A : Matrix ι ι ℂ} (ha : A.IsHermitian) (c : ℝ) (k : ℕ) :
    (testOp c k A).trace.re = ∑ i, test c k (ha.eigenvalues i) := by
  let u := (ha.eigenvectorUnitary : Matrix ι ι ℂ)
  have hu : star u * u = 1 := ha.eigenvectorUnitary.property.1
  have hv : u * star u = 1 := ha.eigenvectorUnitary.property.2
  let f := fun i => (ha.eigenvalues i : ℂ)
  have hd : star u * A * u = Matrix.diagonal f := ha.star_mul_self_mul_eq_diagonal
  let W := 1 + (-(c : ℂ)) • (A*A)
  have ew : star u * W * u = 1 + (-(c:ℂ)) • (Matrix.diagonal f * Matrix.diagonal f) := by
    unfold W
    rw [mul_add, mul_one, add_mul, hu, mul_smul_comm, smul_mul_assoc, ← hd]
    simp only [mul_assoc, ← mul_assoc u (star u), hv, one_mul]
  have ep (l : ℕ) : star u * W^l * u = (star u * W * u)^l := by
    induction l with
    | zero => simp [hu]
    | succ l ih =>
      rw [pow_succ, pow_succ, ← ih]
      simp only [mul_assoc, ← mul_assoc u (star u), hv, one_mul]
  have ht : (star u * W^(2*k) * u).trace = (testOp c k A).trace := by
    rw [Matrix.trace_mul_cycle, hv, one_mul]
    rfl
  rw [← ht, ep, ew, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_smul,
    ← Matrix.diagonal_one, Matrix.diagonal_add, Matrix.diagonal_pow,
    Matrix.trace_diagonal, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((1 + (-(c:ℂ)) * (f i * f i))^(2*k)).re = _
  simp only [test, f, neg_mul, ← sub_eq_add_neg, ← Complex.ofReal_mul,
    ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_pow,Complex.ofReal_re]

variable {κ : Type*} [Fintype κ]

def low (D : Matrix κ ι ℂ) (a : ℝ) : Finset ι :=
  Finset.univ.filter fun i =>
    |(Matrix.isHermitian_transpose_mul_self D).eigenvalues i| ≤ a^2

theorem count_test {c ε a : ℝ} (k : ℕ) (ha : ∀ t, |t| ≤ a^2 → 1 ≤ test c k t + ε)
    (he : 0 ≤ ε) (D : Matrix κ ι ℂ) :
    ((low D a).card : ℝ) ≤ (testOp c k (D.conjTranspose*D)).trace.re + Fintype.card ι * ε := by
  rw [trace_test_formula (Matrix.isHermitian_transpose_mul_self D)]
  let e := (Matrix.isHermitian_transpose_mul_self D).eigenvalues
  calc
    _ = ∑ _i ∈ low D a, (1:ℝ) := by simp
    _ ≤ ∑ i ∈ low D a, (test c k (e i) + ε) :=
      Finset.sum_le_sum fun i hi => ha _ (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i, (test c k (e i) + ε) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro i _ _
      exact add_nonneg (by unfold test; rw [pow_mul]; positivity) he
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end Finite

theorem test_near_zero (c : ℝ) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ t, |t| ≤ a^2 → 1 ≤ test c k t + ε := by
  have hc : Continuous (test c k) := by unfold test; fun_prop
  obtain ⟨b,hb,h⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) ε he
  refine ⟨Real.sqrt (b/2), by positivity, fun t ht => ?_⟩
  rw [Real.sq_sqrt (by positivity : (0:ℝ) ≤ b/2)] at ht
  have hh := h (x := t) (by rw [Real.dist_eq,sub_zero]; linarith)
  rw [Real.dist_eq, show test c k 0 = 1 by simp [test]] at hh
  linarith [(abs_lt.mp hh).1]

variable {α : Type v} {L : Filter α} {s : α → ℕ} {X : ∀ a, Fin m → Mat (s a)}
  {x : Fin m → M}

theorem gram_test_limit (h : Moments L X F x) (B : MatrixFactorData T.FA N hN)
    (ps : List (StarPoly m)) (hm : ps.length ≤ N) (hk : 2*m ≤ N) (c : ℝ) (k : ℕ) :
    Tendsto (fun a => let d := padded (X a) ps hm hk
                      (testOp c k (star d*d)).trace.re / (s a : ℝ)^2) L
      (𝓝 (let d := liftJac T x ps B hm hk
          (N:ℝ) * B.FN.tr (testOp c k (star d*d)))) := by
  have hj := Paired.jacobian (B := B) (X := X) (x := x) ps hm hk
  have ht := ((hj.star_op.mul hj).testing c k).trace_limit h
  have hh := Complex.continuous_re.continuousAt.tendsto.comp ht
  have hre (d : ℂ) (n : ℕ) : (d / (n:ℂ)^2).re = d.re / (n:ℝ)^2 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow,Complex.div_ofReal_re]
  simp only [Function.comp_def,hre,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,
    zero_mul,sub_zero] at hh
  exact hh

/-- A finite polynomial moment test sufficient to bound the bottom singular count. -/
theorem spectral_count (h : Moments L X F x) (hn : ∀ᶠ i in L, 0 < s i)
    (B : MatrixFactorData T.FA N hN) (ps : List (StarPoly m))
    (hm : ps.length ≤ N) (hk : 2*m ≤ N) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in L,
      ((low (padded (X i) ps hm hk) a).card : ℝ) / (s i : ℝ)^2 - (N - ((2*m:ℕ):ℝ)) ≤
        matrixKerDim B hm hk (fun j => dEval T x (ps.get j)) + δ := by
  let d := liftJac T x ps B hm hk
  have hp : 0 < (N : ℝ) := by exact_mod_cast hN
  let ε := δ / (3 * N)
  have he : 0 < ε := by unfold ε; positivity
  have he' : N * ε = δ / 3 := by unfold ε; field_simp; ring
  obtain ⟨c,_,hc⟩ := trace_test_limit B.FN d
  obtain ⟨k,hk'⟩ := (hc.eventually_lt_const (lt_add_of_pos_right _ he)).exists
  obtain ⟨a,ha,ha'⟩ := test_near_zero c k he
  refine ⟨a,ha,?_⟩
  have ht := gram_test_limit h B ps hm hk c k
  have hu := ht.eventually_lt_const (lt_add_of_pos_right _ (show 0 < δ/3 by positivity))
  filter_upwards [hn,hu] with i hi hi'
  let D := padded (X i) ps hm hk
  have hpos : 0 < (s i : ℝ)^2 := by positivity
  have hcut := count_test k ha' he.le D
  rw [← Matrix.star_eq_conjTranspose] at hcut
  simp only [Idx,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at hcut
  have hdiv := div_le_div_of_nonneg_right hcut hpos.le
  have eid : N * ((s i:ℝ) * (s i:ℝ)) * ε / (s i:ℝ)^2 = (N:ℝ) * ε := by
    rw [← sq, mul_right_comm, mul_div_cancel_right₀ _ hpos.ne']
  rw [add_div,eid] at hdiv
  change (testOp c k (star D*D)).trace.re / (s i:ℝ)^2 <
    N * B.FN.tr (testOp c k (star d*d)) + δ/3 at hi'
  change ((low D a).card:ℝ) / (s i:ℝ)^2 - _ ≤ ((2*m:ℕ):ℝ) - N * B.FN.rk d + δ
  linarith [mul_lt_mul_of_pos_left hk' hp]

end Compression.LowerFive.Ch06
