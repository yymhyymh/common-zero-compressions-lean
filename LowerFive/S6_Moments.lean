import LowerFive.S6_Matrix
import LowerFive.S6_Atom

/-! Simultaneous evaluation of finite sums of elementary tensors at a factor
and at finite matrix tuples. Multiplication reverses the right-hand word. -/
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
variable {α : Type v} {L : Filter α} {s : α → ℕ} {X : ∀ a, Fin m → Mat (s a)}
  {x : Fin m → M} {B : MatrixFactorData T.FA N hN}

def Moments (L : Filter α) (X : ∀ a, Fin m → Mat (s a)) (F : II1 M)
    (x : Fin m → M) : Prop :=
  ∀ p, Tendsto (fun a => trn (eval (X a) p)) L (𝓝 (F.tau (eval x p)))

def box (B : MatrixFactorData T.FA N hN) (i j : Fin N) (u : T.A) :=
  B.e i j * B.ι u

def both (T : TensorOpData F) (a b : M) := T.L a * T.R (MulOpposite.op b)

theorem box_mul (B : MatrixFactorData T.FA N hN) (i j k l : Fin N) (a b : T.A) :
    box B i j a * box B k l b = if j = k then box B i l (a*b) else 0 := by
  rw [box,box,box,mul_assoc,← mul_assoc (B.ι a),← B.comm_e,← mul_assoc,← mul_assoc,
    B.mul_e,map_mul]
  split <;> simp only [mul_assoc, zero_mul]

theorem box_star (B : MatrixFactorData T.FA N hN) (i j : Fin N) (a : T.A) :
    star (box B i j a) = box B j i (star a) := by
  rw [box, box, star_mul, B.star_e, ← map_star, B.comm_e]

theorem both_mul (T : TensorOpData F) (a b c d : M) :
    both T a b * both T c d = both T (a*c) (d*b) := by
  simp only [both,map_mul,MulOpposite.op_mul,mul_assoc]
  rw [← mul_assoc (T.R _), ← T.comm, mul_assoc]

theorem both_star (T : TensorOpData F) (a b : M) :
    star (both T a b) = both T (star a) (star b) := by
  rw [both,both,star_mul,← map_star,← map_star,← MulOpposite.op_star,T.comm]

inductive Paired (X : ∀ a, Fin m → Mat (s a)) (x : Fin m → M)
    (B : MatrixFactorData T.FA N hN) : (∀ a, Amp N (s a)) → B.MN → Prop
  | atom (i j : Fin N) (p q : StarPoly m) :
      Paired X x B (fun a => tile i j (lr (eval (X a) p) (eval (X a) q)))
        (box B i j (both T (eval x p) (eval x q)))
  | zero : Paired X x B 0 0
  | add {a b u v} : Paired X x B a u → Paired X x B b v → Paired X x B (a+b) (u+v)
  | scale (c : ℂ) {a u} : Paired X x B a u → Paired X x B (c • a) (c • u)

namespace Paired

variable {A D : ∀ a, Amp N (s a)} {u v : B.MN}

theorem neg (h : Paired X x B A u) : Paired X x B (-A) (-u) := by
  simpa only [neg_one_smul] using h.scale (-1)

theorem sum {ι : Type*} (t : Finset ι) {a : ι → ∀ j, Amp N (s j)} {b : ι → B.MN}
    (h : ∀ i, Paired X x B (a i) (b i)) : Paired X x B (∑ i ∈ t, a i) (∑ i ∈ t, b i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using (zero (X := X) (x := x) (B := B))
  | @insert i t hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi]; exact (h i).add ih

theorem one : Paired X x B 1 1 := by
  have h := sum Finset.univ (fun i => atom (X := X) (x := x) (B := B) i i (.const 1) (.const 1))
  simp only [eval,one_smul,lr_one,box,both,MulOpposite.op_one,map_one,mul_one,B.sum_e] at h
  have h1 : (∑ i : Fin N, fun a : α => tile i i (1 : Op (s a))) = 1 := by
    funext a
    simp only [Finset.sum_apply,tile_id,Pi.one_apply]
  rwa [h1] at h

theorem star_op (h : Paired X x B A u) : Paired X x B (star A) (star u) := by
  induction h with
  | zero => simp only [star_zero]; exact zero
  | add _ _ ha hb => rw [star_add,star_add]; exact ha.add hb
  | scale c _ ha => rw [star_smul,star_smul]; exact ha.scale _
  | atom i j p q =>
    change Paired X x B (fun a => star (tile i j (lr (eval (X a) p) (eval (X a) q)))) _
    simp only [tile_star,lr_star,box_star,both_star]
    simpa only [eval_adj] using (atom (X := X) (x := x) (B := B) j i (adj p) (adj q))

theorem mul (h : Paired X x B A u) (g : Paired X x B D v) :
    Paired X x B (A * D) (u * v) := by
  induction h with
  | zero => rw [zero_mul,zero_mul]; exact zero
  | add _ _ ha hb => rw [add_mul,add_mul]; exact ha.add hb
  | scale c _ ha => rw [smul_mul_assoc,smul_mul_assoc]; exact ha.scale _
  | atom i j p q =>
    induction g with
    | zero => rw [mul_zero,mul_zero]; exact zero
    | add _ _ ha hb => rw [mul_add,mul_add]; exact ha.add hb
    | scale c _ ha => rw [mul_smul_comm,mul_smul_comm]; exact ha.scale _
    | atom k l r t =>
      rw [box_mul]
      change Paired X x B (fun a => tile i j (lr (eval (X a) p) (eval (X a) q)) *
        tile k l (lr (eval (X a) r) (eval (X a) t))) _
      by_cases hj : j = k
      · simp only [tile_mul, if_pos hj, lr_mul, both_mul]
        exact atom i l (.mul p r) (.mul t q)
      · simp only [tile_mul, if_neg hj]
        exact zero

theorem pow (h : Paired X x B A u) (l : ℕ) : Paired X x B (A ^ l) (u ^ l) := by
  induction l with
  | zero => rw [pow_zero,pow_zero]; exact one
  | succ l ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem polynomial (h : Paired X x B A u) (p : Polynomial ℂ) :
    Paired X x B (fun a => Polynomial.aeval (A a) p) (Polynomial.aeval u p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | monomial l c =>
    simp only [Polynomial.aeval_monomial, ← Algebra.smul_def]
    exact (h.pow l).scale c

theorem testing (h : Paired X x B A u) (c : ℝ) (k : ℕ) :
    Paired X x B (testOp c k A) (testOp c k u) :=
  (one.add ((h.mul h).scale (-(c:ℂ)))).pow (2*k)

theorem trace_limit (h : Paired X x B A u) (hm : Moments L X F x) :
    Tendsto (fun a => (A a).trace / (s a : ℂ)^2) L (𝓝 ((N:ℂ) * B.FN.tau u)) := by
  induction h with
  | zero => simp [tendsto_const_nhds]
  | add _ _ ha hb =>
    simpa only [Pi.add_apply, Matrix.trace_add, add_div,map_add,mul_add] using ha.add hb
  | scale c _ ha =>
    simp only [Pi.smul_apply, Matrix.trace_smul, smul_eq_mul, map_smul, mul_div_assoc]
    simpa only [mul_left_comm] using ha.const_mul c
  | atom i j p q =>
    have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    by_cases hij : i = j
    · simp only [tile_trace,if_pos hij,lr_trace,box,B.tau_entry,both,T.prod_tau,
        ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
      simpa only [trn, div_mul_div_comm, sq] using (hm p).mul (hm q)
    · simp [hij, tile_trace,box,B.tau_entry,tendsto_const_nhds]

theorem derivative (p : StarPoly m) (k : Fin (2*m)) (i j : Fin N) :
    Paired X x B (fun a => tile i j (jac (X a) p k)) (box B i j (dEval T x p k)) := by
  have hz : Paired X x B (fun a => tile i j (0 : Op (s a))) (box B i j 0) := by
    simp only [tile_zero,box,map_zero,mul_zero]
    exact zero
  have ho : Paired X x B (fun a => tile i j (1 : Op (s a))) (box B i j 1) := by
    simpa only [eval,one_smul,lr_one,both,MulOpposite.op_one,map_one,mul_one] using
      (atom (X := X) (x := x) (B := B) i j (.const 1) (.const 1))
  induction p with
  | const c => exact hz
  | var l =>
    by_cases he : k.val = 2*l.val <;> simp only [dEval,jac,he,if_true,if_false]
    · exact ho
    · exact hz
  | varStar l =>
    by_cases he : k.val = 2*l.val+1 <;> simp only [dEval,jac,he,if_true,if_false]
    · exact ho
    · exact hz
  | add p q hp hq =>
    simp only [jac,dEval,tile_add,box,map_add,mul_add]
    exact hp.add hq
  | neg p hp =>
    simp only [jac,dEval,tile_neg,box,map_neg,mul_neg]
    exact hp.neg
  | mul p q hp hq =>
    have hl := (atom (X := X) (x := x) (B := B) i i (.const 1) q).mul hp
    have hr := (atom (X := X) (x := x) (B := B) i i p (.const 1)).mul hq
    have h := hl.add hr
    simp only [eval,one_smul,both,MulOpposite.op_one,map_one,one_mul,mul_one,box_mul,
      if_true] at h
    rw [show ∀ (a b : ∀ l, Amp N (s l)), a*b = fun l => a l * b l from fun _ _ => rfl,
        show ∀ (a b : ∀ l, Amp N (s l)), a*b = fun l => a l * b l from fun _ _ => rfl] at h
    simp only [tile_mul,if_true] at h
    simp only [jac,dEval,tile_add,box,map_add,mul_add]
    exact h

theorem jacobian (ps : List (StarPoly m)) (hm : ps.length ≤ N) (hk : 2*m ≤ N) :
    Paired X x B (fun a => padded (X a) ps hm hk) (liftJac T x ps B hm hk) := by
  have h := sum Finset.univ (fun i => sum Finset.univ (fun j =>
    derivative (B := B) (X := X) (x := x) (ps.get i) j (Fin.castLE hm i) (Fin.castLE hk j)))
  have he : (fun a => padded (X a) ps hm hk) =
      ∑ i, ∑ j, fun a => tile (Fin.castLE hm i) (Fin.castLE hk j) (jac (X a) (ps.get i) j) := by
    funext a
    simp only [padded,Finset.sum_apply]
  rw [he]
  exact h

end Paired

theorem gram_moments (h : Moments L X F x) (B : MatrixFactorData T.FA N hN)
    (ps : List (StarPoly m)) (hm : ps.length ≤ N) (hk : 2*m ≤ N) (p : Polynomial ℂ) :
    Tendsto (fun a => let d := padded (X a) ps hm hk
                      (Polynomial.aeval (star d * d) p).trace / (s a : ℂ)^2) L
      (𝓝 (let d := liftJac T x ps B hm hk
          (N:ℂ) * B.FN.tau (Polynomial.aeval (star d * d) p))) := by
  have hj := Paired.jacobian (B := B) (X := X) (x := x) ps hm hk
  exact ((hj.star_op.mul hj).polynomial p).trace_limit h

end Compression.LowerFive.Ch06
