import LowerFive.S6_Spectrum

/-! Removing zero columns at the level of polynomial traces. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix Matrix.L2OpNorm

abbrev Block (m n : ℕ) := Fin m × Idx n

def system (x : Fin m → Mat n) (ps : List (StarPoly m)) :
    Matrix (Block ps.length n) (Block (2*m) n) ℂ :=
  Matrix.of fun i j => jac x (ps.get i.1) j.1 i.2 j.2

def inc (h : m ≤ N) (n : ℕ) : Matrix (Block N n) (Block m n) ℂ :=
  Matrix.of fun i j => if i.1 = Fin.castLE h j.1 then if i.2 = j.2 then 1 else 0 else 0

theorem inc_iso (h : m ≤ N) (n : ℕ) : (inc h n)ᴴ * inc h n = 1 := by
  ext ⟨i,a⟩ ⟨j,b⟩
  have inj (s t : Fin m) : Fin.castLE h s = Fin.castLE h t ↔ s = t :=
    ⟨fun e => Fin.ext (congrArg (fun a : Fin N => a.val) e),congrArg _⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [inc, Matrix.one_apply, ite_mul, mul_ite, inj, Prod.mk.injEq,ite_and,
    @eq_comm _ j i, @eq_comm _ b a]
  split_ifs <;> simp_all

theorem pad_eq (x : Fin m → Mat n) (ps : List (StarPoly m))
    (hm : ps.length ≤ N) (hk : 2*m ≤ N) :
    padded x ps hm hk = inc hm n * system x ps * (inc hk n)ᴴ := by
  ext ⟨u,a⟩ ⟨v,b⟩
  have left (j : Block (2*m) n) :
      (inc hm n * system x ps) (u,a) j =
        ∑ i, if u = Fin.castLE hm i then jac x (ps.get i) j.1 a j.2 else 0 := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : u = Fin.castLE hm i <;> simp [inc,system,h,ite_mul]
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [padded,Matrix.sum_apply,tile,Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : v = Fin.castLE hk i
  · simp only [Matrix.conjTranspose_apply,inc,Matrix.of_apply,h,if_true,
      apply_ite star,star_one,star_zero,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq,
      Finset.mem_univ]
    exact (left (i,b)).symm
  · simp [Matrix.conjTranspose_apply,inc,h]

theorem test_inc {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ ℂ) (hi : Cᴴ * C = 1) (G : Matrix κ κ ℂ) (c : ℝ) (k : ℕ) :
    (testOp c k (C*G*Cᴴ)).trace =
      (Fintype.card ι:ℂ) - Fintype.card κ + (testOp c k G).trace := by
  let w := (1 + (-(c:ℂ)) • (G*G))
  let v := (1 + (-(c:ℂ)) • ((C*G*Cᴴ)*(C*G*Cᴴ)))
  have e1 : v*C = C*w := by
    unfold w v
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_add,Matrix.mul_one,
      Matrix.mul_smul]
    simp only [Matrix.mul_assoc,hi,Matrix.mul_one,← Matrix.mul_assoc Cᴴ C,Matrix.one_mul]
  have e0 : v*(1-C*Cᴴ) = 1-C*Cᴴ := by
    have hc : Cᴴ * (1-C*Cᴴ) = 0 := by
      rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hi,Matrix.one_mul,sub_self]
    unfold v
    rw [Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul,Matrix.mul_assoc,
      Matrix.mul_assoc (C*G) Cᴴ (1-C*Cᴴ),hc,Matrix.mul_zero,Matrix.mul_zero,smul_zero,add_zero]
  have e (l : ℕ) : v^l = 1 - C*Cᴴ + C*w^l*Cᴴ := by
    induction l with
    | zero => rw [pow_zero,pow_zero,Matrix.mul_one,sub_add_cancel]
    | succ l ih =>
      rw [pow_succ',ih,Matrix.mul_add,e0,← Matrix.mul_assoc,← Matrix.mul_assoc,
        e1,Matrix.mul_assoc C w,pow_succ']
  change (v^(2*k)).trace = _ + (w^(2*k)).trace
  rw [e,Matrix.trace_add,Matrix.trace_sub,Matrix.trace_mul_comm C,
    Matrix.trace_mul_cycle,hi,Matrix.one_mul,Matrix.trace_one,Matrix.trace_one]

theorem trace_system (x : Fin m → Mat n) (ps : List (StarPoly m))
    (hm : ps.length ≤ N) (hk : 2*m ≤ N) (c : ℝ) (k : ℕ) :
    let D := padded x ps hm hk
    let J := system x ps
    (testOp c k (star D*D)).trace.re =
      (N - ((2*m:ℕ):ℝ)) * n^2 + (testOp c k (Jᴴ * J)).trace.re := by
  dsimp only
  rw [pad_eq,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (inc hm n)ᴴ (inc hm n),
    inc_iso,Matrix.one_mul]
  rw [← Matrix.mul_assoc (system x ps)ᴴ, ← Matrix.mul_assoc,
    test_inc _ (inc_iso hk n)]
  simp only [Block,Idx,Fintype.card_prod,Fintype.card_fin,Complex.add_re,
    Complex.sub_re,Complex.natCast_re]
  push_cast
  ring

variable {α : Type v} {L : Filter α} {s : α → ℕ} {X : ∀ a, Fin m → Mat (s a)}
  {x : Fin m → M}

theorem system_count (h : Moments L X F x) (hn : ∀ᶠ i in L, 0 < s i)
    (B : MatrixFactorData T.FA N hN) (ps : List (StarPoly m))
    (hm : ps.length ≤ N) (hk : 2*m ≤ N) {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ᶠ i in L,
      ((low (system (X i) ps) a).card : ℝ) ≤
        (matrixKerDim B hm hk (fun j => dEval T x (ps.get j)) + δ) * (s i:ℝ)^2 := by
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
  let J := system (X i) ps
  have hpos : 0 < (s i : ℝ)^2 := by positivity
  have hcut := count_test k ha' he.le J
  simp only [Block,Idx,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul, ← sq] at hcut
  dsimp only at hi'
  rw [trace_system (X i) ps hm hk, div_lt_iff₀ hpos] at hi'
  have hh : ((2*m:ℕ):ℝ) * ε ≤ δ/3 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : ((2*m:ℕ):ℝ) ≤ N) he.le).trans_eq he'
  have hb := mul_le_mul_of_nonneg_right hh hpos.le
  have hh' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hk' hp) hpos
  change ((low J a).card:ℝ) ≤ (((2*m:ℕ):ℝ) - N * B.FN.rk d + δ) * _
  rw [mul_add (N:ℝ) _ ε,he'] at hh'
  dsimp only [J,d] at *
  push_cast at *
  linarith

end Compression.LowerFive.Ch06
