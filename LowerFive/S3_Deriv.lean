import LowerFive.S3_RectUnion
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}
open StarPoly MulOpposite
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)

def cost (x : B.MN) := (N : ℝ) * B.FN.rk x

/-- Killing a family of observables on a common right subspace. -/
def Pay (d : ℝ) (C : B.MN → Prop) : Prop :=
  ∃ z : B.MN, cost B z ≤ d ∧ ∀ y, z*y=0 → C y

variable {B}
theorem Pay.mono {a b : ℝ} {p q : B.MN → Prop} (h : Pay B a p) (le : a ≤ b)
    (w : ∀ y, p y → q y) : Pay B b q := by
  obtain ⟨z,hz,h⟩ := h
  exact ⟨z,hz.trans le,fun y hy => w y (h y hy)⟩

theorem Pay.and {a b : ℝ} {p q : B.MN → Prop} (h : Pay B a p) (k : Pay B b q) :
    Pay B (a+b) (fun y => p y ∧ q y) := by
  obtain ⟨x,hx,h⟩ := h
  obtain ⟨z,hz,k⟩ := k
  obtain ⟨j,hj,_,ht⟩ := U06.join B.FN (B.FN.rs_spec x).proj (B.FN.rs_spec z).proj
  refine ⟨j,?_,fun y hy => ⟨h y ?_,k y ?_⟩⟩
  · rw [cost,B.FN.rk_proj hj.proj]
    rw [← B.FN.rk_right,← B.FN.rk_right] at ht
    apply le_trans (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg N))
    rw [mul_add]
    exact add_le_add hx hz
  · have e := (hj.upper (B.FN.rs x) (by simp)).right
    rw [← (B.FN.rs_spec x).fix,mul_assoc,← e,mul_assoc,hy,mul_zero,mul_zero]
  · have e := (hj.upper (B.FN.rs z) (by simp)).right
    rw [← (B.FN.rs_spec z).fix,mul_assoc,← e,mul_assoc,hy,mul_zero,mul_zero]

theorem pay_sum {ι : Type*} [Fintype ι] {d : ι → ℝ} {P : ι → B.MN → Prop}
    (h : ∀ i, Pay B (d i) (P i)) : Pay B (∑ i, d i) (fun y => ∀ i, P i y) := by
  classical
  suffices ∀ s : Finset ι, Pay B (∑ i ∈ s, d i) (fun y => ∀ i ∈ s, P i y) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0,?_,by simp⟩
    have hp : Projection (0:B.MN) := ⟨zero_mul _,star_zero _⟩
    simp [cost,B.FN.rk_proj hp]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply ((h i).and ih).mono le_rfl
    simp

theorem Pay.bound {d : ℝ} {x : B.MN} (h : Pay B d (fun y => x*y=0)) :
    cost B x ≤ d := by
  obtain ⟨z,hz,h⟩ := h
  have hc := h (1-B.FN.rs z) (by rw [mul_sub,mul_one,(B.FN.rs_spec z).fix,sub_self])
  dsimp only at hc
  rw [mul_sub,mul_one,sub_eq_zero] at hc
  have hr := B.FN.rk_mul_right x (B.FN.rs z)
  rw [← hc,B.FN.rk_proj (B.FN.rs_spec z).proj,← B.FN.rk_right] at hr
  exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)).trans hz

variable (B)
def L (x : M) : B.MN := B.ι (T.L x)
def Rop (x : M) : B.MN := B.ι (T.R (op x))
def box (p q : M) := L B p * Rop B q
def pivot (hn : 0 < N) : Fin N := ⟨0,hn⟩
def pin := B.e (pivot (hn := hn)) (pivot (hn := hn))

theorem l_mul (p q : M) : L B (p*q) = L B p * L B q := by simp [L]
theorem r_mul (p q : M) : Rop B (p*q) = Rop B q * Rop B p := by simp [Rop]
theorem lr (p q : M) : L B p * Rop B q = Rop B q * L B p := by
  unfold L Rop
  rw [← map_mul,← map_mul,T.comm]
theorem l_sub (p q : M) : L B (p-q) = L B p - L B q := by simp [L]
theorem r_sub (p q : M) : Rop B (p-q) = Rop B p - Rop B q := by simp [Rop]
theorem l_one : L B 1 = 1 := by simp [L]
theorem r_one : Rop B 1 = 1 := by simp [Rop]
theorem l_zero : L B 0 = 0 := by simp [L]
theorem r_zero : Rop B 0 = 0 := by simp [Rop]
theorem pinL (p : M) : pin B * L B p = L B p * pin B := B.comm_e _ _ _
theorem pinR (p : M) : pin B * Rop B p = Rop B p * pin B := B.comm_e _ _ _

theorem box_mul (p q r s : M) : box B p q * box B r s = box B (p*r) (s*q) := by
  simp only [box,l_mul,r_mul]
  rw [mul_assoc,← mul_assoc (Rop _ _),← lr]
  simp only [mul_assoc]

theorem boxP {p q : M} (hp : Projection p) (hq : Projection q) : Projection (box B p q) := by
  have h := rectP T hp hq
  have he : box B p q = B.ι (rect T p q) := (map_mul B.ι _ _).symm
  rw [he]
  exact ⟨by rw [← map_mul,h.sq],by rw [← map_star,h.sa]⟩

theorem pinP : Projection (pin B) :=
  ⟨by simp [pin,B.mul_e],by rw [pin,B.star_e]⟩

theorem pinBox (p q : M) : pin B * box B p q = box B p q * pin B := by
  rw [box,← mul_assoc,pinL,mul_assoc,pinR,← mul_assoc]

theorem pinBoxP {p q : M} (hp : Projection p) (hq : Projection q) : Projection (pin B * box B p q) := by
  constructor
  · rw [mul_assoc,← mul_assoc (box _ _ _),← pinBox,
      mul_assoc (pin B) (box _ _ _) (box _ _ _),(boxP B hp hq).sq,← mul_assoc,(pinP B).sq]
  · rw [star_mul,(pinP B).sa,(boxP B hp hq).sa,pinBox]

theorem pinBoxTr {p q : M} (hp : Projection p) (hq : Projection q) :
    (N:ℝ) * B.FN.tr (pin B * box B p q) = F.tr p * F.tr q := by
  have he : box B p q = B.ι (rect T p q) := (map_mul B.ι _ _).symm
  rw [he,pin,II1.tr_eq_re,B.tau_entry,if_pos rfl,tau_real T.FA (rectP T hp hq),rectTr T hp hq,
    ← Complex.ofReal_natCast,← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re,
    mul_inv_cancel_left₀ (by positivity : (N:ℝ) ≠ 0)]

theorem pay_proj {p : B.MN} (hp : Projection p) (x : B.MN) :
    Pay B ((N:ℝ)*B.FN.tr p) (fun y => p*(x*y)=0) := by
  refine ⟨p*x,?_,fun y hy => by dsimp only; rwa [← mul_assoc]⟩
  exact mul_le_mul_of_nonneg_left ((B.FN.rk_mul_left _ _).trans_eq (B.FN.rk_proj hp)) (Nat.cast_nonneg _)


theorem pay_box {p q : M} (hp : Projection p) (hq : Projection q) {x : B.MN} (hx : pin B*x=x) :
    Pay B (F.tr p*F.tr q) (fun y => box B p q * (x*y) = 0) := by
  have h := pay_proj B (pinBoxP B hp hq) x
  rw [pinBoxTr B hp hq] at h
  exact h.mono le_rfl fun y hy => by
    rwa [pinBox, mul_assoc,← mul_assoc (pin B),hx] at hy

theorem pay_except {p q s t : M} (hp : Projection p) (hq : Projection q)
    (hs : Piece s p) (ht : Piece t q) {x : B.MN} (hx : pin B*x=x) :
    Pay B (F.tr p*F.tr q-F.tr s*F.tr t) (fun y => box B p q * (x*y) = box B s t * (x*y)) := by
  have sub : Piece (pin B * box B s t) (pin B * box B p q) := by
    refine subOfFix (pinBoxP B hs.proj ht.proj) (pinBoxP B hp hq) ?_
    rw [mul_assoc,← mul_assoc (box _ _ _),← pinBox,mul_assoc (pin B) (box _ _ _) (box _ _ _),
      box_mul,hs.left,ht.right,← mul_assoc,(pinP B).sq]
  have h := pay_proj B (sub.compl (pinBoxP B hp hq)).proj x
  rw [map_sub,mul_sub,pinBoxTr B hp hq,pinBoxTr B hs.proj ht.proj] at h
  apply h.mono le_rfl
  intro y hy
  dsimp only at hy ⊢
  rw [sub_mul,sub_eq_zero,pinBox,pinBox B s,mul_assoc,mul_assoc (box B s t),← mul_assoc (pin B),hx] at hy
  exact hy

def Tangent (p : M) (x : B.MN) := Rop B p*x+L B p*x=x

theorem tangent_parts {p : M} (hp : Projection p) {x : B.MN} (h : Tangent B p x) :
    box B p (1-p)*x=L B p*x ∧ box B (1-p) p*x=Rop B p*x := by
  have hz := congrArg (L B p * ·) h
  change L B p*(Rop B p*x+L B p*x) = L B p*x at hz
  rw [mul_add,← mul_assoc (L _ _) (L _ _),← l_mul,hp.sq,add_eq_right] at hz
  constructor
  · rw [box,r_sub,r_one,mul_assoc,sub_mul,one_mul,mul_sub,hz,sub_zero]
  · rw [box,l_sub,l_one,mul_assoc,sub_mul,one_mul,hz,sub_zero]

theorem pay_tangent {p : M} (hp : Projection p) {x : B.MN} (hx : pin B*x=x) :
    Pay B (2*F.tr p*(1-F.tr p)) (fun y => Tangent B p (x*y) → x*y=0) := by
  have a := (pay_box B hp (complP hp) hx).and (pay_box B (complP hp) hp hx)
  refine a.mono (by rw [map_sub,F.traceFacts.one]; exact le_of_eq (by ring)) ?_
  intro y hy ht
  obtain ⟨ha,hb⟩ := tangent_parts B hp ht
  unfold Tangent at ht
  rw [← ha,← hb,hy.1,hy.2,add_zero] at ht
  exact ht.symm


section Matrix
variable {k m : ℕ} (hk : k ≤ N)

def idx (j : Fin k) : Fin N := ⟨j.val,lt_of_lt_of_le j.isLt hk⟩
def rowAt (x : B.MN) (j : Fin k) := B.e (pivot hn) (idx hk j) * x

theorem rowPin (x : B.MN) (j : Fin k) : pin B * rowAt B hk x j = rowAt B hk x j := by
  rw [pin,rowAt,← mul_assoc,B.mul_e,if_pos rfl]

theorem matDom (hm : m ≤ N) (d : Fin m → Fin k → T.A) :
    encodeMatrix B hm hk d * domProj B hk = encodeMatrix B hm hk d := by
  have eq (j l : Fin k) : idx hk j = idx hk l ↔ j = l :=
    ⟨fun h => Fin.ext (congrArg (fun x : Fin N => x.val) h),congrArg (idx hk)⟩
  unfold encodeMatrix domProj
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum,Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [mul_assoc,← B.comm_e,← mul_assoc,B.mul_e,if_pos rfl]
  · intro l _ hl
    erw [mul_assoc,← B.comm_e,← mul_assoc,B.mul_e,if_neg ((eq j l).not.mpr hl.symm),zero_mul]

theorem matRow (hm : m ≤ N) (d : Fin m → Fin k → T.A) (x : B.MN) (i : Fin m) :
    rowAt B hm (encodeMatrix B hm hk d * x) i =
    ∑ j, B.ι (d i j) * rowAt B hk x j := by
  rw [rowAt,← mul_assoc,encodeMatrix,Finset.mul_sum,Finset.sum_eq_single_of_mem i
    (Finset.mem_univ i)]
  · rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    erw [← mul_assoc,B.mul_e,if_pos rfl,B.comm_e,mul_assoc]
    rfl
  · intro l _ hl
    rw [Finset.mul_sum]
    apply Finset.sum_eq_zero
    intro j _
    erw [← mul_assoc,B.mul_e,if_neg (show idx hm i ≠ idx hm l from
      fun h => hl (Fin.ext (show l.val = i.val from congrArg (fun x : Fin N => x.val) h.symm))),zero_mul]

theorem coord_zero (s : Finset (Fin k)) (x y : B.MN)
    (h : ∀ j ∈ s, rowAt B hk x j * y = 0) : (coordProj B hk s * x)*y=0 := by
  rw [coordProj,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro j hj
  have e := congrArg (B.e (idx hk j) (pivot hn) * ·) (h j hj)
  dsimp only [rowAt] at e
  rw [← mul_assoc,← mul_assoc,B.mul_e,if_pos rfl,mul_zero] at e
  exact e
end Matrix

section Jet
variable {n : ℕ} (w : Fin n → M) (d : Fin (2*n) → B.MN)

def jet (p : StarPoly n) := ∑ k, B.ι (dEval T w p k)*d k

theorem jet_add (p q : StarPoly n) : jet B w d (.add p q) = jet B w d p + jet B w d q := by
  simp only [jet,dEval,map_add,add_mul,Finset.sum_add_distrib]
theorem jet_neg (p : StarPoly n) : jet B w d (.neg p) = - jet B w d p := by
  simp only [jet,dEval,map_neg,neg_mul,Finset.sum_neg_distrib]
theorem jet_const (c : ℂ) : jet B w d (.const c) = 0 := by simp [jet,dEval]
theorem jet_mul (p q : StarPoly n) :
    jet B w d (.mul p q) = Rop B (eval w q) * jet B w d p + L B (eval w p) * jet B w d q := by
  simp only [jet,dEval,map_add,map_mul,add_mul,Finset.sum_add_distrib,
    L,Rop,Finset.mul_sum,mul_assoc]

def ix (i : Fin n) : Fin (2*n) := ⟨2*i.val,Nat.mul_lt_mul_of_pos_left i.isLt (by decide)⟩
def ix' (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by
  have he := Nat.mul_le_mul_left 2 i.isLt
  change 2 * (i.val + 1) ≤ 2 * n at he
  rw [Nat.mul_succ] at he
  exact he⟩

theorem jet_var (i : Fin n) : jet B w d (.var i) = d (ix i) := by
  rw [jet,Finset.sum_eq_single_of_mem (ix i) (Finset.mem_univ _)]
  · erw [dEval,if_pos rfl,map_one,one_mul]
  · intro k _ h
    erw [dEval,if_neg (fun he => h (Fin.ext he)),map_zero,zero_mul]

theorem jet_star (i : Fin n) : jet B w d (.varStar i) = d (ix' i) := by
  rw [jet,Finset.sum_eq_single_of_mem (ix' i) (Finset.mem_univ _)]
  · erw [dEval,if_pos rfl,map_one,one_mul]
  · intro k _ h
    erw [dEval,if_neg (fun he => h (Fin.ext he)),map_zero,zero_mul]

def kernelMat (eqs : List (StarPoly n)) (hm : eqs.length ≤ N) (hk : 2*n ≤ N) :=
  let MD := encodeMatrix B hm hk (fun i k => dEval T w (eqs.get i) k)
  domProj B hk - B.FN.rs (MD * domProj B hk)

theorem jet_kernel (eqs : List (StarPoly n)) (hm : eqs.length ≤ N) (hk : 2*n ≤ N)
    (y : B.MN) (p : StarPoly n) (hp : p ∈ eqs) :
    jet B w (fun k => rowAt B hk (kernelMat B w eqs hm hk) k * y) p = 0 := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
  let A := encodeMatrix B hm hk (fun i k => dEval T w (eqs.get i) k)
  have ha : A * domProj B hk = A := matDom B hk hm _
  have hz : A * kernelMat B w eqs hm hk = 0 := by
    change A*(domProj B hk - B.FN.rs (A * domProj B hk)) = 0
    rw [mul_sub,ha,(B.FN.rs_spec A).fix,sub_self]
  rw [jet]
  simp_rw [← mul_assoc]
  rw [← Finset.sum_mul,← matRow B hk hm (fun i k => dEval T w (eqs.get i) k) _ i]
  change rowAt B hm (A * _) i * y = 0
  rw [hz,rowAt,mul_zero,zero_mul]

def subPoly (p q : StarPoly n) := p.add q.neg
theorem jet_sub (p q : StarPoly n) :
    jet B w d (subPoly p q)=jet B w d p - jet B w d q := by rw [subPoly,jet_add,jet_neg,sub_eq_add_neg]
theorem eval_sub (p q : StarPoly n) :
    eval w (subPoly p q)=eval w p - eval w q := by rw [subPoly,eval,eval,sub_eq_add_neg]
end Jet

