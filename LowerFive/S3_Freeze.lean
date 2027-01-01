import LowerFive.S3_Dimension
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

open scoped Classical

theorem Pay.restrict {b c : ℝ} (A : B.MN → Prop) {C : B.MN → Prop}
    (h : Pay B b C)
    (hi : ∀ a, Pay B a A → c ≤ a) :
    ∃ u : B.MN, C u ∧ ∀ a, Pay B a (fun y => A (u*y)) → c-b ≤ a := by
  obtain ⟨z,hz,hkill⟩ := h
  let u := 1 - B.FN.rs z
  have hu : z*u=0 := by rw [show u=1-B.FN.rs z from rfl,mul_sub,mul_one,(B.FN.rs_spec z).fix,sub_self]
  refine ⟨u,hkill u hu,fun a ha => ?_⟩
  have h' : Pay B b (fun y => u*y=y) :=
    ⟨z,hz,fun y hy => by dsimp only [u]; rw [sub_mul,one_mul,cancelRS B.FN hy,sub_zero]⟩
  have he := hi _ ((h'.and ha).mono le_rfl (by
    intro y hy
    exact (show u*y=y from hy.1) ▸ (show A (u*y) from hy.2)))
  linarith

theorem r_sum {ι : Type*} [Fintype ι] (f : ι → M) :
    Rop B (∑ i, f i) = ∑ i, Rop B (f i) := by
  have hop : op (∑ i, f i) = ∑ i, op (f i) :=
    map_sum (opAddEquiv : M ≃+ Mᵐᵒᵖ) f Finset.univ
  simp only [Rop,hop,map_sum]

theorem l_sum {ι : Type*} [Fintype ι] (f : ι → M) :
    L B (∑ i, f i) = ∑ i, L B (f i) := by simp [L,map_sum]

theorem inner_mul (v : B.MN) (x y : M) :
    innerJet B v (x*y)=Rop B y * innerJet B v x + L B x * innerJet B v y :=
  inner_check B v (.product x y)

theorem box_fix {p q : M} (hp : Projection p) (hq : Projection q)
    {u : B.MN} (h : box B p q * u=u) : L B p*u=u ∧ Rop B q*u=u := by
  constructor
  · calc
      _ = L B p*(box B p q*u) := by rw [h]
      _ = u := by rw [box,← mul_assoc,← mul_assoc,← l_mul,hp.sq]; exact h
  · calc
      _ = Rop B q*(box B p q*u) := by rw [h]
      _ = u := by
        rw [box,← mul_assoc,← mul_assoc,← lr,mul_assoc (L B p),← r_mul,hq.sq]
        exact h

theorem box_pin (p q : M) {u : B.MN} (h : pin B*u=u) :
    pin B*(box B p q*u)=box B p q*u := by rw [← mul_assoc,pinBox,mul_assoc,h]

theorem diag_projection (h : Partition 1 P) (v : B.MN) :
    let p := ∑ l, box B (P l) (P l)
    Projection p ∧ p * (∑ l, Rop B (P l) * (innerJet B v (P l))) = 0 := by
  intro p
  have hd (i : Fin 4) : box B (P i) (P i)*p = box B (P i) (P i) := by
    unfold p
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),
      (boxP B (h.proj i) (h.proj i)).sq]
    intro j _ hj
    rw [box_mul,h.sep i j hj.symm,box,l_zero,zero_mul]
  have hp : Projection p := by
    constructor
    · exact (Finset.sum_mul _ _ p).trans (Finset.sum_congr rfl fun i _ => hd i)
    · unfold p
      rw [star_sum]
      exact Finset.sum_congr rfl fun i _ => (boxP B (h.proj i) (h.proj i)).sa
  refine ⟨hp,?_⟩
  have eq : (∑ l, Rop B (P l) * innerJet B v (P l)) = v-p*v := by
    have one : ∑ l, Rop B (P l)=1 := by rw [← r_sum,h.tot,r_one]
    have id (i) : Rop B (P i)*Rop B (P i)=Rop B (P i) := by rw [← r_mul,(h.proj i).sq]
    simp only [innerJet,mul_sub,← mul_assoc,id,← lr,Finset.sum_sub_distrib,
      ← Finset.sum_mul,one,one_mul,p,box]
  rw [eq,mul_sub,← mul_assoc,hp.sq,sub_self]


def flagRules (P : Fin 4 → M) : Finset (Rule M) :=
  insert (.plus 0 0) (Finset.univ.biUnion (fun i => Finset.univ.image fun j => .product (P i) (P j)))

theorem flag_transport (h : Partition 1 P) {d : M → B.MN} (hd : Checks B d (flagRules P)) (i) :
    d (P i) = innerJet B (transport B d P) (P i) := by
  have zero : d 0=0 := by
    have he := hd (.plus 0 0) (Finset.mem_insert_self _ _)
    rw [tests,zero_add] at he
    exact add_left_cancel ((add_zero _).trans he).symm
  have r (j) : Rop B (P i)*(Rop B (P j)*d (P j)) -
      L B (P i)*(Rop B (P j)*d (P j)) = Rop B (P j)*d (P i) := by
    have h1 := hd (.product (P i) (P j))
      (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,
        Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩⟩))
    rw [tests] at h1
    have a := congrArg (Rop B (P j) * ·) h1
    dsimp only at a
    rw [mul_add,← mul_assoc,← r_mul,(h.proj j).sq] at a
    rw [← mul_assoc (L _ _),lr,mul_assoc (Rop B _),← mul_assoc (Rop B _) (Rop B _),← r_mul]
    by_cases hij : i=j
    · subst j
      rw [(h.proj i).sq] at a ⊢
      exact sub_eq_iff_eq_add.mpr a
    · rw [h.sep i j hij,zero,mul_zero] at a
      rw [h.sep j i (Ne.symm hij),r_zero,zero_mul]
      exact sub_eq_iff_eq_add.mpr a
  simp only [innerJet,transport,Finset.mul_sum,← Finset.sum_sub_distrib,r,
    ← Finset.sum_mul,← r_sum,h.tot,r_one,one_mul]

theorem flag_price (h : Partition 1 P) {d : M → B.MN} (hd : Checks B d (flagRules P))
    (pinD : Pinned B d) :
    Pay B (1 - ∑ l, F.tr (P l)^2) (fun y => ∀ l, d (P l) * y=0) := by
  let p := ∑ l, box B (P l) (P l)
  let u := transport B d P
  have pu : pin B*u=u := transport_pin B pinD P
  have hp : Projection p := (diag_projection B h 0).1
  have hu : p*u=0 := by
    have id : u=∑ l, Rop B (P l) * innerJet B u (P l) :=
      Finset.sum_congr rfl fun i _ => congrArg (Rop B (P i) * ·) (flag_transport B h hd i)
    exact (congrArg (p * ·) id).trans (diag_projection B h u).2
  have comm : pin B*p=p*pin B := by
    unfold p; rw [Finset.mul_sum,Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => pinBox B _ _
  have le : Piece (pin B*p) (pin B) := by
    refine subOfFix ⟨?_,?_⟩ (pinP B) (by rw [← mul_assoc,(pinP B).sq])
    · rw [mul_assoc,← mul_assoc p,← comm,mul_assoc (pin B) p p,hp.sq,← mul_assoc,(pinP B).sq]
    · rw [star_mul,hp.sa,(pinP B).sa,comm]
  have t : (N:ℝ)*B.FN.tr (pin B*p) = ∑ l, F.tr (P l)^2 := by
    unfold p
    rw [Finset.mul_sum,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (pinBoxTr B (h.proj i) (h.proj i)).trans (pow_two _).symm
  have c := pin_cost B
  rw [cost,B.FN.rk_proj (pinP B)] at c
  have hpay := pay_proj B (le.compl (pinP B)).proj u
  rw [map_sub,mul_sub,t,c] at hpay
  apply hpay.mono le_rfl
  intro y hy i
  rw [← mul_assoc,sub_mul,pu,mul_assoc,hu,mul_zero,sub_zero] at hy
  rw [flag_transport B h hd,innerJet,sub_mul,mul_assoc,mul_assoc (L _ _),hy,mul_zero,mul_zero,sub_self]


theorem box_inner (v : B.MN) (x p : M) :
    box B p p * innerJet B v x = 0 ↔ box B p (x*p) * v = box B (p*x) p * v := by
  rw [innerJet,mul_sub,sub_eq_zero,box,← mul_assoc,← mul_assoc (L B _ * Rop B _),
     mul_assoc (L B p) (Rop B p) (Rop B x),← r_mul,
     mul_assoc (L B p) (Rop B p) (L B x),← lr,← mul_assoc (L _ _) (L _ _),← l_mul]
  rfl

theorem left_box (p q s : M) (v : B.MN) :
    L B s * (box B p q * v) = box B (s*p) q * v := by
  rw [box,box,l_mul,← mul_assoc,← mul_assoc]
theorem right_box (p q s : M) (v : B.MN) :
    Rop B s * (box B p q * v) = box B p (q*s) * v := by
  rw [box,box,r_mul,← mul_assoc,← mul_assoc,← lr,mul_assoc (L _ _)]

def component (p q : M) (v : B.MN) := (2:ℝ) • (box B p (q*p)*v)

theorem component_box {p : M} (hp : Projection p) (q : M) (v : B.MN) :
    box B p p * component B p q v = component B p q v := by
  rw [component,mul_smul_comm,← mul_assoc,box_mul,hp.sq,mul_assoc,hp.sq]

theorem component_eq {p q : M} (h : comp p q=(1/2:ℝ) • p) {v : B.MN}
    (hp : box B p p * innerJet B v q=0) (hq : box B q q * innerJet B v p=0) :
    L B q * component B p q v = box B q p * v ∧
    Rop B q * component B p q v = box B p q * v := by
  rw [box_inner] at hp hq
  unfold comp at h
  constructor
  · have ht := congrArg (Rop B p * ·) hq
    dsimp only at ht
    rw [right_box,right_box,h] at ht
    rw [component,mul_smul_comm,left_box,← ht,box,box,r_scale,mul_smul_comm,smul_mul_assoc]
    norm_num [smul_smul]
  · have ht := congrArg (L B p * ·) hq
    dsimp only at ht
    rw [left_box,left_box,← mul_assoc p q p,h] at ht
    rw [component,hp,mul_smul_comm,right_box,ht,box,box,l_scale,smul_mul_assoc,smul_mul_assoc]
    norm_num [smul_smul]

def diagonal (P : Fin 4 → M) (q : M) (v : B.MN) := ∑ l, component B (P l) q v

theorem diagonal_eq (hP : Row W.X 1 P) (a : Fin 3) {v : B.MN}
    (hp : ∀ l, box B (P l) (P l) * innerJet B v (W.Q a)=0)
    (hq : ∀ l, box B (W.Q a) (W.Q a) * innerJet B v (P l)=0) :
    L B (W.Q a) * diagonal B P (W.Q a) v = L B (W.Q a) * v ∧
    Rop B (W.Q a) * diagonal B P (W.Q a) v = Rop B (W.Q a) * v := by
  have he (l) := component_eq B (half hP a l) (hp l) (hq l)
  constructor
  · rw [diagonal,Finset.mul_sum]
    simp only [fun l => (he l).1,box,← Finset.sum_mul,
      ← Finset.mul_sum,← r_sum,hP.tot,r_one,mul_one]
  · rw [diagonal,Finset.mul_sum]
    simp only [fun l => (he l).2,box,← Finset.sum_mul,
      ← l_sum,hP.tot,l_one,one_mul]


def compRules (p q : M) : Finset (Rule M) := {.product p q,.product (p*q) p}
def halfRules (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) :=
  (Finset.univ.biUnion fun l => insert (.scale (1/2) (P l))
    (compRules (P l) (W.Q a))) ∪
  (Finset.univ.biUnion fun j => compRules (W.Q a) (D P j) ∪
    {Rule.plus (P 0) (P j.succ),.scale 2 (P 0+P j.succ),.plus (D P j) 1,.unit})

theorem comp_fixed {d : M → B.MN} {p q : M} (h : Checks B d (compRules p q))
    (z : d p=0) : d (comp p q)=box B p p*d q := by
  have h1 := h (.product p q) (by simp [compRules])
  have h2 := h (.product (p*q) p) (by simp [compRules])
  rw [comp,h2,h1,z,mul_zero,mul_zero,zero_add,add_zero,box,lr,mul_assoc]

theorem fixed_D {d : M → B.MN} {a} (h : Checks B d (halfRules W P a))
    (hP : ∀ i, d (P i)=0) (j) : d (D P j)=0 := by
  have ht (r) (hr : r ∈ ({Rule.plus (P 0) (P j.succ),.scale 2 (P 0+P j.succ),
      .plus (D P j) 1,.unit} : Finset (Rule M))) :=
    h r (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
      Finset.mem_union_right _ hr⟩))
  have he := ht (.plus (D P j) 1) (by simp)
  rw [tests,show D P j + 1 = (2:ℝ) • (P 0 + P j.succ) by rw [D,sub_add_cancel],
    ht (.scale 2 (P 0+P j.succ)) (by simp),ht (.plus (P 0) (P j.succ)) (by simp),
    ht .unit (by simp),hP,hP,add_zero,smul_zero,add_zero] at he
  exact he.symm

theorem from_pairs (h : Partition 1 P) (q : M) (v : B.MN)
    (hz : ∀ j, box B q q * innerJet B v (D P j) = 0) (l) :
    box B q q * innerJet B v (P l) = 0 := by
  let f (l) := box B q q * innerJet B v (P l)
  have hp (j : Fin 3) : f j.succ = -f 0 := by
    have e := hz j
    have hc : innerJet B v (D P j) = (2:ℝ) • (innerJet B v (P 0) + innerJet B v (P j.succ)) := by
      simp only [D,innerJet,r_sub,l_sub,r_scale,l_scale,r_one,l_one,sub_mul,one_mul,
        smul_mul_assoc]
      simp only [Rop,L,op_add,map_add,add_mul]
      module
    rw [hc,mul_smul_comm,mul_add] at e
    exact eq_neg_of_add_eq_zero_right ((smul_eq_zero.mp e).resolve_left (by norm_num))
  have sum : ∑ i, f i=0 := by
    simp only [f,innerJet,← Finset.mul_sum,Finset.sum_sub_distrib,← Finset.sum_mul,
      ← r_sum,← l_sum,h.tot,r_one,l_one,sub_self,mul_zero]
  rw [Fin.sum_univ_succ] at sum
  simp only [hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin] at sum
  have h0 : f 0=0 := by
    apply (smul_eq_zero.mp (show (2:ℝ) • f 0=0 by
      rw [two_smul]
      exact neg_eq_zero.mp (by rw [← sum]; abel))).resolve_left (by norm_num)
  change f l=0
  cases l using Fin.cases with
  | zero => exact h0
  | succ i => rw [hp,h0,neg_zero]

theorem implement_diagonal (hP : Row W.X 1 P) {a} {d : M → B.MN}
    (hc : Checks B d (halfRules W P a)) (h0 : ∀ i, d (P i)=0) (v : B.MN)
    (hq : adjust B d v (W.Q a)=0) (ht : ∀ j, adjust B d v (Tj W P a j)=0) :
    L B (W.Q a) * diagonal B P (W.Q a) v = L B (W.Q a) * v ∧
    Rop B (W.Q a) * diagonal B P (W.Q a) v = Rop B (W.Q a) * v := by
  apply diagonal_eq B hP a
  · intro l
    have h (r) (hr : r ∈ insert (.scale (1/2) (P l)) (compRules (P l) (W.Q a))) :=
      hc r (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,hr⟩))
    have e := comp_fixed B (p := P l) (q := W.Q a)
      (fun r hr => h r (Finset.mem_insert_of_mem hr)) (h0 l)
    rw [half hP,h (.scale (1/2) (P l)) (Finset.mem_insert_self _ _),h0,smul_zero] at e
    rw [adjust,sub_eq_zero] at hq
    rw [← hq,← e]
  · apply from_pairs B hP.toPartition
    intro j
    have e := ht j
    rw [Tj,comp_fixed B (q := D P j) (fun r hr => adjust_check B v hc r
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_union_left _ hr⟩))) hq,
      adjust,fixed_D B hc h0,_root_.zero_sub,mul_neg,neg_eq_zero] at e
    exact e

