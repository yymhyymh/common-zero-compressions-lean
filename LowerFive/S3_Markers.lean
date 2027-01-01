import LowerFive.S3_Gauge
import Nodes.U33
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

theorem supportL (x : M) {u : B.MN} (hx : L B x*u=0) : L B (F.rs x)*u=0 := by
  rw [← U33.rs_gram F x]
  exact (ampLeg B (leftLeg T)).zero (show star (star x*x)=_ by simp)
    (show L B (star x*x)*u=0 by rw [l_mul,mul_assoc,hx,mul_zero])

theorem supportR (x : M) {u : B.MN} (hx : Rop B x*u=0) : Rop B (F.ls x)*u=0 := by
  have eq : F.ls x = F.rs (star x) := by rw [← F.ls_star,star_star]
  rw [eq,← U33.rs_gram F (star x),star_star]
  exact (ampLeg B (rightLeg T)).zero (show star (x*star x)=x*star x by simp)
    (show Rop B (x*star x)*u=0 by rw [r_mul,mul_assoc,hx,mul_zero])

theorem block_recover {p E : M} (hp : Projection p) (he : Projection E) {x : B.MN}
    (hx : box B p p*x=x) (hl : L B E*x=0) (hr : Rop B E*x=0)
    (h0 : box B (p-F.ls (p*E)) (p-F.ls (p*E))*x=0) : x=0 := by
  obtain ⟨l,r⟩ := box_fix B hp hp hx
  have a := supportL B (E*p) (u := x) (by rw [l_mul,mul_assoc,l,hl])
  rw [← F.ls_star,star_mul,hp.sa,he.sa] at a
  have b := supportR B (p*E) (u := x) (by rw [r_mul,mul_assoc,r,hr])
  rwa [box,mul_assoc,l_sub,r_sub,sub_mul (Rop B p),r,b,sub_zero,sub_mul,l,a,sub_zero] at h0

theorem block_pay (W : CommonPieceWitness F e) (P : Fin 4 → M) {l : Fin 4}
    (hp : Projection (P l)) (x : Fin 3 → B.MN) (pinX : ∀ a, pin B*x a=x a)
    (hx : ∀ a, box B (P l) (P l)*x a=x a) :
    Pay B (F.tr (P l)^2+2*(F.tr (P l)-(e-z W P l))^2)
      (fun y => (∀ a, L B W.E * (x a*y)=L B W.E * (x 0*y)) →
        (∀ a, Rop B W.E * (x a*y)=Rop B W.E * (x 0*y)) → ∀ a, x a*y=0) := by
  let b := P l-F.ls (P l*W.E)
  have pb : Projection b :=
    (((F.ls_spec (P l*W.E)).least _ hp (by rw [← mul_assoc,hp.sq])).compl hp).proj
  have tb : F.tr b=F.tr (P l)-(e-z W P l) := by
    unfold b
    rw [map_sub,(H_spec W P l).2.2,sub_sub_cancel]; rfl
  apply ((pay_box B hp hp (pinX 0)).and ((pay_box B pb pb (pinX 1)).and
    (pay_box B pb pb (pinX 2)))).mono (by rw [tb]; exact le_of_eq (by ring))
  intro y hy hL hR a
  have z : x 0*y=0 := by rw [← hx 0,mul_assoc]; exact hy.1
  have k (j) (hz : box B b b*(x j*y)=0) : x j*y=0 :=
    block_recover B hp W.projE (by rw [← mul_assoc,hx]) (by rw [hL,z,mul_zero])
      (by rw [hR,z,mul_zero]) hz
  fin_cases a
  · exact z
  · exact k 1 hy.2.1
  · exact k 2 hy.2.2

theorem diagonal_read (h : Partition 1 P) (q : M) (v : B.MN) (l) :
    L B (P l)*diagonal B P q v=component B (P l) q v ∧
    Rop B (P l)*diagonal B P q v=component B (P l) q v := by
  have fix := box_fix B (h.proj l) (h.proj l) (component_box B (h.proj l) q v)
  constructor
  · rw [diagonal,Finset.mul_sum,Finset.sum_eq_single_of_mem l (Finset.mem_univ _),fix.1]
    intro j _ hj
    rw [component,mul_smul_comm,left_box,h.sep l j hj.symm,box,l_zero,zero_mul,zero_mul,smul_zero]
  · rw [diagonal,Finset.mul_sum,Finset.sum_eq_single_of_mem l (Finset.mem_univ _),fix.2]
    intro j _ hj
    rw [component,mul_smul_comm,right_box,mul_assoc q,h.sep j l hj,mul_zero,box,r_zero,mul_zero,
      zero_mul,smul_zero]

def mark (E : M) (d w x : B.MN) := Rop B E*(d-x)+w
def dualMark (E : M) (d w x : B.MN) := L B E*(d+x)-w

def remaining (W : CommonPieceWitness F e) (P : Fin 4 → M) :=
  ∑ l, (F.tr (P l)^2 + 2*(F.tr (P l) - (e-z W P l))^2)

theorem remaining_pay (hP : Row W.X 1 P) (d w : B.MN)
    {v : Fin 3 → B.MN} (hv : ∀ a, pin B*v a=v a) :
    let X := fun a => diagonal B P (W.Q a) (v a)
    Pay B (remaining W P) (fun y => (∀ a, mark B W.E d w (X a)*y=0 ∧
      dualMark B W.E d w (X a)*y=0) → ∀ a, X a*y=0) := by
  intro X
  let x := fun l a => component B (P l) (W.Q a) (v a)
  have px (l a) : pin B*x l a=x l a := by
    unfold x component
    rw [mul_smul_comm,box_pin B _ _ (hv a)]
  have h := pay_sum (fun l => block_pay B W P (hP.proj l) (x l) (px l)
    (fun a => component_box B (hP.proj l) _ _))
  apply h.mono le_rfl
  intro y hy hz a
  have same (a) : L B W.E*(X a*y)=L B W.E*(X 0*y) ∧
      Rop B W.E*(X a*y)=Rop B W.E*(X 0*y) := by
    have l := (hz a).2.trans (hz 0).2.symm
    have r := (hz a).1.trans (hz 0).1.symm
    simp only [dualMark,sub_mul,sub_left_inj,mul_add,add_mul,add_right_inj,mul_assoc] at l
    simp only [mark,add_mul,add_left_inj,mul_sub,sub_mul,sub_right_inj,mul_assoc] at r
    exact ⟨l,r⟩
  change (∑ l, x l a)*y=0
  rw [Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro l _
  have read (j) : L B (P l)*X j=x l j ∧ Rop B (P l)*X j=x l j :=
    diagonal_read B hP.toPartition _ _ l
  apply hy l _ _ a
  · intro j
    rw [← (read j).2,← (read 0).2,mul_assoc,mul_assoc (Rop _ _) _ y,← mul_assoc,lr,
      mul_assoc,(same j).1,← mul_assoc (L _ _) (Rop _ _),lr,mul_assoc]
  · intro j
    rw [← (read j).1,← (read 0).1,mul_assoc,mul_assoc (L _ _) _ y,← mul_assoc,← lr,
      mul_assoc,(same j).2,← mul_assoc (Rop _ _) (L _ _),← lr,mul_assoc]


def markRules (W : CommonPieceWitness F e) :=
  insert (Rule.product W.E W.E) (Finset.univ.biUnion fun a =>
    {Rule.product (W.Q a) W.E,Rule.product W.E (W.Q a)})

theorem marks_box {d : M → B.MN} {a} (h : Checks B d (markRules W))
    {w X : B.MN} (hw : box B W.E W.E*w=w) (hq : adjust B d X (W.Q a)=0) :
    box B (W.Q a) W.E*mark B W.E (d W.E) w X = mark B W.E (d W.E) w X ∧
    box B W.E (W.Q a)*dualMark B W.E (d W.E) w X = dualMark B W.E (d W.E) w X := by
  have eq := qPiece W a
  have ck := adjust_check B X h
  have l := ck (.product (W.Q a) W.E) (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,by simp⟩))
  have r := ck (.product W.E (W.Q a)) (Finset.mem_insert_of_mem
    (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,by simp⟩))
  rw [tests,eq.left,hq,mul_zero,zero_add] at l
  rw [tests,eq.right,hq,mul_zero,add_zero] at r
  have lw : box B (W.Q a) W.E*w=w := by
    calc
      _ = box B (W.Q a) W.E*(box B W.E W.E*w) := by rw [hw]
      _ = w := by rw [← mul_assoc,box_mul,eq.left,W.projE.sq,hw]
  have rw' : box B W.E (W.Q a)*w=w := by
    calc
      _ = box B W.E (W.Q a)*(box B W.E W.E*w) := by rw [hw]
      _ = w := by rw [← mul_assoc,box_mul,eq.right,W.projE.sq,hw]
  have kl : L B (W.Q a)*(d W.E-Rop B W.E*X)=d W.E-Rop B W.E*X := by
    rw [adjust,innerJet,show d W.E-(Rop B W.E*X-L B W.E*X)=d W.E-Rop B W.E*X+L B W.E*X by abel,mul_add,← mul_assoc (L _ _) (L _ _),← l_mul,eq.left,
      add_left_inj] at l
    exact l.symm
  have kr : Rop B (W.Q a)*(d W.E+L B W.E*X)=d W.E+L B W.E*X := by
    rw [adjust,innerJet,show d W.E-(Rop B W.E*X-L B W.E*X)=d W.E+L B W.E*X-Rop B W.E*X by abel,mul_sub,← mul_assoc (Rop _ _) (Rop _ _),
      ← r_mul,eq.right,sub_left_inj] at r
    exact r.symm
  have el : Rop B W.E*(d W.E-X) = Rop B W.E*(d W.E-Rop B W.E*X) := by
    rw [mul_sub,mul_sub,← mul_assoc,← r_mul,W.projE.sq]
  have er : L B W.E*(d W.E+X) = L B W.E*(d W.E+L B W.E*X) := by
    rw [mul_add,mul_add,← mul_assoc,← l_mul,W.projE.sq]
  constructor
  · rw [mark,mul_add,lw,el,box,mul_assoc,← mul_assoc (Rop _ _) (Rop _ _),← r_mul,
      W.projE.sq,← mul_assoc,lr,mul_assoc,kl]
  · rw [dualMark,mul_sub,rw',er,box,lr,mul_assoc,← mul_assoc (L _ _) (L _ _),← l_mul,
      W.projE.sq,← mul_assoc,← lr,mul_assoc,kr]


theorem mark_pin {p : M} {d w X : B.MN} (hd : pin B*d=d) (hw : pin B*w=w)
    (hx : pin B*X=X) :
    pin B * mark B p d w X=mark B p d w X ∧
    pin B * dualMark B p d w X=dualMark B p d w X := by
  constructor
  · rw [mark,mul_add,hw,← mul_assoc,pinR,mul_assoc,mul_sub,hd,hx]
  · rw [dualMark,mul_sub,hw,← mul_assoc,pinL,mul_assoc,mul_add,hd,hx]

theorem mark_eq {p q : M} (hp : Piece p q) {v X d w : B.MN}
    (h : L B q*X=L B q*v ∧ Rop B q*X=Rop B q*v) :
    mark B p d w X=mark B p d w v ∧ dualMark B p d w X=dualMark B p d w v := by
  have l := congrArg (L B p * ·) h.1
  have r := congrArg (Rop B p * ·) h.2
  simp only [← mul_assoc,← l_mul,hp.right] at l
  simp only [← mul_assoc,← r_mul,hp.left] at r
  simp only [mark,dualMark,mul_add,mul_sub,l,r,and_self]

def MarkerPrice (T : TensorOpData F) (W : CommonPieceWitness F e) (P : Fin 4 → M)
    (U : Fin 3 → M) (s : Finset (Rule M)) (loss : ℝ) : Prop :=
  ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn) (d : M → B.MN)
    (v : Fin 3 → B.MN) (w : B.MN), Pinned B d → Checks B d s →
    Checks B d (markRules W) → (∀ i, d (P i)=0) → pin B*w=w →
    box B W.E W.E*w=w → (∀ a, pin B*v a=v a) →
    (∀ a, ∀ x ∈ generators W P a (U a), adjust B d (v a) x=0) →
    Pay B (3*e-loss) (fun y => ∀ a, mark B W.E (d W.E) w (v a)*y=0 ∧
      dualMark B W.E (d W.E) w (v a)*y=0)

theorem price_zero (T : TensorOpData F) (W : CommonPieceWitness F e) (P : Fin 4 → M)
    (U : Fin 3 → M) : MarkerPrice T W P U ∅ 0 := by
  intro n hn B d v w pd _ check _ pw hw pv fix
  have h (a) : Pay B e (fun y => mark B W.E (d W.E) w (v a)*y=0 ∧
      dualMark B W.E (d W.E) w (v a)*y=0) := by
    obtain ⟨l,r⟩ := marks_box B (a := a) check hw (fix a _ (Finset.mem_insert_self _ _))
    obtain ⟨pl,pr⟩ := mark_pin B (p := W.E) (pd W.E) pw (pv a)
    apply ((pay_box B (qHalf W a).1 W.projE pl).and (pay_box B W.projE (qHalf W a).1 pr)).mono
      (by rw [W.trE,(qHalf W a).2]; exact le_of_eq (by ring))
    intro y hy
    simpa only [← mul_assoc,l,r] using hy
  apply (pay_sum h).mono _ (fun _ h => h)
  rw [Fin.sum_univ_three]; exact le_of_eq (by ring)

theorem recover {U : Fin 3 → M} (hP : Row W.X 1 P) {d : M → B.MN} {v : Fin 3 → B.MN}
    {w : Tags → B.MN} (hd : ∀ l, d (P l)=0) (hv : ∀ a i,
      box B (atom W P a i) (atom W P a i)*v a=w (some (a,i)))
    (fix : ∀ a, ∀ x ∈ generators W P a (U a), adjust B d (v a) x=0)
    {y : B.MN} (hy : ∀ a, L B (W.Q a)*(v a*y)=0 ∧ Rop B (W.Q a)*(v a*y)=0)
    (he : d W.E*y=0) (hw : w none*y=0) :
    (∀ i, d (base W P i)*y=0) ∧ ∀ i, w i*y=0 := by
  have q (a) : d (W.Q a)*y=0 := by
    have t := fix a _ (Finset.mem_insert_self _ _)
    rw [adjust,sub_eq_zero] at t
    rw [t,innerJet,sub_mul,mul_assoc,mul_assoc (L _ _),(hy a).1,(hy a).2,sub_self]
  constructor
  · intro i
    unfold base
    split_ifs
    · exact he
    · exact q _
    · rw [hd,zero_mul]
  · rintro (_|⟨a,i⟩)
    · exact hw
    · have hp := atomPiece hP a i
      have z : box B (atom W P a i) (atom W P a i) * Rop B (W.Q a) =
          box B (atom W P a i) (atom W P a i) := by
        rw [box,mul_assoc,← r_mul,hp.left]
      rw [← hv,mul_assoc,← z,mul_assoc,(hy a).2,mul_zero]


theorem master_ceiling
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P)
    (U : Fin 3 → M) (hu : ∀ a, CentralCut W P a (U a))
    {s : Finset (Rule M)} {loss : ℝ} (price : MarkerPrice T W P U s loss)
    (δ : ℝ) (hd : 0 < δ) : 3/2-e-e^2 ≤ ceilingDim W P loss + δ := by
  let rules := s ∪ (markRules W ∪ Finset.univ.biUnion (halfRules W P))
  obtain ⟨n,hn,B,d,w,v,pd,check,h0,pw,bw,pv,bv,fix,lower⟩ :=
    freeze_rows F T hMF e W P hP hBase U hu rules hd
  have cs : Checks B d s := fun r hr => check _ (Finset.mem_union_left _ hr)
  have cm : Checks B d (markRules W) := fun r hr => check _
    (Finset.mem_union_right _ (Finset.mem_union_left _ hr))
  have ch (a) : Checks B d (halfRules W P a) := fun r hr => check _
    (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hr⟩)))
  have he (a) := implement_diagonal B hP (ch a) h0 (v a) (fix a _ (Finset.mem_insert_self _ _))
    (fun j => fix a _ (by simp [generators]))
  have pc := price B d v (w none) pd cs cm h0 (pw none) (bw none) pv fix
  have pr := remaining_pay B hP (d W.E) (w none) pv
  suffices 3/2-e-e^2 + (e^2 + ∑ a, c W P a) - (1 - ∑ l, F.tr (P l)^2) - δ ≤
      3*e-loss + remaining W P by
    unfold remaining at this
    unfold ceilingDim
    linarith only [this]
  apply lower
  apply (pc.and pr).mono le_rfl
  intro y hy
  let X (a) := diagonal B P (W.Q a) (v a)
  have hz (a) : mark B W.E (d W.E) (w none) (X a)*y=0 ∧
      dualMark B W.E (d W.E) (w none) (X a)*y=0 := by
    have eq := mark_eq B (d := d W.E) (w := w none) (qPiece W a) (he a)
    unfold X
    rw [eq.1,eq.2]
    exact hy.1 a
  have hx : ∀ a, X a*y=0 := hy.2 hz
  have hq (a) : L B (W.Q a)*(v a*y)=0 ∧ Rop B (W.Q a)*(v a*y)=0 := by
    have l : L B (W.Q a)*X a=L B (W.Q a)*v a := (he a).1
    have r : Rop B (W.Q a)*X a=Rop B (W.Q a)*v a := (he a).2
    rw [← mul_assoc,← mul_assoc,l.symm,r.symm,mul_assoc,mul_assoc (Rop _ _),hx,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨hl,hr⟩ := hz 0
  simp only [mark,dualMark,add_mul,sub_mul,mul_assoc,hx,sub_zero,add_zero] at hl hr
  have ee := cm (.product W.E W.E) (Finset.mem_insert_self _ _)
  rw [tests,W.projE.sq] at ee
  have de : d W.E*y=0 := by
    calc
      _ = (Rop B W.E*d W.E+L B W.E*d W.E)*y := congrArg (· * y) ee
      _ = _ := by rw [add_mul,mul_assoc,mul_assoc (L _ _),sub_eq_zero.mp hr,hl]
  rw [de,mul_zero,zero_add] at hl
  exact recover B hP h0 bv fix hq de hl

theorem master_83
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P)
    (U : Fin 3 → M) (hu : ∀ a, CentralCut W P a (U a))
    {s : Finset (Rule M)} {loss : ℝ} (price : MarkerPrice T W P U s loss) :
    loss + (∑ a, c W P a) - 2*v F P ≤ 8*e^2 + J W P :=
  master_of_ceiling hP (master_ceiling F T hMF e W P hP hBase U hu price)

theorem central_G (hP : Row W.X 1 P) (a : Fin 3) : CentralCut W P a (G W P a) :=
  ⟨⟨(G_piece hP a).proj,(G_piece hP a).proj.sq,(G_piece hP a).proj.sq⟩,G_comm_T hP a⟩

theorem coarse_of_row
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P) : Coarse W P :=
  coarse_bounds hP le_rfl (master_83 F T hMF e W P hP hBase _ (central_G hP)
    (price_zero T W P _))

