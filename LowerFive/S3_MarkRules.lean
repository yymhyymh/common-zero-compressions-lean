import LowerFive.S3_Columns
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
variable {a : Fin 3} {U V K : M} {h : Fin 4 → M}
variable {d : M → B.MN} {w v : B.MN}

theorem marks_sum (cm : Checks B d (markRules W)) (w v : B.MN) :
    adjust B d v W.E=mark B W.E (d W.E) w v + dualMark B W.E (d W.E) w v := by
  have t := cm (.product W.E W.E) (Finset.mem_insert_self _ _)
  rw [tests,W.projE.sq] at t
  rw [adjust,innerJet,mark,dualMark,mul_add,mul_sub]
  linear_combination (norm := abel) t

theorem freeze_col (fix : ∀ x ∈ generators W P a U, adjust B d v x=0) (i) :
    adjust B d v (col W P a i)=0 := by
  cases i using Fin.cases with
  | zero => exact fix _ (Finset.mem_insert_self _ _)
  | succ j => simp only [col,Fin.cons_succ]; exact fix _ (by simp [generators])

theorem col_sa (hP : Row W.X 1 P) (a : Fin 3) (i) :
    star (col W P a i)=col W P a i := by
  cases i using Fin.cases with
  | zero => exact (qHalf W a).1.sa
  | succ j => simpa [col] using Tj_sa hP a j

theorem col_comm (hP : Row W.X 1 P) (hu : ActiveOn W P a U) (i) :
    U * col W P a i = col W P a i * U := by
  cases i using Fin.cases with
  | zero =>
    have h := hu.cut.1.trans (G_piece hP a)
    exact h.right.trans h.left.symm
  | succ j => simpa [col] using hu.cut.2 j

def productRules (x y z : M) : Finset (Rule M) := {.product x y,.product (x*y) z}
def sumRules (f : Fin 4 → M) : Finset (Rule M) :=
  {.plus (f 0) (f 1),.plus (f 0+f 1) (f 2),.plus (f 0+f 1+f 2) (f 3),.plus 0 0}

theorem zero_sum_rule (f : Fin 4 → M) (hz : ∑ i, f i=0) (hs : Checks B d (sumRules f)) :
    ∑ i,d (f i)=0 := by
  have h := hs (.plus 0 0) (by simp [sumRules])
  rw [tests,zero_add] at h
  have z : d 0=0 := add_left_cancel ((add_zero _).trans h).symm
  have t := congrArg d hz
  rw [Fin.sum_univ_four,hs (.plus (f 0+f 1+f 2) (f 3)) (by simp [sumRules]),
    hs (.plus (f 0+f 1) (f 2)) (by simp [sumRules]),hs (.plus (f 0) (f 1)) (by simp [sumRules]),z] at t
  rwa [Fin.sum_univ_four]

def kernelRules (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (U : M)
    (h : Fin 4 → M) : Finset (Rule M) :=
  sumRules (fun i => U*col W P a i*W.E*h i) ∪
    Finset.univ.biUnion fun i => insert (.product U (col W P a i))
      (productRules (U*col W P a i) W.E (h i))

theorem kernel_diff (hh : Columns W P a U V K h)
    (fix : ∀ x ∈ generators W P a U, adjust B d v x=0)
    (ck : Checks B d (kernelRules W P a U h))
    {I J : B.MN} (he : adjust B d v W.E=I+J) (hj : L B W.E*J=J) :
    (1-L B V)*(∑ i, box B (U*col W P a i) (h i))*I=0 := by
  let D := adjust B d v
  have check := adjust_check B v ck
  let X (i) := U*col W P a i
  have calc1 (i) :
      (1-L B V)*D (X i*W.E*h i) = (1-L B V)*(box B (X i) (h i)*I) := by
    have r (t) (ht : t ∈ insert (Rule.product U (col W P a i))
        (productRules (X i) W.E (h i))) : tests B D t :=
      check _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩))
    have x0 : D (X i)=0 := by
      unfold X
      rw [r _ (Finset.mem_insert_self _ _),show D U=0 from fix U (by simp [generators]),
        show D (col W P a i)=0 from freeze_col B fix i,mul_zero,mul_zero,zero_add]
    have vz : (1-L B V)*L B (X i*W.E)=0 := by
      rw [sub_mul,one_mul,← l_mul,show V*(X i*W.E)=X i*W.E from hh.full i,sub_self]
    have vj : (1-L B V)*(L B (X i)*J)=0 := by
      rw [← hj,← mul_assoc (L _ _) (L _ _),← l_mul,← mul_assoc,vz,zero_mul]
    rw [r (.product (X i*W.E) (h i)) (by simp [productRules]),
      r (.product (X i) W.E) (by simp [productRules]),x0,mul_zero,zero_add,
      show D W.E=I+J from he,mul_add,mul_add,mul_add,← mul_assoc (1-L B V) (L B (X i*W.E)),vz,zero_mul,
      add_zero]
    have hv : (1-L B V)*Rop B (h i)=Rop B (h i)*(1-L B V) := by
      rw [sub_mul,mul_sub,one_mul,mul_one,lr]
    rw [mul_add,← mul_assoc (1-L B V) (Rop B (h i)) (L B (X i)*J),hv,mul_assoc,vj,mul_zero,add_zero,
      box,lr,mul_assoc (Rop B (h i))]
  have t := zero_sum_rule B _ hh.eqn
    (show Checks B D (sumRules (fun i => X i*W.E*h i)) from fun r h =>
      check r (Finset.mem_union_left _ h))
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
  change (∑ i, (1-L B V)*(box B (X i) (h i)*I))=0
  simp_rw [← calc1]
  rw [← Finset.mul_sum,t,mul_zero]


def moment (E t : M) (I J : B.MN) := Rop B (t*E)*J + L B (E*t)*I

theorem moment_box {Q E t : M} {I J : B.MN} (hp : Projection Q) (he : Projection E)
    (i : box B Q E * I=I) (j : box B E Q * J=J) :
    box B E E * moment B E t I J = moment B E t I J := by
  have l := (box_fix B he hp j).1
  have r := (box_fix B hp he i).2
  rw [moment,mul_add]
  congr 1
  · rw [box,mul_assoc,← mul_assoc (Rop _ _) (Rop _ _),← r_mul,mul_assoc t,he.sq,
      ← mul_assoc,lr,mul_assoc,l]
  · rw [box,lr,mul_assoc,← mul_assoc (L _ _) (L _ _),← l_mul,← mul_assoc E,he.sq,
      ← mul_assoc,← lr,mul_assoc,r]

theorem moment_pin {E t : M} {I J : B.MN} (i : pin B*I=I) (j : pin B*J=J) :
    pin B*moment B E t I J=moment B E t I J := by
  rw [moment,mul_add,← mul_assoc,pinR,mul_assoc,j,← mul_assoc (pin B),pinL,mul_assoc (L _ _),i]

theorem moment_zero (cm : Checks B d (markRules W)) (v w : B.MN) (hw : box B W.E W.E*w=w) (a : Fin 3) :
    moment B W.E (W.Q a) (mark B W.E (d W.E) w v) (dualMark B W.E (d W.E) w v)=0 := by
  have hp := qPiece W a
  have h := cm (.product W.E W.E) (Finset.mem_insert_self _ _)
  rw [tests,W.projE.sq] at h
  have t := congrArg (L B W.E * ·) h
  dsimp only at t
  rw [mul_add,← mul_assoc (L _ _) (L _ _),← l_mul,W.projE.sq] at t
  have l := add_right_cancel (t.symm.trans (zero_add _).symm)
  rw [← mul_assoc] at l
  simp only [moment,hp.left,hp.right,dualMark,mark,mul_sub,mul_add,← mul_assoc,← lr,l]
  have z : Rop B W.E*w=L B W.E*w := by
    obtain ⟨l',r'⟩ := box_fix B W.projE W.projE hw
    exact r'.trans l'.symm
  rw [z]
  abel

theorem comp_jet {p x : M} (ck : Checks B d (productRules p x p)) (hx : d x=0) :
    d (comp p x)=Rop B (x*p)*d p+L B (p*x)*d p := by
  rw [comp,ck (.product (p*x) p) (by simp [productRules]),
    ck (.product p x) (by simp [productRules]),hx,mul_zero,add_zero,← mul_assoc,← r_mul]

theorem moment_formula (cm : Checks B d (markRules W)) {x : M} (hx : adjust B d v x=0)
    (ck : Checks B d (productRules W.E x W.E)) (hW : box B W.E W.E*w=w) :
    moment B W.E x (mark B W.E (d W.E) w v) (dualMark B W.E (d W.E) w v) =
      d (comp W.E x) - Rop B (comp W.E x)*(d W.E+w) - L B (comp W.E x)*(d W.E-w) := by
  obtain ⟨hw',hw⟩ := box_fix B W.projE W.projE hW
  have hh := comp_jet B (adjust_check B v ck) hx
  rw [marks_sum B cm w,adjust,innerJet,mul_add,mul_add] at hh
  let I := mark B W.E (d W.E) w v
  let J := dualMark B W.E (d W.E) w v
  have t : Rop B (x*W.E)*I = Rop B (comp W.E x)*(d W.E-v+w) := by
    unfold I mark
    rw [mul_add,← mul_assoc,← r_mul,← mul_assoc W.E x]
    have tw : Rop B (comp W.E x)*w=Rop B (x*W.E)*w := by
      conv_rhs => rhs; rw [← hw]
      rw [← mul_assoc,← r_mul,← mul_assoc W.E x]; rfl
    rw [mul_add (Rop B (comp W.E x)),tw]; rfl
  have s : L B (W.E*x)*J=L B (comp W.E x)*(d W.E+v-w) := by
    unfold J dualMark
    rw [mul_sub,← mul_assoc,← l_mul]
    have tw : L B (comp W.E x)*w=L B (W.E*x)*w := by
      conv_rhs => rhs; rw [← hw']
      rw [← mul_assoc,← l_mul]; rfl
    rw [mul_sub (L B (comp W.E x)),tw]; rfl
  change Rop B (x*W.E)*J+L B (W.E*x)*I=_
  change d (comp W.E x) - _ = (Rop B (x*W.E)*I + Rop B (x*W.E)*J) +
    (L B (W.E*x)*I + L B (W.E*x)*J) at hh
  rw [t,s] at hh
  simp only [mul_add,mul_sub] at hh ⊢
  linear_combination (norm := abel) -hh


def edgeRules (E r p : M) : Finset (Rule M) :=
  {.product r p,.product p r,.product E p,.product p E,.plus 0 0}

theorem jet_nil (h : tests B d (.plus 0 0)) : d 0=0 := by
  rw [tests,zero_add] at h
  exact add_left_cancel ((add_zero _).trans h).symm

theorem edge_zeros {E r p s : M} {i j : B.MN}
    (ck : Checks B d (edgeRules E r p)) (pe : Projection E) (he : Piece p E) (hs : Piece s r)
    (hz : r*p=0) (hr : Projection r) (se : s*E=0)
    (di : Rop B E*i=i) (dj : L B E*j=j) (de : d E=i+j) (dr : d r=0) :
    box B s p*i=0 ∧ box B p s*j=0 := by
  have pr : p*r=0 := by simpa [he.proj.sa,hr.sa] using congrArg star hz
  have es : E*s=0 := by
    simpa [hs.proj.sa,pe.sa] using congrArg star se
  have dz := jet_nil B (ck _ (by simp [edgeRules]))
  have hl := ck (.product r p) (by simp [edgeRules])
  have hh := ck (.product p r) (by simp [edgeRules])
  rw [tests,hz,dz,dr,mul_zero,zero_add] at hl
  rw [tests,pr,dz,dr,mul_zero,add_zero] at hh
  have sl : L B s*d p=0 := by
    rw [← hs.right,l_mul,mul_assoc,← hl,mul_zero]
  have sr : Rop B s*d p=0 := by
    rw [← hs.left,r_mul,mul_assoc,← hh,mul_zero]
  have esl : L B s * L B E=0 := by rw [← l_mul,se,l_zero]
  have esr : Rop B s * Rop B E=0 := by rw [← r_mul,es,r_zero]
  have sli : L B s*j=0 := by rw [← dj,← mul_assoc,esl,zero_mul]
  have sri : Rop B s*i=0 := by rw [← di,← mul_assoc,esr,zero_mul]
  constructor
  · have t := ck (.product E p) (by simp [edgeRules])
    rw [tests,he.left,de] at t
    have w := congrArg (L B s * ·) t
    dsimp only at w
    rw [sl,mul_add,← mul_assoc (L B s) (L B E),esl,zero_mul,add_zero,
      ← mul_assoc,lr,mul_assoc,mul_add,sli,add_zero] at w
    rw [box,lr,mul_assoc,← w]
  · have t := ck (.product p E) (by simp [edgeRules])
    rw [tests,he.right,de] at t
    have w := congrArg (Rop B s * ·) t
    dsimp only at w
    rw [sr,mul_add,← mul_assoc,esr,zero_mul,zero_add,← mul_assoc,← lr,mul_assoc,
      mul_add,sri,zero_add] at w
    rw [box,mul_assoc,← w]

def sliceRules (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) :=
  halfRules W P a ∪ Finset.univ.biUnion fun l =>
    insert (.scale 2 (comp (W.Q a) (P l))) (compRules (W.Q a) (P l)) ∪
      edgeRules W.E (R W P a l) (H W P l)

theorem slice_fixed (hP : Row W.X 1 P)
    (ck : Checks B d (sliceRules W P a)) (h0 : ∀ i, d (P i)=0)
    (fix : ∀ x ∈ generators W P a U, adjust B d v x=0) (l) :
    adjust B d v (R W P a l)=0 := by
  have hc : Checks B d (halfRules W P a) := fun r hr => ck r (Finset.mem_union_left _ hr)
  have hq := fix _ (Finset.mem_insert_self _ _)
  have h (r) (hr : r ∈ insert (.scale 2 (comp (W.Q a) (P l))) (compRules (W.Q a) (P l))) :=
    adjust_check B v ck r (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨l,Finset.mem_univ _,Finset.mem_union_left _ hr⟩))
  rw [R,h _ (Finset.mem_insert_self _ _),comp_fixed B (q := P l)
    (fun r hr => h r (Finset.mem_insert_of_mem hr)) hq,adjust,h0,_root_.zero_sub,mul_neg]
  suffices box B (W.Q a) (W.Q a) * innerJet B v (P l)=0 by rw [this,neg_zero,smul_zero]
  apply from_pairs B hP.toPartition
  intro j
  have t := fix (Tj W P a j) (by simp [generators])
  rw [Tj,comp_fixed B (q := D P j) (fun r hr => adjust_check B v hc r
    (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_union_left _ hr⟩))) hq,
    adjust,fixed_D B hc h0,_root_.zero_sub,mul_neg,neg_eq_zero] at t
  exact t

theorem slice_zero (hP : Row W.X 1 P)
    (ck : Checks B d (sliceRules W P a)) (h0 : ∀ i, d (P i)=0)
    (fix : ∀ x ∈ generators W P a U, adjust B d v x=0) (l) {s : M}
    (hs : Piece s (R W P a l)) (hz : s*W.E=0) {i j : B.MN}
    (di : Rop B W.E*i=i) (dj : L B W.E*j=j) (de : adjust B d v W.E=i+j) :
    box B s (H W P l)*i=0 ∧ box B (H W P l) s*j=0 := by
  have h := H_spec W P l
  apply edge_zeros B (fun r hr => adjust_check B v ck r (Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨l,Finset.mem_univ _,Finset.mem_union_right _ hr⟩)))
    W.projE h.1 hs _ (R_piece hP a l).proj hz di dj de (slice_fixed B hP ck h0 fix l)
  rw [R,comp,smul_mul_assoc,mul_assoc,(h.1.trans (qPiece W a)).left,
    mul_assoc,h.2.1,mul_zero,smul_zero]

theorem extra_zero {E t : M} {i j : B.MN} (p : Projection E) (ht : star t=t) (zt : t*E=0)
    (ck : tests B d (.product E t)) (z0 : d 0=0) (di : Rop B E*i=i)
    (de : d E=i+j) (dt : d t=0) : Rop B t*j=0 := by
  have et : E*t=0 := by simpa [p.sa,ht] using congrArg star zt
  have zi : Rop B t*i=0 := by rw [← di,← mul_assoc,← r_mul,et,r_zero,zero_mul]
  rw [tests,et,z0,de,dt,mul_add,zi,mul_zero,zero_add,add_zero] at ck
  exact ck.symm

