import LowerFive.S3_DualUnion
import LowerFive.S3_MarkRules
import LowerFive.S3_Selection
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
variable {a : Fin 3} {U V K X : M} {h : Fin 4 → M}
variable {d : M → B.MN} {w v : B.MN}

theorem pay_in_box {p q : M} (hp : Projection p) (hq : Projection q)
    {x : B.MN} (px : pin B*x=x) (bx : box B p q*x=x) :
    Pay B (F.tr p*F.tr q) (fun y => x*y=0) :=
  (pay_box B hp hq px).mono le_rfl fun y hy => by rwa [← mul_assoc,bx] at hy

theorem pay_kernel (hP : Row W.X 1 P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) (fix : ∀ x ∈ generators W P a U, adjust B d v x=0)
    (ck : Checks B d (kernelRules W P a U h))
    {I J : B.MN} (pi : pin B*I=I) (bi : box B (W.Q a) W.E*I=I)
    (he : adjust B d v W.E=I+J) (hj : L B W.E*J=J) :
    Pay B (F.tr (W.Q a)*F.tr W.E-(theta/16-20*e)*F.tr K) (fun y => I*y=0) := by
  have z : B.ι (trimmed T W P a U V h)*I=0 := by
    simpa only [trimmed,kernelOp,rect,box,L,Rop,map_sub,map_one,map_mul,map_sum] using
      kernel_diff B hh fix ck he hj
  have sub : trimmed T W P a U V h * rect T (W.Q a) W.E = trimmed T W P a U V h := by
    rw [trimmed,mul_assoc,(kernel_support T hP hu hh).1]
  exact (rs_box T B (qHalf W a).1 W.projE sub pi bi z).mono
    (sub_le_sub_left (rank_trim T hP hu hh) _) (fun _ h => h)

theorem pay_slices (hP : Row W.X 1 P) (hc : Coarse W P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) (fix : ∀ x ∈ generators W P a U, adjust B d v x=0)
    (ck : Checks B d (sliceRules W P a)) (h0 : ∀ i, d (P i)=0)
    {p : M} (hp : Projection p) (sub : Piece (U-V) p)
    {I J : B.MN} (pi : pin B*I=I) (bi : box B (W.Q a) W.E*I=I)
    (pj : pin B*(Rop B p*J)=Rop B p*J) (bj : box B W.E p*(Rop B p*J)=Rop B p*J)
    (he : adjust B d v W.E=I+J) (hj : L B W.E*J=J) :
    Pay B (F.tr (W.Q a)*F.tr W.E+F.tr W.E*F.tr p-1.12/3*Z W P)
      (fun y => I*y=0 ∧ Rop B p*J*y=0) := by
  obtain ⟨S,hs,hr,hz,ht,ds⟩ := slices hP hc hu hh
  have sh (l) := (H_spec W P l).1
  obtain ⟨rl,rr⟩ := rank_two_unions T (fun l => (hs l).proj) (fun l => (sh l).proj) ds
    (H_triple hP) ht
  have zero (l) := slice_zero B hP ck h0 fix l (hr l) (hz l)
    (box_fix B (qHalf W a).1 W.projE bi).2 hj he
  have li := pay_rectangles T B (qHalf W a).1 W.projE pi bi
    (fun l => (hr l).trans (R_piece hP a l)) sh (fun l => (zero l).1) rl
  have rj := pay_rectangles T B W.projE hp pj bj sh (fun l => (hs l).trans sub) (by
    intro l
    rw [← mul_assoc,box,mul_assoc (L _ _),← r_mul,((hs l).trans sub).left]
    exact (zero l).2) rr
  apply (li.and rj).mono _ (fun _ h => h)
  change _ - 3/4*0.249*Z W P + (_ - 3/4*0.249*Z W P) ≤ _
  linarith only [Z_nonneg W P]


theorem pay_row (hP : Row W.X 1 P) (hc : Coarse W P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) (fix : ∀ x ∈ generators W P a U, adjust B d v x=0)
    (ck : Checks B d (kernelRules W P a U h)) (cs : Checks B d (sliceRules W P a))
    (h0 : ∀ i, d (P i)=0) (hx : Piece X (W.Q a) ∧ U*X=0)
    {I J : B.MN} (pi : pin B*I=I) (bi : box B (W.Q a) W.E*I=I)
    (pj : pin B*J=J) (bj : box B W.E (W.Q a)*J=J)
    (he : adjust B d v W.E=I+J) (mode : Bool) :
    Pay B (e-e*F.tr V-e*F.tr X-reduction W P mode (F.tr K))
      (fun y => I*y=0 ∧ Rop B (W.Q a-V-X)*(J*y)=0) := by
  let p := W.Q a-V-X
  obtain ⟨hp,sub⟩ := tail_piece hP hu hh hx.1 hx.2
  have hj := (box_fix B W.projE (qHalf W a).1 bj).1
  have jp : pin B*(Rop B p*J)=Rop B p*J := by rw [← mul_assoc,pinR,mul_assoc,pj]
  have jb : box B W.E p*(Rop B p*J)=Rop B p*J := by
    rw [box,mul_assoc,← mul_assoc (Rop _ _) (Rop _ _),← r_mul,show p*p=p from hp.proj.sq,
      ← mul_assoc,lr,mul_assoc,hj]
  cases mode
  · apply (pay_slices B hP hc hu hh fix cs h0 hp.proj sub pi bi jp jb he hj).mono
      _ (fun y hy => ⟨hy.1,by rw [← mul_assoc]; exact hy.2⟩)
    simp only [p,map_sub,(qHalf W a).2,W.trE,reduction,Bool.false_eq_true,if_false]
    exact le_of_eq (by ring)
  · apply ((pay_kernel B hP hu hh fix ck pi bi he hj).and
      (pay_in_box B W.projE hp.proj jp jb)).mono
      _ (fun y hy => ⟨hy.1,by rw [← mul_assoc]; exact hy.2⟩)
    simp only [p,map_sub,(qHalf W a).2,W.trE,reduction,if_true]
    exact le_of_eq (by ring)

