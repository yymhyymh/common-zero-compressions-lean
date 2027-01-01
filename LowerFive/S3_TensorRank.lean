import LowerFive.S3_Markers
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open MulOpposite
variable (T : TensorOpData F)
theorem rect_mul (p q r s : M) : rect T p q * rect T r s=rect T (p*r) (s*q) := by
  simp only [rect,op_mul,map_mul]
  rw [mul_assoc,← mul_assoc (T.R _),← T.comm]
  simp only [mul_assoc]

theorem rect_rs (x y : M) : T.FA.rs (rect T x y) = rect T (F.rs x) (F.ls y) := by
  let p := rect T (F.rs x) (F.ls y)
  let r := rect T x y
  have hp : Projection p := rectP T (F.rs_spec x).proj (F.ls_spec y).proj
  have rp : r*p=r := by unfold r p; rw [rect_mul,(F.rs_spec x).fix,(F.ls_spec y).fix]
  have h := (T.FA.rs_spec r).least p hp rp
  let z := 1-T.FA.rs r
  have hz : T.L x*(T.R (op y)*z)=0 := by
    rw [← mul_assoc]
    change r*(1-T.FA.rs r)=0
    rw [mul_sub,mul_one,(T.FA.rs_spec r).fix,sub_self]
  have h1 : T.L (F.rs x)*(T.R (op y)*z)=0 := by
    rw [← U33.rs_gram F x]
    exact (leftLeg T).zero (show star (star x*x)=star x*x by simp)
      (show T.L (star x*x)*(T.R (op y)*z)=0 by rw [map_mul,mul_assoc,hz,mul_zero])
  rw [← mul_assoc,T.comm,mul_assoc] at h1
  have h2 : T.R (op (F.ls y))*(T.L (F.rs x)*z)=0 := by
    have eq : F.ls y = F.rs (star y) := by rw [← F.ls_star,star_star]
    rw [eq,← U33.rs_gram F (star y),star_star]
    exact (rightLeg T).zero (show star (y*star y)=y*star y by simp)
      (show T.R (op (y*star y))*(T.L (F.rs x)*z)=0 by
        rw [op_mul,map_mul,mul_assoc,h1,mul_zero])
  rw [← mul_assoc,← T.comm] at h2
  change p*(1-T.FA.rs r)=0 at h2
  rw [mul_sub,mul_one,sub_eq_zero] at h2
  exact h.left.symm.trans h2.symm

theorem rect_rank (x y : M) : T.FA.rk (rect T x y)=F.rk x * F.rk y := by
  rw [T.FA.rk_right,rect_rs,rectTr T (F.rs_spec x).proj (F.ls_spec y).proj,← F.rk_right]
  rfl

variable {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
theorem rs_box {p q : M} (hp : Projection p) (hq : Projection q) {a : T.A}
    (h : a*rect T p q=a) {x : B.MN} (hx : pin B*x=x)
    (hb : box B p q*x=x) (zero : B.ι a*x=0) :
    Pay B (F.tr p*F.tr q - T.FA.rk a) (fun y => x*y=0) := by
  have sub := (T.FA.rs_spec a).least _ (rectP T hp hq) h
  let b := rect T p q-T.FA.rs a
  have pb : Projection b := (sub.compl (rectP T hp hq)).proj
  have z : B.ι (T.FA.rs a)*x=0 := by
    let J : Leg T.FA B.FN := {
      f := B.ι.toAddMonoidHom
      unit := map_one B.ι
      adj := map_star B.ι
      order := .inl (map_mul B.ι)
      trace := tr_amp B }
    rw [← U33.rs_gram T.FA a]
    exact J.zero (show star (star a*a)=star a*a by simp)
      (show B.ι (star a*a)*x=0 by rw [map_mul,mul_assoc,zero,mul_zero])
  have bx : B.ι b*x=x := by
    rw [show b=rect T p q-T.FA.rs a from rfl,map_sub,sub_mul,z,sub_zero,rect,map_mul]
    exact hb
  have pp : Projection (pin B*B.ι b) := by
    have hs : Projection (B.ι b) := ⟨by rw [← map_mul,pb.sq],by rw [← map_star,pb.sa]⟩
    have c : pin B*B.ι b=B.ι b*pin B := B.comm_e _ _ _
    constructor
    · rw [mul_assoc,← mul_assoc (B.ι b),← c,mul_assoc (pin B) (B.ι b) (B.ι b),hs.sq,← mul_assoc,(pinP B).sq]
    · rw [star_mul,(pinP B).sa,hs.sa,c]
  have ht : (N:ℝ)*B.FN.tr (pin B*B.ι b)=T.FA.tr b := by
    rw [pin,II1.tr_eq_re,B.tau_entry,if_pos rfl,tau_real T.FA pb,← Complex.ofReal_natCast,
      ← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.ofReal_re,mul_inv_cancel_left₀
        (by positivity : (N:ℝ) ≠ 0)]
  have he := pay_proj B pp x
  rw [ht,show b=rect T p q-T.FA.rs a from rfl,map_sub,rectTr T hp hq,← T.FA.rk_right] at he
  apply he.mono le_rfl
  intro y hy
  change pin B * B.ι b * (x*y) = 0 at hy
  rwa [← mul_assoc,mul_assoc (pin B),bx,hx] at hy


theorem rk_twice (F : II1 M) (x : M) : F.rk (x+x)=F.rk x := by
  have h (a : M) (t : ℝ) : F.rk (t • a) ≤ F.rk a := by
    have e := F.rk_mul_right (t • (1:M)) a
    rwa [smul_mul_assoc,one_mul] at e
  rw [← two_smul ℝ]
  exact le_antisymm (h _ _) (by simpa [smul_smul] using h ((2:ℝ) • x) (1/2))

theorem rect_left (x p q : M) : T.L x * rect T p q=rect T (x*p) q := by
  rw [rect,rect,map_mul,mul_assoc]

theorem rect_right (x p q : M) : rect T p q * T.L x=rect T (p*x) q := by
  rw [rect,rect,map_mul,mul_assoc,← T.comm,← mul_assoc]
