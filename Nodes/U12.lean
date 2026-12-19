import Approved
import Nodes.U05
import Nodes.U06
import Nodes.U07
import Nodes.U11

/-! U12 实际镜像与跨侧算子（上册 23–24 页）。
所有等式均在原代数中。角内的零次幂用 U05.cornerPow。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U12
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M]
variable {p q C Y b d e r x y w : M} {X : Fin 3 → M}

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

def rawCross (p : M) (X : Fin 3 → M) (a : Fin 3) := (1-p) * X a * p

def Z_of (C J : M) : M := ((1/2 : ℝ) • (C*J + J*C)) ^ 2

theorem Z_neg (C J : M) : Z_of C (-J) = Z_of C J := by
  rw [Z_of, mul_neg, neg_mul, ← neg_add, smul_neg, neg_sq, Z_of]

theorem halfDifference (p : M) : p - (1-p) = (2 : ℝ) • p - 1 := by
  rw [two_smul]
  abel

private theorem compl (hp : Projection p) : Projection (1-p) :=
  ((show Piece p 1 from ⟨hp,mul_one _,one_mul _⟩).compl ⟨one_mul _,star_one _⟩).proj

private theorem adjLeft (hp : Projection p) (h : p*x = x) : star x*p = star x := by
  simpa only [star_mul,hp.sa] using congrArg star h

private theorem adjRight (hp : Projection p) (h : x*p = x) : p*star x = star x := by
  simpa only [star_mul,hp.sa] using congrArg star h

private theorem orth (h : p*q = 0) (hx : x*p = x) (hy : q*y = y) : x*y = 0 := by
  rw [← hx, ← hy, mul_assoc, ← mul_assoc p, h, zero_mul, mul_zero]

private theorem opp (hp : Projection p) : p*(1-p) = 0 := by
  rw [mul_sub,mul_one,hp.sq,sub_self]

private theorem opp' (hp : Projection p) : (1-p)*p = 0 := by
  rw [sub_mul,one_mul,hp.sq,sub_self]

private theorem cornerSq (h : InCorner p x) : InCorner p (x*x) :=
  ⟨by rw [← mul_assoc,h.1], by rw [mul_assoc,h.2]⟩

private theorem cornerComp (hp : Projection p) (C : M) : InCorner p (comp p C) :=
  (U05.corner_iff hp).mpr ⟨C,rfl⟩

private theorem saComp (hp : Projection p) (hs : star C = C) : star (comp p C) = comp p C := by
  rw [comp,star_mul,star_mul,hp.sa,hs,mul_assoc]

private theorem projNorm (hp : Projection p) : ‖p‖ ≤ 1 := by
  have h : ‖star p*p‖ = ‖p‖ * ‖p‖ := CStarRing.norm_star_mul_self
  rw [hp.sa,hp.sq] at h
  nlinarith

/-- 三个分块等式共用的插入单位计算。 -/
private theorem insertUnit (hs : C*C = 1) (h : p+q = 1) (x y : M) :
    x*C*p*(C*y) + x*C*q*(C*y) = x*y := by
  rw [← add_mul, ← mul_add, h, mul_one, ← mul_assoc, mul_assoc x, hs, mul_one]

theorem blockEquations (hp : Projection p) (ha : star C = C) (hs : C*C = 1) :
    let Y := comp p C
    let b := p*C*(1-p)
    let d := comp (1-p) C
    b*star b = p-Y*Y ∧ star b*b = (1-p)-d*d ∧ Y*b = -b*d := by
  let q := 1-p
  have hq : Projection q := compl hp
  have full : p+q = 1 := add_sub_cancel _ _
  have adj : star (p*C*q) = q*C*p := by rw [star_mul,star_mul,hq.sa,hp.sa,ha,mul_assoc]
  dsimp only [comp]
  rw [adj]
  have a := insertUnit hs full p p
  have c := insertUnit hs full q q
  have t := insertUnit hs full p q
  rw [hp.sq] at a
  rw [hq.sq] at c
  rw [show p*q = 0 from opp hp] at t
  change p*C*q*(q*C*p) = p-p*C*p*(p*C*p) ∧
    q*C*p*(p*C*q) = q-q*C*q*(q*C*q) ∧ p*C*p*(p*C*q) = -(p*C*q)*(q*C*q)
  have reduce (x y z : M) (hz : Projection z) :
      x*C*z*(z*C*y) = x*C*z*(C*y) := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (x*C),hz.sq,mul_assoc]
  simp only [reduce _ _ _ hp,reduce _ _ _ hq,neg_mul]
  exact ⟨eq_sub_of_add_eq' a,eq_sub_of_add_eq c,eq_neg_of_add_eq_zero_left t⟩

private theorem nonnegPos (h : Compression.Library.Pos x) : 0 ≤ x := by
  obtain ⟨t,rfl⟩ := h
  exact star_mul_self_nonneg _

private theorem validChi (x : M) {S : Set ℝ} (hs : MeasurableSet S) : ValidBorel x (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const,1,fun t _ => ?_⟩
  unfold chi
  split <;> simp

private theorem validSqrt (x : M) : ValidBorel x (fun t => (Real.sqrt t : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable, Real.sqrt ‖x‖,
    fun t ht => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self t).trans ht)

variable [WStarAlgebra M] (F : II1 M)

/-- 在正元上把 S01 的实平方根与连续演算识别。负半轴由 U06 的支撑公式消去。 -/
theorem sqrt_fc (h : Compression.Library.Pos x) :
    CFC.sqrt x = F.fc x (fun t => (Real.sqrt t : ℂ)) := by
  obtain ⟨a,rfl⟩ := h
  have sa : star (star a*a) = star a*a := by rw [star_mul,star_star]
  have hv := validSqrt (star a*a)
  have eq : (fun t => (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ)) =
      fun t : ℝ => (t : ℂ) * chi (Set.Ioi 0) t := by
    funext t
    by_cases ht : 0 < t
    · rw [← Complex.ofReal_mul,Real.mul_self_sqrt ht.le]
      simp [chi,ht]
    · simp [chi,ht,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
  apply CFC.sqrt_unique
  · have hc : ValidBorel (star a*a) (fun t => (t : ℂ)) :=
      ⟨Complex.measurable_ofReal, ‖star a*a‖, fun t ht => by simpa using ht⟩
    unfold II1.fc
    rw [← F.borel.prod sa hv hv,eq,F.borel.prod sa hc (validChi _ measurableSet_Ioi),
      F.borel.coord sa]
    change star a*a*F.spectral (star a*a) (Set.Ioi 0) = _
    rw [← U06.rs_spectral,mul_assoc,(F.rs_spec a).fix]
  · exact nonnegPos (F.borel.pos sa hv (by intro t _; simp [Real.sqrt_nonneg]))

theorem modulus_fc (x : M) :
    F.modulus x = F.fc (star x*x) (fun t => (Real.sqrt t : ℂ)) :=
  (CFC.sqrt_unique (F.pol x).sq (nonnegPos (F.pol x).pos)).symm.trans
    (sqrt_fc F ⟨x,rfl⟩)


include F in
/-- x 在 a 的值域上为零，则也在它的左支撑上为零。 -/
theorem cancelSupport {a : M} (ha : Left a e) (h : x*a = 0) : x*e = 0 := by
  have sa : star (star x*x) = star x*x := by simp
  have t : star x*x*a = a*0 := by rw [mul_assoc,h,mul_zero,mul_zero]
  have tr := F.borel.intertwine sa (star_zero M) t
    (validChi _ (S := Set.Ioi 0) measurableSet_Ioi) (validChi _ measurableSet_Ioi)
  change F.spectral (star x*x) (Set.Ioi 0)*a = a * F.fc 0 (chi (Set.Ioi 0)) at tr
  rw [← U06.rs_spectral,F.fc_zero (validChi (0:M) (S := Set.Ioi 0) measurableSet_Ioi).1] at tr
  simp [chi] at tr
  have hr := F.rs_spec x
  have l := ha.least _ (compl hr.proj) (by rw [sub_mul,one_mul,tr,sub_zero])
  have z := l.left
  rw [sub_mul,one_mul,sub_eq_self] at z
  rw [← hr.fix,mul_assoc,z,mul_zero]

omit [WStarAlgebra M] in
private theorem commDefect (h : InCorner p x) : (p-x*x)*x = x*(p-x*x) := by
  rw [sub_mul,mul_sub,h.1,h.2,mul_assoc]

/-- 极因子在整个源角上交织，包含核上的等式。 -/
theorem polarMirror (hy : InCorner p Y) (hd : InCorner q d)
    (hl : b*star b = p-Y*Y) (hr : star b*b = q-d*d) (ht : Y*b = -b*d) :
    let u := (F.pol b).v
    let a := F.modulus b
    d*a = a*d ∧ d*F.rs b = F.rs b*d ∧ Y*F.ls b = F.ls b*Y ∧
    (Y*u+u*d)*a = 0 ∧ Y*u = -u*d ∧ u*d*star u = -Y*F.ls b := by
  let u := (F.pol b).v
  have hs : star (star b*b) = star b*b := by simp
  have hh : star b*b*d = d*(star b*b) := by rw [hr,commDefect hd]
  have da : d*F.modulus b = F.modulus b*d := by
    rw [modulus_fc]
    exact (F.fc_commute hs hh (validSqrt _)).symm
  have ds : d*F.rs b = F.rs b*d := by
    rw [U06.rs_spectral]
    exact (F.fc_commute hs hh (validChi _ measurableSet_Ioi)).symm
  have ys : Y*F.ls b = F.ls b*Y := by
    rw [U06.ls_spectral]
    exact (F.fc_commute (show star (b*star b) = b*star b by simp)
      (by rw [hl,commDefect hy]) (validChi _ measurableSet_Ioi)).symm
  have uf : u*F.modulus b = b := (F.pol b).fac
  have us : u*F.rs b = u := (mul_assoc _ _ _).symm.trans (F.pol b).unit
  have z : (Y*u+u*d)*F.modulus b = 0 := by
    rw [add_mul,mul_assoc,uf,mul_assoc,da,← mul_assoc,uf,ht,neg_mul,neg_add_cancel]
  have lift := cancelSupport F (show Left (F.modulus b) (F.rs b) from (F.pol b).absSupport) z
  rw [add_mul,mul_assoc,us,mul_assoc,ds,← mul_assoc,us] at lift
  have anti : Y*u = -u*d := by rw [neg_mul]; exact eq_neg_of_add_eq_zero_left lift
  refine ⟨da,ds,ys,z,anti,?_⟩
  change u*d*star u = -Y*(u*star u)
  rw [← mul_assoc,neg_mul Y,anti,neg_mul u,neg_neg]

omit [WStarAlgebra M] in
private theorem remSquare (hp : Projection p) (he : Piece e p) (hy : InCorner p Y)
    (hc : Y*e = e*Y) (hz : (p-Y*Y)*(p-e) = 0) :
    Y*(p-e) = (p-e)*Y ∧ Y*Y*(p-e) = p-e ∧ (Y*(p-e))^2 = p-e := by
  have h := he.compl hp
  have comm : Y*(p-e) = (p-e)*Y := by rw [mul_sub,sub_mul,hy.1,hy.2,hc]
  rw [sub_mul,h.left,sub_eq_zero] at hz
  refine ⟨comm,hz.symm,?_⟩
  rw [sq,← mul_assoc,mul_assoc Y (p-e),← comm,← mul_assoc, hz.symm,h.proj.sq]

theorem remainderSquares (hp : Projection p) (hq : Projection q)
    (le : Piece (F.ls b) p) (re : Piece (F.rs b) q)
    (hy : InCorner p Y) (hd : InCorner q d)
    (hl : b*star b = p-Y*Y) (hr : star b*b = q-d*d)
    (cy : Y*F.ls b = F.ls b*Y) (cd : d*F.rs b = F.rs b*d) :
    let r := p-F.ls b
    let s := q-F.rs b
    (Y*r = r*Y ∧ Y*Y*r = r ∧ (Y*r)^2 = r) ∧
    (d*s = s*d ∧ d*d*s = s ∧ (d*s)^2 = s) := by
  constructor
  · apply remSquare hp le hy cy
    have h := F.ls_spec b
    have k : p*b = b := by rw [← h.fix,← mul_assoc,le.left]
    rw [← hl,mul_assoc,mul_sub,adjLeft hp k,adjLeft h.proj h.fix,sub_self,mul_zero]
  · apply remSquare hq re hd cd
    have h := F.rs_spec b
    have k : b*q = b := by rw [← h.fix,mul_assoc,re.right]
    rw [← hr,mul_assoc,mul_sub,k,h.fix,sub_self,mul_zero]


/-! ### 在两个剩余角内按 ±1 配对 -/

def endProj (r x : M) : M := r * ((1/2 : ℝ) • (1+x))

section Algebra
omit [WStarAlgebra M]

private theorem endExpr (r x : M) : endProj r x = (1/2 : ℝ) • (r+r*x) := by
  rw [endProj,mul_smul_comm,mul_add,mul_one]

theorem endProj_neg (r x : M) : endProj r (-x) = r * ((1/2 : ℝ) • (1-x)) := by
  rw [endProj,sub_eq_add_neg]

private theorem endSum (r x : M) : endProj r x + endProj r (-x) = r := by
  rw [endExpr,endExpr,mul_neg,← smul_add,
    show r+r*x+(r+-(r*x)) = r+r by abel,smul_add,← add_smul,add_halves,one_smul]

theorem endpoint (hr : Projection r) (hs : star x = x) (hc : x*r = r*x)
    (hsq : x*x*r = r) : Piece (endProj r x) r ∧ x*endProj r x = endProj r x := by
  have l : r*endProj r x = endProj r x := by rw [endProj,← mul_assoc,hr.sq]
  have sa : star (endProj r x) = endProj r x := by
    rw [endExpr,star_smul,star_trivial,star_add,hr.sa,star_mul,hr.sa,hs,hc]
  have e : x*endProj r x = endProj r x := by
    rw [endExpr,mul_smul_comm,mul_add,← hc,← mul_assoc,hsq,add_comm]
  refine ⟨⟨⟨?_,sa⟩,by simpa only [sa] using adjLeft hr l,l⟩,e⟩
  conv_lhs => lhs; rw [endExpr]
  rw [smul_mul_assoc,add_mul,l,mul_assoc,e,l,smul_add,← add_smul,add_halves,one_smul]

private theorem endOrth (hr : Projection r) (hs : star x = x) (hc : x*r = r*x)
    (hsq : x*x*r = r) : endProj r x * endProj r (-x) = 0 := by
  have h := (endpoint hr hs hc hsq).1
  rw [show endProj r (-x) = r-endProj r x from eq_sub_of_add_eq' (endSum r x),
    mul_sub,h.right,h.proj.sq,sub_self]

private theorem orthReverse (hp : Projection p) (hq : Projection q) (h : p*q = 0) :
    q*p = 0 := by simpa only [star_mul,hp.sa,hq.sa,star_zero] using congrArg star h

private theorem glue {s t u v : M} (hp : Projection p) (hq : Projection q)
    (hs : Projection s) (ht : Projection t) (h : EquivBy p q u) (k : EquivBy s t v)
    (a : p*s = 0) (b : q*t = 0) : EquivBy (p+s) (q+t) (u+v) := by
  have a' := orthReverse hp hs a
  have b' := orthReverse hq ht b
  refine ⟨?_,?_,?_,?_⟩
  · rw [star_add,add_mul,mul_add,mul_add,h.initial,k.initial,
      orth b (adjLeft hq h.onDst) k.onDst,orth b' (adjLeft ht k.onDst) h.onDst,
      add_zero,zero_add]
  · rw [star_add,add_mul,mul_add,mul_add,h.final,k.final,
      orth a h.onSrc (adjRight hs k.onSrc),orth a' k.onSrc (adjRight hp h.onSrc),
      add_zero,zero_add]
  · rw [add_mul,mul_add,mul_add,h.onSrc,k.onSrc,orth a h.onSrc hs.sq,
      orth a' k.onSrc hp.sq,add_zero,zero_add]
  · rw [add_mul,mul_add,mul_add,h.onDst,k.onDst,orth b hq.sq k.onDst,
      orth b' ht.sq h.onDst,add_zero,zero_add]

private theorem endMove (hx : star x = x) (hp : Projection p)
    (l : y*q = q) (r : x*p = p) (h : EquivBy p q w) : y*w = w*x := by
  have k : p*x = p := by simpa only [star_mul,hp.sa,hx] using congrArg star r
  calc
    y*w = y*(q*w) := by rw [h.onDst]
    _ = w := by rw [← mul_assoc,l,h.onDst]
    _ = w*x := by rw [← h.onSrc,mul_assoc,k]
end Algebra

private theorem endTrace (ht : F.tr r = F.tr e) (hx : F.tr (x*r) = F.tr (y*e)) :
    F.tr (endProj r x) = F.tr (endProj e y) := by
  rw [endExpr,endExpr,map_smul,map_smul,map_add,map_add,ht,
    F.traceFacts.cyclic r x,F.traceFacts.cyclic e y,hx]

/-- 在 r 和 s 上分别取 Y 和 -d 的两个端点。显式保留两条部分等距。 -/
theorem matchEndpoints {s : M} (hr : Projection r) (hs : Projection s)
    (hy : star Y = Y) (hd : star d = d)
    (cy : Y*r = r*Y) (cd : d*s = s*d) (yy : Y*Y*r = r) (dd : d*d*s = s)
    (ht : F.tr r = F.tr s) (hm : F.tr (Y*r) = F.tr (-d*s)) :
    F.tr (endProj r Y) = F.tr (endProj s (-d)) ∧
    F.tr (endProj r (-Y)) = F.tr (endProj s d) ∧
    ∃ vp vm, EquivBy (endProj s (-d)) (endProj r Y) vp ∧
      EquivBy (endProj s d) (endProj r (-Y)) vm ∧
      EquivBy s r (vp+vm) ∧ Y*(vp+vm) = -(vp+vm)*d := by
  have ny : star (-Y) = -Y := by rw [star_neg,hy]
  have nd : star (-d) = -d := by rw [star_neg,hd]
  have nc : -d*s = s*(-d) := by rw [neg_mul,cd,mul_neg]
  have ns : -d * -d * s = s := by rw [neg_mul_neg,dd]
  obtain ⟨py,fy⟩ := endpoint hr hy cy yy
  obtain ⟨my,gy⟩ := endpoint hr ny (by rw [neg_mul,cy,mul_neg]) (by rw [neg_mul_neg,yy])
  obtain ⟨pd,fd⟩ := endpoint hs nd nc ns
  obtain ⟨md,gd⟩ := endpoint hs hd cd dd
  have tp := endTrace F ht hm
  have tm : F.tr (endProj r (-Y)) = F.tr (endProj s d) := by
    apply endTrace F ht
    rw [neg_mul,map_neg] at hm
    rw [neg_mul,map_neg,hm,neg_neg]
  obtain ⟨v,hv⟩ := F.equivOfTrace pd.proj py.proj tp.symm
  obtain ⟨u,hu⟩ := F.equivOfTrace md.proj my.proj tm.symm
  refine ⟨tp,tm,v,u,hv,hu,?_,?_⟩
  · have a := endOrth hs nd nc ns
    rw [neg_neg] at a
    have k := glue pd.proj py.proj md.proj my.proj hv hu a (endOrth hr hy cy yy)
    have sum := endSum s (-d)
    rw [neg_neg] at sum
    rwa [sum,endSum] at k
  · have l := endMove nd pd.proj fy fd hv
    have m := endMove hd md.proj gy gd hu
    rw [neg_mul] at m
    rw [mul_add,l,mul_neg,neg_eq_iff_eq_neg.mp m,neg_mul,add_mul,neg_add]


theorem blockTrace (hp : Projection p) (ht : F.tr C = 0) :
    F.tr (comp p C) = F.tr (-comp (1-p) C) := by
  have tr (x : M) (hx : Projection x) : F.tr (comp x C) = F.tr (x*C) := by
    rw [comp,F.traceFacts.cyclic,← mul_assoc,hx.sq]
  rw [map_neg,tr p hp,tr _ (compl hp),sub_mul,one_mul,map_sub,ht,_root_.zero_sub,neg_neg]

/-- 补齐后的 w 在原支撑上仍是极因子。 -/
theorem completeMirror (hp : Projection p) (hq : Projection q)
    (hy : InCorner p Y) (hd : InCorner q d) (sy : star Y = Y) (sd : star d = d)
    (lb : p*b = b) (rb : b*q = b)
    (hl : b*star b = p-Y*Y) (hr : star b*b = q-d*d) (ht : Y*b = -b*d)
    (mass : F.tr p = F.tr q) (balance : F.tr Y = F.tr (-d)) :
    let u := (F.pol b).v
    let r := p-F.ls b
    let s := q-F.rs b
    F.tr (Y*F.ls b) = F.tr (-d*F.rs b) ∧
    ∃ vp vm, EquivBy (endProj s (-d)) (endProj r Y) vp ∧
      EquivBy (endProj s d) (endProj r (-Y)) vm ∧
      let w := u+vp+vm
      EquivBy q p w ∧ w*F.rs b = u ∧ Y*w = -w*d ∧ w*d*star w = -Y ∧ w*F.modulus b = b := by
  let u := (F.pol b).v
  have hu : EquivBy (F.rs b) (F.ls b) u :=
    ⟨rfl,rfl,(mul_assoc _ _ _).symm.trans (F.pol b).unit,(F.pol b).unit⟩
  have le := (F.ls_spec b).least p hp lb
  have re := (F.rs_spec b).least q hq rb
  obtain ⟨_,cd,cy,_,anti,mir⟩ := polarMirror F hy hd hl hr ht
  obtain ⟨⟨c₁,k₁,_⟩,⟨c₂,k₂,_⟩⟩ := remainderSquares F hp hq le re hy hd hl hr cy cd
  have tr : F.tr (Y*F.ls b) = F.tr (-d*F.rs b) := by
    change u*d*star u = -Y*F.ls b at mir
    rw [neg_mul] at mir
    rw [neg_mul,map_neg,← neg_eq_iff_eq_neg.mpr mir]
    rw [map_neg,mul_assoc,F.traceFacts.cyclic u, mul_assoc,hu.initial]
  have t : F.tr (p-F.ls b) = F.tr (q-F.rs b) := by
    rw [map_sub,map_sub,mass,U06.support_trace]
  have m : F.tr (Y*(p-F.ls b)) = F.tr (-d*(q-F.rs b)) := by
    rw [mul_sub,mul_sub,hy.2,neg_mul d q,hd.2,map_sub,map_sub,balance,tr]
  obtain ⟨_,_,vp,vm,hp',hm',hv,hanti⟩ := matchEndpoints F (le.compl hp).proj
    (re.compl hq).proj sy sd c₁ c₂ k₁ k₂ t m
  have oz : F.rs b*(q-F.rs b) = 0 := by rw [mul_sub,re.right,re.proj.sq,sub_self]
  have ew := glue re.proj le.proj (re.compl hq).proj (le.compl hp).proj hu hv oz
    (by rw [mul_sub,le.right,le.proj.sq,sub_self])
  rw [add_sub_cancel,add_sub_cancel,← add_assoc] at ew
  let w := u+vp+vm
  have rest : w*F.rs b = u := by
    unfold w
    rw [add_assoc,add_mul,hu.onSrc,
      orth (orthReverse re.proj (re.compl hq).proj oz) hv.onSrc re.proj.sq,add_zero]
  have inter : Y*w = -w*d := by
    unfold w
    rw [add_assoc,mul_add,anti,hanti,← add_mul,← neg_add]
  refine ⟨tr,vp,vm,hp',hm',ew,rest,inter,?_,?_⟩
  · change w*d*star w = -Y
    rw [neg_mul] at inter
    rw [← neg_eq_iff_eq_neg.mpr inter,neg_mul,mul_assoc,ew.final,hy.2]
  · change w*F.modulus b = b
    have a : F.rs b*F.modulus b = F.modulus b := (F.pol b).absSupport.fix
    rw [← a,← mul_assoc,rest]
    exact (F.pol b).fac

/-- 正根的两种演算，并记录收缩、角支撑及交换性。 -/
structure RootData (F : II1 M) (p Y G : M) : Prop where
  corner : InCorner p G
  sa : star G = G
  pos : Compression.Library.Pos G
  sq : G*G = p-Y*Y
  sqrt : G = CFC.sqrt (p-Y*Y)
  cornerSqrt : G = F.fcCorner p (p-Y*Y) (fun t => (Real.sqrt t : ℂ))
  comm : G*Y = Y*G
  norm : ‖G‖ ≤ 1

theorem positiveRoot (hp : Projection p) (hy : InCorner p Y) (sy : star Y = Y)
    (hw : EquivBy q p w) (rb : b*q = b) (hl : b*star b = p-Y*Y)
    (fac : w*F.modulus b = b) : RootData F p Y (b*star w) := by
  let G := b*star w
  have pos : Compression.Library.Pos G := by
    obtain ⟨z,hz⟩ := (F.pol b).pos
    change F.modulus b = star z*z at hz
    refine ⟨z*star w,?_⟩
    unfold G
    rw [star_mul,star_star,← mul_assoc,mul_assoc w,← hz,fac]
  have sa : star G = G := by
    obtain ⟨t,ht⟩ := pos
    rw [ht,star_mul,star_star]
  have sqG : G*G = p-Y*Y := by
    conv_lhs => rhs; rw [← sa]
    unfold G
    rw [star_mul,star_star,← mul_assoc,mul_assoc b,hw.initial,rb,hl]
  have sqpos : Compression.Library.Pos (p-Y*Y) := ⟨G,by rw [sa,sqG]⟩
  have root : G = CFC.sqrt (p-Y*Y) := (CFC.sqrt_unique sqG (nonnegPos pos)).symm
  have fc := root.trans (sqrt_fc F sqpos)
  have ss : star (p-Y*Y) = p-Y*Y := by rw [star_sub,hp.sa,star_mul,sy]
  have hcorner : InCorner p (p-Y*Y) :=
    ⟨by rw [mul_sub,hp.sq,(cornerSq hy).1],by rw [sub_mul,hp.sq,(cornerSq hy).2]⟩
  have e := fc.trans (F.fc_corner_zero hp hcorner ss (validSqrt _) (by simp))
  refine ⟨by change InCorner p G; rw [e]; exact U05.fcCorner_mem F hp _ _,sa,pos,sqG,root,e,?_,?_⟩
  · change G*Y = Y*G
    rw [fc,F.fc_commute ss (commDefect hy) (validSqrt _)]
  · change ‖G‖ ≤ 1
    have bound : G*G ≤ p := by
      rw [sqG]
      exact sub_le_self _ (by simpa only [sy] using star_mul_self_nonneg Y)
    have pp : p ≤ 1 := (CStarAlgebra.norm_le_one_iff_of_nonneg p
      (by simpa only [hp.sa,hp.sq] using star_mul_self_nonneg p)).mp (projNorm hp)
    have h := (CStarAlgebra.norm_le_one_iff_of_nonneg (G*G)
      (by simpa only [sa] using star_mul_self_nonneg G)).mpr (bound.trans pp)
    have k : ‖star G*G‖ = ‖G‖ * ‖G‖ := CStarRing.norm_star_mul_self
    rw [sa] at k
    nlinarith


/-! ### 跨侧矩形和两列坐标 -/
section Coordinates
omit [WStarAlgebra M]

theorem crossRaw (hw : EquivBy (1-p) p w) (X : Fin 3 → M) (a : Fin 3) :
    crossOp w p X a = w * rawCross p X a := by
  rw [rawCross,← mul_assoc,← mul_assoc,hw.onSrc,crossOp]

theorem crossCorner (hp : Projection p) (hw : EquivBy q p w) (X : Fin 3 → M) (a : Fin 3) :
    InCorner p (crossOp w p X a) := by
  rw [crossOp]
  exact ⟨by rw [← mul_assoc,← mul_assoc,hw.onDst],by rw [mul_assoc,hp.sq]⟩

theorem crossUnitary (hp : Projection p) (hw : EquivBy (1-p) p w) {a : Fin 3}
    (ha : star (X a) = X a) (hs : X a*X a = 1)
    (hl : comp p (X a) = 0) (hr : comp (1-p) (X a) = 0) :
    let t := crossOp w p X a
    t*star t = p ∧ star t*t = p := by
  let b := p*X a*(1-p)
  have hq := compl hp
  have h : crossOp w p X a = w*star b := by
    rw [crossRaw hw,rawCross]
    unfold b
    rw [star_mul,star_mul,ha,hp.sa,hq.sa,mul_assoc (1-p)]
  obtain ⟨e,f,_⟩ := blockEquations hp ha hs
  rw [hl,zero_mul,sub_zero] at e
  rw [hr,zero_mul,sub_zero] at f
  have rb : b*(1-p) = b := by unfold b; rw [mul_assoc,hq.sq]
  dsimp only
  rw [h,star_mul w (star b),star_star]
  constructor
  · rw [← mul_assoc,mul_assoc w,f,hw.onSrc,hw.final]
  · rw [← mul_assoc,mul_assoc b,hw.initial,rb,e]

theorem mirrorFrame (hp : Projection p) (hw : EquivBy (1-p) p w) :
    U07.ColFrame p ![p,star w] ∧ U07.frameProj ![p,star w] = 1 := by
  have wp := orth (opp' hp) hw.onSrc hp.sq
  have pw := orth (opp hp) hp.sq (adjRight (compl hp) hw.onSrc)
  constructor
  · apply U07.ColFrame.of_gram hp
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hp.sa,hp.sq,hw.final,wp,pw]
  · simp [U07.frameProj,Fin.sum_univ_two,hp.sa,hp.sq,hw.initial]

theorem mirrorCoords (h : Chart X p (1-p) w) (hs : star (X 2) = X 2)
    {G : M} (g : p*X 2*(1-p)*star w = G) (sa : star G = G) :
    crossOp w p X 2 = G ∧
    U07.coords ![p,star w] ![p,star w] (X 2) =
      ![![comp p (X 2),G],![G,-comp p (X 2)]] := by
  have top : p*X 2*star w = G := by
    rwa [mul_assoc _ (1-p),adjRight h.rp h.domainW] at g
  have bot : w*X 2*p = G := by
    simpa only [star_mul,star_star,h.lp.sa,hs,sa,← mul_assoc] using congrArg star top
  refine ⟨bot,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U07.coords,h.lp.sa,top,bot,h.mirror,comp]

/-- 消掉非对角块后平方，所得多项式不含所选的镜像。 -/
theorem Z_blocks (hp : Projection p) (C : M) :
    Z_of C (p-(1-p)) = comp p C*comp p C + comp (1-p) C*comp (1-p) C := by
  have hy := cornerComp hp C
  have hd := cornerComp (compl hp) C
  have t : C*(p-(1-p))+(p-(1-p))*C =
      (comp p C-comp (1-p) C)+(comp p C-comp (1-p) C) := by
    simp only [comp,mul_sub,sub_mul,mul_one,one_mul,mul_assoc]
    abel
  rw [Z_of,t,smul_add,← add_smul,add_halves,one_smul,sq,sub_mul,mul_sub,mul_sub,
    orth (opp hp) hy.2 hd.1,orth (opp' hp) hd.2 hy.1,sub_zero,_root_.zero_sub,sub_neg_eq_add]

end Coordinates


/-! ### 全角多项式的幂、矩及 Borel 分布 -/
open U05 (cornerPow)
variable {Z : M}

omit [WStarAlgebra M] in
private theorem intertwineSq (anti : Y*w = -w*d) : Y*Y*w = w*(d*d) := by
  rw [mul_assoc,anti,neg_mul,mul_neg,← mul_assoc,anti,neg_mul,neg_mul,neg_neg,mul_assoc]

omit [WStarAlgebra M] in
theorem diagonalPow (hp : Projection p) (hy : InCorner p x) (hd : InCorner (1-p) y)
    (j : ℕ) : (x+y)^j = cornerPow p x j + cornerPow (1-p) y j := by
  induction j with
  | zero => rw [pow_zero,U05.cornerPow_zero,U05.cornerPow_zero,add_sub_cancel]
  | succ j ih =>
    rw [pow_succ,ih,add_mul,mul_add,mul_add,
      orth (opp hp) (U05.cornerPow_mem hp hy j).2 hd.1,
      orth (opp' hp) (U05.cornerPow_mem (compl hp) hd j).2 hy.1,add_zero,zero_add]
    rfl

private theorem cornerMoment (hp : Projection p) (hw : EquivBy (1-p) p w)
    (hy : InCorner p x) (hd : InCorner (1-p) y) (hi : x*w = w*y) (j : ℕ) :
    F.tau ((x+y)^j) = (2:ℂ) * F.tau (cornerPow p x j) := by
  have inter : cornerPow p x j*w = w*cornerPow (1-p) y j := by
    induction j with
    | zero => exact hw.onDst.trans hw.onSrc.symm
    | succ j ih =>
      rw [U05.cornerPow_succ,U05.cornerPow_succ,mul_assoc,hi,← mul_assoc,ih,mul_assoc]
  have he := F.cyclic (cornerPow p x j*w) (star w)
  rw [mul_assoc,hw.final,(U05.cornerPow_mem hp hy j).2,inter,← mul_assoc,hw.initial,
    (U05.cornerPow_mem (compl hp) hd j).1] at he
  rw [diagonalPow hp hy hd,map_add,← he,two_mul]

private theorem realTwice {a c : M} (h : F.tau a = (2:ℂ)*F.tau c) : F.tr a = 2*F.tr c := by
  rw [F.tr_eq_re,F.tr_eq_re,h,two_mul,Complex.add_re,two_mul]

/-- 对所有自然数使用角内单位。j > 0 时另给出通常的环境幂。 -/
structure Moments (F : II1 M) (p Y d Z : M) : Prop where
  pow : ∀ j : ℕ, Z^j = cornerPow p (Y*Y) j + cornerPow (1-p) (d*d) j
  tau : ∀ j : ℕ, F.tau (Z^j) = (2:ℂ)*F.tau (cornerPow p (Y*Y) j)
  tr : ∀ j : ℕ, F.tr (Z^j) = 2*F.tr (cornerPow p (Y*Y) j)
  corner : ∀ j : ℕ, F.tr (Z^j) = F.cornerTr p (cornerPow p (Y*Y) j)
  positive : ∀ j : ℕ, 0 < j →
    Z^j = (Y*Y)^j + (d*d)^j ∧ F.tau (Z^j) = (2:ℂ)*F.tau ((Y*Y)^j) ∧
    F.tr (Z^j) = 2*F.tr ((Y*Y)^j) ∧ F.tr (Z^j) = F.cornerTr p ((Y*Y)^j)

theorem moments (hp : Projection p) (ht : F.tr p = 1/2) (hw : EquivBy (1-p) p w)
    (hy : InCorner p Y) (hd : InCorner (1-p) d) (anti : Y*w = -w*d)
    (hz : Z = Y*Y+d*d) : Moments F p Y d Z := by
  subst Z
  have h := diagonalPow hp (cornerSq hy) (cornerSq hd)
  have t := cornerMoment F hp hw (cornerSq hy) (cornerSq hd) (intertwineSq anti)
  have r := fun j => realTwice F (t j)
  have c := fun j => (r j).trans (U05.half_trace F ht _).symm
  refine ⟨h,t,r,c,?_⟩
  rintro (_ | j) hj
  · exact False.elim (Nat.lt_irrefl 0 hj)
  · rw [← U05.cornerPow_eq (cornerSq hy),← U05.cornerPow_eq (cornerSq hd)]
    exact ⟨h _,t _,r _,c _⟩

private theorem modCorner (hp : Projection p) (hx : InCorner p x) :
    InCorner p (F.modulus x) := by
  have k := (F.rs_spec x).least _ hp hx.2
  have h : F.rs x*F.modulus x = F.modulus x := (F.pol x).absSupport.fix
  have l : p*F.modulus x = F.modulus x := by rw [← h,← mul_assoc,k.left]
  have sa : star (F.modulus x) = F.modulus x := (F.pol x).sa
  exact ⟨l,by simpa only [sa] using adjLeft hp l⟩

theorem sqrtBlocks (hp : Projection p) (hw : EquivBy (1-p) p w)
    (hy : InCorner p Y) (hd : InCorner (1-p) d) (sy : star Y = Y) (sd : star d = d)
    (anti : Y*w = -w*d) (hz : Z = Y*Y+d*d) :
    CFC.sqrt Z = F.modulus Y + F.modulus d ∧
    F.modulus Y*w = w*F.modulus d ∧ w*F.modulus d*star w = F.modulus Y := by
  have my := modCorner F hp hy
  have md := modCorner F (compl hp) hd
  have inter : F.modulus Y*w = w*F.modulus d := by
    rw [modulus_fc,modulus_fc,sy,sd]
    exact F.borel.intertwine (by rw [star_mul,sy]) (by rw [star_mul,sd])
      (intertwineSq anti) (validSqrt _) (validSqrt _)
  refine ⟨?_,inter,by rw [← inter,mul_assoc,hw.final,my.2]⟩
  apply CFC.sqrt_unique
  · have ysq : F.modulus Y*F.modulus Y = star Y*Y := (F.pol Y).sq
    have dsq : F.modulus d*F.modulus d = star d*d := (F.pol d).sq
    rw [add_mul,mul_add,mul_add,orth (opp hp) my.2 md.1,orth (opp' hp) md.2 my.1,
      add_zero,zero_add,ysq,dsq,sy,sd,hz]
  · exact add_nonneg (nonnegPos (F.pol Y).pos) (nonnegPos (F.pol d).pos)


/-- 只要求 f 在全角元的范数区间上有界。两条交织分别读取两个对角块，
第二条以 w 识别右块，故常数项也按角单位计。 -/
theorem borelTwice (hp : Projection p) (hw : EquivBy (1-p) p w)
    (hx : InCorner p x) (hy : InCorner (1-p) y) (sx : star x = x) (sy : star y = y)
    (hi : x*w = w*y) {f : ℝ → ℂ} (hf : ValidBorel (x+y) f) :
    F.tau (F.fc (x+y) f) = (2:ℂ) * F.tau (F.fcCorner p x f) := by
  have hq := compl hp
  have s : star (x+y) = x+y := by rw [star_add,sx,sy]
  have l : p*(x+y) = x := by rw [mul_add,hx.1,orth (opp hp) hp.sq hy.1,add_zero]
  have norm : ‖x‖ ≤ ‖x+y‖ := calc
    _ = ‖p*(x+y)‖ := congrArg _ l.symm
    _ ≤ ‖p‖*‖x+y‖ := norm_mul_le _ _
    _ ≤ ‖x+y‖ := mul_le_of_le_one_left (norm_nonneg _) (projNorm hp)
  obtain ⟨bound,hb⟩ := hf.2
  have vf : ValidBorel x f := ⟨hf.1,bound,fun t ht => hb t (ht.trans norm)⟩
  have first : F.fc x f*p = p*F.fc (x+y) f :=
    F.borel.intertwine sx s (hx.2.trans l.symm) vf hf
  have second : F.fc x f*w = w*F.fc (x+y) f :=
    F.borel.intertwine sx s (by rw [mul_add,orth (opp' hp) hw.onSrc hx.1,zero_add,hi]) vf hf
  have cut : F.fcCorner p x f = F.fc x f*p := by
    rw [II1.fcCorner,comp,← F.fc_commute sx (hx.2.trans hx.1.symm) vf,mul_assoc,hp.sq]
  have right : F.tau (F.fc (x+y) f*(1-p)) = F.tau (F.fc x f*p) := by
    rw [← hw.initial,← mul_assoc,F.cyclic _ w,← mul_assoc,← second,mul_assoc,hw.final]
  have left : F.tau (F.fc (x+y) f*p) = F.tau (F.fc x f*p) := by
    rw [F.cyclic,first]
  calc
    _ = F.tau (F.fc (x+y) f*p + F.fc (x+y) f*(1-p)) := by
      rw [← mul_add,add_sub_cancel,mul_one]
    _ = _ := by rw [map_add,left,right,cut,two_mul]

structure Distribution (F : II1 M) (p Y d Z : M) : Prop extends Moments F p Y d Z where
  blocks : Z = Y*Y+d*d
  sa : star Z = Z
  pos : Compression.Library.Pos Z
  sqrt : CFC.sqrt Z = F.modulus Y + F.modulus d
  borel : ∀ {f : ℝ → ℂ}, ValidBorel (CFC.sqrt Z) f →
    F.tau (F.fc (CFC.sqrt Z) f) = (2:ℂ)*F.tau (F.fcCorner p (F.modulus Y) f)
  spectral : ∀ {S : Set ℝ}, MeasurableSet S →
    F.tr (F.spectral (CFC.sqrt Z) S) = F.cornerTr p (F.fcCorner p (F.modulus Y) (chi S))

theorem distribution (hp : Projection p) (ht : F.tr p = 1/2) (hw : EquivBy (1-p) p w)
    (hy : InCorner p Y) (hd : InCorner (1-p) d) (sy : star Y = Y) (sd : star d = d)
    (anti : Y*w = -w*d) (hz : Z = Y*Y+d*d) :
    w*F.modulus d*star w = F.modulus Y ∧ Distribution F p Y d Z := by
  obtain ⟨root,inter,moveAbs⟩ := sqrtBlocks F hp hw hy hd sy sd anti hz
  have dist {f : ℝ → ℂ} (hf : ValidBorel (CFC.sqrt Z) f) :
      F.tau (F.fc (CFC.sqrt Z) f) = (2:ℂ)*F.tau (F.fcCorner p (F.modulus Y) f) := by
    rw [root] at hf ⊢
    exact borelTwice F hp hw (modCorner F hp hy) (modCorner F (compl hp) hd)
      (F.pol Y).sa (F.pol d).sa inter hf
  refine ⟨moveAbs,moments F hp ht hw hy hd anti hz,hz,?_,?_,root,dist,?_⟩
  · rw [hz,star_add,star_mul,star_mul,sy,sd]
  · refine ⟨Y+d,?_⟩
    rw [star_add,sy,sd,add_mul,mul_add,mul_add,orth (opp hp) hy.2 hd.1,
      orth (opp' hp) hd.2 hy.1,zero_add,add_zero,hz]
  · intro S hs
    rw [U05.half_trace F ht]
    exact realTwice F (dist (validChi _ hs))


/-! ### 压缩与符号族的统一接口 -/

/-- J 作为参数保留，使符号族的矩和谱公式直接含有 U11.J。
右角始终是 1-p。第 0、1 项的酉性通过 i ≠ 2 读取。 -/
structure MirrorChart (F : II1 M) (X : Fin 3 → M) (p J w G : M) : Prop where
  difference : J = p-(1-p)
  halfTrace : F.tr p = 1/2
  chart : Chart X p (1-p) w
  equiv : EquivBy (1-p) p w
  anti : comp p (X 2)*w = -w*comp (1-p) (X 2)
  mirror : w*comp (1-p) (X 2)*star w = -comp p (X 2)
  extendsPolar : w*F.rs (p*X 2*(1-p)) = (F.pol (p*X 2*(1-p))).v
  factorization : w*F.modulus (p*X 2*(1-p)) = p*X 2*(1-p)
  rootEq : p*X 2*(1-p)*star w = G
  root : RootData F p (comp p (X 2)) G
  frame : U07.ColFrame p ![p,star w]
  full : U07.frameProj ![p,star w] = 1
  coords : U07.coords ![p,star w] ![p,star w] (X 2) =
    ![![comp p (X 2),G],![G,-comp p (X 2)]]
  raw : ∀ a, crossOp w p X a = w*rawCross p X a
  corner : ∀ a, InCorner p (crossOp w p X a)
  unitary : ∀ a, a ≠ 2 → let t := crossOp w p X a
                         t*star t = p ∧ star t*t = p
  third : crossOp w p X 2 = G
  mirrorAbs : w*F.modulus (comp (1-p) (X 2))*star w = F.modulus (comp p (X 2))
  even : Z_of (X 2) (-J) = Z_of (X 2) J
  dist : Distribution F p (comp p (X 2)) (comp (1-p) (X 2)) (Z_of (X 2) J)

omit [WStarAlgebra M] in
private theorem zeroAB (a : comp p (X 0) = 0) (b : comp p (X 1) = 0) :
    ∀ i : Fin 3, i ≠ 2 → comp p (X i) = 0 := by
  intro i hi
  fin_cases i
  · exact a
  · exact b
  · exact (hi rfl).elim

theorem mirrorChart (hX : SymInput F.tr X) (hp : Projection p) (ht : F.tr p = 1/2)
    (ha : comp p (X 0) = 0) (hb : comp p (X 1) = 0)
    (ha' : comp (1-p) (X 0) = 0) (hb' : comp (1-p) (X 1) = 0) :
    ∃ w G, MirrorChart F X p (p-(1-p)) w G := by
  let q := 1-p
  let Y := comp p (X 2)
  let b := p*X 2*q
  let d := comp q (X 2)
  have hq : Projection q := compl hp
  have mass : F.tr p = F.tr q := by
    unfold q
    rw [map_sub,F.traceFacts.one,ht]
    norm_num
  obtain ⟨sa,sqC,zero⟩ := hX 2
  have hy := cornerComp hp (X 2)
  have hd := cornerComp hq (X 2)
  have sy := saComp hp sa
  have sd := saComp hq sa
  have lb : p*b = b := by unfold b; rw [← mul_assoc,← mul_assoc,hp.sq]
  have rb : b*q = b := by unfold b; rw [mul_assoc,hq.sq]
  obtain ⟨hl,hr,off⟩ := blockEquations hp sa sqC
  obtain ⟨_,vp,vm,_,_,ew,extP,anti,mir,fac⟩ :=
    completeMirror F hp hq hy hd sy sd lb rb hl hr off mass (blockTrace F hp zero)
  let w := (F.pol b).v+vp+vm
  have hw : EquivBy q p w := ew
  have rawMir : w*X 2*star w = -Y := by
    change w*(q*X 2*q)*star w = -Y at mir
    rwa [← mul_assoc,← mul_assoc,hw.onSrc,mul_assoc _ q,adjRight hq hw.onSrc] at mir
  have chart : Chart X p (1-p) w :=
    ⟨hp,hq,add_sub_cancel _ _,hw.final,hw.initial,hw.onDst,hw.onSrc,
      zeroAB ha hb,zeroAB ha' hb',rawMir⟩
  have root := positiveRoot F hp hy sy hw rb hl fac
  obtain ⟨frame,full⟩ := mirrorFrame hp hw
  obtain ⟨third,coords⟩ := mirrorCoords chart sa rfl root.sa
  obtain ⟨moveAbs,dist⟩ := distribution F hp ht hw hy hd sy sd anti (Z_blocks hp (X 2))
  exact ⟨w,b*star w,rfl,ht,chart,hw,anti,mir,extP,fac,rfl,root,frame,full,coords,
    crossRaw hw X,crossCorner hp hw X,fun i hi =>
      crossUnitary hp hw (hX i).1 (hX i).2.1 (chart.leftAB i hi) (chart.rightAB i hi),
    third,moveAbs,Z_neg _ _,dist⟩

variable {J₀ U u : M} {cols : Fin 2 → M} {v : ℝ → ℝ}

theorem forSignHalf (hX : SymInput F.tr X) (h : U11.SignHalf F (X 0) (X 1) p U u cols v) :
    (∃ w G, MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G) ∧
    Z_of (X 2) (U11.J F p u cols (-v)) = Z_of (X 2) (U11.J F p u cols v) := by
  refine ⟨?_,by rw [h.flipNeg,Z_neg]⟩
  have diff : U11.J F p u cols v = U11.half F p u cols v - (1-U11.half F p u cols v) := by
    rw [halfDifference,U11.half,U10.half,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,
      one_smul,add_sub_cancel_left]
  rw [diff]
  exact mirrorChart F hX h.proj h.tr h.zeroA h.zeroB h.zeroA' h.zeroB'

theorem forVaryingHalf (hX : SymInput F.tr X) {z : Scale F p U}
    {Alg : NonUnitalStarSubalgebra ℂ M}
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u) (hv : U11.SignFun v) :
    (∃ w G, MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G) ∧
    Z_of (X 2) (U11.J F p u cols (-v)) = Z_of (X 2) (U11.J F p u cols v) :=
  forSignHalf F hX (h.atSign hv)

/-- U12。对每个符号分别选镜像，符号取反的等式在原代数中成立。 -/
theorem result (hX : SymInput F.tr X) :
    ∃ (J₀ p : M) (cols : Fin 2 → M) (U : M) (z : Scale F p U)
      (Alg : NonUnitalStarSubalgebra ℂ M) (u : M),
      U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u ∧
      ∀ {v : ℝ → ℝ}, U11.SignFun v →
        (∃ w G, MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G) ∧
        Z_of (X 2) (U11.J F p u cols (-v)) = Z_of (X 2) (U11.J F p u cols v) := by
  have pair : U10.SymPair F (X 0) (X 1) :=
    ⟨(hX 0).1,(hX 0).2.1,(hX 0).2.2,(hX 1).1,(hX 1).2.1,(hX 1).2.2⟩
  obtain ⟨J₀,p,cols,U,z,Alg,u,h⟩ := U11.result F pair
  exact ⟨J₀,p,cols,U,z,Alg,u,h,fun hv => forVaryingHalf F hX h hv⟩

end
end Compression.Work.U12
