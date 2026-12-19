import Approved
import Nodes.L04
import Nodes.U44

/-! L05　精确交织特例（下册 §2.6–2.8）。
角内反转必须由实际元素实现。正负部取连续函数演算，支撑取最小左支撑。
图列沿用 U44 的归一化，核上的两片分别补到两列。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L05
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M]
variable {p Y G u a b e f k v : M}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-- 实际角内酉反转，不能用同分布替代。 -/
def CornerFlip (p Y u : M) : Prop :=
  InCorner p u ∧ star u * u = p ∧ u * star u = p ∧ u * Y * star u = -Y

private theorem adj (ha : star a = a) (hb : star b = b) (h : a * b = v) :
    b * a = star v := by
  rw [← h, star_mul, ha, hb]

private theorem comm_of_sa (ha : star a = a) (hb : star b = b) (h : star (a*b) = a*b) :
    a*b = b*a := by rw [← h, star_mul, ha, hb]

/-- 在角内对正负部分解使用唯一性。 -/
theorem CornerFlip.parts (h : CornerFlip p Y u) (sy : star Y = Y)
    (ha : Y⁺ * p = Y⁺) : u * Y⁺ * star u = Y⁻ ∧ u * Y⁻ * star u = Y⁺ := by
  have sub : -Y = u * Y⁺ * star u - u * Y⁻ * star u := by
    rw [← sub_mul, ← mul_sub, CFC.posPart_sub_negPart Y sy, h.2.2.2]
  have prod : u * Y⁺ * star u * (u * Y⁻ * star u) = 0 := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (u * Y⁺), h.2.1, mul_assoc u, ha,
      mul_assoc u, CFC.posPart_mul_negPart, mul_zero, zero_mul]
  have t := CFC.posPart_negPart_unique sub prod (conjugate_nonneg' (CFC.posPart_nonneg Y) u)
    (conjugate_nonneg' (CFC.negPart_nonneg Y) u)
  rw [CFC.posPart_neg, CFC.negPart_neg] at t
  exact ⟨t.1.symm, t.2.symm⟩

/-- 与平方交换的角内酉元保持正根。 -/
private theorem root_invariant (hg : InCorner p G) (ng : 0 ≤ G)
    (hi : star u * u = p) (hf : u * star u = p) (hc : u * (G*G) = G*G * u) :
    u * G * star u = G := by
  have sq : u * G * star u * (u * G * star u) = G * G := by
    rw [← mul_assoc, ← mul_assoc, mul_assoc (u * G), hi, mul_assoc u, hg.2,
      mul_assoc u, hc, mul_assoc _ u, hf, mul_assoc, hg.2]
  exact (CFC.sqrt_unique sq (conjugate_nonneg' ng u)).symm.trans (CFC.sqrt_mul_self G ng)

private theorem root_commute (hp : Projection p) (hg : InCorner p G) (ng : 0 ≤ G)
    (he : Piece e p) (hc : e * (G*G) = G*G * e) : e * G = G * e := by
  let s := e + e - p
  have sa : star s = s := by unfold s; rw [star_sub, star_add, he.proj.sa, hp.sa]
  have sq : s * s = p := by
    simp only [s, sub_mul, add_mul, mul_sub, mul_add, he.proj.sq, he.left, he.right, hp.sq]
    abel
  have comm : s * (G*G) = G*G * s := by
    rw [show s = e + e - p from rfl, sub_mul, mul_sub, add_mul, mul_add, hc,
      ← mul_assoc p, hg.1, mul_assoc G G p, hg.2]
  have eq := root_invariant hg ng (show star s*s = p by rw [sa, sq])
    (show s*star s = p by rw [sa, sq]) comm
  have t := congrArg (fun x => x*s) eq
  change s*G*star s*s = G*s at t
  rw [mul_assoc, sa, sq, mul_assoc, hg.2] at t
  unfold s at t
  rw [sub_mul, mul_sub, add_mul, mul_add, hg.1, hg.2, sub_left_inj] at t
  exact (smul_right_injective M (by norm_num : (2:ℝ) ≠ 0)) (by simpa only [two_smul] using t)

variable [WStarAlgebra M] (F : II1 M)

def pPos (Y : M) := F.ls Y⁺
def pNeg (Y : M) := F.ls Y⁻
def pZero (p Y : M) := p - (pPos F Y + pNeg F Y)

/-- 最小左支撑在角内酉共轭下保持。使用两次最小性，允许 p 不满。 -/
theorem ls_conjugate (hp : Projection p) (hu : InCorner p u) (hi : star u*u = p) (hf : u*star u = p)
    (ha : InCorner p a) : u * F.ls a * star u = F.ls (u*a*star u) := by
  let b := u*a*star u
  have la := F.ls_spec a
  have lb : Left b (F.ls b) := F.ls_spec b
  have ea := la.least p hp ha.1
  have eb := lb.least p hp (by
    unfold b
    rw [← mul_assoc, ← mul_assoc, hu.1])
  have proj {x t : M} (h : Piece x p) (ht : star t*t = p) : Projection (t*x*star t) := by
    refine ⟨?_, by rw [star_mul, star_star, star_mul, h.proj.sa, mul_assoc]⟩
    calc
      _ = t * (x * (star t * t) * x) * star t := by simp only [mul_assoc]
      _ = _ := by rw [ht,h.right,h.proj.sq]
  have le := lb.least _ (proj ea hi) (by
    unfold b
    calc
      _ = u * (F.ls a * (star u*u) * a) * star u := by simp only [mul_assoc]
      _ = _ := by rw [hi, ea.right, la.fix])
  have back := la.least _ (proj (t := star u) eb (by rw [star_star,hf])) (by
    rw [star_star, mul_assoc, show u*a = b*u by unfold b; rw [mul_assoc,hi,mul_assoc,ha.2],
      mul_assoc, ← mul_assoc (F.ls b), lb.fix]
    unfold b
    rw [mul_assoc _ (star u), hi, mul_assoc, ha.2, ← mul_assoc, hi, ha.1])
  have h := congrArg (fun x => u*x*star u) back.right
  dsimp only at h
  rw [star_star] at h
  have eq : u * F.ls a * star u * F.ls b = u * F.ls a * star u := by
    calc
      _ = u * (F.ls a * (star u * F.ls b * u)) * star u := by
        simp only [mul_assoc, hf, eb.right]
      _ = _ := h
  exact eq.symm.trans le.left

/-- 仅用连续正负部和 P03 得到实际支撑交织，不调用 Borel 交织律。 -/
theorem flip_support (hp : Projection p) (hy : InCorner p Y) (sy : star Y = Y)
    (h : CornerFlip p Y u) : u * pPos F Y * star u = pNeg F Y := by
  have sa := (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg Y)).star_eq
  have sq : Y⁺ * Y⁺ = Y⁺ * Y := by
    calc
      _ = Y⁺ * (Y⁺ - Y⁻) := by rw [mul_sub, CFC.posPart_mul_negPart, sub_zero]
      _ = _ := by rw [CFC.posPart_sub_negPart Y sy]
  have z : Y⁺ * (1-p) = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, sa, mul_assoc, ← mul_assoc Y⁺, sq, mul_assoc Y⁺, mul_sub Y,
      mul_one, hy.2, sub_self, mul_zero, mul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at z
  have pa := (adj sa hp.sa z.symm).trans sa
  exact (ls_conjugate F hp h.1 h.2.1 h.2.2.1 ⟨pa,z.symm⟩).trans
    (congrArg F.ls (h.parts sy z.symm).1)

/-- 正负谱支撑及其在 p 中的正交补。支撑正交用 U12 的消去引理。 -/
theorem sign_supports (hp : Projection p) (hy : InCorner p Y) (sy : star Y = Y)
    (h : CornerFlip p Y u) :
    let e := pPos F Y
    let f := pNeg F Y
    let k := pZero F p Y
    Piece e p ∧ Piece f p ∧ Piece k p ∧ e*f = 0 ∧ e*k = 0 ∧ f*k = 0 ∧
    e + f + k = p ∧ e*Y = Y*e ∧ f*Y = Y*f ∧ k*Y = Y*k ∧ Y*k = 0 ∧
    u*e*star u = f := by
  let e := pPos F Y
  let f := pNeg F Y
  let k := pZero F p Y
  have a : Left Y⁺ e := F.ls_spec _
  have b : Left Y⁻ f := F.ls_spec _
  have sa := (IsSelfAdjoint.of_nonneg (CFC.posPart_nonneg Y)).star_eq
  have sb := (IsSelfAdjoint.of_nonneg (CFC.negPart_nonneg Y)).star_eq
  have ea : Y⁺ * e = Y⁺ := (adj a.proj.sa sa a.fix).trans sa
  have fb : Y⁻ * f = Y⁻ := (adj b.proj.sa sb b.fix).trans sb
  have eb := U12.cancelSupport F a (CFC.negPart_mul_posPart Y)
  have fa := U12.cancelSupport F b (CFC.posPart_mul_negPart Y)
  have ef := U12.cancelSupport F b ((adj sb a.proj.sa eb).trans (star_zero M))
  have sub := CFC.posPart_sub_negPart Y sy
  have ye : Y*e = Y⁺ := by
    calc
      _ = (Y⁺ - Y⁻)*e := congrArg (· * e) sub.symm
      _ = _ := by rw [sub_mul, ea, eb, sub_zero]
  have yf : Y*f = -Y⁻ := by
    calc
      _ = (Y⁺ - Y⁻)*f := congrArg (· * f) sub.symm
      _ = _ := by rw [sub_mul, fa, fb, _root_.zero_sub]
  have pa : p * Y⁺ = Y⁺ := by rw [← ye, ← mul_assoc, hy.1]
  have pb : p * Y⁻ = Y⁻ := by rw [← neg_inj, ← mul_neg, ← yf, ← mul_assoc, hy.1]
  have he := a.least p hp pa
  have hf := b.least p hp pb
  have d : Piece (e+f) p := ⟨merge_proj a.proj b.proj ef,
    by rw [add_mul,he.right,hf.right], by rw [mul_add,he.left,hf.left]⟩
  have hk : Piece k p := d.compl hp
  have yk : Y*k = 0 := by
    change Y*(p-(e+f)) = 0
    rw [mul_sub, hy.2, mul_add, ye, yf, ← sub_eq_add_neg, sub, sub_self]
  refine ⟨he, hf, hk, ef, ?_, ?_, add_sub_cancel _ _, ?_, ?_, ?_, yk,
    flip_support F hp hy sy h⟩
  · change e*(p-(e+f)) = 0
    rw [mul_sub, he.right, mul_add, a.proj.sq, ef, add_zero, sub_self]
  · change f*(p-(e+f)) = 0
    rw [mul_sub, hf.right, mul_add, b.proj.sq, rev_prod a.proj b.proj ef, zero_add, sub_self]
  · exact (comm_of_sa sy a.proj.sa (by rw [ye,sa])).symm
  · exact (comm_of_sa sy b.proj.sa (by rw [yf,star_neg,sb])).symm
  · exact (comm_of_sa sy hk.proj.sa (by rw [yk,star_zero])).symm

section Root
omit [WStarAlgebra M]

/-- 反转保持偶函数 G。每个约化 Y 的子投影都约化 G，核上 G 为单位。 -/
theorem root_actions (hp : Projection p) (hy : InCorner p Y) (h : CornerFlip p Y u)
    (hg : InCorner p G) (ng : 0 ≤ G) (sq : G*G = p-Y*Y) :
    u*Y = -Y*u ∧ u*G*star u = G ∧ u*G = G*u ∧
    (∀ e, Piece e p → e*Y = Y*e → e*G = G*e) ∧
    (∀ k, Piece k p → Y*k = 0 → k*G = k ∧ G*k = k) := by
  have anti : u*Y = -Y*u := by
    rw [← h.2.2.2, mul_assoc, h.2.1, mul_assoc, hy.2]
  have even : u*(G*G) = G*G*u := by
    rw [sq, mul_sub, sub_mul, h.1.1, h.1.2, ← mul_assoc, anti, mul_assoc,
      anti, ← mul_assoc, neg_mul_neg]
  have inv := root_invariant hg ng h.2.1 h.2.2.1 even
  have comm (e : M) (he : Piece e p) (c : e*Y = Y*e) : e*G = G*e := by
    apply root_commute hp hg ng he
    rw [sq, mul_sub, sub_mul, he.right, he.left, ← mul_assoc, c, mul_assoc, c, ← mul_assoc]
  refine ⟨anti, inv, ?_, comm, ?_⟩
  · calc
      _ = u*G*star u*u := by rw [mul_assoc, h.2.1, mul_assoc, hg.2]
      _ = G*u := by rw [inv]
  · intro k hk z
    have kk : G*G*k = k := by rw [sq, sub_mul, hk.left, mul_assoc, z, mul_zero, sub_zero]
    have kg := root_commute hp hg ng hk (by
      have s : star (G*G) = G*G := by rw [star_mul, (IsSelfAdjoint.of_nonneg ng).star_eq]
      rw [(adj s hk.proj.sa kk).trans hk.proj.sa, kk])
    have pos : 0 ≤ G*k := by
      have pos := conjugate_nonneg ng k
      rwa [hk.proj.sa, kg, mul_assoc, hk.proj.sq] at pos
    have pk : 0 ≤ k := by simpa only [hk.proj.sa,hk.proj.sq] using star_mul_self_nonneg k
    have gk : G*k = k := by
      have t : G*k*(G*k) = k := by
        rw [← mul_assoc, mul_assoc G k, kg, ← mul_assoc, kk, hk.proj.sq]
      exact (CFC.sqrt_unique t pos).symm.trans (CFC.sqrt_unique hk.proj.sq pk)
    exact ⟨kg.trans gk, gk⟩

end Root

/-- 两列分别为 (e + v)/√2 和 (e - v)/√2，v = u e。
PairSplit 给出两列的 Gram 等式、像投影、正交和、迹与零压缩。 -/
theorem graph_split (h : CornerFlip p Y u) (sy : star Y = Y)
    (he : Piece e p) (hf : Piece f p) (ef : e*f = 0) (flip : u*e*star u = f)
    (cy : e*Y = Y*e) (cg : e*G = G*e) (sg : star G = G)
    (ay : u*Y = -Y*u) (ag : u*G = G*u) :
    let v := u*e
    EquivBy e f v ∧ star v*Y*v = -(e*Y*e) ∧ star v*G*v = e*G*e ∧
    U44.PairSplit F Y e f v ∧
    star (U44.vPlus e v) * G * U44.vMinus e v = 0 ∧
    U44.EPlus e v * G * U44.EMinus e v = 0 := by
  let v := u*e
  have ini : star v*v = e := by
    unfold v
    rw [star_mul, he.proj.sa, ← mul_assoc, mul_assoc e, h.2.1, he.right, he.proj.sq]
  have fin : v*star v = f := by
    unfold v
    rw [star_mul, he.proj.sa, ← mul_assoc, mul_assoc u, he.proj.sq, flip]
  have src : v*e = v := by unfold v; rw [mul_assoc, he.proj.sq]
  have hv : EquivBy e f v :=
    ⟨ini, fin, src, by rw [← fin, mul_assoc, ini, src]⟩
  have vy : v*Y = -(Y*v) := by
    unfold v
    rw [mul_assoc, cy, ← mul_assoc, ay, neg_mul, neg_mul, mul_assoc]
  have vg : v*G = G*v := by
    unfold v
    rw [mul_assoc, cg, ← mul_assoc, ag, mul_assoc]
  have y : star v*Y*v = -(e*Y*e) := by
    rw [mul_assoc, ← neg_eq_iff_eq_neg.mpr vy, mul_neg, ← mul_assoc, ini,
      mul_assoc, ← cy, ← mul_assoc, he.proj.sq]
  have g : star v*G*v = e*G*e := by
    rw [mul_assoc, ← vg, ← mul_assoc, ini, mul_assoc, ← cg, ← mul_assoc, he.proj.sq]
  have opp : comp f Y = -U42.copy v (comp e Y) := by
    calc
      _ = v * (star v*Y*v) * star v := by rw [comp, ← fin]; simp only [mul_assoc]
      _ = _ := by rw [y, mul_neg, neg_mul, U42.copy, comp]
  have split := U44.opposite_pair_split F he.proj hf.proj ef hv sy
    (by rw [cy, mul_assoc, ef, mul_zero]) opp
  have ev : e*v = 0 := by rw [← hv.onDst, ← mul_assoc, ef, zero_mul]
  have gv : e*G*v = 0 := by rw [cg, mul_assoc, ev, mul_zero]
  have ge : star v*G*e = 0 := by
    simpa only [star_mul, he.proj.sa, sg, star_zero, mul_assoc] using congrArg star gv
  have cross : star (U44.vPlus e v) * G * U44.vMinus e v = 0 := by
    simp only [U44.vPlus, U44.vMinus, star_smul, star_trivial, star_add, he.proj.sa,
      smul_mul_assoc, mul_smul_comm, add_mul, mul_sub, gv, ge, g,
      add_zero, zero_add, sub_self, smul_zero]
  refine ⟨hv, y, g, split, cross, ?_⟩
  change U44.EPlus e v * G * U44.EMinus e v = 0
  rw [U44.EPlus, U44.EMinus, ← mul_assoc, mul_assoc (U44.vPlus e v),
    mul_assoc (U44.vPlus e v), cross, mul_zero, zero_mul]

/-- 把核等迹切开，同时保留 Y 与 G 在每片上的作用。 -/
theorem halve_kernel (hk : Projection k) (sy : star Y = Y) (yk : Y*k = 0)
    (kg : k*G = k) (gk : G*k = k) :
    ∃ i j, Piece i k ∧ Piece j k ∧ i+j = k ∧ i*j = 0 ∧
      F.tr i = F.tr k / 2 ∧ F.tr j = F.tr k / 2 ∧
      Y*i = 0 ∧ i*Y = 0 ∧ Y*j = 0 ∧ j*Y = 0 ∧
      comp i Y = 0 ∧ comp j Y = 0 ∧ i*G = i ∧ G*j = j ∧ i*G*j = 0 := by
  have t := F.traceFacts.nonneg hk
  obtain ⟨i, hi, ti⟩ := F.cuts hk (F.tr k / 2) (by linarith) (by linarith)
  let j := k-i
  have hj : Piece j k := hi.compl hk
  have ij : i*j = 0 := by unfold j; rw [mul_sub, hi.right, hi.proj.sq, sub_self]
  have kill {x : M} (hx : Piece x k) : Y*x = 0 := by
    rw [← hx.left, ← mul_assoc, yk, zero_mul]
  have ig : i*G = i := by rw [← hi.right, mul_assoc, kg]
  have gj : G*j = j := by rw [← hj.left, ← mul_assoc, gk]
  refine ⟨i,j,hi,hj,add_sub_cancel _ _,ij,ti,?_,kill hi,?_,kill hj,?_,?_,?_,ig,gj,?_⟩
  · unfold j
    rw [map_sub,ti]
    ring
  · exact (adj sy hi.proj.sa (kill hi)).trans (star_zero M)
  · exact (adj sy hj.proj.sa (kill hj)).trans (star_zero M)
  · rw [comp, mul_assoc, kill hi, mul_zero]
  · rw [comp, mul_assoc, kill hj, mul_zero]
  · rw [ig, ij]


/-- 在任意半角内组合图投影与核片。这里只需正性和平方等式。 -/
theorem split_of_flip (hp : Projection p) (ht : F.tr p = 1/2)
    (hy : InCorner p Y) (sy : star Y = Y) (hg : InCorner p G)
    (ng : 0 ≤ G) (sq : G*G = p-Y*Y) (h : CornerFlip p Y u) :
    ∃ R L, Projection R ∧ Projection L ∧ R*L = 0 ∧ R+L = p ∧
      F.tr R = 1/4 ∧ F.tr L = 1/4 ∧ L01.sigma F R = 1/2 ∧ L01.sigma F L = 1/2 ∧
      comp R Y = 0 ∧ comp L Y = 0 ∧ R*G*L = 0 := by
  let e := pPos F Y
  let f := pNeg F Y
  let k := pZero F p Y
  obtain ⟨he,hf,hk,ef,ek,fk,tot,cy,_,_,yk,flip⟩ := sign_supports F hp hy sy h
  obtain ⟨ay,_,ag,comm,kernel⟩ := root_actions hp hy h hg ng sq
  obtain ⟨_,_,_,s,_,cross⟩ := graph_split F h sy he hf ef flip cy
    (comm e he cy) (IsSelfAdjoint.of_nonneg ng).star_eq ay ag
  obtain ⟨kg,gk⟩ := kernel k hk yk
  obtain ⟨i,j,hi,hj,sum,ij,ti,tj,yi,iy,yj,jy,_,_,ig,gj,igj⟩ :=
    halve_kernel F hk.proj sy yk kg gk
  let A := U44.EPlus e (u*e)
  let B := U44.EMinus e (u*e)
  have pa : Projection A := s.projA
  have pb : Projection B := s.projB
  have ab : A*B = 0 := s.orth
  have all : A+B = e+f := s.total
  have full : A+B+k = p := by rw [all]; exact tot
  have sep {x t : M} (hx : x*(A+B) = x) (ht : Piece t k) : x*t = 0 := by
    have z : (A+B)*k = 0 := by rw [all, add_mul, ek, fk, add_zero]
    rw [← hx, ← ht.left, mul_assoc, ← mul_assoc (A+B), z, zero_mul, mul_zero]
  have aa : A*(A+B) = A := by rw [mul_add,pa.sq,ab,add_zero]
  have bb : B*(A+B) = B := by rw [mul_add,rev_prod pa pb ab,pb.sq,zero_add]
  have aj := sep aa hj
  have ib := rev_prod pb hi.proj (sep bb hi)
  have total : A+i+(B+j) = p := by rw [add_add_add_comm,sum,full]
  have ta : F.tr (A+i) = 1/4 := by
    have t := congrArg F.tr total
    simp only [map_add,ht,ti,tj,show F.tr A = F.tr e from s.trA,
      show F.tr B = F.tr e from s.trB] at t
    rw [map_add, ti, show F.tr A = F.tr e from s.trA]
    linarith
  have tb : F.tr (B+j) = 1/4 := by
    have t := congrArg F.tr total
    rw [map_add,ta,ht] at t
    linarith
  have kill {x t : M} (z : comp x Y = 0) (l : t*Y = 0) (r : Y*t = 0) :
      comp (x+t) Y = 0 := by
    rw [comp, add_mul, l, add_zero, mul_add, ← comp, z, mul_assoc, r, mul_zero, add_zero]
  refine ⟨A+i, B+j, merge_proj pa hi.proj (sep aa hi), merge_proj pb hj.proj (sep bb hj),
    ?_, total, ta, tb, ?_, ?_, kill s.zeroA iy yi, kill s.zeroB jy yj, ?_⟩
  · rw [add_mul, mul_add, mul_add, ab, aj, ib, ij, add_zero, add_zero]
  · rw [L01.sigma, ta]; norm_num
  · rw [L01.sigma, tb]; norm_num
  · change A*G*B = 0 at cross
    rw [add_mul, add_mul, mul_add, mul_add, cross, igj, ig, ib, mul_assoc, gj, aj,
      add_zero, add_zero]

variable {X P : Fin 3 → M} {J w R L : M}

/-- U12 的正根与第三个跨侧矩形都使用同一张图。 -/
theorem halves_of_flip (hX : SymInput F.tr X) (H : U12.MirrorChart F X p J w G)
    (h : CornerFlip p (comp p (X 2)) u) :
    ∃ R L, Projection R ∧ Projection L ∧ R*L = 0 ∧ R+L = p ∧
      F.tr R = 1/4 ∧ F.tr L = 1/4 ∧ L01.sigma F R = 1/2 ∧ L01.sigma F L = 1/2 ∧
      comp R (comp p (X 2)) = 0 ∧ comp L (comp p (X 2)) = 0 ∧ R*G*L = 0 :=
  split_of_flip F H.chart.lp H.halfTrace ((U05.corner_iff H.chart.lp).mpr ⟨X 2,rfl⟩)
    (H.chart.y_sa (hX 2).1) H.root.corner (by rw [H.root.sqrt]; exact CFC.sqrt_nonneg)
    H.root.sq h


/-- 第三片取零，左右两侧都使用同一行。 -/
theorem sigma_of_halves (H : U12.MirrorChart F X p J w G)
    (hr : Projection R) (hl : Projection L) (o : R*L = 0) (t : R+L = p)
    (sr : L01.sigma F R = 1/2) (sl : L01.sigma F L = 1/2)
    (zr : comp R (comp p (X 2)) = 0) (zl : comp L (comp p (X 2)) = 0)
    (z : R*G*L = 0) :
    L01.SigmaSmallPair F X p w ![R,L,0] ![R,L,0] L R := by
  have p0 : Projection (0 : M) := ⟨zero_mul _,star_zero _⟩
  have a : Side X p ![R,L,0] := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact hr
      · exact hl
      · exact p0
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact o | exact rev_prod hr hl o |
          exact zero_mul _ | exact mul_zero _
    · rw [Fin.sum_univ_three]
      change R + L + 0 = p
      rw [add_zero,t]
    · intro i
      fin_cases i
      · exact zr
      · exact zl
      · change comp 0 _ = 0
        rw [comp,zero_mul,zero_mul]
  have sm : L01.sigma F 0 < 1/1000 := by norm_num [L01.sigma]
  refine ⟨a,a,?_,sm,sm,⟨hl,hl.sq,hl.sq⟩,⟨hr,hr.sq,hr.sq⟩,?_,?_,?_⟩
  · intro i
    change (0:M) * _ * 0 = 0
    rw [zero_mul, zero_mul]
  · rw [sl]; norm_num
  · rw [sr]; norm_num
  · rw [H.third, z, F.rk_proj p0, map_zero]
    norm_num

/-- 从同一对 R,L 读取半角迹与全迹两种接口。 -/
theorem smallPair_of_flip (hX : SymInput F.tr X) (H : U12.MirrorChart F X p J w G)
    (h : CornerFlip p (comp p (X 2)) u) :
    ∃ R L, L01.SigmaSmallPair F X p w ![R,L,0] ![R,L,0] L R ∧
      SmallPair F.tr X p w ![R,L,0] ![R,L,0] L R := by
  obtain ⟨R,L,hr,hl,o,t,_,_,sr,sl,zr,zl,z⟩ := halves_of_flip F hX H h
  have a := sigma_of_halves F H hr hl o t sr sl zr zl z
  exact ⟨R,L,a,L01.smallPair_of_sigma F a⟩

theorem paired_of_flip (hX : SymInput F.tr X) (H : U12.MirrorChart F X p J w G)
    (h : CornerFlip p (comp p (X 2)) u) : Paired F.tr X := by
  obtain ⟨_,_,s,_⟩ := smallPair_of_flip F hX H h
  exact L01.paired_of_sigma F H.chart s

theorem chartFive_of_flip (hX : SymInput F.tr X) (H : U12.MirrorChart F X p J w G)
    (h : CornerFlip p (comp p (X 2)) u) : ChartFive F.tr X :=
  L04.chartFive_of_paired F hX (paired_of_flip F hX H h)

theorem equalZero_five_of_flip (hX : SymInput F.tr X) (H : U12.MirrorChart F X p J w G)
    (h : CornerFlip p (comp p (X 2)) u) : EqualZero F.tr X 5 :=
  L04.equalZero_five_of_paired F hX (paired_of_flip F hX H h)

theorem equalBlocks_five_of_flip (hP : HalfInput F.tr P)
    (H : U12.MirrorChart F (center P) p J w G)
    (h : CornerFlip p (comp p (center P 2)) u) : EqualBlocks F.tr P 5 :=
  from_zero (equalZero_five_of_flip F (center_sym F.traceFacts hP) H h)

omit [WStarAlgebra M] in
private theorem drop_last {A : Fin 3 → M} (a : Row X p A) (z : A 2 = 0) :
    Row X p ![A 0,A 1] := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i
    fin_cases i
    · exact a.proj 0
    · exact a.proj 1
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact (hij rfl).elim
    · exact a.sep 0 1 (by decide)
    · exact a.sep 1 0 (by decide)
    · exact (hij rfl).elim
  · have t := a.tot
    rw [Fin.sum_univ_three,z,add_zero] at t
    rw [Fin.sum_univ_two]
    exact t
  · intro i
    fin_cases i
    · exact a.kill 0
    · exact a.kill 1

/-- 两侧分别去掉零片，右侧通过 w 搬回原空间。 -/
theorem four_rows {q : M} (H : Chart X p q w) (s : Side X p ![R,L,0])
    (tr : F.tr R = 1/4) (tl : F.tr L = 1/4) :
    Row X 1 ![R,L,move w R,move w L] ∧
    ∀ i : Fin 4, F.tr (![R,L,move w R,move w L] i) = 1/4 := by
  have a : Row X p ![R,L] := drop_last (s.asLeft H) rfl
  have b : Row X q ![move w R,move w L] := drop_last (s.asRight H) (by
    change move w 0 = 0
    rw [move,mul_zero,zero_mul])
  have eq : Fin.append ![R,L] ![move w R,move w L] = ![R,L,move w R,move w L] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨eq ▸ a.join b H.full, ?_⟩
  intro i
  fin_cases i
  · exact tr
  · exact tl
  · exact (H.trace_move F.traceFacts s.toPartition 0).trans tr
  · exact (H.trace_move F.traceFacts s.toPartition 1).trans tl

theorem equalZero_four_of_flip (hX : SymInput F.tr X) (H : U12.MirrorChart F X p J w G)
    (h : CornerFlip p (comp p (X 2)) u) : EqualZero F.tr X 4 := by
  obtain ⟨R,L,hr,hl,o,t,tr,tl,sr,sl,zr,zl,z⟩ := halves_of_flip F hX H h
  have a := sigma_of_halves F H hr hl o t sr sl zr zl z
  obtain ⟨row,mass⟩ := four_rows F H.chart a.l tr tl
  exact ⟨![R,L,move w R,move w L],row,by norm_num; exact mass⟩


theorem equalBlocks_four_of_flip (hP : HalfInput F.tr P)
    (H : U12.MirrorChart F (center P) p J w G)
    (h : CornerFlip p (comp p (center P 2)) u) : EqualBlocks F.tr P 4 :=
  from_zero (equalZero_four_of_flip F (center_sym F.traceFacts hP) H h)

/-- 仅给定公共半角时，用 U12 构造镜像，再应用实际角内反转。 -/
theorem of_common_half (hX : SymInput F.tr X) (hp : Projection p) (ht : F.tr p = 1/2)
    (ha : comp p (X 0) = 0) (hb : comp p (X 1) = 0)
    (ha' : comp (1-p) (X 0) = 0) (hb' : comp (1-p) (X 1) = 0)
    (h : CornerFlip p (comp p (X 2)) u) :
    Paired F.tr X ∧ ChartFive F.tr X ∧ EqualZero F.tr X 5 ∧ EqualZero F.tr X 4 := by
  obtain ⟨w,G,H⟩ := U12.mirrorChart F hX hp ht ha hb ha' hb'
  exact ⟨paired_of_flip F hX H h, chartFive_of_flip F hX H h,
    equalZero_five_of_flip F hX H h, equalZero_four_of_flip F hX H h⟩

/-- 第 16 页汇总。同一个 R,L 同时给出两种 SmallPair 及四块的显式行。 -/
theorem result (hX : SymInput F.tr X) (H : U12.MirrorChart F X p J w G)
    (h : CornerFlip p (comp p (X 2)) u) :
    (∃ R L, Projection R ∧ Projection L ∧ R*L = 0 ∧ R+L = p ∧
      F.tr R = 1/4 ∧ F.tr L = 1/4 ∧ L01.sigma F R = 1/2 ∧ L01.sigma F L = 1/2 ∧
      comp R (comp p (X 2)) = 0 ∧ comp L (comp p (X 2)) = 0 ∧ R*G*L = 0 ∧
      L01.SigmaSmallPair F X p w ![R,L,0] ![R,L,0] L R ∧
      SmallPair F.tr X p w ![R,L,0] ![R,L,0] L R ∧
      Row X 1 ![R,L,move w R,move w L] ∧
      ∀ i : Fin 4, F.tr (![R,L,move w R,move w L] i) = 1/4) ∧
    Paired F.tr X ∧ ChartFive F.tr X ∧ EqualZero F.tr X 5 ∧ EqualZero F.tr X 4 := by
  obtain ⟨R,L,hr,hl,o,t,tr,tl,sr,sl,zr,zl,z⟩ := halves_of_flip F hX H h
  have a := sigma_of_halves F H hr hl o t sr sl zr zl z
  have paired := L01.paired_of_sigma F H.chart a
  obtain ⟨row,mass⟩ := four_rows F H.chart a.l tr tl
  exact ⟨⟨R,L,hr,hl,o,t,tr,tl,sr,sl,zr,zl,z,a,L01.smallPair_of_sigma F a,row,mass⟩,
    paired, L04.chartFive_of_paired F hX paired, L04.equalZero_five_of_paired F hX paired,
    ⟨![R,L,move w R,move w L],row,by norm_num; exact mass⟩⟩

end
end Compression.Work.L05
