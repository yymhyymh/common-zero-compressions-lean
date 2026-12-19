import Approved
import Nodes.L41

/-! 下册 §§10.7–10.8。r 是全迹，正文中的半角行质量为 2*r。
主组和 W 的数据在 SideInput 中列出。辅助组直接取 L41 的落地结果。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L42
open U37 L41

noncomputable section
set_option autoImplicit false

section Algebra
variable {M : Type*} [Ring M] [StarRing M]
  {e f P Q Y Z x y z : M}

/-- 将压缩等式左乘 «Π₂»-Z。只用投影吸收律，无需 Y 自伴。 -/
theorem sub_kernel_zero (hP : Projection P) (hz : Piece Z P)
    (h : comp P Y = comp Z Y) :
    comp (P-Z) Y = 0 ∧ (P-Z)*Y*Z = 0 := by
  have k := congrArg (fun t => (P-Z)*t) h
  change (P-Z)*(P*Y*P) = (P-Z)*(Z*Y*Z) at k
  have dz : (P-Z)*Z = 0 := by rw [sub_mul, hz.left, hz.proj.sq, sub_self]
  rw [← mul_assoc, ← mul_assoc, (hz.compl hP).right,
    ← mul_assoc (P-Z) (Z*Y), ← mul_assoc (P-Z) Z, dz, zero_mul, zero_mul] at k
  exact ⟨(hz.compl hP).restrict k, hz.restrict k⟩

/-- 表一的每个有向矩形都可按此取伴随。 -/
theorem reverse_rect (he : Projection e) (hf : Projection f)
    (hy : star Y = Y) (h : e*Y*f = 0) : f*Y*e = 0 := by
  simpa only [star_mul, he.sa, hf.sa, hy, star_zero, mul_assoc] using congrArg star h

omit [StarRing M] in
private theorem cut (he : e*P = e) (h : P*Y*f = 0) : e*Y*f = 0 := by
  rw [← he, mul_assoc e, mul_assoc e, h, mul_zero]

private theorem small_zero (he : Piece e P) (h : comp P Y = 0) : comp e Y = 0 :=
  Book.zero_sub (X := fun _ => Y) (fun _ => h) he.right he.left 0

private theorem add_zero_comp (he : Projection e) (hf : Projection f) (o : e*f = 0)
    (hy : star Y = Y) (ze : comp e Y = 0) (zf : comp f Y = 0)
    (k : e*Y*f = 0) : comp (e+f) Y = 0 :=
  ((merge_iff (X := fun _ => Y) he hf o (fun _ => hy) (fun _ => ze)
    (fun _ => zf)).mpr (fun _ => reverse_rect he hf hy k)) 0

private theorem first_piece (he : Projection e) (hf : Projection f) (o : e*f = 0) :
    Piece e (e+f) :=
  ⟨he, by rw [mul_add, he.sq, o, add_zero],
    by rw [add_mul, he.sq, rev_prod he hf o, add_zero]⟩

private theorem second_piece (he : Projection e) (hf : Projection f) (o : e*f = 0) :
    Piece f (e+f) := by
  rw [add_comm]
  exact first_piece hf he (rev_prod he hf o)

private theorem disjoint (he : Piece e P) (hf : Piece f Q) (o : P*Q = 0) : e*f = 0 := by
  rw [← he.right, ← hf.left, ← mul_assoc, mul_assoc e P, o, mul_zero, zero_mul]

private theorem product_piece (he : Projection e) (hP : Projection P) (c : P*e = e*P) :
    Piece (e*P) e := by
  have l : e*(e*P) = e*P := by rw [← mul_assoc, he.sq]
  have r : e*P*e = e*P := by rw [mul_assoc, c, l]
  exact ⟨⟨by rw [← mul_assoc, r, mul_assoc, hP.sq], by rw [star_mul, he.sa, hP.sa, c]⟩, r, l⟩

private theorem triple (hx : Projection x) (hy : Projection y) (hz : Projection z)
    (xy : x*y = 0) (xz : x*z = 0) (yz : y*z = 0) (tot : x+y+z = P) :
    Partition P ![x,y,z] := by
  refine ⟨?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
  · intro i j ne
    fin_cases i <;> fin_cases j
    · exact (ne rfl).elim
    · exact xy
    · exact xz
    · exact rev_prod hx hy xy
    · exact (ne rfl).elim
    · exact yz
    · exact rev_prod hx hz xz
    · exact rev_prod hy hz yz
    · exact (ne rfl).elim
  · rw [Fin.sum_univ_three]
    exact tot

private theorem pairPart (he : Projection e) (hf : Projection f) (o : e*f = 0)
    (tot : e+f = P) : Partition P ![e,f,0] :=
  triple he hf ⟨mul_zero _, star_zero _⟩ o (mul_zero _) (mul_zero _) (by rw [add_zero, tot])

private theorem entry {E : Fin 3 → M} (h : Partition P E) (i) : Piece (E i) P :=
  ⟨h.proj i, h.right i, h.left i⟩

/-- 在两个正交区域内按同一色号相加。 -/
private theorem combine_three {u v w T : M} (h : Partition P ![x,y,z])
    (k : Partition Q ![u,v,w]) (o : P*Q = 0) (tot : P+Q = T) :
    Partition T ![x+u,y+v,z+w] := by
  let E := ![x,y,z]
  let D := ![u,v,w]
  have cross (i j : Fin 3) : E i * D j = 0 := disjoint (entry h i) (entry k j) o
  have out : Partition T (fun i => E i + D i) := by
    refine ⟨fun i => merge_proj (h.proj i) (k.proj i) (cross i i), ?_, ?_⟩
    · intro i j ne
      change (E i + D i) * (E j + D j) = 0
      rw [add_mul, mul_add, mul_add, cross, rev_prod (h.proj j) (k.proj i) (cross j i),
        h.sep i j ne, k.sep i j ne, add_zero, add_zero]
    · rw [Finset.sum_add_distrib, h.tot, k.tot, tot]
  have eq : (fun i => E i + D i) = ![x+u,y+v,z+w] := by funext i; fin_cases i <;> rfl
  rwa [eq] at out

end Algebra

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {a : MomentData 3} {r δ ε : ℝ}

/-- L28/L39 的实际主组三色，U38 的两条主组外部矩形，L10 的例外谱。
外部条件只在取辅助组之前的未用行上指定。Q 约化 Y 已足够处理 W。 -/
structure SideInput (s : ScalarModel a) (m : FrozenMain F a r δ ε)
    (_A : AuxSide s m) (p : M) where
  half : Projection p
  traceHalf : F.tr p = 1/2
  «Π₁» : M
  «Π₂» : M
  first : Piece «Π₁» m.P_main
  second : Piece «Π₂» m.P_main
  kernel : Piece m.Z «Π₂»
  sep₁₂ : «Π₁»*«Π₂» = 0
  sep₁₃ : «Π₁»*m.d₀ = 0
  sep₂₃ : «Π₂»*m.d₀ = 0
  total : «Π₁»+«Π₂»+m.d₀ = m.P_main
  trace₁ : F.tr «Π₁» = 72*r
  trace₂ : F.tr «Π₂» = 75*r
  traceR : F.tr (m.R*m.P_main) = 76*r
  traceL : F.tr (m.L*m.P_main) = 76*r
  zero₁ : comp «Π₁» m.Y = 0
  kernelComp : comp «Π₂» m.Y = comp m.Z m.Y
  firstZ : «Π₁»*m.Y*m.Z = 0
  exitR : (m.R-m.R*m.P_main)*m.Y*«Π₁» = 0
  exitL : (m.L-m.L*m.P_main)*m.Y*(«Π₂»-m.Z) = 0
  R_W : M
  L_W : M
  inside : Piece m.Q p
  projRW : Projection R_W
  projLW : Projection L_W
  sepW : R_W*L_W = 0
  splitW : R_W+L_W = p-m.Q
  balanceW : F.tr R_W = F.tr L_W
  balance : F.tr m.R = F.tr m.L
  zeroRW : comp R_W m.Y = 0
  zeroLW : comp L_W m.Y = 0

variable {s : ScalarModel a} {m : FrozenMain F a r δ ε} {A : AuxSide s m} {p : M}

namespace SideInput
variable (I : SideInput s m A p)

abbrev «Π₂_hat» := I.«Π₂» - m.Z
abbrev R₀ (_I : SideInput s m A p) := m.R - m.R*A.B
abbrev L₀ (_I : SideInput s m A p) := m.L - m.L*A.B
abbrev J_I := I.R_W + I.R₀ + I.«Π₁» + A.U₁ + A.N_A
abbrev J_II := I.L_W + I.L₀ + I.«Π₂_hat» + A.U₂
abbrev d (_I : SideInput s m A p) := A.d

theorem hatPiece : Piece I.«Π₂_hat» m.P_main := (I.kernel.compl I.second.proj).trans I.second

theorem hatZero : comp I.«Π₂_hat» m.Y = 0 ∧ I.«Π₂_hat»*m.Y*m.Z = 0 :=
  sub_kernel_zero I.second.proj I.kernel I.kernelComp

private theorem commL {B : M} (h : Piece B m.Q) (c : B*m.R = m.R*B) :
    B*m.L = m.L*B := by
  have t := h.right.trans h.left.symm
  rw [m.split, mul_add, add_mul, c] at t
  exact add_left_cancel t

theorem mainRows : Projection (m.R*m.P_main) ∧ Projection (m.L*m.P_main) :=
  ⟨(product_piece m.right m.main.proj m.commute).proj,
    (product_piece m.left m.main.proj (commL m.main m.commute)).proj⟩

theorem pieceR : Piece I.R₀ m.R :=
  (product_piece m.right A.pieceB.proj A.commute).compl m.right

theorem pieceL : Piece I.L₀ m.L :=
  (product_piece m.left A.pieceB.proj (commL A.pieceB A.commute)).compl m.left

theorem sepRows : I.R₀*I.L₀ = 0 := disjoint I.pieceR I.pieceL m.sep

theorem sumRows : I.R₀+I.L₀ = m.Q-A.B := by
  rw [R₀, L₀, sub_add_sub_comm, ← add_mul, ← m.split, A.pieceB.left]

theorem outside : I.R₀+I.L₀ = m.R+m.L-m.P_main-A.P_A := by
  rw [I.sumRows, ← m.split, AuxSide.B, sub_add_eq_sub_sub]

theorem outerRows : Partition (m.Q-A.B) ![I.R₀,I.L₀,0] :=
  pairPart I.pieceR.proj I.pieceL.proj I.sepRows I.sumRows


theorem Wpart : Partition (p-m.Q) ![I.R_W,I.L_W,0] :=
  pairPart I.projRW I.projLW I.sepW I.splitW

include I in
theorem WQ : (p-m.Q)*m.Q = 0 := by
  rw [sub_mul, I.inside.left, I.inside.proj.sq, sub_self]

theorem mainPart : Partition (m.P_main-m.Z) ![I.«Π₁»,I.«Π₂_hat»,m.d₀] := by
  have h : I.«Π₁»*m.Z = 0 := by rw [← I.kernel.left, ← mul_assoc, I.sep₁₂, zero_mul]
  have k : m.Z*m.d₀ = 0 := by rw [← I.kernel.right, mul_assoc, I.sep₂₃, mul_zero]
  refine triple I.first.proj I.hatPiece.proj m.third.proj ?_ I.sep₁₃ ?_ ?_
  · rw [«Π₂_hat», mul_sub, I.sep₁₂, h, sub_self]
  · rw [«Π₂_hat», sub_mul, I.sep₂₃, k, sub_self]
  · rw [«Π₂_hat», ← I.total]
    abel

/-- U₁、U₂ 合起来接收一次 Z，不要求任何一块单独包含 Z。 -/
theorem auxPart :
    Partition (A.P_A+m.Z) ![A.U₁+A.N_A,A.U₂,A.d_A] := by
  have u := A.aux
  have un : A.U₁*A.N_A = 0 := rev_prod u.projN u.proj₁ u.orthN₁
  have cover : A.d_A+A.N_A+A.U₁+A.U₂ = A.P_A+m.Z := u.cover
  apply triple (merge_proj u.proj₁ u.projN un) u.proj₂ u.projD
  · rw [add_mul, u.orth₁₂, u.orthN₂, add_zero]
  · apply rev_prod u.projD (merge_proj u.proj₁ u.projN un)
    rw [mul_add, u.orthD₁, u.orthDN, add_zero]
  · exact rev_prod u.projD u.proj₂ u.orthD₂
  · rw [← cover]
    abel

theorem usedPart :
    Partition A.B ![I.«Π₁»+(A.U₁+A.N_A), I.«Π₂_hat»+A.U₂, A.d] := by
  have zp : m.Z*A.P_A = 0 := by rw [← m.kernel.right, mul_assoc, A.aux.oldP, mul_zero]
  apply combine_three I.mainPart (auxPart (A := A))
  · rw [mul_add, sub_mul, sub_mul, A.aux.oldP, zp, m.kernel.left, m.kernel.proj.sq,
      sub_self, sub_self, add_zero]
  · rw [AuxSide.B]
    abel

theorem freePart : Partition (p-A.B) ![I.R_W+I.R₀,I.L_W+I.L₀,0] := by
  have o : (p-m.Q)*(m.Q-A.B) = 0 := by
    rw [mul_sub, I.WQ, ← A.pieceB.left, ← mul_assoc, I.WQ, zero_mul, sub_self]
  have t : p-m.Q+(m.Q-A.B) = p-A.B := by abel
  simpa only [add_zero] using combine_three I.Wpart I.outerRows o t

include I in
theorem freeOrth : (p-A.B)*A.B = 0 := by
  rw [sub_mul, (A.pieceB.trans I.inside).left, A.pieceB.proj.sq, sub_self]

theorem partition : Partition p ![I.J_I,I.J_II,I.d] := by
  have h := combine_three I.freePart I.usedPart I.freeOrth (sub_add_cancel p A.B)
  simpa only [zero_add, J_I, J_II, d, add_assoc] using h

theorem sum : I.J_I + I.J_II + I.d = p := by
  have h := I.partition.tot
  rw [Fin.sum_univ_three] at h
  exact h

theorem keepR : Piece (I.R_W+I.R₀) I.J_I := by
  rw [J_I, add_assoc (I.R_W+I.R₀), add_assoc (I.R_W+I.R₀), add_assoc I.«Π₁»]
  exact first_piece (I.freePart.proj 0) (I.usedPart.proj 0)
    (disjoint (entry I.freePart 0) (entry I.usedPart 0) I.freeOrth)

theorem keepL : Piece (I.L_W+I.L₀) I.J_II := by
  rw [J_II, add_assoc (I.L_W+I.L₀)]
  exact first_piece (I.freePart.proj 1) (I.usedPart.proj 1)
    (disjoint (entry I.freePart 1) (entry I.usedPart 1) I.freeOrth)

theorem freeR : I.R_W+I.R₀ = (I.R_W+m.R)-m.R*A.B := (add_sub_assoc ..).symm
theorem freeL : I.L_W+I.L₀ = (I.L_W+m.L)-m.L*A.B := (add_sub_assoc ..).symm

/- 全迹计算。每排从主组和辅助组中分别扣去 76r、9r。 -/
theorem fullRows : F.tr (I.R_W+m.R) = 1/4 ∧ F.tr (I.L_W+m.L) = 1/4 := by
  have h := congrArg F.tr I.splitW
  rw [map_add, map_sub, I.traceHalf, m.split, map_add] at h
  rw [map_add, map_add]
  constructor <;> linarith only [h, I.balanceW, I.balance]

theorem traceRows : F.tr I.R₀ = F.tr m.R - 85*r ∧ F.tr I.L₀ = F.tr m.L - 85*r := by
  rw [R₀, L₀, AuxSide.B, mul_add m.R m.P_main, mul_add m.L m.P_main, map_sub, map_sub,
    map_add F.tr (m.R*m.P_main), map_add F.tr (m.L*m.P_main),
    I.traceR, I.traceL, A.row_trace.1, A.row_trace.2]
  constructor <;> ring

theorem traceFree : F.tr (I.R_W+I.R₀) = 1/4 - 85*r ∧ F.tr (I.L_W+I.L₀) = 1/4 - 85*r := by
  rw [map_add, map_add, I.traceRows.1, I.traceRows.2, ← add_sub_assoc, ← add_sub_assoc,
    ← map_add, ← map_add, I.fullRows.1, I.fullRows.2]
  exact ⟨rfl, rfl⟩

theorem traceHat : F.tr I.«Π₂_hat» = 74*r := by
  rw [«Π₂_hat», map_sub, I.trace₂, m.traceZ]
  ring

theorem traceI : F.tr I.J_I = 1/4 - 5*r := by
  rw [J_I, map_add, map_add, map_add, I.traceFree.1, I.trace₁, A.aux.trace₁,
    show F.tr A.N_A = 3*r from A.aux.traceN]
  ring

theorem traceII : F.tr I.J_II = 1/4 - 6*r := by
  rw [J_II, map_add, map_add, I.traceFree.2, I.traceHat, A.aux.trace₂]
  ring

theorem traceD : F.tr I.d = 11*r := A.traceD

theorem half_free {r_h : ℝ} (h : r_h = 2*r) :
    2*F.tr (I.R_W+I.R₀) = 1/2 - 85*r_h ∧ 2*F.tr (I.L_W+I.L₀) = 1/2 - 85*r_h := by
  rw [I.traceFree.1, I.traceFree.2, h]
  constructor <;> ring

theorem half_mass {r_h : ℝ} (h : r_h = 2*r) :
    2*F.tr I.J_I = 1/2 - 5*r_h ∧ 2*F.tr I.J_II = 1/2 - 6*r_h ∧
    2*F.tr I.d = 11*r_h := by
  rw [I.traceI, I.traceII, I.traceD, h]
  exact ⟨by ring, by ring, by ring⟩


end SideInput

/-- 表一中一项及其伴随方向。 -/
structure Rect (Y e f : M) : Prop where
  forward : e*Y*f = 0
  backward : f*Y*e = 0

omit [WStarAlgebra M] in
private theorem rect {Y e f : M} (hy : star Y = Y) (he : Projection e)
    (hf : Projection f) (k : e*Y*f = 0) : Rect Y e f :=
  ⟨k, reverse_rect he hf hy k⟩

namespace SideInput
variable (I : SideInput s m A p)

private theorem outer_kill {e : M} (he : Piece e (m.Q-A.B)) :
    e*m.P_main = 0 ∧ e*A.P_A = 0 := by
  have k : e*A.B = 0 := by
    rw [← he.right, mul_assoc, sub_mul, A.pieceB.left, A.pieceB.proj.sq, sub_self, mul_zero]
  have h : m.P_main*A.P_A = 0 := A.aux.oldP
  have l : Piece m.P_main A.B := first_piece m.main.proj A.pieceP.proj h
  have r : Piece A.P_A A.B := second_piece m.main.proj A.pieceP.proj h
  exact ⟨by rw [← l.left, ← mul_assoc, k, zero_mul],
    by rw [← r.left, ← mul_assoc, k, zero_mul]⟩

theorem unusedR : I.R₀*m.P_main = 0 ∧ I.R₀*A.P_A = 0 :=
  outer_kill (A := A) (entry I.outerRows 0)

theorem unusedL : I.L₀*m.P_main = 0 ∧ I.L₀*A.P_A = 0 :=
  outer_kill (A := A) (entry I.outerRows 1)

theorem zeroR : comp I.R₀ m.Y = 0 := by
  have h := L41.kill_of_ls F m.cover I.unusedR.1
  unfold comp at h
  rw [← mul_assoc, ← mul_assoc, I.pieceR.right] at h
  exact I.pieceR.restrict h

theorem zeroL : comp I.L₀ m.Y = 0 := small_zero I.pieceL m.zeroL

theorem R_first : Rect m.Y I.R₀ I.«Π₁» := by
  apply rect m.sa I.pieceR.proj I.first.proj
  exact cut (by rw [mul_sub, I.pieceR.right, ← mul_assoc, I.pieceR.right,
    I.unusedR.1, sub_zero]) I.exitR

theorem L_hat : Rect m.Y I.L₀ I.«Π₂_hat» := by
  apply rect m.sa I.pieceL.proj I.hatPiece.proj
  exact cut (by rw [mul_sub, I.pieceL.right, ← mul_assoc, I.pieceL.right,
    I.unusedL.1, sub_zero]) I.exitL

private theorem from_outside {e f : M} (he : Piece e (m.Q-A.B)) (hf : Projection f)
    (k : (m.R+m.L-m.P_main-A.P_A)*m.Y*f = 0) : Rect m.Y e f := by
  rw [← m.split, ← sub_add_eq_sub_sub] at k
  exact rect m.sa he.proj hf (cut he.right k)

theorem R_Z : Rect m.Y I.R₀ m.Z :=
  from_outside (A := A) (entry I.outerRows 0) m.kernel.proj A.aux.outZ

theorem L_Z : Rect m.Y I.L₀ m.Z :=
  from_outside (A := A) (entry I.outerRows 1) m.kernel.proj A.aux.outZ

theorem first_Z : Rect m.Y I.«Π₁» m.Z := rect m.sa I.first.proj m.kernel.proj I.firstZ

theorem hat_Z : Rect m.Y I.«Π₂_hat» m.Z := rect m.sa I.hatPiece.proj m.kernel.proj I.hatZero.2

theorem main_aux : Rect m.Y m.P_main A.P_A := ⟨A.aux.oldYp, A.aux.pYold⟩

/-- 先核对原表中的整个边界补角 P_A - b_A b_A*。 -/
theorem R_interior :
    Rect m.Y I.R₀ (A.P_A - U46.B_A s m.R (m.L*m.Y*m.R) A.z) := by
  have h := A.aux.rows
  apply from_outside (A := A) (entry I.outerRows 0) (h.bPiece.compl A.pieceP.proj).proj
  have eq : A.P_A - U46.B_A s m.R (m.L*m.Y*m.R) A.z = A.N_A + A.S_A := by
    rw [show A.P_A = _ from h.decomp]
    unfold AuxSide.N_A AuxSide.S_A
    abel
  rw [eq]
  exact h.outside.2.2

theorem L_aux : Rect m.Y I.L₀ A.P_A := by
  have h : (m.L-m.L*A.P_A)*m.Y*A.P_A = 0 := by
    rw [A.row_split.2]
    exact A.aux.rows.group.unusedL
  apply rect m.sa I.pieceL.proj A.pieceP.proj
  exact cut (by rw [mul_sub, I.pieceL.right, ← mul_assoc, I.pieceL.right,
    I.unusedL.2, sub_zero]) h

theorem R_U : Rect m.Y I.R₀ A.U₁ :=
  from_outside (A := A) (entry I.outerRows 0) A.aux.proj₁ A.aux.out₁

theorem R_N : Rect m.Y I.R₀ A.N_A :=
  from_outside (A := A) (entry I.outerRows 0) A.aux.projN A.aux.outN

theorem L_U : Rect m.Y I.L₀ A.U₂ :=
  from_outside (A := A) (entry I.outerRows 1) A.aux.proj₂ A.aux.out₂

theorem first_U : Rect m.Y I.«Π₁» A.U₁ :=
  rect m.sa I.first.proj A.aux.proj₁ (A.aux.avoidJ _ I.first I.firstZ).1

theorem hat_U : Rect m.Y I.«Π₂_hat» A.U₂ :=
  rect m.sa I.hatPiece.proj A.aux.proj₂ (A.aux.avoidJ _ I.hatPiece I.hatZero.2).2

theorem first_N : Rect m.Y I.«Π₁» A.N_A :=
  rect m.sa I.first.proj A.aux.projN (A.aux.rows.nPiece.restrict (cut I.first.right A.aux.oldYp))

theorem N_U : Rect m.Y A.N_A A.U₁ := ⟨A.aux.nY₁, A.aux.firstYn⟩

include I in
theorem W_Q : Rect m.Y (p-m.Q) m.Q := by
  apply rect m.sa (I.inside.compl I.half).proj I.inside.proj
  rw [mul_assoc, ← m.red, ← mul_assoc, I.WQ, zero_mul]

theorem RW_Q : Rect m.Y I.R_W m.Q :=
  rect m.sa I.projRW I.inside.proj (cut (I.Wpart.right 0) I.W_Q.forward)

theorem LW_Q : Rect m.Y I.L_W m.Q :=
  rect m.sa I.projLW I.inside.proj (cut (I.Wpart.right 1) I.W_Q.forward)


/-- W 与 Q 的任意子片双向无交叉，特别包括本侧的两个余行。 -/
theorem W_pieces {e : M} (he : Piece e m.Q) :
    Rect m.Y I.R_W e ∧ Rect m.Y I.L_W e :=
  ⟨rect m.sa I.projRW he.proj (he.restrict I.RW_Q.forward),
    rect m.sa I.projLW he.proj (he.restrict I.LW_Q.forward)⟩

theorem zeroFree :
    comp (I.R_W+I.R₀) m.Y = 0 ∧ comp (I.L_W+I.L₀) m.Y = 0 := by
  have q := A.pieceB.compl I.inside.proj
  have hR : Piece I.R₀ m.Q := (entry I.outerRows 0).trans q
  have hL : Piece I.L₀ m.Q := (entry I.outerRows 1).trans q
  exact ⟨add_zero_comp I.projRW hR.proj (disjoint (entry I.Wpart 0) hR I.WQ) m.sa
      I.zeroRW I.zeroR (I.W_pieces hR).1.forward,
    add_zero_comp I.projLW hL.proj (disjoint (entry I.Wpart 1) hL I.WQ) m.sa
      I.zeroLW I.zeroL (I.W_pieces hL).2.forward⟩

theorem zeroUsed :
    comp (I.«Π₁»+(A.U₁+A.N_A)) m.Y = 0 ∧ comp (I.«Π₂_hat»+A.U₂) m.Y = 0 := by
  have hz : A.N_A*m.Y*A.N_A = 0 := A.aux.zeroN
  have hn := N_U (A := A)
  have h₁ := I.zero₁
  have h₂ := I.hatZero.1
  have u := A.aux.zero₁
  have v := A.aux.zero₂
  unfold comp at h₁ h₂ u v
  simp only [comp, add_mul, mul_add, h₁, h₂, u, v, hz, hn.forward, hn.backward,
    I.first_U.forward, I.first_U.backward, I.first_N.forward, I.first_N.backward,
    I.hat_U.forward, I.hat_U.backward, add_zero, and_self]

theorem zeroI : comp I.J_I m.Y = 0 := by
  have h : Piece (I.«Π₁»+(A.U₁+A.N_A)) A.B := entry I.usedPart 0
  rw [J_I, add_assoc (I.R_W+I.R₀), add_assoc (I.R_W+I.R₀), add_assoc I.«Π₁»]
  apply add_zero_comp (I.freePart.proj 0) h.proj
    (disjoint (entry I.freePart 0) h I.freeOrth) m.sa I.zeroFree.1 I.zeroUsed.1
  have w := (I.W_pieces (h.trans A.pieceB)).1.forward
  change (I.R_W+I.R₀)*m.Y*(I.«Π₁»+(A.U₁+A.N_A)) = 0
  rw [add_mul, add_mul, w, zero_add, mul_add, mul_add, I.R_first.forward, I.R_U.forward,
    I.R_N.forward, add_zero, add_zero]

theorem zeroII : comp I.J_II m.Y = 0 := by
  have h : Piece (I.«Π₂_hat»+A.U₂) A.B := entry I.usedPart 1
  rw [J_II, add_assoc (I.L_W+I.L₀)]
  apply add_zero_comp (I.freePart.proj 1) h.proj
    (disjoint (entry I.freePart 1) h I.freeOrth) m.sa I.zeroFree.2 I.zeroUsed.2
  have w := (I.W_pieces (h.trans A.pieceB)).2.forward
  change (I.L_W+I.L₀)*m.Y*(I.«Π₂_hat»+A.U₂) = 0
  rw [add_mul, add_mul, w, zero_add, mul_add, I.L_hat.forward, I.L_U.forward, add_zero]

theorem zeroD : comp I.d m.Y = 0 := A.zeroD

end SideInput


/-- L43 读取的证书。三块按 (10.1) 定义在 I 上，因而第三色与 L41
输出的 A.d 定义相等，跨侧矩形无需另作投影识别。 -/
structure SideBlocks (I : SideInput s m A p) : Prop where
  partition : Partition p ![I.J_I,I.J_II,I.d]
  zeroI : comp I.J_I m.Y = 0
  zeroII : comp I.J_II m.Y = 0
  zeroD : comp I.d m.Y = 0
  traceI : F.tr I.J_I = 1/4 - 5*r
  traceII : F.tr I.J_II = 1/4 - 6*r
  traceD : F.tr I.d = 11*r
  half_mass : ∀ {r_h : ℝ}, r_h = 2*r →
    2*F.tr I.J_I = 1/2 - 5*r_h ∧ 2*F.tr I.J_II = 1/2 - 6*r_h ∧ 2*F.tr I.d = 11*r_h
  keepR : Piece (I.R_W+I.R₀) I.J_I
  keepL : Piece (I.L_W+I.L₀) I.J_II
  freeR : I.R_W+I.R₀ = (I.R_W+m.R)-m.R*A.B
  freeL : I.L_W+I.L₀ = (I.L_W+m.L)-m.L*A.B
  traceFree : F.tr (I.R_W+I.R₀) = 1/4 - 85*r ∧ F.tr (I.L_W+I.L₀) = 1/4 - 85*r
  half_free : ∀ {r_h : ℝ}, r_h = 2*r →
    2*F.tr (I.R_W+I.R₀) = 1/2 - 85*r_h ∧ 2*F.tr (I.L_W+I.L₀) = 1/2 - 85*r_h

namespace SideBlocks
variable {I : SideInput s m A p}

abbrev J_I (_ : SideBlocks I) := I.J_I
abbrev J_II (_ : SideBlocks I) := I.J_II
abbrev d (_ : SideBlocks I) := A.d

theorem pieces (b : SideBlocks I) :
    Piece b.J_I p ∧ Piece b.J_II p ∧ Piece b.d p :=
  ⟨entry b.partition 0, entry b.partition 1, entry b.partition 2⟩

end SideBlocks

/-- 式 (10.1) 及表一。仅从冻结的主组、已落地的辅助组和本侧输入合成。 -/
theorem result (I : SideInput s m A p) : SideBlocks I :=
  ⟨I.partition, I.zeroI, I.zeroII, I.zeroD, I.traceI, I.traceII, I.traceD,
    I.half_mass, I.keepR, I.keepL, I.freeR, I.freeL, I.traceFree, I.half_free⟩

/-- 三个全空间算子限制到半角后，逐片读取压缩。 -/
theorem row_of_three {D : Type*} [Ring D] [StarRing D] {X : Fin 3 → D}
    {q Y e f g : D} (h : Partition q ![e,f,g])
    (ze : comp e Y = 0) (zf : comp f Y = 0) (zg : comp g Y = 0)
    (x₀ : comp q (X 0) = 0) (x₁ : comp q (X 1) = 0) (x₂ : comp q (X 2) = Y) :
    Row X q ![e,f,g] := by
  have kill {u : D} (hu : Piece u q) (zu : comp u Y = 0) : ZeroOn X u := by
    intro i
    fin_cases i
    · exact small_zero hu x₀
    · exact small_zero hu x₁
    · change comp u (X 2) = 0
      rw [← x₂, comp, comp, ← mul_assoc u, ← mul_assoc u, hu.right,
        mul_assoc _ q u, hu.left] at zu
      exact zu
  refine ⟨h, ?_⟩
  intro j
  fin_cases j
  · exact kill (entry h 0) ze
  · exact kill (entry h 1) zf
  · exact kill (entry h 2) zg

theorem SideBlocks.to_row {I : SideInput s m A p} (b : SideBlocks I) {X : Fin 3 → M}
    (x₀ : comp p (X 0) = 0) (x₁ : comp p (X 1) = 0) (x₂ : comp p (X 2) = m.Y) :
    Row X p ![b.J_I,b.J_II,b.d] :=
  row_of_three b.partition b.zeroI b.zeroII b.zeroD x₀ x₁ x₂

theorem to_row (I : SideInput s m A p) {X : Fin 3 → M}
    (x₀ : comp p (X 0) = 0) (x₁ : comp p (X 1) = 0) (x₂ : comp p (X 2) = m.Y) :
    Row X p ![I.J_I,I.J_II,I.d] :=
  (result I).to_row x₀ x₁ x₂

end
end Compression.Work.L42

