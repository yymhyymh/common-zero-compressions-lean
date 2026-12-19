import Approved
import Nodes.U44
import Nodes.U09

/-! U45 · §12.1, §12.10–12.12. 永久三色与公共源的正交强和。 -/
open Compression Compression.Book Compression.Library Filter
namespace Compression.Work.U45
noncomputable section
open U07 U44
set_option autoImplicit false
universe u

variable {l r ε Δ z : ℝ}
variable {M : Type u} [CStarAlgebra M] {e X Z p q d : M} {cols : Fin 4 → M}

private theorem sub_of_left (hp : Projection p) (hq : Projection q) (h : q*p = p) :
    Piece p q :=
  ⟨hp, by simpa only [star_mul,hp.sa,hq.sa] using congrArg star h, h⟩

private theorem join_piece (hp : Piece p d) (hq : Piece q d) (h : p*q = 0) :
    Piece (p+q) d :=
  ⟨merge_proj hp.proj hq.proj h, by rw [add_mul,hp.right,hq.right],
    by rw [mul_add,hp.left,hq.left]⟩

/-- 旧批次包含在以后每次开局的累计投影里。 -/
private theorem earlier {A a : ℕ → M} (hA : ∀ j, Projection (A j))
    (ha : ∀ j, Projection (a j)) (hs : ∀ j, A (j+1) = A j + a j)
    (ho : ∀ j, A j * a j = 0) {j k : ℕ} (h : j < k) : Piece (a j) (A k) := by
  induction k, h using Nat.le_induction with
  | base =>
    apply sub_of_left (ha j) (hA _)
    rw [hs,add_mul,ho,(ha j).sq,zero_add]
  | succ k _ ih =>
    apply ih.trans
    apply sub_of_left (hA k) (hA _)
    rw [hs,add_mul,(hA k).sq,rev_prod (hA k) (ha k) (ho k),add_zero]

private theorem separate {a : ℕ → M} (hx : star X = X) (ha : ∀ j, Projection (a j))
    (lt : ∀ j k, j < k → Apart X (a j) (a k)) :
    ∀ j k, j ≠ k → Apart X (a j) (a k) := by
  intro j k h
  rcases lt_or_gt_of_ne h with h|h
  · exact lt j k h
  · exact (lt k j h).symm hx (ha k) (ha j)

variable [WStarAlgebra M] {F : II1 M} {S : Plan M}

/-- 在同一个计划上同时递推自由行和三项累计量。 -/
structure Run (F : II1 M) (l r ε Δ : ℝ) (e X Z : M) (cols : Fin 4 → M)
    (S : Plan M) where
  p : ℕ → M
  A : ℕ → M
  B : ℕ → M
  C : ℕ → M
  f : ℕ → Frames M
  a : ℕ → M
  b : ℕ → M
  start : p 0 = Z ∧ A 0 = 0 ∧ B 0 = 0 ∧ C 0 = 0
  state : ∀ j, StepState F l r Δ (F.tr Z) e X cols S j (p j) (A j) (B j) (C j)
  round : ∀ j, RoundOut F l r ε Δ (increment Δ j) e X (p j) cols (S j) (f j) (a j) (b j)
  ext : ∀ j, Extension X (A j) (B j) (C j) (a j) (b j) (third (f j)) (nextRow (f j))
  next : ∀ j, p (j+1) = nextRow (f j)
  addA : ∀ j, A (j+1) = A j + a j
  addB : ∀ j, B (j+1) = B j + b j
  addC : ∀ j, C (j+1) = C j + third (f j)

theorem iterate (ht : Threshold.{u} l r ε Δ)
    (h : StepState F l r Δ (F.tr Z) e X cols S 0 Z 0 0 0) :
    Nonempty (Run F l r ε Δ e X Z cols S) := by
  let D (j : ℕ) := {v : M × M × M × M //
    StepState F l r Δ (F.tr Z) e X cols S j v.1 v.2.1 v.2.2.1 v.2.2.2}
  choose f a b H using fun (j : ℕ) (v : D j) => U44.step ht v.property
  let V : ∀ j, D j := Nat.rec (motive := D) ⟨(Z,0,0,0),h⟩ fun j v =>
    ⟨(nextRow (f j v),v.val.2.1 + a j v,v.val.2.2.1 + b j v,
      v.val.2.2.2 + third (f j v)),(H j v).2.2⟩
  have succ (j : ℕ) : (V j.succ).val =
      (nextRow (f j (V j)), (V j).val.2.1 + a j (V j), (V j).val.2.2.1 + b j (V j),
        (V j).val.2.2.2 + third (f j (V j))) := by
    unfold V
    dsimp
  exact ⟨⟨fun j => (V j).val.1, fun j => (V j).val.2.1,
    fun j => (V j).val.2.2.1, fun j => (V j).val.2.2.2,
    fun j => f j (V j), fun j => a j (V j), fun j => b j (V j),
    by simp [V],fun j => (V j).property,fun j => (H j (V j)).1,
    fun j => (H j (V j)).2.1,
    fun j => congrArg Prod.fst (succ j),fun j => congrArg (fun v => v.2.1) (succ j),
    fun j => congrArg (fun v => v.2.2.1) (succ j),fun j => congrArg (fun v => v.2.2.2) (succ j)⟩⟩

namespace Run
variable (R : Run F l r ε Δ e X Z cols S)

def s (S : Plan M) (j : ℕ) := ∑ m, S j m
def w (j : ℕ) := combined (R.f j)
def c (j : ℕ) := third (R.f j)

/-- 每轮压缩仍以同一 Δ 控制，允许自由行的迹为零。 -/
theorem amplitude (j : ℕ) :
    ‖comp (R.p j) X‖ ≤ U43.osc (R.p j) (comp (R.p j) X) ∧
    U43.osc (R.p j) (comp (R.p j) X) < 3*Δ/4 := by
  have hj := R.state j
  have h0 := (U43.osc_nonneg _ _).trans_lt (R.state 0).bound
  rw [budget_zero] at h0
  have hΔ : 0 < Δ := by linarith
  refine ⟨U43.norm_le_osc F hj.colors.pp hj.center.mem hj.center.sa hj.center.tr,
    hj.bound.trans ?_⟩
  rw [budget,mul_sub]
  have pos : 0 < Δ * (1 / 2^(j+2)) := by positivity
  linarith only [pos]

theorem oldA {j k : ℕ} (h : j < k) : Piece (R.a j) (R.A k) :=
  earlier (fun i => (R.state i).colors.pa) (fun i => (R.round i).colors.pa)
    R.addA (fun i => (R.ext i).aa.orth) h

theorem oldB {j k : ℕ} (h : j < k) : Piece (R.b j) (R.B k) :=
  earlier (fun i => (R.state i).colors.pb) (fun i => (R.round i).colors.pb)
    R.addB (fun i => (R.ext i).bb.orth) h

theorem oldC {j k : ℕ} (h : j < k) : Piece (R.c j) (R.C k) :=
  earlier (fun i => (R.state i).colors.pc) (fun i => (R.round i).colors.pc)
    R.addC (fun i => (R.ext i).cc.orth) h

theorem apartA : ∀ j k, j ≠ k → Apart X (R.a j) (R.a k) :=
  separate (R.state 0).sa (fun j => (R.round j).colors.pa)
    fun _ k h => (R.ext k).aa.left (R.oldA h).right

theorem apartB : ∀ j k, j ≠ k → Apart X (R.b j) (R.b k) :=
  separate (R.state 0).sa (fun j => (R.round j).colors.pb)
    fun _ k h => (R.ext k).bb.left (R.oldB h).right

theorem apartC : ∀ j k, j ≠ k → Apart X (R.c j) (R.c k) :=
  separate (R.state 0).sa (fun j => (R.round j).colors.pc)
    fun _ k h => (R.ext k).cc.left (R.oldC h).right

/-- 在两轮都已完成后的同一个状态中读出异色正交。 -/
theorem orth (j k : ℕ) :
    R.a j * R.b k = 0 ∧ R.a j * R.c k = 0 ∧ R.b j * R.c k = 0 := by
  let n := max j k + 1
  have hj : j < n := Nat.lt_succ_of_le (le_max_left _ _)
  have hk : k < n := Nat.lt_succ_of_le (le_max_right _ _)
  have H := (R.state n).colors
  have cut {u v P Q : M} (hu : Piece u P) (hv : Piece v Q) (h : P*Q = 0) : u*v = 0 := by
    rw [← hu.right,← hv.left,← mul_assoc,mul_assoc u,h,mul_zero,zero_mul]
  exact ⟨cut (R.oldA hj) (R.oldB hk) H.ab,cut (R.oldA hj) (R.oldC hk) H.ac,
    cut (R.oldB hj) (R.oldC hk) H.bc⟩

theorem scalar (j : ℕ) : Piece (R.c j) (frameProj cols) := by
  apply sub_of_left (R.round j).colors.pc (R.state j).rows.frame.projection
  rw [third,← mul_assoc,(R.round j).scalar_support.2.1]

theorem supported (h : Apart X Z (frameProj cols)) (j : ℕ) :
    Piece (R.a j) (frameProj cols + Z) ∧ Piece (R.b j) (frameProj cols + Z) ∧
    frameProj cols * R.w j = R.w j ∧ Z * R.w j = 0 := by
  have hz : Projection Z := R.start.1 ▸ (R.state 0).colors.pp
  have hs := (R.state j).rows.frame.projection
  have sz := rev_prod hz hs h.orth
  have hd := merge_proj hs hz sz
  have sub : Piece (frameProj cols) (frameProj cols + Z) :=
    sub_of_left hs hd (by rw [add_mul,hs.sq,h.orth,add_zero])
  have hp : Piece (R.p j) (frameProj cols + Z) := by
    cases j with
    | zero =>
      rw [R.start.1]
      exact sub_of_left hz hd (by rw [add_mul,sz,hz.sq,zero_add])
    | succ k =>
      rw [R.next]
      exact (R.round k).nextTotal.trans ((R.round k).scalar_support.1.trans sub)
  have ht := (R.round j).scalar_support.1.trans sub
  have fix {y : M} (hy : Projection y) (heq : (R.p j + total cols (S j))*y = y) :
      Piece y (frameProj cols + Z) := by
    apply sub_of_left hy hd
    rw [← heq,← mul_assoc,mul_add,hp.left,ht.left]
  obtain ⟨ha,hb,_,_⟩ := (R.round j).colors.support (R.round j).cover
  have hw : frameProj cols * R.w j = R.w j := (R.round j).scalar_support.2.1
  exact ⟨fix (R.round j).colors.pa ha,fix (R.round j).colors.pb hb,hw,(h.right hw).orth⟩

theorem trace (j : ℕ) :
    F.tr (R.a j) = 5 * mass (F.tr Z) (j+1) ∧
    F.tr (R.b j) = 5 * mass (F.tr Z) (j+1) ∧
    F.tr (R.c j) = 3 * mass (F.tr Z) (j+1) ∧
    F.tr (s S j) = 3 * mass (F.tr Z) (j+1) := by
  have heq : F.tr (s S j) = F.tr (R.c j) := by
    rw [s,← (R.round j).exits.initial,F.traceFacts.cyclic]
    rfl
  rw [heq,c,(R.round j).massA,(R.round j).massB,(R.round j).exits.mass,
    (R.state j).traceP,mass_succ]
  exact ⟨rfl,rfl,rfl,rfl⟩

end Run

theorem mass_sum (z t : ℝ) : HasSum (fun j : ℕ => t * mass z (j+1)) (t*z) := by
  have h := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (t*z/2)
  rw [show t*z/2 * (1 - 1/2)⁻¹ = t*z by ring] at h
  apply h.congr_fun
  intro j
  rw [mass,pow_succ,div_pow,one_pow]
  ring

theorem sources (hs : Schedule F e z S) (he : Projection e) (ht : F.tr e = 3*z) :
    Library.OrthogonalFamily (Run.s S) ∧ ProjSup (Set.range (Run.s S)) e ∧
    HasSum (fun j => F.tr (Run.s S j)) (F.tr e) ∧
    F.BoundedStrong atTop (fun J : Finset ℕ => ∑ j ∈ J, Run.s S j) e := by
  have sub (j) : Piece (Run.s S j) e := by
    apply sub_of_left (U09.finite_orthogonal_sum (hs.slices j).orth _).1 he
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => ((hs.slices j).sub m).left
  have sep (j k) (h : j < k) : Run.s S k * Run.s S j = 0 := by
    rw [Run.s,Run.s,Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun m _ => hs.disjoint j k h i m
  have ho : Library.OrthogonalFamily (Run.s S) := by
    refine ⟨fun j => (sub j).proj,?_⟩
    intro j k ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact rev_prod (sub k).proj (sub j).proj (sep j k h)
    · exact sep k j h
  have sum : HasSum (fun j => F.tr (Run.s S j)) (F.tr e) := by
    rw [ht]
    apply (mass_sum z 3).congr_fun
    intro j
    simp [Run.s,map_sum,(hs.slices j).mass,mass_succ,nsmul_eq_mul]
  obtain ⟨p,hp,trp,lim,_⟩ := U09.orthogonal_sum F _ ho
  have eq := F.piece_eq (U09.orthogonal_sum_piece F ho hp sub) he (trp.unique sum)
  exact ⟨ho,eq ▸ hp,sum,eq ▸ lim⟩

/-- 单色的每一对矩形（含对角）消失，故上确界仍压零。 -/
structure ColorSum (F : II1 M) (X d : M) (t : ℝ) (a : ℕ → M) (U : M) : Prop where
  orth : Library.OrthogonalFamily a
  sup : ProjSup (Set.range a) U
  strong : F.BoundedStrong atTop (fun J : Finset ℕ => ∑ j ∈ J, a j) U
  sub : Piece U d
  trace : F.tr U = t
  zero : comp U X = 0

private theorem sum_color {a : ℕ → M} {t : ℝ} (ha : ∀ j, Piece (a j) d)
    (hz : ∀ j, comp (a j) X = 0) (sep : ∀ j k, j ≠ k → Apart X (a j) (a k))
    (ht : ∀ j, F.tr (a j) = t * mass z (j+1)) :
    ∃ U, ColorSum F X d (t*z) a U := by
  have ho : Library.OrthogonalFamily a :=
    ⟨fun j => (ha j).proj,fun j k h => (sep j k h).orth⟩
  obtain ⟨U,hU,trU,lim,_⟩ := U09.orthogonal_sum F a ho
  refine ⟨U,ho,hU,lim,U09.orthogonal_sum_piece F ho hU ha,
    trU.unique ((mass_sum z t).congr_fun ht),U09.sup_zero F hU ?_⟩
  intro j k
  by_cases h : j = k
  · subst k
    exact hz j
  exact (sep j k h).cross

private theorem orth_sup {a b : ℕ → M} (F : II1 M)
    (ha : ProjSup (Set.range a) p) (hb : ProjSup (Set.range b) q)
    (h : ∀ i j, a i * b j = 0) : p*q = 0 := by
  have H : p * 1 * q = 0 := by
    apply U09.sup_cross F ha hb
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    rw [mul_one,h]
  simpa only [mul_one] using H

/-- 右乘每个源片的读数决定整个右支撑在 e 上的元素。 -/
private theorem agree_on_sources {s : ℕ → M} {x y : M}
    (lim : F.BoundedStrong atTop (fun J : Finset ℕ => ∑ j ∈ J, s j) e)
    (hx : x*e = x) (hy : y*e = y) (h : ∀ j, x*s j = y*s j) : x = y := by
  have Xlim := F.strongMul (U09.boundedStrong_const F atTop x) lim
  have Ylim := F.strongMul (U09.boundedStrong_const F atTop y) lim
  rw [hx] at Xlim
  rw [hy] at Ylim
  simp only [Finset.mul_sum,h] at Xlim Ylim
  exact U09.boundedStrong_unique F Xlim Ylim

/-- 模平方偏差逐片等于局部偏差，且是它们的有界强直和。 -/
structure CoordinateLimit (F : II1 M) (e x : M) (s v : ℕ → M) (ε : ℝ) : Prop where
  left : ∀ j, s j * x = v j
  right : ∀ j, x * s j = v j
  corner : ∀ j, InCorner (s j) (err (s j) (v j))
  small : ∀ j, ‖err (s j) (v j)‖ < ε/2
  diagonal : ∀ j, s j * err e x = err (s j) (v j) ∧ err e x * s j = err (s j) (v j)
  strong : F.BoundedStrong atTop (fun J : Finset ℕ => ∑ j ∈ J, err (s j) (v j)) (err e x)
  bound : ‖err e x‖ ≤ ε/2

theorem coordinate_limit {s v : ℕ → M} {x : M} (hε : 0 < ε)
    (ho : Library.OrthogonalFamily s) (hs : ProjSup (Set.range s) e)
    (lim : F.BoundedStrong atTop (fun J : Finset ℕ => ∑ j ∈ J, s j) e)
    (hx : x*e = x) (act : ∀ j, x*s j = v j) (mem : ∀ j, InCorner (s j) (v j))
    (hd : ∀ j, InCorner (s j) (err (s j) (v j))) (hb : ∀ j, ‖err (s j) (v j)‖ < ε/2) :
    CoordinateLimit F e x s v ε := by
  have sub (j) := hs.upper _ (Set.mem_range_self j)
  have left (j) : s j * x = v j := by
    apply agree_on_sources lim (by rw [mul_assoc,hx]) (by rw [← act,mul_assoc,(sub j).right])
    intro k
    rw [mul_assoc,act]
    by_cases h : j = k
    · subst k
      rw [(mem j).1,(mem j).2]
    rw [← (mem k).1,← mul_assoc,ho.sep j k h,zero_mul,
      ← (mem j).2,mul_assoc,ho.sep j k h,mul_zero]
  have diag (j) : err e x * s j = err (s j) (v j) := by
    have adj : star x * s j = star (v j) := by
      simpa only [star_mul,(ho.proj j).sa] using congrArg star (left j)
    have mul : star x * v j = star (v j) * v j := by
      calc
        _ = star x * (s j * v j) := by rw [(mem j).1]
        _ = _ := by rw [← mul_assoc,adj]
    rw [err,sub_mul,mul_assoc,act,mul,smul_mul_assoc,(sub j).left,err]
  obtain ⟨D,hD,hact,hlim⟩ := F.diagonalSum s (fun j => err (s j) (v j)) ho hd
    (ε/2) (half_pos hε).le (fun j => (hb j).le)
  have H := F.strongMul (U09.boundedStrong_const F atTop (err e x)) lim
  have fix : err e x * e = err e x := by
    rw [err,sub_mul,mul_assoc,hx,smul_mul_assoc,hs.proj.sq]
  simp only [Finset.mul_sum,diag,fix] at H
  have eq := U09.boundedStrong_unique F H hlim
  subst D
  exact ⟨left,act,hd,hb,hact,hlim,hD⟩

/-- 保留实际轮次与强极限之间的对应，供逐片使用。 -/
structure Limits (F : II1 M) {l r ε Δ : ℝ} {e X Z : M} {cols : Fin 4 → M}
    {S : Plan M} (R : Run F l r ε Δ e X Z cols S) (w U₁ U₂ : M) : Prop where
  equiv : EquivBy e (w * star w) w
  src : Library.OrthogonalFamily (Run.s S)
  srcSup : ProjSup (Set.range (Run.s S)) e
  srcTrace : HasSum (fun j => F.tr (Run.s S j)) (F.tr e)
  srcStrong : F.BoundedStrong atTop (fun J : Finset ℕ => ∑ j ∈ J, Run.s S j) e
  first : ColorSum F X (frameProj cols + Z) (5*F.tr Z) R.a U₁
  second : ColorSum F X (frameProj cols + Z) (5*F.tr Z) R.b U₂
  last : ColorSum F X (frameProj cols) (3*F.tr Z) R.c (w * star w)
  act : ∀ j, w * Run.s S j = R.w j ∧ R.c j * w = R.w j
  strong : F.BoundedStrong atTop (fun J : Finset ℕ => ∑ j ∈ J, R.w j) w
  adjoint : F.BoundedStrong atTop (fun J : Finset ℕ => ∑ j ∈ J, star (R.w j)) (star w)
  coord : ∀ i, CoordinateLimit F e (star (cols i) * w) (Run.s S)
    (fun j => star (cols i) * R.w j) ε

/-- 先分别取源和三色的上确界，再在指定的初、终投影之间合并末列。 -/
theorem Run.limits (R : Run F l r ε Δ e X Z cols S)
    (hε : 0 < ε) (he : F.tr e = 3 * F.tr Z) (h : Apart X Z (frameProj cols)) :
    ∃ w U₁ U₂, Limits F R w U₁ U₂ := by
  obtain ⟨ho,hs,ht,hl⟩ := sources (R.state 0).plan (R.state 0).rows.frame.proj he
  obtain ⟨U₁,h₁⟩ := sum_color (fun j => (R.supported h j).1)
    (fun j => (R.round j).colors.za) R.apartA (fun j => (R.trace j).1)
  obtain ⟨U₂,h₂⟩ := sum_color (fun j => (R.supported h j).2.1)
    (fun j => (R.round j).colors.zb) R.apartB (fun j => (R.trace j).2.1)
  obtain ⟨C,hC⟩ := sum_color R.scalar (fun j => (R.round j).colors.zc)
    R.apartC (fun j => (R.trace j).2.2.1)
  have spec (j) : star (R.w j) * R.w j = Run.s S j ∧ R.w j * star (R.w j) = R.c j :=
    ⟨(R.round j).exits.initial,rfl⟩
  obtain ⟨w,init,fin,_,act,lim,adj⟩ :=
    U09.partial_isometry_sum F ho hC.orth spec hs hC.sup
  subst C
  have frame : ColFrame e (fun _ : Fin 1 => w) := by
    apply ColFrame.of_gram hs.proj
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
    exact init
  have hw : w*e = w := frame.onSrc 0
  refine ⟨w,U₁,U₂,frame.equivBy 0,ho,hs,ht,hl,h₁,h₂,hC,act,lim,adj,?_⟩
  intro i
  exact coordinate_limit hε ho hs hl (by rw [mul_assoc,hw])
    (fun j => by rw [mul_assoc,(act j).1]) (fun j => (R.round j).exits.coord i)
    (fun j => (R.round j).exits.error i) (fun j => (R.round j).exits.small i)

/-- §12.1 的四行输出。坐标按传入的 cols 编号，余部在整个标量行与 Z 的和内。
最后一个字段还记录实现这些输出的实际强和。 -/
structure FourRowsOut (F : II1 M) (e_h X Z : M) (cols : Fin 4 → M)
    (ε : ℝ) (w_A U₁ U₂ : M) : Prop where
  initial : star w_A * w_A = e_h
  source : w_A * e_h = w_A
  target : (w_A * star w_A) * w_A = w_A
  scalar : frameProj cols * w_A = w_A
  noZ : Z * w_A = 0
  zero : star w_A * X * w_A = 0
  expand : w_A = ∑ i, cols i * (star (cols i) * w_A)
  coord : ∀ i, InCorner e_h (star (cols i) * w_A)
  bound : ∀ i, ‖err e_h (star (cols i) * w_A)‖ ≤ ε/2
  error : ∀ i, ‖star (star (cols i) * w_A) * (star (cols i) * w_A) -
    (1/4 : ℝ) • e_h‖ < ε
  proj₁ : Projection U₁
  proj₂ : Projection U₂
  projW : Projection (w_A * star w_A)
  piece₁ : Piece U₁ (frameProj cols + Z)
  piece₂ : Piece U₂ (frameProj cols + Z)
  pieceW : Piece (w_A * star w_A) (frameProj cols)
  pieceTotal : Piece (w_A * star w_A) (frameProj cols + Z)
  orth₁₂ : U₁ * U₂ = 0
  orth₁W : U₁ * (w_A * star w_A) = 0
  orth₂W : U₂ * (w_A * star w_A) = 0
  zero₁ : comp U₁ X = 0
  zero₂ : comp U₂ X = 0
  zeroW : comp (w_A * star w_A) X = 0
  mass₁ : F.tr U₁ = 5 * F.tr Z
  mass₂ : F.tr U₂ = 5 * F.tr Z
  massW : F.tr (w_A * star w_A) = 3 * F.tr Z
  cover : U₁ + U₂ + w_A * star w_A = frameProj cols + Z
  remainder : U₁ + U₂ = frameProj cols + Z - w_A * star w_A
  external : ∀ Y₀, Y₀ * X * (frameProj cols + Z) = 0 →
    Y₀ * X * U₁ = 0 ∧ Y₀ * X * U₂ = 0
  limits : ∃ l r Δ S, ∃ R : Run F l r ε Δ e_h X Z cols S, Limits F R w_A U₁ U₂

theorem FourRowsOut.apart {w U₁ U₂ Y₀ : M} (H : FourRowsOut F e X Z cols ε w U₁ U₂)
    (h : Apart X Y₀ (frameProj cols + Z)) : Apart X Y₀ U₁ ∧ Apart X Y₀ U₂ :=
  ⟨h.right H.piece₁.left,h.right H.piece₂.left⟩

/-- 三种永久投影共占 13 倍的初始误差行质量。这里只对永久投影用忠实性。 -/
theorem Limits.output {R : Run F l r ε Δ e X Z cols S} {w U₁ U₂ : M}
    (H : Limits F R w U₁ U₂) (hε : 0 < ε) (he : F.tr e = 3 * F.tr Z)
    (hz : Projection Z) (h : Apart X Z (frameProj cols)) :
    FourRowsOut F e X Z cols ε w U₁ U₂ := by
  have rows := (R.state 0).rows.frame
  have hs := rows.projection
  have hd := merge_proj hs hz (rev_prod hz hs h.orth)
  have sub := H.last.sub.trans (sub_of_left hs hd (by rw [add_mul,hs.sq,h.orth,add_zero]))
  have ab := orth_sup F H.first.sup H.second.sup (fun i j => (R.orth i j).1)
  have ac := orth_sup F H.first.sup H.last.sup (fun i j => (R.orth i j).2.1)
  have bc := orth_sup F H.second.sup H.last.sup (fun i j => (R.orth i j).2.2)
  have total := join_piece (join_piece H.first.sub H.second.sub ab) sub
    (by rw [add_mul,ac,bc,add_zero])
  have cover := F.piece_eq total hd (by
    rw [map_add,map_add,map_add,H.first.trace,H.second.trace,H.last.trace,rows.tr_frameProj F,he]
    norm_num
    ring)
  have fix := H.equiv.onDst
  have scalar : frameProj cols * w = w := by
    calc
      _ = frameProj cols * ((w * star w) * w) := by rw [fix]
      _ = _ := by rw [← mul_assoc,H.last.sub.left,fix]
  have zw : star w * X * w = 0 := by
    have adj : star w * (w * star w) = star w := by
      simpa only [star_mul,star_star] using congrArg star fix
    calc
      _ = star w * comp (w * star w) X * w := by
        rw [comp,← mul_assoc (star w) _ (w * star w),← mul_assoc (star w) _ X,
          adj,mul_assoc (star w * X),fix]
      _ = 0 := by rw [H.last.zero,mul_zero,zero_mul]
  have expand : w = ∑ i, cols i * (star (cols i) * w) := by
    simpa only [frameProj,Finset.sum_mul,mul_assoc] using scalar.symm
  have coord (i) : InCorner e (star (cols i) * w) := by
    have hi : e * star (cols i) = star (cols i) := by
      simpa only [star_mul,rows.proj.sa] using congrArg star (rows.onSrc i)
    exact ⟨by rw [← mul_assoc,hi],by rw [mul_assoc,H.equiv.onSrc]⟩
  exact ⟨H.equiv.initial,H.equiv.onSrc,fix,scalar,(h.right scalar).orth,zw,expand,coord,
    fun i => (H.coord i).bound,fun i => (H.coord i).bound.trans_lt (half_lt_self hε),
    H.first.sup.proj,H.second.sup.proj,H.last.sup.proj,H.first.sub,H.second.sub,H.last.sub,sub,
    ab,ac,bc,H.first.zero,H.second.zero,H.last.zero,H.first.trace,H.second.trace,H.last.trace,
    cover,eq_sub_iff_add_eq.mpr cover,fun _ hk => ⟨H.first.sub.restrict hk,H.second.sub.restrict hk⟩,
    ⟨l,r,Δ,S,R,H⟩⟩

/-- 统一门槛为 Δ/4。因子、角、标量行与 Z 的质量均在选定门槛后给出。 -/
theorem result (hl : 0 < l) (hr : l < r) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
        {e_h X Z : M} {cols : Fin 4 → M},
        star X = X → ScalarRows e_h X cols l r → Projection Z →
        F.tr e_h = 3 * F.tr Z → U42.Centered F Z (comp Z X) →
        Apart X Z (frameProj cols) → ‖comp Z X‖ < δ →
        ∃ w_A U₁ U₂, FourRowsOut F e_h X Z cols ε w_A U₁ U₂ := by
  obtain ⟨Δ,ht⟩ := U44.uniform_threshold.{u} hl hr hε
  refine ⟨Δ/4,div_pos ht.pos (by norm_num),?_⟩
  intro M _ _ F e_h X Z cols hx hc hz he hcenter ha hn
  have ho : U43.osc Z (comp Z X) < Δ/2 :=
    (U43.osc_le_two_mul_norm hz hcenter.mem hcenter.sa).trans_lt (by linarith only [hn])
  obtain ⟨S,hS⟩ := U44.initial_state hx hc he hz hcenter ho ha
  obtain ⟨R⟩ := iterate ht hS
  obtain ⟨w,U₁,U₂,H⟩ := R.limits hε he ha
  exact ⟨w,U₁,U₂,H.output hε he hz ha⟩

end
end Compression.Work.U45
