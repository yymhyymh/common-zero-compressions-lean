import Approved
import Nodes.L04
import Nodes.L10
import Nodes.L13
import Nodes.L29
import Nodes.L37
import Nodes.L38
import Nodes.L39
import Nodes.L40
import Nodes.L41
import Nodes.L42
import Nodes.L43

/-! 下册 §§10.1、10.11、10.12。两侧共用同一个实际半角、镜像和行源。
在角内两侧都计算 Y。矩列估计用半角迹，主辅组装配和扩大预算用全迹。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L44
noncomputable section
open L31

set_option autoImplicit false
set_option maxHeartbeats 2000000
universe v

variable {M : Type v} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M}

section Main
variable {b : L34.Plan} {Q R L Y e p q z d₀ : M} {δ κ width loss : ℝ}

/-- 只保留 L29 实现后的主组。第三色由实际五列的像投影指定。 -/
private structure Main (F : II1 M) (b : L34.Plan) (Q R L Y e d₀ : M) (δ : ℝ) where
  p : M
  q : M
  z : M
  P₁ : M
  P₂ : M
  Z : M
  B : ℝ
  mi : L13.MainInterface F b.model Q R L Y e p q z
  lifted : L28.Lifted F.tr Q Y e (L13.h R Y p) (L13.P_main b.model R L Y p q z)
    P₁ P₂ d₀ Z 75 B
  centered : F.tr (comp Z Y) = 0
  small : ‖comp Z Y‖ < δ

private theorem solve {ok : M} (solver : L40.Solver.{v} b κ δ)
    (rows : U35.Rows F Y Q R L width loss)
    (prep : L13.Prepared F 75 R L Y e p q ok width) (hw : width < solver.c_h) :
    ∃ f : L38.AffineCols 75 R (U35.S R L Y) (U35.T R L Y) e,
      f.p = p ∧ f.q = q ∧ f.Close κ ∧
      f.refOp = L30.B_u R (U35.T R L Y) (U35.S R L Y) (L34.pol b) ∧
      (∃ A, L14.ColorRows (L13.model b.model prep.active.frame.proj)
        (L39.modelCols b.model f) A) ∧
      ∀ z, U37.Input b.data R L (U35.T R L Y) e z → ok * z = z →
        let D := fun i => f.fullCol i z
        U07.ColFrame e D ∧ Piece (U07.frameProj D) Q ∧
        Nonempty (Main F b Q R L Y e (U07.frameProj D) δ) := by
  obtain ⟨_,_,f,_,_,fp,fq,close,_,ref,_,color,run⟩ :=
    solver.solve rows prep (prep.norm.trans_lt hw)
  refine ⟨f,fp,fq,close,ref,⟨_,color⟩,?_⟩
  intro z input hz D
  obtain ⟨mi,_,eq,frame,piece,lifted,center,small⟩ :=
    run z input (prep.region.avoid z hz)
  refine ⟨frame,?_,?_⟩
  · exact eq.symm ▸ piece
  · change U07.frameProj D = _ at eq
    rw [eq]
    exact ⟨⟨p,q,z,_,_,_,_,mi,lifted,center,small⟩⟩

namespace Main
variable (m : Main F b Q R L Y e d₀ δ)
private abbrev P := L13.P_main b.model R L Y m.p m.q m.z

private theorem cover : Piece (F.ls (comp R Y)) m.P := by
  have hp : m.P * m.p = m.p := by
    have f := m.mi.colFrame.fix ((L13.orderIdx 75).symm (Sum.inl 0))
    simpa only [L13.flat, Function.comp_apply, Equiv.apply_symm_apply, L13.frame,
      Sum.elim_inl, Fin.cons_zero, P, L13.P_main] using f
  have fix : m.P * (m.p * star m.p) = m.p * star m.p := by rw [← mul_assoc,hp]
  have pr := m.mi.group.active.pPiece.proj
  exact m.mi.group.active.coverH.trans ⟨pr, by
    simpa only [star_mul, star_star, m.mi.piece.proj.sa, P] using congrArg star fix, fix⟩

private theorem splitRows (rows : U35.Rows F Y Q R L width loss) :
    R * m.P = m.p * star m.p + b.model.R_z R (U35.T R L Y) m.z ∧
    L * m.P = m.q * star m.q + b.model.L_z R (U35.T R L Y) m.z := by
  have a := m.mi.group.active
  have g := m.mi.group.ordinary.realization
  have rl {x : M} (hx : Piece x L) : R * x = 0 := by
    rw [← hx.left, ← mul_assoc, rows.orth, zero_mul]
  have lr {x : M} (hx : Piece x R) : L * x = 0 := by
    rw [← hx.left, ← mul_assoc, rev_prod rows.projR rows.projL rows.orth, zero_mul]
  unfold P
  rw [m.mi.sum]
  simp only [mul_add, a.pPiece.left, a.qPiece.left, g.pieceR.left, g.pieceL.left,
    rl a.qPiece, rl g.pieceL, lr a.pPiece, lr g.pieceR, zero_add, add_zero, and_self]

private theorem commute (rows : U35.Rows F Y Q R L width loss) : m.P * R = R * m.P := by
  have eq := (m.splitRows rows).1
  have g := m.mi.group.ordinary.realization.pieceR.proj
  exact Eq.trans (by
    simpa only [star_mul, star_add, star_star, rows.projR.sa, m.mi.piece.proj.sa, P, g.sa]
      using congrArg star eq) eq.symm

private theorem exitR (rows : U35.Rows F Y Q R L width loss) :
    (R - R*m.P)*Y*m.P₁ = 0 := by
  have hz := congrArg (R * ·) m.lifted.exit1
  simpa only [← mul_assoc, mul_sub, rows.right.right, mul_zero, P] using hz

private theorem exitL (rows : U35.Rows F Y Q R L width loss) :
    (L - L*m.P)*Y*(m.P₂-m.Z) = 0 := by
  rw [(m.splitRows rows).2, ← sub_sub, mul_sub]
  exact sub_eq_zero.mpr ((m.lifted.second.restrict m.mi.unusedL).trans
    (m.lifted.kernel.restrict m.mi.unusedL).symm)

end Main
end Main


variable {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : L06.JointLimit F X p u cols} {W : Finset ℝ}
  {hX : SymInput F.tr X} {h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u}
  {H : L07.ExceptionalData L W} {d : Layers L W} {O : OrientationLimits d} {tol : ℝ}
  {Z : L34.SamplingSetup hX h H d O tol} {δ_rk δ_used δ_small : ℝ}

private abbrev halfAt (d : Layers L W) (k : ℕ) := U11.half F p u cols (d.sel.v k)
private abbrev sumQ (d : Layers L W) (k : ℕ) := ∑ i, (layerData d k).Qj i

section Freeze
variable {k : ℕ} {b : L34.Plan} {e d₀ RW LW : M} {a r c δ ε : ℝ} {I : Fin 6 → Set ℝ}
  (m : Main F b (sumQ d k) ((layerData d k).R b) ((layerData d k).L b) (Y d k) e d₀ δ)
  (rows : L40.Side d b k a r c) (et : F.tr e = r) (pos : 0 < r)
  (win : L40.AuxWindows d b I ε a k) (mass : ∀ i, 2241*r < F.tr (L40.auxWin d b I k i))

private def freeze (hx : SymInput F.tr X) : L41.FrozenMain F (L40.auxData b) r δ ε where
  R := (layerData d k).R b
  L := (layerData d k).L b
  Y := Y d k
  Q := sumQ d k
  P_main := m.P
  d₀ := d₀
  Z := m.Z
  W := L40.auxWin d b I k
  split := rows.rows.split.symm
  right := rows.rows.projR
  left := rows.rows.projL
  sep := rows.rows.orth
  sa := (d.chart k).chart.y_sa (hx 2).1
  red := rows.rows.reduce
  zeroL := rows.rows.zero
  contract := rows.rows.normS
  main := m.mi.piece
  commute := m.commute rows.rows
  cover := m.cover
  traceMain := by rw [Main.P, m.mi.mass, et]; norm_num [L33.n_ref]
  third := m.lifted.third
  traceThird := by rw [m.lifted.traceThird, et]
  zeroThird := m.lifted.zeroThird
  kernel := m.lifted.kernel
  traceZ := m.lifted.traceZ.trans et
  centered := m.centered
  exit := m.lifted.exit
  small := m.small
  pos := pos
  window := win.window
  disjoint := win.disjoint
  reducing := win.reducing
  narrow := win.narrow
  mass := mass

private def sideInput (hx : SymInput F.tr X)
    (eq : sumQ d k = L08.Qcorner F X (halfAt d k) W)
    (ex : L10.ExceptionalPair F X (halfAt d k) (d.G k) W RW LW)
    (A : L41.AuxSide (U37.model (L40.auxData b)) (freeze m rows et pos win mass hx)) :
    L42.SideInput _ (freeze m rows et pos win mass hx) A (halfAt d k) where
  half := (d.chart k).chart.lp
  traceHalf := (d.chart k).halfTrace
  «Π₁» := m.P₁
  «Π₂» := m.P₂
  first := m.lifted.first
  second := m.lifted.second
  kernel := m.lifted.sub
  sep₁₂ := m.lifted.orth12
  sep₁₃ := m.lifted.orth13
  sep₂₃ := m.lifted.orth23
  total := m.lifted.total
  trace₁ := by rw [m.lifted.traceFirst, et]; norm_num
  trace₂ := by rw [m.lifted.traceSecond, et]; norm_num
  traceR := by
    change F.tr ((layerData d k).R b * m.P) = _
    rw [(m.splitRows rows.rows).1, map_add, m.mi.group.active.trP,
      (m.mi.group.ordinary.realization.traces F).1, et]
    norm_num [L33.n_ref]
    ring
  traceL := by
    change F.tr ((layerData d k).L b * m.P) = _
    rw [(m.splitRows rows.rows).2, map_add, m.mi.group.active.trQ,
      (m.mi.group.ordinary.realization.traces F).2.1, et]
    norm_num [L33.n_ref]
    ring
  zero₁ := m.lifted.zero1
  kernelComp := m.lifted.second_eq
  firstZ := m.lifted.iso
  exitR := m.exitR rows.rows
  exitL := m.exitL rows.rows
  R_W := RW
  L_W := LW
  inside := by
    change Piece (sumQ d k) _
    rw [eq, show L08.Qcorner F X (halfAt d k) W = halfAt d k - (RW+LW) by
      rw [ex.sum_eq, sub_sub_cancel]]
    exact ex.pieceQ
  projRW := ex.pieceR.proj
  projLW := ex.pieceL.proj
  sepW := ex.orth
  splitW := ex.sum_eq.trans (congrArg (halfAt d k - ·) eq.symm)
  balanceW := ex.equal
  balance := rows.rows.equal
  zeroRW := ex.zeroR
  zeroLW := ex.zeroL

end Freeze

private theorem corner_eq (S : L40.SelectedLayer Z δ_rk δ_used δ_small) :
    sumQ d S.k = L08.Qcorner F X (halfAt d S.k) W :=
  (S.actual.layer.rows (Z.oriL S.k)).corner

/-- 在同向格上保留两排。例外部分取同一对行，两个混合矩形由谱区分离消失。 -/
private theorem assemble (S : L40.SelectedLayer Z δ_rk δ_used δ_small)
    {e dₗ dᵣ : M} (et : F.tr e = S.r)
    (l : Main F Z.left (sumQ d S.k) ((layerData d S.k).R Z.left)
      ((layerData d S.k).L Z.left) (Y d S.k) e dₗ S.constants.aux.δL)
    (b : Main F Z.right (sumQ d S.k) ((layerData d S.k).R Z.right)
      ((layerData d S.k).L Z.right) (Y d S.k) e dᵣ S.constants.aux.δR)
    (cross : L39.ThreeDirections (d.w S.k) (halfAt d S.k) X dₗ dᵣ) :
    ∃ A B U V, L43.Expandable F.tr X (halfAt d S.k) (d.w S.k) A B U V S.r (1/200) δ_rk := by
  let ml := freeze l S.actual.left et S.budget.pos S.actual.auxL S.auxL_mass hX
  let mr := freeze b S.actual.right et S.budget.pos S.actual.auxR S.auxR_mass hX
  obtain ⟨out⟩ := S.constants.aux.land ml mr (crossOp (d.w S.k) (halfAt d S.k) X)
    cross.physical
  have C := d.chart S.k
  obtain ⟨RW,LW,ex⟩ := L10.exceptionalPair H hX h d.sel S.k C
  let il := sideInput l S.actual.left et S.budget.pos S.actual.auxL S.auxL_mass hX
    (corner_eq S) ex out.left
  let ir := sideInput b S.actual.right et S.budget.pos S.actual.auxR S.auxR_mass hX
    (corner_eq S) ex out.right
  have same := S.actual.sameRows
  have ql : Piece (L40.L_same Z S.k) (L08.Qcorner F X (halfAt d S.k) W) := by
    rw [← corner_eq S]
    exact same.left.trans S.actual.left.rows.left
  have qr : Piece (L40.R_same Z S.k) (L08.Qcorner F X (halfAt d S.k) W) := by
    rw [← corner_eq S]
    exact same.right.trans S.actual.right.rows.right
  have rw₀ := L42.reverse_rect ex.pieceL.proj qr.proj C.root.sa (qr.restrict ex.leftG)
  obtain ⟨hl,hr,tl,tr,rk⟩ := L43.same_orientation_rows il ir same.left same.right
    same.lossL same.lossR same.rank ex.crossG (ql.restrict ex.rightG) rw₀
  obtain ⟨U,hu,_,_,_,_,_,uJ,tu⟩ := L43.left_region il hl
  obtain ⟨V,hv,_,_,_,_,_,vJ,tv⟩ := L43.right_region ir hr
  have x₀ := C.chart.leftAB 0 (by decide)
  have x₁ := C.chart.leftAB 1 (by decide)
  refine ⟨_,_,U,V,L43.to_row il x₀ x₁ rfl,L43.to_row ir x₀ x₁ rfl,out.cross,
    il.traceD,ir.traceD,uJ,vJ,(sub_lt_sub_right tl _).trans_le tu,
    (sub_lt_sub_right tr _).trans_le tv,?_⟩
  rw [C.third]
  exact L43.rankBelow_compress F hu hv rk

private theorem loss_half {e R L Y p q ok : M} {r : ℝ}
    (reg : L13.Available F 75 R L Y e p q ok) (he : 2 * F.tr e = r) :
    2 * F.tr (R-ok) ≤ 2 * (75 : ℕ) * r := by
  rw [map_sub, ← he, mul_sub]
  exact reg.lossHalf

/-- 任意预算下只用选定层。输出保留该层的半角、镜像、行迹及秩余量。 -/
theorem expandable_of_selected (S : L40.SelectedLayer Z δ_rk δ_used δ_small) :
    ∃ A B U V, L43.Expandable F.tr X (U11.half F p u cols (d.sel.v S.k))
      (d.w S.k) A B U V S.r (1/200) δ_rk := by
  have l := S.actual.left
  have b := S.actual.right
  -- 两侧共用原因子内的源 e。r 是全迹，r_h 是半角迹。
  have le := (le_min_iff.mp l.room).1.trans (F.trace_le_one l.rows.projR)
  obtain ⟨e,he,et⟩ := F.dimensionRange S.r S.budget.pos.le le
  have eh : 2 * F.tr e = S.r_h := S.half_trace et
  obtain ⟨pl,ql,ol,prepL,_⟩ := L13.of_rows l.rows 75 he (l.rank.trans_eq et.symm)
    (et.trans_le l.room)
  obtain ⟨pr,qr,or',prepR,_⟩ := L13.of_rows b.rows 75 he (b.rank.trans_eq et.symm)
    (et.trans_le b.room)
  -- 在选矩列之前同时固定两套仿射系数。
  obtain ⟨fl,_,_,cl,bl,_,runL⟩ := solve S.constants.left l.rows prepL S.widthL
  obtain ⟨fr,fp,fq,cr,br,⟨_,color⟩,runR⟩ := solve S.constants.right b.rows prepR S.widthR
  subst pr
  subst qr
  have spec : L35.SpectralNet F ((layerData d S.k).R Z.left) ((layerData d S.k).R Z.right)
      (L35.flatten (L30.U_rect (T d S.k) fl.refOp fr.refOp)) Z.c Z.K₁ S.constants.net := by
    rw [bl,br]
    exact S.actual.spectral
  have wl := l.rich.1
  obtain ⟨_,⟨gram⟩⟩ := L37.result_of_le Z.left.data Z.outer.left.valid.positive
    S.constants.lam_pos S.constants.lam_le spec prepL.region.piece prepR.region.piece
    (loss_half prepL.region eh) (loss_half prepR.region eh) he S.budget.half_pos eh
    S.constants.eta_pos S.constants.eta_le S.budget.column l.rows.projL l.rows.orth
    l.rows.rangeT l.rows.sourceT l.rows.normS
    (fun i => (layerData d S.k).Rwin Z.left (Z.left.outer i))
    (fun i => (wl.window i).pieceR) (fun i => (wl.window i).commS)
    wl.orth wl.estimate wl.tolerance S.left_mass
  obtain ⟨frame,piece,⟨mainL⟩⟩ := runL gram.z_l gram.input gram.left_fix
  let D : L38.CrossData 75 (L07.s₀ L) ((layerData d S.k).R Z.right)
      ((layerData d S.k).S Z.right) ((layerData d S.k).T Z.right) e :=
    ⟨fr,fun j => fl.fullCol j gram.z_l,T d S.k,he,frame.onSrc⟩
  have dn (i) : ‖D.D i‖ ≤ 1 :=
    L38.isometry_norm he (by exact (frame.gram i i).trans (if_pos rfl))
  have kl : ∀ i, ‖fl.refOp i‖ ≤ L40.K₂ Z := by rw [bl]; exact S.K_bounds.1
  have kr : ∀ i, ‖fr.refOp i‖ ≤ L40.K₂ Z := by rw [br]; exact S.K_bounds.2.1
  let part := L38.ofLeftMomentGram (d := D) fl gram prepR.region.piece.proj
    (fun _ => rfl) dn cl cr (L40.K₂_one Z) kl kr S.K_bounds.2.2 S.constants.perturb.le
  -- 左列和右主组均落在同一谱角，因而可从基方向恢复全部三个实体矩形。
  have inside : Piece (sumQ d S.k) (L08.Qcorner F X (halfAt d S.k) W) := by
    rw [← corner_eq S]
    exact ⟨l.rows.projQ,l.rows.projQ.sq,l.rows.projQ.sq⟩
  have fix (j) : L08.Qcorner F X (halfAt d S.k) W * D.D j = D.D j := by
    have hq : Piece (U07.frameProj D.D) (L08.Qcorner F X (halfAt d S.k) W) :=
      piece.trans inside
    have hf : U07.frameProj D.D * D.D j = D.D j := frame.fix j
    rw [← hf, ← mul_assoc, hq.left]
  have wr := b.rich.1
  obtain ⟨c,_,_,_,_,_,cross⟩ := L39.result_all_three (d := D) H hX h (d.sel.sign S.k)
    (d.chart S.k) rfl frame fix Z.outer.right.valid.positive part (S.constants.zc_small part)
    b.rows inside prepR.active prepR.region Z.right.model color eh
    wr.window wr.orth wr.estimate wr.tolerance b.mass S.budget.right.le
  obtain ⟨_,_,⟨mainR⟩⟩ := runR c.z_r c.input c.region
  exact assemble S et mainL mainR cross


/-- 标准预算给出同一镜像坐标中的 SmallPair。 -/
theorem paired_of_selected (S : L40.SelectedLayer Z (1/200) (1/200) (1/2000)) :
    Paired F.tr X := by
  obtain ⟨A,B,U,V,E⟩ := expandable_of_selected S
  exact ⟨_,_,_,A,B,U,V,(d.chart S.k).chart,E.smallPair S.budget.used S.budget.small⟩

theorem paired_of_pos (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (H : L07.ExceptionalData L W) (sel : L09.JointSelection L W) (hs : 0 < L07.s₀ L) :
    Paired F.tr X := by
  obtain ⟨_,_,_,_,⟨S⟩⟩ := L40.result hX h H sel hs
  exact paired_of_selected S

theorem paired (F : II1 M) (X : Fin 3 → M) (hX : SymInput F.tr X) : Paired F.tr X := by
  obtain ⟨_,_,_,_,_,_,_,h,_,_,sel,H,branch⟩ := L10.branch_of_symInput hX
  rcases branch with ⟨_,done,_⟩ | ⟨hs,_⟩
  · exact done
  · exact paired_of_pos hX h H sel hs

theorem chartFive (F : II1 M) (X : Fin 3 → M) (hX : SymInput F.tr X) :
    ChartFive F.tr X :=
  L04.chartFive_of_paired F hX (paired F X hX)

theorem result (F : II1 M) :
    (∀ X, SymInput F.tr X → Paired F.tr X) ∧
    (∀ X, SymInput F.tr X → ChartFive F.tr X) :=
  ⟨paired F, chartFive F⟩

end
end Compression.Work.L44
