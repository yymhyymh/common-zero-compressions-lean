import Approved
import Nodes.U03
import Nodes.L44

/-! 下册 §§11.1–11.3。所有预算用全迹计。开区域给出投影见证，
闭包仅在五维实向量空间中取。 -/
open Compression Compression.Book Compression.Library Filter
open scoped Topology
namespace Compression.Work.L46
noncomputable section
open L31
set_option autoImplicit false
set_option maxHeartbeats 2000000
universe v
variable {M : Type v} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M}

section Sampling
open L06 L30 L32 L33 L34
variable {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : JointLimit F X p u cols} {W : Finset ℝ} {d : Layers L W}
  {O : OrientationLimits d} {ε : ℝ}

/-- L33 的逐批选择，保留任意初始禁表。 -/
private theorem separate_cons {α : Type*} {n : ℕ} (f : α → Finset ℝ)
    (a : α) (v : Fin n → α) (hv : Pairwise (fun i j => Disjoint (f (v i)) (f (v j))))
    (ha : ∀ j, Disjoint (f (v j)) (f a)) :
    Pairwise (fun i j => Disjoint (f (Fin.cons (α := fun _ => α) a v i)) (f (Fin.cons (α := fun _ => α) a v j))) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ]
  · exact fun h => (h rfl).elim
  · exact fun _ => (ha _).symm
  · exact fun _ => ha _
  · exact fun h => hv (fun e => h (congrArg Fin.succ e))

private theorem many {α : Type*} (f : α → Finset ℝ) (hu : ∀ a, L07.InUnit (f a))
    (base : Finset ℝ) (pick : ∀ D, base ⊆ D → L07.InUnit D → ∃ a, Disjoint (f a) D)
    (n : ℕ) (D : Finset ℝ) (hb : base ⊆ D) (hd : L07.InUnit D) :
    ∃ v : Fin n → α, (∀ i, Disjoint (f (v i)) D) ∧
      Pairwise (fun i j => Disjoint (f (v i)) (f (v j))) := by
  induction n generalizing D with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := pick D hb hd
    obtain ⟨v,hv,sep⟩ := ih (D ∪ f a) (hb.trans Finset.subset_union_left) (hd.union (hu a))
    refine ⟨Fin.cons a v, ?_, separate_cons f a v sep
      (fun i => (hv i).mono_right Finset.subset_union_right)⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => simpa only [Fin.cons_succ] using (hv i).mono_right Finset.subset_union_left


private def Light (ε : ℝ) (a : Batch O) : Prop :=
  ∀ i, L.ν (a.item i).φx < ε ∧ L.ν (a.item i).φy < ε

/-- 在确定外窗之前换掉控制函数。取样位置和正定矩阵保持原样。 -/
private theorem light_batch (O : OrientationLimits d) (hs : 0 < L07.s₀ L)
    (he : 0 < ε) (le : ε ≤ atomLimit) (D : Finset ℝ)
    (hb : forbiddenBase L W ∪ bigAtoms L ε ⊆ D) (hu : L07.InUnit D) :
    ∃ a : {a : Batch O // Light ε a}, Disjoint a.val.pts D := by
  obtain ⟨a,ha⟩ := single_pair O hs D (Finset.subset_union_left.trans hb) hu
  have avoid (i) := (ha.mono_left (a.sub i)).mono_right (Finset.subset_union_right.trans hb)
  have small := (bigAtoms_spec L he).2
  choose f hf tf using fun i => small (a.item i).P.x (a.item i).P.hx
    (Finset.disjoint_left.mp (avoid i) (by simp [SampleItem.pts]))
  choose g hg tg using fun i => small (a.item i).P.y (a.item i).P.hy
    (Finset.disjoint_left.mp (avoid i) (by simp [SampleItem.pts]))
  let item (i) : SampleItem O := { a.item i with
    φx := f i, φy := g i, ctrlX := ⟨hf i,(tf i).trans_le le⟩, ctrlY := ⟨hg i,(tg i).trans_le le⟩ }
  exact ⟨⟨⟨a.len,item,a.pos,a.bound,a.sep,a.pd⟩,fun i => ⟨tf i,tg i⟩⟩,ha⟩

private def LightRef (ε : ℝ) (R : ReferenceModel O) : Prop :=
  ∀ t, L.ν (R.A.sample t).φx < ε ∧ L.ν (R.A.sample t).φy < ε

private theorem light_reference (H : L07.ExceptionalData L W) (O : OrientationLimits d)
    (hs : 0 < L07.s₀ L) (he : 0 < ε) (le : ε ≤ atomLimit) :
    ∃ R : ReferenceModel O, LightRef ε R := by
  obtain ⟨v,_,sep⟩ := many (fun a : {a : Batch O // Light ε a} => a.val.pts)
    (fun a => a.val.inside) _ (light_batch O hs he le) 25 _ (Finset.Subset.refl _)
    ((forbiddenBase_inUnit H).union (bigAtoms_spec L he).1)
  let e : Pair ≃ Fin 25 := finProdFinEquiv
  let A : Allocation O := ⟨fun q => (v (e q)).val, fun {_ _} h => sep (e.injective.ne h)⟩
  obtain ⟨G⟩ := grid_exists A H hs
  obtain ⟨b,hb,bound⟩ := G.lower_bound
  exact ⟨⟨A,G,b,hb,bound⟩,fun t => (v (e t.1)).property t.2⟩

variable (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
  (H : L07.ExceptionalData L W)

/- L34.small_window 的可变阈值版。先截掉例外点邻域，再用实际层的迹收敛。 -/
include hX h H in
private theorem window_bound (d : Layers L W) (heps : 0 < ε) (O : OrientationLimits d) {b : Plan} {δ : ℝ} (hb : Ready L W b δ)
    (r : Node) {φ : Test} (hc : ControlAt (b.data.d r) φ) (hs : L.ν φ < ε)
    (he : ∀ x ∈ b.outer r, φ x = 1) :
    ∀ᶠ n in atTop, 2 * F.tr (∑ i ∈ U35.winCells (O.φ n) (b.outer r), q d (O.φ n) i)
      < 2*ε := by
  classical
  let f : Test := fun x => min (φ x) (max 0 (2 * Metric.infDist x (W : Set ℝ) / b.η - 1))
  have hp := hb.valid.radius
  have hw : Window W f := by
    refine ⟨(by
      have cc : Continuous (fun x => max 0 (2 * Metric.infDist x (W : Set ℝ) / b.η - 1)) := by
        have := Metric.continuous_infDist_pt (W : Set ℝ)
        fun_prop
      exact continuous_min.comp_continuousOn (hc.1.prodMk cc.continuousOn)),fun t ht =>
      ⟨le_min (hc.2.1 t ht).1 (le_max_left _ _),(min_le_left _ _).trans (hc.2.1 t ht).2⟩,
      b.η/2,half_pos hp,?_⟩
    rintro t ht ⟨y,hy,hy'⟩
    have e := Metric.infDist_le_dist_of_mem (x := t) (s := (W : Set ℝ)) (y := y) hy
    rw [Real.dist_eq] at e
    have le : 2 * Metric.infDist t (W : Set ℝ) / b.η - 1 ≤ 0 :=
      sub_nonpos.mpr ((div_le_iff₀ hp).mpr (by linarith))
    unfold f
    rw [max_eq_left le,min_eq_right (hc.2.1 t ht).1]
  have sub := L.state.mono hw.cont hc.1 (fun t _ => min_le_left _ _)
  filter_upwards [(trace_step d hX h H O hw).eventually
    (gt_mem_nhds (sub.trans_lt (hs.trans (by linarith [heps] : ε < 2*ε))))]
    with n hn
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) hn
  let k := O.φ n
  have nn (i) := F.traceFacts.nonneg ((assembly d hX h H k (fun _ => true)).block.proj i)
  rw [stepOp,map_sum,map_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (U35.winCells k (b.outer r))) (fun i _ _ => ?_))
  · apply Finset.sum_le_sum
    intro i hi
    have mem := U35.mem_win.mp hi
    have lo : b.η ≤ Metric.infDist (U35.cellLabel k i) (W : Set ℝ) := by
      refine le_of_not_gt fun lt => ?_
      obtain ⟨y,hy,lt⟩ := (Metric.infDist_lt_iff (show (W : Set ℝ).Nonempty from
        ⟨0,H.zero_mem⟩)).mp lt
      rw [Real.dist_eq] at lt
      exact (not_le_of_gt lt) (hb.gap r _ (Metric.ball_subset_closedBall (by rwa [← hb.outer])) y hy)
    have one : f (U35.cellLabel k i) = 1 := by
      unfold f
      rw [he _ mem,min_eq_left]
      exact le_max_of_le_right (le_sub_iff_add_le.mpr ((le_div_iff₀ hp).mpr (by linarith)))
    rw [one,one_smul]
  · rw [map_smul,smul_eq_mul]
    exact mul_nonneg (hw.nn _ (U35.unit_label (U35.label_mem _ _))) (nn i)

include hX h H in
private theorem diff_bound {R : ReferenceModel O} {B : Budget R} {l r : Plan}
    (ho : Outer R B l r) (small : LightRef ε R) (he : 0 < ε)
    {lam : ℝ} (hle : ε ≤ lam / 4000) :
    ∀ᶠ n in atTop, F.tr ((layerData d (O.φ n)).diffProjection l r) < lam / 8 := by
  let A := R.A
  have cl := ho.ctrlL
  have cr := ho.ctrlR
  have wl (t : A.SampleIdx) := window_bound hX h H d he O ho.left (A.slot t)
    (φ := (A.sample t).φx) (by rw [ho.nodesL, show R.grid.dL (A.slot t) = _ from R.grid.hitL t]; exact (A.sample t).ctrlX.1)
    (small t).1 (fun x hx => ho.capL t x (Metric.ball_subset_closedBall
      (by rwa [← ho.left.outer])))
  have wr (t : A.SampleIdx) := window_bound hX h H d he O ho.right (A.slot t)
    (φ := (A.sample t).φy) (by rw [ho.nodesR, show R.grid.dR (A.slot t) = _ from R.grid.hitR t]; exact (A.sample t).ctrlY.1)
    (small t).2 (fun x hx => ho.capR t x (Metric.ball_subset_closedBall
      (by rwa [← ho.right.outer])))
  let B : Bool → Plan := fun e => if e then l else r
  have lim : ∀ᶠ n in atTop, ∀ t : Bool × A.SampleIdx,
      2 * F.tr (∑ i ∈ U35.winCells (O.φ n) ((B t.1).outer (A.slot t.2)), q d (O.φ n) i)
        < 2 * ε := by
    refine eventually_all.mpr ?_
    rintro ⟨_ | _, t⟩
    · exact wr t
    · exact wl t
  filter_upwards [lim] with n hn
  let k := O.φ n
  let v (t : Bool × A.SampleIdx) := U35.winCells k ((B t.1).outer (A.slot t.2))
  let s' := L12.diffCells (l.ori k) (r.ori k)
  have cov (i) (hi : i ∈ s') : ∃ t, i ∈ v t := by
    have ne : l.ori k i ≠ r.ori k i := (Finset.mem_filter.mp hi).2
    by_cases e : l.ori k i = false
    · obtain ⟨t,ht⟩ := off_default cl e
      exact ⟨(true,t),ht⟩
    · obtain ⟨t,ht⟩ := off_default cr (show r.ori k i = false by
        cases el : l.ori k i <;> cases er : r.ori k i <;> simp_all only [ne_eq,not_true_eq_false])
      exact ⟨(false,t),ht⟩
  have ub := union_bound (fun i => 2 * F.tr (q d k i))
    (fun i => mul_nonneg (by norm_num) (F.traceFacts.nonneg
      ((assembly d hX h H k (fun _ => true)).block.proj i))) s' v cov
    (e := 2 * ε) (fun t => by rw [← Finset.mul_sum,← map_sum]; exact (hn t).le)
  rw [← Finset.mul_sum,← map_sum,Fintype.card_prod,Fintype.card_bool,A.card] at ub
  have card : (↑(2*A.N_tot) : ℝ) ≤ 150 := by
    exact_mod_cast (show 2*A.N_tot ≤ 150 by
      have := A.budget.1.trans A.budget.2
      unfold n_ref at this
      omega)

  have mass : 2 * F.tr ((layerData d (O.φ n)).diffProjection l r) ≤ 150 * (2*ε) :=
    ub.trans (mul_le_mul_of_nonneg_right card (by positivity))
  linarith only [mass,he,hle]

end Sampling


/- L44 的主组、冻结与 SideInput 为该模块私有。这里局部复用其构造，
在 assemble 中显式携带两排损失和两个普通块的迹。 -/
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
    {mis : ℝ} (hd : F.tr (L40.diffProjection Z S.k) / 2 < mis)
    {e dₗ dᵣ : M} (et : F.tr e = S.r)
    (l : Main F Z.left (sumQ d S.k) ((layerData d S.k).R Z.left)
      ((layerData d S.k).L Z.left) (Y d S.k) e dₗ S.constants.aux.δL)
    (b : Main F Z.right (sumQ d S.k) ((layerData d S.k).R Z.right)
      ((layerData d S.k).L Z.right) (Y d S.k) e dᵣ S.constants.aux.δR)
    (cross : L39.ThreeDirections (d.w S.k) (halfAt d S.k) X dₗ dᵣ) :
    ∃ A B U V, L43.Expandable F.tr X (halfAt d S.k) (d.w S.k) A B U V S.r mis δ_rk ∧
      F.tr (A 0) = 1/4 - 5*S.r ∧ F.tr (B 1) = 1/4 - 6*S.r := by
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
    (same.eqL.trans_lt hd) (same.eqR.trans_lt hd) same.rank ex.crossG (ql.restrict ex.rightG) rw₀
  obtain ⟨U,hu,_,_,_,_,_,uJ,tu⟩ := L43.left_region il hl
  obtain ⟨V,hv,_,_,_,_,_,vJ,tv⟩ := L43.right_region ir hr
  have x₀ := C.chart.leftAB 0 (by decide)
  have x₁ := C.chart.leftAB 1 (by decide)
  refine ⟨_,_,U,V,⟨L43.to_row il x₀ x₁ rfl,L43.to_row ir x₀ x₁ rfl,out.cross,
    il.traceD,ir.traceD,uJ,vJ,(sub_lt_sub_right tl _).trans_le tu,
    (sub_lt_sub_right tr _).trans_le tv,?_⟩,il.traceI,ir.traceII⟩
  rw [C.third]
  exact L43.rankBelow_compress F hu hv rk

private theorem loss_half {e R L Y p q ok : M} {r : ℝ}
    (reg : L13.Available F 75 R L Y e p q ok) (he : 2 * F.tr e = r) :
    2 * F.tr (R-ok) ≤ 2 * (75 : ℕ) * r := by
  rw [map_sub, ← he, mul_sub]
  exact reg.lossHalf

/-- 任意预算下只用选定层。输出保留该层的半角、镜像、行迹及秩余量。 -/
theorem expandable_of_selected (S : L40.SelectedLayer Z δ_rk δ_used δ_small)
    {mis : ℝ} (hd : F.tr (L40.diffProjection Z S.k) / 2 < mis) :
    ∃ A B U V, L43.Expandable F.tr X (U11.half F p u cols (d.sel.v S.k))
      (d.w S.k) A B U V S.r mis δ_rk ∧
      F.tr (A 0) = 1/4 - 5*S.r ∧ F.tr (B 1) = 1/4 - 6*S.r := by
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
  exact assemble S hd et mainL mainR cross

/-- §11.2。同一层同时实现行、秩和异向损失预算。右侧未取片的
第二色为 L42 的 J_II，因此保留其精确全迹 1/4 - 6r。 -/
theorem expandable (F : II1 M) (X : Fin 3 → M) (hX : SymInput F.tr X)
    {lam : ℝ} (hl : 0 < lam) :
    ∃ p q w A B U V r, Chart X p q w ∧
      L43.Expandable F.tr X p w A B U V r (lam/16) (lam/16) ∧
      0 ≤ r ∧ 170*r < lam/16 ∧ 11*r < lam/32 ∧
      F.tr p = 1/2 ∧ F.tr (A 0) = 1/4 - 5*r ∧ F.tr (B 1) = 1/4 - 6*r := by
  obtain ⟨J₀,p,cols,U,s,Alg,u,h,L,W,sel,H,branch⟩ := L10.branch_of_symInput hX
  rcases branch with ⟨hz,_⟩ | ⟨hs₀,ordinary⟩
  · obtain ⟨w,G,C,_,_⟩ := L08.exists_mirror H hX h (sel.sign 0)
    obtain ⟨R,D,b⟩ := L10.exceptionalPair H hX h sel 0 C
    have z := L10.Qcorner_zero H hX h hz (sel.sign 0) C
    have full : R + D = U11.half F p u cols (sel.v 0) := by rw [b.sum_eq,z,sub_zero]
    have tr := congrArg F.tr full
    rw [map_add,C.halfTrace] at tr
    have a := (b.toExceptionalSplit.side full).asLeft C.chart
    have tR : F.tr R = 1/4 := by linarith only [tr,b.equal]
    have tD : F.tr D = 1/4 := by linarith only [tr,b.equal]
    have p0 : Projection (0 : M) := ⟨zero_mul _, star_zero _⟩
    refine ⟨_,_,w,![R,D,0],![R,D,0],D,R,0,C.chart,?_,le_rfl,by linarith,by linarith,
      C.halfTrace,?_,?_⟩
    · refine ⟨a,a,fun i => mul_zero _,?_,?_,
        ⟨b.pieceL.proj,b.pieceL.proj.sq,b.pieceL.proj.sq⟩,
        ⟨b.pieceR.proj,b.pieceR.proj.sq,b.pieceR.proj.sq⟩,
        by linarith only [tD,hl],by linarith only [tR,hl],?_⟩
      · change F.tr 0 = _
        rw [map_zero,mul_zero]
      · change F.tr 0 = _
        rw [map_zero,mul_zero]
      · apply L43.rankBelow_of_rk
        rw [C.third,b.crossG,F.rk_proj p0,map_zero]
        positivity
    · change F.tr R = _
      linarith only [tR]
    · change F.tr D = _
      linarith only [tD]
  have charts (k : ℕ) : ∃ w G, U12.MirrorChart F X (U11.half F p u cols (sel.v k))
      (U11.J F p u cols (sel.v k)) w G := by
    obtain ⟨w,G,_,_,chart,_⟩ := ordinary.layer k
    exact ⟨w,G,chart⟩
  choose w G chart using charts
  obtain ⟨ms,_,_⟩ := L11.result hX h H.zero_mem sel
  let d : Layers L W := ⟨sel,w,G,chart,ms⟩
  let O : OrientationLimits d := L31.result hX h H sel chart ms

  let ε := min L32.atomLimit (lam/4000)
  have he : 0 < ε := lt_min L32.atomLimit_pos (by positivity)
  obtain ⟨R,hR⟩ := light_reference H O hs₀ he (min_le_left _ _)
  obtain ⟨Z,hZ⟩ := L34.result_of_reference hX h H R 1 zero_lt_one
  have light : LightRef ε Z.ref := hZ.symm ▸ hR
  have diff := diff_bound hX h H Z.outer light he (min_le_right _ (lam/4000))
  obtain ⟨C⟩ := L40.fix_constants Z
  have hk : 0 < lam/16 := by positivity
  obtain ⟨r,B⟩ := L40.choose_trace C hk (show 0 < lam/32 by positivity)
  obtain ⟨i,hi,hd⟩ := ((L40.eventually_layer C B.pos B.room hk).and diff).exists
  let S : L40.SelectedLayer Z (lam/16) (lam/16) (lam/32) := ⟨C,r,B,i,hi⟩
  have loss : F.tr (L40.diffProjection Z S.k) / 2 < lam/16 := by
    change F.tr (L40.diffProjection Z S.k) < lam/8 at hd
    linarith only [hd]
  obtain ⟨A,D,u',v',E,ta,td⟩ := expandable_of_selected S loss
  exact ⟨_,_,_,A,D,u',v',r,(d.chart S.k).chart,E,B.pos.le,B.used,B.small,
    (d.chart S.k).halfTrace,ta,td⟩

section Enlarge

/-- 从末次目标迹反推四次核切片的迹。 -/
private theorem avoid (F : II1 M) {a b c : M} (hc : Projection c)
    (ha : Projection a) (hb : Projection b) (y : M) (T : Fin 3 → M)
    {z : ℝ} (hz : 0 ≤ z) (room : z + F.tr a + 3 * F.tr b ≤ F.tr c) :
    ∃ d, Piece d c ∧ F.tr d = z ∧ a*y*d = 0 ∧ ∀ i, b*T i*d = 0 := by
  have nn := F.traceFacts.nonneg hb
  obtain ⟨_,h₁,t₁,k₁⟩ := F.kernelSlice hc ha y (z + 3 * F.tr b)
    (by positivity) (by linarith)
  obtain ⟨_,h₂,t₂,k₂⟩ := F.kernelSlice h₁.proj hb (T 0) (z + 2 * F.tr b)
    (by positivity) (by linarith)
  obtain ⟨_,h₃,t₃,k₃⟩ := F.kernelSlice h₂.proj hb (T 1) (z + F.tr b)
    (by positivity) (by linarith)
  obtain ⟨d,h₄,t₄,k₄⟩ := F.kernelSlice h₃.proj hb (T 2) z hz (by linarith)
  have g := (h₄.trans h₃).trans h₂
  refine ⟨d,g.trans h₁,t₄,g.restrict k₁,?_⟩
  intro i
  fin_cases i
  · exact (h₄.trans h₃).restrict k₂
  · exact h₄.restrict k₃
  · exact k₄

/-- 全迹版扩大引理。左右第三色的最终迹分别为 x 和 y。 -/
theorem enlarge {A B : Fin 3 → M} {q w V : M} {r lam x y : ℝ}
    (hx : SymInput F.tr X) (C : Chart X p q w)
    (E : L43.Expandable F.tr X p w A B U V r (lam/16) (lam/16))
    (hl : 0 < lam) (hz : 0 ≤ 1/4 - lam)
    (used : 170*r < lam/16) (small : 11*r < lam/32)
    (hL : 11*r ≤ x) (hR : 11*r ≤ y) (room : x + y < 1/4 - lam) :
    ∃ D G, Side X p D ∧ Side X p G ∧ D 0 = A 0 ∧ G 1 = B 1 ∧
      F.tr (D 2) = x ∧ F.tr (G 2) = y ∧ ∀ i, G 2 * crossOp w p X i * D 2 = 0 := by
  let T := crossOp w p X
  let Y := comp p (X 2)
  have hy := C.y_sa (hx 2).1
  have a := L43.side_of_row E.l
  have b := L43.side_of_row E.rgt
  obtain ⟨s,hs,fix',ts⟩ := E.lowRank
  obtain ⟨U₀,hU₀,tU₀,kill⟩ := F.kernelSlice E.leL.proj hs 1 (F.tr U - F.tr s)
    (by linarith only [hz,hl,used,E.bigL,ts]) le_rfl
  rw [mul_one] at kill
  have ker : (V * T 2 * U) * U₀ = 0 := by
    unfold T
    rw [← fix',mul_assoc _ s,kill,mul_zero]
  have loss : F.tr (A 2) + 3 * F.tr (B 2) < lam/8 := by
    rw [E.traceL,E.traceR]
    linarith only [small]
  obtain ⟨c,hc,tc,oldL,oldNew⟩ :=
    avoid F hU₀.proj (a.proj 2) (b.proj 2) Y T hz
      (by linarith only [hl,tU₀,E.bigL,used,ts,loss])
  obtain ⟨d',hd,td,oldR,adj⟩ :=
    avoid F E.leR.proj (b.proj 2) (a.proj 2) Y (fun i => star (T i)) hz
      (by linarith only [hl,E.bigR,used,loss,E.traceL,E.traceR])
  have nn₀ := F.traceFacts.nonneg (a.proj 2)
  obtain ⟨u,v,hu,hv,tu,tv,k₀,k₁⟩ := F.two_rectangles hc.proj hd.proj
    (tc.trans td.symm) (T 0) (T 1) (sub_nonneg.mpr hL) (sub_nonneg.mpr hR)
    (by linarith only [room,td,nn₀,E.traceL])
  have hu₀ := hu.trans hc
  have huU := hu₀.trans hU₀
  have hvV := hv.trans hd
  have left := a.shift_ok (show (1 : Fin 3) ≠ 2 by decide) (huU.trans E.leL)
    hy (hu.restrict oldL)
  have right := b.shift_ok (show (0 : Fin 3) ≠ 2 by decide) (hvV.trans E.leR)
    hy (hv.restrict oldR)
  refine ⟨_,_,left,right,rfl,rfl,?_,?_,?_⟩
  · change F.tr (A 2 + u) = x
    rw [map_add,tu,E.traceL,add_sub_cancel]
  · change F.tr (B 2 + v) = y
    rw [map_add,tv,E.traceR,add_sub_cancel]
  intro i
  change (B 2 + v) * T i * (A 2 + u) = 0
  refine cross_four (E.lr i) (hu.restrict (oldNew i)) ?_ ?_
  · simpa only [star_mul,hv.proj.sa,(a.proj 2).sa,star_star,star_zero,mul_assoc]
      using congrArg star (hv.restrict (adj i))
  · fin_cases i
    · exact k₀
    · exact k₁
    · change v * T 2 * u = 0
      rw [← L02.restrict_rectangle huU hvV,mul_assoc,hu₀.restrict ker,mul_zero]

end Enlarge

def OpenSimplex : Set (Fin 5 → ℝ) :=
  {t | (∀ j, 0 < t j ∧ t j < 1/4) ∧ ∑ j, t j = 1}

def ClosedSimplex : Set (Fin 5 → ℝ) :=
  {t | (∀ j, 0 ≤ t j ∧ t j ≤ 1/4) ∧ ∑ j, t j = 1}

def CommonTraces (F : II1 M) : Set (Fin 5 → ℝ) :=
  {t | ∀ P : Fin 3 → M, HalfInput F.tr P → ∃ E : Fin 5 → M, Partition 1 E ∧
    (∀ j, F.tr (E j) = t j) ∧ (∀ j i, comp (E j) (P i) = (1/2 : ℝ) • E j)}

/-- σ 依次列出左侧两块、右侧两块和共享块的下标。
A、B 都在原因子中，B 已经搬回右半角。 -/
def Assigned (F : II1 M) (P : Fin 3 → M) (t : Fin 5 → ℝ)
    (σ : Equiv.Perm (Fin 5)) (E : Fin 5 → M) : Prop :=
  ∃ (p q : M) (A B : Fin 3 → M), p + q = 1 ∧
    Row (center P) p A ∧ Row (center P) q B ∧
    E (σ 0) = A 0 ∧ E (σ 1) = A 1 ∧ E (σ 2) = B 0 ∧ E (σ 3) = B 1 ∧
    E (σ 4) = A 2 + B 2 ∧
    F.tr (A 2) = 1/2 - (t (σ 0) + t (σ 1)) ∧
    F.tr (B 2) = 1/2 - (t (σ 2) + t (σ 3)) ∧
    ∀ i, B 2 * center P i * A 2 = 0

private theorem margin {t : Fin 5 → ℝ} (ht : t ∈ OpenSimplex)
    (a b : ℝ) (ha : a = 1 - 2*(t 0+t 1)) (hb : b = 1 - 2*(t 2+t 3)) :
    a/2 + b/2 = t 4 ∧ ∃ lam : ℝ, 0 < lam ∧ lam < a/2 ∧ lam < b/2 ∧
      a/2 + b/2 < 1/4 - lam ∧ max (t 0) (t 1) < 1/4 - lam ∧
      max (t 2) (t 3) < 1/4 - lam := by
  have sum := ht.2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_four] at sum
  change t 0 + t 1 + t 2 + t 3 + t 4 = 1 at sum
  have eq : a/2 + b/2 = t 4 := by linarith
  let ρ := min a (min b (min (1/2-a-b) (min (1/2-2*t 0)
    (min (1/2-2*t 1) (min (1/2-2*t 2) (1/2-2*t 3))))))
  have pos : 0 < ρ := by
    simp only [ρ,lt_min_iff]
    repeat' first | constructor | linarith [(ht.1 0).2,(ht.1 1).2,(ht.1 2).2,(ht.1 3).2,(ht.1 4).2]
  have le : ρ ≤ min a (min b (min (1/2-a-b) (min (1/2-2*t 0)
      (min (1/2-2*t 1) (min (1/2-2*t 2) (1/2-2*t 3)))))) := le_rfl
  simp only [le_min_iff] at le
  obtain ⟨l₁,l₂,l₃,l₄,l₅,l₆,l₇⟩ := le
  refine ⟨eq,ρ/20,by positivity,?_,?_,?_,?_,?_⟩ <;>
    (try rw [max_lt_iff]) <;> (try constructor) <;> linarith

/-- 先补两侧第三色，再由 L04 在较大普通色的源核内精确调迹。 -/
private theorem ordered (F : II1 M) (P : Fin 3 → M) (hP : HalfInput F.tr P)
    (t : Fin 5 → ℝ) (ht : t ∈ OpenSimplex) :
    ∃ E : Fin 5 → M, Row (center P) 1 E ∧ (∀ j, F.tr (E j) = t j) ∧
      Assigned F P t (Equiv.refl _) E := by
  let a := 1 - 2*(t 0+t 1)
  let b := 1 - 2*(t 2+t 3)
  obtain ⟨eq,lam,hl,ha,hb,room,ml,mr⟩ := margin ht a b rfl rfl
  have hx := U01.center_sym_II1 F hP
  obtain ⟨p,q,w,A,B,U,V,r,C,E,_,used,small,tp,ta,tb⟩ := expandable F _ hx hl
  obtain ⟨D,G,left,right,d₀,g₁,td,tg,cross⟩ := enlarge hx C E hl
    (by linarith only [room,eq,(ht.1 4).1]) used small
    (by linarith only [hl,ha,small]) (by linarith only [hl,hb,small]) room
  have sumL := congrArg F.tr left.tot
  have sumR := congrArg F.tr right.tot
  rw [Fin.sum_univ_three,map_add,map_add,td,tp] at sumL
  rw [Fin.sum_univ_three,map_add,map_add,tg,tp] at sumR
  obtain ⟨L,l,fixL,l₀,l₁⟩ := L04.balance_two_of_max F hx C left (t 0) (t 1)
    (by unfold a at sumL; linarith only [sumL])
    (le_max_of_le_left (by rw [d₀,ta]; linarith only [ml,hl,used]))
  obtain ⟨R,r',fixR,r₀,r₁⟩ := L04.balance_two_of_max F hx C right (t 2) (t 3)
    (by unfold b at sumR; linarith only [sumR])
    (le_max_of_le_right (by rw [g₁,tb]; linarith only [mr,hl,used]))
  let R' := fun i => move w (R i)
  have trR (i) : F.tr (R' i) = F.tr (R i) := C.trace_move F.traceFacts r'.toPartition i
  have z (i) : R' 2 * center P i * L 2 = 0 := by
    apply l.cross (B := R) (w := w)
    rw [fixR,fixL]
    exact cross i
  have rows := (l.asLeft C).join (r'.asRight C) C.full
  refine ⟨_,merge_last rows (fun i => (hx i).1) z,?_,p,q,L,R',C.full,
    l.asLeft C,r'.asRight C,rfl,rfl,rfl,rfl,rfl,?_,?_,z⟩
  · intro i
    fin_cases i
    · exact l₀
    · exact l₁
    · exact (trR 0).trans r₀
    · exact (trR 1).trans r₁
    · change F.tr (L 2 + R' 2) = t 4
      rw [map_add,trR,fixL,fixR,td,tg,eq]
  · change F.tr (L 2) = 1/2 - (t 0 + t 1)
    rw [fixL,td]
    unfold a
    ring
  · change F.tr (R' 2) = 1/2 - (t 2 + t 3)
    rw [trR,fixR,tg]
    unfold b
    ring

/-- σ 4 指定共享色，σ 0、σ 1 在左，σ 2、σ 3 在右。最终迹按原下标读取。 -/
theorem prescribed_traces_perm (F : II1 M) (t : Fin 5 → ℝ) (ht : t ∈ OpenSimplex)
    (σ : Equiv.Perm (Fin 5)) (P : Fin 3 → M) (hP : HalfInput F.tr P) :
    ∃ E : Fin 5 → M, Partition 1 E ∧ (∀ j, F.tr (E j) = t j) ∧
      (∀ j i, comp (E j) (P i) = (1/2 : ℝ) • E j) ∧ Assigned F P t σ E := by
  have hs : t ∘ σ ∈ OpenSimplex :=
    ⟨fun j => ht.1 (σ j),(Equiv.sum_comp σ t).trans ht.2⟩
  obtain ⟨D,row,tr,assigned⟩ := ordered F P hP (t ∘ σ) hs
  refine ⟨D ∘ σ.symm,⟨fun j => row.proj _,fun i j h => row.sep _ _ (σ.symm.injective.ne h),
    (Equiv.sum_comp σ.symm D).trans row.tot⟩,?_,?_,?_⟩
  · intro j
    exact (tr (σ.symm j)).trans (congrArg t (σ.apply_symm_apply j))
  · exact fun j i => (U01.centered_zero_iff_II1 F (row.proj (σ.symm j)) i).mp (row.kill _ i)
  · simpa only [Assigned,Function.comp_apply,Equiv.symm_apply_apply,Equiv.refl_apply]
      using assigned

theorem prescribed_traces (F : II1 M) (t : Fin 5 → ℝ) (ht : t ∈ OpenSimplex)
    (P : Fin 3 → M) (hP : HalfInput F.tr P) :
    ∃ E : Fin 5 → M, Partition 1 E ∧ (∀ j, F.tr (E j) = t j) ∧
      ∀ j i, comp (E j) (P i) = (1/2 : ℝ) • E j := by
  obtain ⟨E,hE,tr,hc,_⟩ := prescribed_traces_perm F t ht (Equiv.refl _) P hP
  exact ⟨E,hE,tr,hc⟩

theorem openSimplex_subset_commonTraces (F : II1 M) : OpenSimplex ⊆ CommonTraces F :=
  fun t ht => prescribed_traces F t ht

theorem commonTraces_subset_closedSimplex (F : II1 M) : CommonTraces F ⊆ ClosedSimplex := by
  intro t ht
  obtain ⟨P,hP,bound,_⟩ := U03.result F
  obtain ⟨E,hE,tr,hc⟩ := ht P hP
  constructor
  · intro j
    rw [← tr]
    exact ⟨F.traceFacts.nonneg (hE.proj j),bound _ (hE.proj j) (hc j)⟩
  · rw [← show (fun j => F.tr (E j)) = t from funext tr,← map_sum,hE.tot,F.traceFacts.one]

theorem isClosed_closedSimplex : IsClosed ClosedSimplex := by
  have box : IsClosed {t : Fin 5 → ℝ | ∀ j, 0 ≤ t j ∧ t j ≤ 1/4} := by
    rw [Set.setOf_forall]
    exact isClosed_iInter fun j => isClosed_Icc.preimage (continuous_apply j)
  exact box.inter (isClosed_eq (continuous_finset_sum _ fun j _ => continuous_apply j)
    continuous_const)

/-- 沿着通往五等分向量的线段取右极限。这里的空间只有五个实坐标。 -/
theorem closure_openSimplex : closure OpenSimplex = ClosedSimplex := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun t ht => ⟨fun j => ⟨(ht.1 j).1.le,(ht.1 j).2.le⟩,ht.2⟩)
      isClosed_closedSimplex
  intro t ht
  let f : ℝ → Fin 5 → ℝ := fun e j => (1-e)*t j + e*(1/5)
  have cont : Continuous f := continuous_pi fun j => by unfold f; fun_prop
  have lim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    have h0 : f 0 = t := by ext j; simp [f]
    exact h0 ▸ (show Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) from
      cont.continuousWithinAt.tendsto)
  apply mem_closure_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with e he he'
  change 0 < e at he
  change e < 1 at he'
  constructor
  · intro j
    have nonneg := sub_nonneg.mpr he'.le
    have lo := mul_nonneg nonneg (ht.1 j).1
    have hi := mul_le_mul_of_nonneg_left (ht.1 j).2 nonneg
    unfold f
    constructor <;> linarith
  · unfold f
    rw [Finset.sum_add_distrib,← Finset.mul_sum,ht.2,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
    ring

theorem closure_commonTraces (F : II1 M) : closure (CommonTraces F) = ClosedSimplex := by
  apply Set.Subset.antisymm (closure_minimal (commonTraces_subset_closedSimplex F)
    isClosed_closedSimplex)
  rw [← closure_openSimplex]
  exact closure_mono (openSimplex_subset_commonTraces F)

/-- §§11.1–11.3。开区域内的实现、指定分组及共同允许迹的数值闭包。 -/
theorem result (F : II1 M) :
    (∀ t ∈ OpenSimplex, ∀ P : Fin 3 → M, HalfInput F.tr P →
      ∃ E : Fin 5 → M, Partition 1 E ∧ (∀ j, F.tr (E j) = t j) ∧
        ∀ j i, comp (E j) (P i) = (1/2 : ℝ) • E j) ∧
    (∀ t ∈ OpenSimplex, ∀ (σ : Equiv.Perm (Fin 5)) (P : Fin 3 → M), HalfInput F.tr P →
      ∃ E : Fin 5 → M, Partition 1 E ∧ (∀ j, F.tr (E j) = t j) ∧
        (∀ j i, comp (E j) (P i) = (1/2 : ℝ) • E j) ∧ Assigned F P t σ E) ∧
    closure (CommonTraces F) = ClosedSimplex :=
  ⟨prescribed_traces F,prescribed_traces_perm F,closure_commonTraces F⟩

end
end Compression.Work.L46
