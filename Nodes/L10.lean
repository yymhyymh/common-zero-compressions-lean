import Approved
import Nodes.L04
import Nodes.L08
import Nodes.L09
import Nodes.U31

/-! 下册 §3.7。有限例外行、零维分支和正交基矩形的还原。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L10
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : L06.JointLimit F X p u cols} {W : Finset ℝ}
  {a J w G R D : M}

local notation "I" => Set.Icc (0 : ℝ) 1
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-! ### 角内谱片。全空间的零谱片还包括 1 - a。 -/

omit [WStarAlgebra M] in
private theorem validChi (x : M) {S : Set ℝ} (hs : MeasurableSet S) :
    ValidBorel x (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

private theorem modulus_data (hX : SymInput F.tr X) (C : U12.MirrorChart F X a J w G) :
    let y := F.modulus (comp a (X 2))
    0 ≤ y ∧ ‖y‖ ≤ 1 ∧ y * y = comp a (X 2) * comp a (X 2) := by
  let Y := comp a (X 2)
  let y := F.modulus Y
  have pos : 0 ≤ y := by
    obtain ⟨x,hx⟩ := (F.pol Y).pos
    change 0 ≤ (F.pol Y).a
    rw [hx]
    exact star_mul_self_nonneg _
  have sqy : y * y = Y * Y := by
    have e : y * y = star Y * Y := (F.pol Y).sq
    rw [e, show star Y = Y from C.chart.y_sa (hX 2).1]
  refine ⟨pos, ?_, sqy⟩
  have ha := C.chart.lp
  have le : a ≤ 1 := by
    have t := star_mul_self_nonneg (1-a)
    rw [star_sub, star_one, ha.sa, sub_mul, one_mul, mul_sub, mul_one, ha.sq,
      sub_self, sub_zero] at t
    exact sub_nonneg.mp t
  have hsq : star y * y ≤ a := by
    rw [(IsSelfAdjoint.of_nonneg pos).star_eq, sqy]
    apply sub_nonneg.mp
    rw [← C.root.sq]
    simpa only [C.root.sa] using star_mul_self_nonneg G
  have n := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (star_mul_self_nonneg y)).mpr
    (hsq.trans le)
  rw [CStarRing.norm_star_mul_self] at n
  change ‖y‖ ≤ 1
  nlinarith

private theorem spectral_partition (hW : L07.InUnit W) (hd : 0 ≤ D) (hn : ‖D‖ ≤ 1) :
    F.spectral D W + F.spectral D (I \ (W : Set ℝ)) = 1 := by
  have sa := IsSelfAdjoint.of_nonneg hd
  have full := (L08.live_left F hd hn (continuous_const (y := (1 : ℝ)))).fix
  have live : L08.liveSet (fun _ => (1 : ℝ)) = I := by ext; simp [L08.liveSet]
  rw [live, cfc_const_one ℝ D sa, mul_one] at full
  have parts : chi I = fun t => chi W t + chi (I \ (W : Set ℝ)) t := by
    funext t
    by_cases ht : t ∈ W
    · have hi := hW t ht
      simp [chi, ht, hi.1, hi.2]
    · simp [chi, ht]
  rw [← full, II1.spectral, II1.spectral, II1.spectral, parts]
  exact (F.borel.sum sa.star_eq (validChi _ W.measurableSet)
    (validChi _ (measurableSet_Icc.diff W.measurableSet))).symm

/-- 两种谱投影约定下的精确等式。 -/
theorem exceptional_spectrum (H : L07.ExceptionalData L W) (hX : SymInput F.tr X)
    (C : U12.MirrorChart F X a J w G) :
    let y := F.modulus (comp a (X 2))
    let Q := L08.Qcorner F X a W
    a - Q = F.fcCorner a y (chi W) ∧ F.spectral y W = a - Q + (1-a) := by
  obtain ⟨hd, hn, _⟩ := modulus_data hX C
  have part := spectral_partition (F := F) H.inUnit hd hn
  have hq := (L08.corner_identities H.zero_mem C).piece
  let Q := L08.Qcorner F X a W
  let y := F.modulus (comp a (X 2))
  have ambient : F.spectral y W = 1 - Q := eq_sub_of_add_eq part
  change a - Q = comp a (F.spectral y W) ∧ F.spectral y W = a - Q + (1-a)
  rw [ambient, comp_sub, comp_id C.chart.lp, comp, hq.left, hq.right]
  exact ⟨rfl, by abel⟩


/-- 同一对行供两侧复用。保留 U31 的等迹、正交、双向 G 矩形等全部性质，
并把补角写成后续小块实际使用的 Qcorner。 -/
structure ExceptionalPair (F : II1 M) (X : Fin 3 → M) (a G : M) (W : Finset ℝ)
    (RW LW : M) : Prop extends U31.ExceptionalSplit F a (comp a (X 2)) G W RW LW where
  rightIn : Piece RW (a - L08.Qcorner F X a W)
  leftIn : Piece LW (a - L08.Qcorner F X a W)
  sum_eq : RW + LW = a - L08.Qcorner F X a W
  killR : comp RW (X 2) = 0
  killL : comp LW (X 2) = 0
  rightY : RW * comp a (X 2) * L08.Qcorner F X a W = 0
  leftY : LW * comp a (X 2) * L08.Qcorner F X a W = 0
  rightG : RW * G * L08.Qcorner F X a W = 0
  leftG : LW * G * L08.Qcorner F X a W = 0
  commuteG : L08.Qcorner F X a W * G = G * L08.Qcorner F X a W

theorem exceptionalPair (H : L07.ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (sel : L09.JointSelection L W) (k : ℕ)
    (C : U12.MirrorChart F X (U11.half F p u cols (sel.v k)) (U11.J F p u cols (sel.v k)) w G) :
    ∃ RW LW, ExceptionalPair F X (U11.half F p u cols (sel.v k)) G W RW LW := by
  let a := U11.half F p u cols (sel.v k)
  let Q := L08.Qcorner F X a W
  obtain ⟨r, l, b⟩ := U31.exceptionalSplit_of_chart hX h (sel.sign k) (sel.exact k) C
  have eq : r + l = a - Q := b.sum.trans (exceptional_spectrum H hX C).1.symm
  have q : Q = a - (r + l) := by rw [eq, sub_sub_cancel]
  dsimp only [Q, a] at q
  have rev := rev_prod b.pieceR.proj b.pieceL.proj b.orth
  refine ⟨r, l, b, ?_, ?_, eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← eq]
    exact ⟨b.pieceR.proj, by rw [mul_add, b.pieceR.proj.sq, b.orth, add_zero],
      by rw [add_mul, b.pieceR.proj.sq, rev, add_zero]⟩
  · rw [← eq]
    exact ⟨b.pieceL.proj, by rw [mul_add, b.pieceL.proj.sq, rev, zero_add],
      by rw [add_mul, b.pieceL.proj.sq, b.orth, zero_add]⟩
  · rw [← comp_in b.pieceR.right b.pieceR.left, b.zeroR]
  · rw [← comp_in b.pieceL.right b.pieceL.left, b.zeroL]
  · rw [q]; exact b.crossYQ_R
  · rw [q]; exact b.crossYQ_L
  · rw [q]; exact b.crossGQ_R
  · rw [q]; exact b.crossGQ_L
  · rw [q, sub_mul, mul_sub, C.root.corner.1, C.root.corner.2, b.commG]

/-! ### 零维分支 -/

omit [WStarAlgebra M] in
theorem Tcorner_single (w a : M) (X : Fin 3 → M) (i : Fin 3) :
    L08.Tcorner w a X (Pi.single i (1 : ℂ)) = crossOp w a X i := by
  simp [L08.Tcorner, Pi.single_apply, ite_smul]

theorem V0_top_of_zero (L : L06.JointLimit F X p u cols) (hz : L07.s₀ L = 0) :
    L07.V₀ L = ⊤ := by
  have hbot : L07.V₁ L = ⊥ := Submodule.finrank_eq_zero.mp hz
  simpa only [hbot, sup_bot_eq] using (L07.isCompl L).sup_eq_top

/-- 在 [0,1] ∖ W 上，1 - t² 处处非零。最小支撑排除被它消去的子投影。 -/
private theorem spectral_gap_zero (hd : 0 ≤ D) (hn : ‖D‖ ≤ 1) (h1 : 1 ∈ W)
    (hz : F.spectral D (I \ (W : Set ℝ)) * (1 - D * D) = 0) :
    F.spectral D (I \ (W : Set ℝ)) = 0 := by
  let Q := F.spectral D (I \ (W : Set ℝ))
  let f := fun t : ℝ => 1 - t ^ 2
  have hf : Continuous f := by unfold f; fun_prop
  have sa := IsSelfAdjoint.of_nonneg hd
  have hq : Projection Q := F.spectral_proj sa.star_eq (measurableSet_Icc.diff W.measurableSet)
  have sub : I \ (W : Set ℝ) ⊆ L08.liveSet f := by
    rintro t ⟨ht, hw⟩
    refine ⟨ht, ?_⟩
    have lt : t < 1 := lt_of_le_of_ne ht.2 (fun e => hw (e.symm ▸ h1 : t ∈ W))
    exact ne_of_gt (by unfold f; nlinarith [ht.1])
  have ms : MeasurableSet (L08.liveSet f) :=
    measurableSet_Icc.inter (hf.measurable (measurableSet_singleton (0 : ℝ)).compl)
  have below : Piece Q (F.spectral D (L08.liveSet f)) :=
    F.borel.mono sa.star_eq (measurableSet_Icc.diff W.measurableSet) ms sub
  have support := L08.live_left F hd hn hf
  have eval : cfc f D = 1 - D * D := by
    rw [show f = fun t : ℝ => 1 - t ^ 2 from rfl,
      cfc_sub (fun _ => 1) (fun t : ℝ => t ^ 2) D,
      cfc_const_one ℝ D sa, cfc_pow_id (R := ℝ) D 2 sa, sq]
  rw [eval] at support
  have hc := (show Piece Q 1 from ⟨hq, mul_one _, one_mul _⟩).compl ⟨one_mul _, star_one _⟩
  have dis := below.trans (support.least _ hc.proj (by rw [sub_mul, one_mul, hz, sub_zero]))
  exact dis.right.symm.trans (by rw [mul_sub, mul_one, hq.sq, sub_self])


/-- 对任意实际符号成立，无须另选镜像或先满足逐层平衡条件。 -/
theorem Qcorner_zero (H : L07.ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (hz : L07.s₀ L = 0) {v : L06.Test} (hv : U11.SignFun v)
    (C : U12.MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G) :
    L08.Qcorner F X (U11.half F p u cols v) W = 0 := by
  let a := U11.half F p u cols v
  let Q := L08.Qcorner F X a W
  have hq : Piece Q a := (L08.corner_identities H.zero_mem C).piece
  have he : Pi.single (2 : Fin 3) (1 : ℂ) ∈ L07.V₀ L := by
    rw [V0_top_of_zero L hz]
    exact Submodule.mem_top
  have z : Q * G * Q = 0 := by
    simpa only [Tcorner_single, C.third] using L08.rect_vanish_corner H hX h hv C he
  -- 正性把压缩零提升为单侧乘积零。
  have zg : Q * G = 0 := by
    obtain ⟨b, hb⟩ := C.root.pos
    have bz : b * Q = 0 := by
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      rw [star_mul, hq.proj.sa, ← mul_assoc, mul_assoc Q, ← hb, z]
    rw [hb, ← mul_assoc, ← hq.proj.sa, ← star_mul, bz, star_zero, zero_mul]
  obtain ⟨hd, hn, sqy⟩ := modulus_data hX C
  apply spectral_gap_zero hd hn H.one_mem
  change Q * (1 - _ * _) = 0
  have zz : Q * (G * G) = 0 := by rw [← mul_assoc, zg, zero_mul]
  rw [C.root.sq, mul_sub, hq.right] at zz
  rw [sqy, mul_sub, mul_one]
  exact zz

/-- 共享小块均为零，左右采用同一三分解，U = LW、V = RW。 -/
theorem smallPair_of_Q_zero (C : U12.MirrorChart F X a J w G)
    (b : ExceptionalPair F X a G W R D) (hz : L08.Qcorner F X a W = 0) :
    SmallPair F.tr X a w ![R,D,0] ![R,D,0] D R := by
  have full : R + D = a := by rw [b.sum_eq, hz, sub_zero]
  have side := b.toExceptionalSplit.side full
  have tr := congrArg F.tr full
  rw [map_add, C.halfTrace] at tr
  have p0 : Projection (0 : M) := ⟨zero_mul _, star_zero _⟩
  have small : L01.sigma F 0 < 1 / 1000 := by norm_num [L01.sigma]
  apply L01.smallPair_of_sigma F
  refine ⟨side, side, fun i => ?_, small, small,
    ⟨b.pieceL.proj, b.pieceL.proj.sq, b.pieceL.proj.sq⟩,
    ⟨b.pieceR.proj, b.pieceR.proj.sq, b.pieceR.proj.sq⟩, ?_, ?_, ?_⟩
  · change (0 : M) * crossOp w a X i * 0 = 0
    rw [mul_zero]
  · unfold L01.sigma
    linarith [b.equal]
  · unfold L01.sigma
    linarith [b.equal]
  · rw [C.third, b.crossG, F.rk_proj p0, map_zero]
    norm_num

theorem paired_of_zero (H : L07.ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (sel : L09.JointSelection L W) (hz : L07.s₀ L = 0) :
    Paired F.tr X ∧ ChartFive F.tr X := by
  obtain ⟨w, G, C, _, _⟩ := L08.exists_mirror H hX h (sel.sign 0)
  obtain ⟨r, l, b⟩ := exceptionalPair H hX h sel 0 C
  have z := Qcorner_zero H hX h hz (sel.sign 0) C
  have paired : Paired F.tr X :=
    ⟨_, _, w, ![r,l,0], ![r,l,0], l, r, C.chart, smallPair_of_Q_zero C b z⟩
  exact ⟨paired, L04.chartFive_of_paired F hX paired⟩


/-! ### 在 V₁ 的正交基上测试，恢复全部实体矩形 -/

def Tcr (L : L06.JointLimit F X p u cols) (w a : M) (Xs : Fin 3 → M)
    (α : Fin (L07.s₀ L)) : M :=
  L08.Tcorner w a Xs (L07.basis₁ L α : L06.Vec)

private def rectangle (w a : M) (X : Fin 3 → M) (eL eR : M) : L06.Vec →ₗ[ℂ] M where
  toFun z := eR * L08.Tcorner w a X z * eL
  map_add' z z' := by
    simp only [L08.Tcorner, Pi.add_apply, add_smul, Finset.sum_add_distrib, mul_add, add_mul]
  map_smul' c z := by
    simp only [L08.Tcorner, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum,
      mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

/-- 对同一符号的任意镜像成立，也允许 s₀ = 0。 -/
theorem recover_all_cross (H : L07.ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    {v : L06.Test} (hv : U11.SignFun v)
    (C : U12.MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G)
    {eL eR : M}
    (hl : Piece eL (L08.Qcorner F X (U11.half F p u cols v) W))
    (hr : Piece eR (L08.Qcorner F X (U11.half F p u cols v) W))
    (ht : ∀ α, eR * Tcr L w (U11.half F p u cols v) X α * eL = 0) :
    ∀ i : Fin 3, eR * crossOp w (U11.half F p u cols v) X i * eL = 0 ∧
      (star w * eR * w) * X i * eL = 0 := by
  let a := U11.half F p u cols v
  let T := rectangle w a X eL eR
  have null₀ : ∀ z ∈ L07.V₀ L, T z = 0 :=
    fun _ hz => (L08.small_blocks H hX h hv C hz hl hr).1
  have null₁ : T.comp (L07.V₁ L).subtype = 0 :=
    (L07.basis₁ L).ext fun α => ht α
  have vanish (z : L06.Vec) : T z = 0 := by
    have hz : z ∈ L07.V₀ L ⊔ L07.V₁ L := by
      rw [(L07.isCompl L).sup_eq_top]
      exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hz
    have ty : T y = 0 := DFunLike.congr_fun null₁ (⟨y, hy⟩ : L07.V₁ L)
    rw [map_add, null₀ x hx, ty, add_zero]
  intro i
  have eq : eR * crossOp w a X i * eL = 0 := by
    rw [← Tcorner_single]
    exact vanish _
  have sub := (L08.corner_identities H.zero_mem C).piece
  exact ⟨eq, (L01.move_cross_iff C.chart (hl.trans sub) (hr.trans sub) i).mpr eq⟩

/-- 普通分支的同一层内，镜像、两行与基方向方程共用同一个半角。 -/
def Layer (L : L06.JointLimit F X p u cols) (W : Finset ℝ) (v : L06.Test) : Prop :=
  let a := U11.half F p u cols v
  let Q := L08.Qcorner F X a W
  ∃ w G RW LW, U12.MirrorChart F X a (U11.J F p u cols v) w G ∧
    ExceptionalPair F X a G W RW LW ∧
    ∀ {eL eR : M}, Piece eL Q → Piece eR Q →
      (∀ α, eR * Tcr L w a X α * eL = 0) →
      ∀ i : Fin 3, eR * crossOp w a X i * eL = 0 ∧ (star w * eR * w) * X i * eL = 0

structure OrdinaryData (L : L06.JointLimit F X p u cols) (W : Finset ℝ)
    (sel : L09.JointSelection L W) : Prop where
  orthonormal : ∀ i j : Fin (L07.s₀ L),
    dotProduct (star (L07.basis₁ L i : L06.Vec)) (L07.basis₁ L j : L06.Vec) =
      if i = j then 1 else 0
  layer : ∀ k : ℕ, Layer L W (sel.v k)

/-- 固定共同极限、例外表和共同选择后的 §3.7 二分。 -/
theorem result (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (H : L07.ExceptionalData L W) (sel : L09.JointSelection L W) :
    (L07.s₀ L = 0 ∧ Paired F.tr X ∧ ChartFive F.tr X) ∨
    (0 < L07.s₀ L ∧ OrdinaryData L W sel) := by
  rcases Nat.eq_zero_or_pos (L07.s₀ L) with hz | hp
  · exact Or.inl ⟨hz, paired_of_zero H hX h sel hz⟩
  refine Or.inr ⟨hp, L07.basis₁_orthonormal L, fun k => ?_⟩
  obtain ⟨w, G, C, _, _⟩ := L08.exists_mirror H hX h (sel.sign k)
  obtain ⟨r, l, b⟩ := exceptionalPair H hX h sel k C
  exact ⟨w, G, r, l, C, b, fun hl hr => recover_all_cross H hX h (sel.sign k) C hl hr⟩

/-- 从原始三元组出发取得全套数据和分支，保留共同选择以供后续章节使用。 -/
theorem branch_of_symInput (hX : SymInput F.tr X) :
    ∃ (J₀ p : M) (cols : Fin 2 → M) (U : M) (s : Scale F p U)
      (Alg : NonUnitalStarSubalgebra ℂ M) (u : M),
      U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u ∧
      ∃ (L : L06.JointLimit F X p u cols) (W : Finset ℝ) (sel : L09.JointSelection L W),
        L07.ExceptionalData L W ∧
        ((L07.s₀ L = 0 ∧ Paired F.tr X ∧ ChartFive F.tr X) ∨
         (0 < L07.s₀ L ∧ OrdinaryData L W sel)) := by
  have pair : U10.SymPair F (X 0) (X 1) :=
    ⟨(hX 0).1, (hX 0).2.1, (hX 0).2.2, (hX 1).1, (hX 1).2.1, (hX 1).2.2⟩
  obtain ⟨J₀, p, cols, U, s, Alg, u, h⟩ := U11.result F pair
  obtain ⟨L, W, H, ⟨sel⟩⟩ := L09.exists_complete hX h
  exact ⟨J₀, p, cols, U, s, Alg, u, h, L, W, sel, H, result hX h H sel⟩

end
end Compression.Work.L10
