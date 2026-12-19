import Approved
import Nodes.L12
import Nodes.L42

/-! 下册 §§10.9–10.10。左右三色都在 pMp 中，r 及所有损失均按全迹计。
L41 的两个辅助组确定后，L42 的第三色与 H.cross 中的投影定义相等。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L43
open U37 L41 L42

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

theorem rankBelow_of_rk (F : II1 M) {x : M} {t : ℝ} (h : F.rk x < t) :
    RankBelow F.tr x t :=
  ⟨F.rs x, (F.rs_spec x).proj, (F.rs_spec x).fix, (F.rk_right x).symm.trans_lt h⟩

theorem rankBelow_compress (F : II1 M) {U V R_c L_c G : M} {t : ℝ}
    (hU : Piece U L_c) (hV : Piece V R_c) (h : F.rk (R_c * G * L_c) < t) :
    RankBelow F.tr (V * G * U) t := by
  apply rankBelow_of_rk
  have eq : V * (R_c * G * L_c) * U = V * G * U := by
    rw [← mul_assoc V, ← mul_assoc V, hV.right, mul_assoc _ L_c, hU.left]
  rw [← eq]
  exact (F.rk_mul_left _ _).trans_lt ((F.rk_mul_right _ _).trans_lt h)

section Algebra
variable {D : Type*} [Ring D] [StarRing D] {P Q W E C : D}

private theorem row_in (hp : Projection P) (hq : Piece Q P)
    (hw : Piece W (P-Q)) (he : Piece E Q) : Piece (W+E) P := by
  have wp := hw.trans (hq.compl hp)
  have ep := he.trans hq
  have wq : W*Q = 0 := by
    rw [← hw.right, mul_assoc, sub_mul, hq.left, hq.proj.sq, sub_self, mul_zero]
  have we : W*E = 0 := by rw [← he.left, ← mul_assoc, wq, zero_mul]
  exact ⟨merge_proj hw.proj he.proj we, by rw [add_mul, wp.right, ep.right],
    by rw [mul_add, wp.left, ep.left]⟩

private theorem extend_row (hp : Projection P) (hq : Piece Q P)
    (hw : Piece W (P-Q)) (he : Piece E Q) (hc : Piece C E) :
    Piece (W+C) (W+E) := by
  have wc : W*E = 0 := by
    rw [← hw.right, ← he.left, ← mul_assoc, mul_assoc W, sub_mul, hq.left,
      hq.proj.sq, sub_self, mul_zero, zero_mul]
  have ew := rev_prod hw.proj he.proj wc
  have cw : C*W = 0 := by rw [← hc.right, mul_assoc, ew, mul_zero]
  exact ⟨(row_in hp hq hw (hc.trans he)).proj,
    by rw [add_mul, mul_add, mul_add, hw.proj.sq, wc, cw, hc.right, add_zero, zero_add],
    by rw [mul_add, add_mul, add_mul, hw.proj.sq, ew, rev_prod hc.proj hw.proj cw,
      hc.left, add_zero, zero_add]⟩

theorem side_of_row {X : Fin 3 → D} {A : Fin 3 → D} (h : Row X P A) :
    Side X P A :=
  ⟨h.toPartition, fun i => (comp_in (h.right i) (h.left i)).trans (h.kill i 2)⟩

end Algebra

variable {F : II1 M} {p w : M} {X : Fin 3 → M} {r : ℝ}

section OneSide
variable {a : MomentData 3} {δ ε : ℝ} {s : ScalarModel a}
  {m : FrozenMain F a r δ ε} {A : AuxSide s m} (I : SideInput s m A p)

theorem to_row (x₀ : comp p (X 0) = 0) (x₁ : comp p (X 1) = 0)
    (x₂ : comp p (X 2) = m.Y) : Row X p ![I.J_I,I.J_II,I.d] :=
  L42.to_row I x₀ x₁ x₂

/-- 右侧的局部坐标为 -Y。压缩的负号对三个零块都无影响。 -/
theorem to_row_neg (x₀ : comp p (X 0) = 0) (x₁ : comp p (X 1) = 0)
    (x₂ : comp p (X 2) = -m.Y) : Row X p ![I.J_I,I.J_II,I.d] := by
  have neg {e : M} (h : comp e m.Y = 0) : comp e (-m.Y) = 0 := by
    simpa only [comp, mul_neg, neg_mul, neg_zero] using congrArg Neg.neg h
  have b := L42.result I
  exact L42.row_of_three b.partition (neg b.zeroI) (neg b.zeroII) (neg b.zeroD) x₀ x₁ x₂

private theorem L_piece (m : FrozenMain F a r δ ε) : Piece m.L m.Q := by
  rw [m.split]
  exact ⟨m.left, by rw [mul_add, rev_prod m.right m.left m.sep, m.left.sq, zero_add],
    by rw [add_mul, m.sep, m.left.sq, zero_add]⟩

private theorem R_piece (m : FrozenMain F a r δ ε) : Piece m.R m.Q := by
  rw [m.split]
  exact ⟨m.right, by rw [mul_add, m.right.sq, m.sep, add_zero],
    by rw [add_mul, m.right.sq, rev_prod m.right m.left m.sep, add_zero]⟩

private theorem LW_piece : Piece I.L_W (p-m.Q) :=
  ⟨I.projLW, I.Wpart.right 1, I.Wpart.left 1⟩

private theorem RW_piece : Piece I.R_W (p-m.Q) :=
  ⟨I.projRW, I.Wpart.right 0, I.Wpart.left 0⟩

/-- 交投影保留最大性。free = full - E*B 只用在左乘 U 的方向。 -/
private theorem meet_free {C full free E B J : M} (hp : Projection p)
    (hf : Piece full p) (hc : Piece C full) (hb : Piece B p) (tb : F.tr B = 170*r)
    (eq : free = full - E*B) (keep : Piece free J) :
    ∃ U, Piece U C ∧ Piece U (p-B) ∧ (∀ u, Piece u C → Piece u (p-B) → Piece u U) ∧
      U*B = 0 ∧ B*U = 0 ∧ Piece U free ∧ Piece U J ∧ F.tr C - 170*r ≤ F.tr U := by
  obtain ⟨U, hu, hv, greatest, _, bound⟩ :=
    U06.meet_in F hp (hc.trans hf) (hb.compl hp)
  have bu : B*U = 0 := by
    rw [← hv.left, ← mul_assoc, mul_sub, hb.right, hb.proj.sq, sub_self, zero_mul]
  have fixed : free*U = U := by
    rw [eq, sub_mul, (hu.trans hc).left, mul_assoc E, bu, mul_zero, sub_zero]
  have piece : Piece U free :=
    ⟨hu.proj, by simpa only [star_mul, keep.proj.sa, hu.proj.sa] using congrArg star fixed,
      fixed⟩
  rw [map_sub, tb] at bound
  exact ⟨U, hu, hv, greatest, rev_prod hb.proj hu.proj bu, bu, piece, piece.trans keep,
    by linarith only [bound]⟩

theorem left_region {L_c : M} (hc : Piece L_c (I.L_W + m.L)) :
    ∃ U, Piece U L_c ∧ Piece U (p-A.B) ∧
      (∀ u, Piece u L_c → Piece u (p-A.B) → Piece u U) ∧
      U*A.B = 0 ∧ A.B*U = 0 ∧ Piece U (I.L_W + I.L₀) ∧ Piece U I.J_II ∧
      F.tr L_c - 170*r ≤ F.tr U :=
  meet_free I.half (row_in I.half I.inside (LW_piece I) (L_piece m)) hc
    (A.pieceB.trans I.inside) A.traceB (L42.result I).freeL (L42.result I).keepL

theorem right_region {R_c : M} (hc : Piece R_c (I.R_W + m.R)) :
    ∃ V, Piece V R_c ∧ Piece V (p-A.B) ∧
      (∀ v, Piece v R_c → Piece v (p-A.B) → Piece v V) ∧
      V*A.B = 0 ∧ A.B*V = 0 ∧ Piece V (I.R_W + I.R₀) ∧ Piece V I.J_I ∧
      F.tr R_c - 170*r ≤ F.tr V :=
  meet_free I.half (row_in I.half I.inside (RW_piece I) (R_piece m)) hc
    (A.pieceB.trans I.inside) A.traceB (L42.result I).freeR (L42.result I).keepR

end OneSide

/-- L12 的同向格与异向格分割全层。由逐格半迹算出一排的精确损失。
对左排和右排可分别使用 (assembly.cell i).half.2 和 .half.1。 -/
theorem orientation_loss (F : II1 M) {k : ℕ} (l b : Fin (2^k) → Bool)
    (D Q : Fin (2^k) → M) (half : ∀ i, F.tr (D i) = F.tr (Q i) / 2) :
    F.tr ((∑ i, D i) - ∑ i ∈ L12.sameCells l b, D i) =
      F.tr (∑ i ∈ L12.diffCells l b, Q i) / 2 := by
  have split : (∑ i ∈ L12.sameCells l b, D i) + (∑ i ∈ L12.diffCells l b, D i) =
      ∑ i, D i := Finset.sum_filter_add_sum_filter_not _ (fun i => l i = b i) D
  rw [← split, add_sub_cancel_left, map_sum, map_sum, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => half i

variable {aₗ aᵣ : MomentData 3} {δₗ εₗ δᵣ εᵣ : ℝ}
  {sₗ : ScalarModel aₗ} {sᵣ : ScalarModel aᵣ}
  {mₗ : FrozenMain F aₗ r δₗ εₗ} {mᵣ : FrozenMain F aᵣ r δᵣ εᵣ}
  {δ_mis δ_rk : ℝ}

/-- L12.Conclusion.same 提供两个子片和秩上界。异向格预算用在删去的行上，
可由 orientation_loss 读取。W 与其余格的正交性由 L42 的分割给出。 -/
theorem same_orientation_rows {Aₗ : AuxSide sₗ mₗ} {Aᵣ : AuxSide sᵣ mᵣ}
    (Iₗ : SideInput sₗ mₗ Aₗ p) (Iᵣ : SideInput sᵣ mᵣ Aᵣ p)
    {L_same R_same G : M} (hl : Piece L_same mₗ.L) (hr : Piece R_same mᵣ.R)
    (lossL : F.tr (mₗ.L - L_same) < δ_mis) (lossR : F.tr (mᵣ.R - R_same) < δ_mis)
    (rk : F.rk (R_same * G * L_same) < δ_rk)
    (ww : Iᵣ.R_W * G * Iₗ.L_W = 0) (wl : Iᵣ.R_W * G * L_same = 0)
    (rw₀ : R_same * G * Iₗ.L_W = 0) :
    Piece (Iₗ.L_W + L_same) (Iₗ.L_W + mₗ.L) ∧
    Piece (Iᵣ.R_W + R_same) (Iᵣ.R_W + mᵣ.R) ∧
    1/4 - δ_mis < F.tr (Iₗ.L_W + L_same) ∧
    1/4 - δ_mis < F.tr (Iᵣ.R_W + R_same) ∧
    F.rk ((Iᵣ.R_W + R_same) * G * (Iₗ.L_W + L_same)) < δ_rk := by
  refine ⟨extend_row Iₗ.half Iₗ.inside (LW_piece Iₗ) (L_piece mₗ) hl,
    extend_row Iᵣ.half Iᵣ.inside (RW_piece Iᵣ) (R_piece mᵣ) hr, ?_, ?_, ?_⟩
  · rw [← Iₗ.fullRows.2, map_add, map_add]
    rw [map_sub] at lossL
    linarith only [lossL]
  · rw [← Iᵣ.fullRows.1, map_add, map_add]
    rw [map_sub] at lossR
    linarith only [lossR]
  · simpa only [add_mul, mul_add, ww, wl, rw₀, zero_add] using rk

/-- §10.9–10.10 的输出。两个严格余量均可由 L46 独立指定。 -/
structure Expandable (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) (p w : M)
    (A B : Fin 3 → M) (U V : M) (r δ_mis δ_rk : ℝ) : Prop where
  l : Row X p A
  rgt : Row X p B
  lr : ∀ i, B 2 * crossOp w p X i * A 2 = 0
  traceL : tr (A 2) = 11*r
  traceR : tr (B 2) = 11*r
  leL : Piece U (A 1)
  leR : Piece V (B 0)
  bigL : 1/4 - δ_mis - 170*r < tr U
  bigR : 1/4 - δ_mis - 170*r < tr V
  lowRank : RankBelow tr (V * crossOp w p X 2 * U) δ_rk

omit [WStarAlgebra M] in
theorem Expandable.smallPair {tr : M →ₗ[ℝ] ℝ} {A B : Fin 3 → M} {U V : M}
    (h : Expandable tr X p w A B U V r (1/200) (1/200))
    (used : 170*r < 1/200) (small : 11*r < 1/2000) :
    SmallPair tr X p w A B U V := by
  have room : (23:ℝ)/100 < 1/4 - 1/200 - 170*r := by linarith only [used]
  exact ⟨side_of_row h.l, side_of_row h.rgt, h.traceL.trans_lt small, h.traceR.trans_lt small,
    h.lr, h.leL, h.leR, room.trans h.bigL, room.trans h.bigR, h.lowRank⟩

variable (H : BothAuxOut sₗ sᵣ mₗ mᵣ (crossOp w p X))
  (Iₗ : SideInput sₗ mₗ H.left p) (Iᵣ : SideInput sᵣ mᵣ H.right p)
  {L_c R_c : M}

/-- 左右局部算子互为相反数。正行迹已包含在 FrozenMain.pos 中。
余量的正性无需另传，以下结论在给定的严格界下成立。 -/
theorem expandable_regions
    (x₀ : comp p (X 0) = 0) (x₁ : comp p (X 1) = 0)
    (x₂ₗ : comp p (X 2) = mₗ.Y) (x₂ᵣ : comp p (X 2) = -mᵣ.Y)
    (hl : Piece L_c (Iₗ.L_W + mₗ.L)) (hr : Piece R_c (Iᵣ.R_W + mᵣ.R))
    (tl : 1/4 - δ_mis < F.tr L_c) (tr : 1/4 - δ_mis < F.tr R_c)
    (rk : F.rk (R_c * crossOp w p X 2 * L_c) < δ_rk) :
    ∃ U V, Expandable F.tr X p w ![Iₗ.J_I,Iₗ.J_II,Iₗ.d] ![Iᵣ.J_I,Iᵣ.J_II,Iᵣ.d]
      U V r δ_mis δ_rk := by
  have left := to_row Iₗ x₀ x₁ x₂ₗ
  have right := to_row_neg Iᵣ x₀ x₁ x₂ᵣ
  have cross : ∀ i, Iᵣ.d * crossOp w p X i * Iₗ.d = 0 := H.cross
  obtain ⟨U, hu, _, _, _, _, _, uJ, tu⟩ := left_region Iₗ hl
  obtain ⟨V, hv, _, _, _, _, _, vJ, tv⟩ := right_region Iᵣ hr
  exact ⟨U, V, left, right, cross, Iₗ.traceD, Iᵣ.traceD, uJ, vJ,
    (sub_lt_sub_right tl _).trans_le tu, (sub_lt_sub_right tr _).trans_le tv,
    rankBelow_compress F hu hv rk⟩

/-- 正文固定预算下的一般分支，保留原来的两组三色及坐标。 -/
theorem result
    (x₀ : comp p (X 0) = 0) (x₁ : comp p (X 1) = 0)
    (x₂ₗ : comp p (X 2) = mₗ.Y) (x₂ᵣ : comp p (X 2) = -mᵣ.Y)
    (hl : Piece L_c (Iₗ.L_W + mₗ.L)) (hr : Piece R_c (Iᵣ.R_W + mᵣ.R))
    (tl : 1/4 - 1/200 < F.tr L_c) (tr : 1/4 - 1/200 < F.tr R_c)
    (rk : F.rk (R_c * crossOp w p X 2 * L_c) < 1/200)
    (used : 170*r < 1/200) (small : 11*r < 1/2000) :
    ∃ U V, SmallPair F.tr X p w ![Iₗ.J_I,Iₗ.J_II,Iₗ.d] ![Iᵣ.J_I,Iᵣ.J_II,Iᵣ.d] U V := by
  obtain ⟨U, V, h⟩ := expandable_regions H Iₗ Iᵣ x₀ x₁ x₂ₗ x₂ᵣ hl hr tl tr rk
  exact ⟨U, V, h.smallPair used small⟩

/-- L44 直接使用同一 Chart 的前两个压缩等式。 -/
theorem to_paired {q : M} (chart : Chart X p q w)
    (x₂ₗ : comp p (X 2) = mₗ.Y) (x₂ᵣ : comp p (X 2) = -mᵣ.Y)
    (hl : Piece L_c (Iₗ.L_W + mₗ.L)) (hr : Piece R_c (Iᵣ.R_W + mᵣ.R))
    (tl : 1/4 - 1/200 < F.tr L_c) (tr : 1/4 - 1/200 < F.tr R_c)
    (rk : F.rk (R_c * crossOp w p X 2 * L_c) < 1/200)
    (used : 170*r < 1/200) (small : 11*r < 1/2000) :
    Paired F.tr X := by
  obtain ⟨U, V, h⟩ := result H Iₗ Iᵣ (chart.leftAB 0 (by decide)) (chart.leftAB 1 (by decide))
    x₂ₗ x₂ᵣ hl hr tl tr rk used small
  exact ⟨p, q, w, _, _, U, V, chart, h⟩

end Compression.Work.L43
