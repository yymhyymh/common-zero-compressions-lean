import Approved
import Nodes.U12

/-! L01　两个可扩大的三分解（下册第 7–9、11 页）。
两组分解都写在 pMp 中。只有搬回原空间后，左右两片才自动正交。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L01

set_option autoImplicit false

section Algebra
variable {M : Type*} [Ring M] [StarRing M]
variable {X : Fin 3 → M} {p q w d d' : M}

/-- 单片搬运，无需先补成三分解。 -/
theorem move_piece (H : Chart X p q w) (hd : Piece d p) : Piece (move w d) q := by
  have adj : q * star w = star w := by
    simpa only [star_mul, H.rp.sa] using congrArg star H.domainW
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · calc
      _ = star w * (d * (w * star w) * d) * w := by simp only [move, mul_assoc]
      _ = move w d := by rw [H.dst, hd.right, hd.proj.sq, move]
  · simp only [move, star_mul, star_star, hd.proj.sa, mul_assoc]
  · rw [move, mul_assoc, H.domainW]
  · rw [move, ← mul_assoc, ← mul_assoc, adj]

theorem merge_blocks (H : Chart X p q w) (hd : Piece d p) (hd' : Piece d' p)
    (z : comp d (X 2) = 0) (z' : comp d' (X 2) = 0) :
    d * move w d' = 0 ∧ move w d' * d = 0 ∧ Projection (d + move w d') ∧
    ZeroOn X d ∧ ZeroOn X (move w d') := by
  have hm := move_piece H hd'
  have dq : d * q = 0 := by
    rw [eq_sub_of_add_eq' H.full, mul_sub, mul_one, hd.right, sub_self]
  have orth : d * move w d' = 0 := by rw [← hm.left, ← mul_assoc, dq, zero_mul]
  refine ⟨orth, rev_prod hd.proj hm.proj orth, merge_proj hd.proj hm.proj orth, ?_, ?_⟩
  · intro i
    by_cases hi : i = 2
    · exact hi.symm ▸ z
    rw [← comp_in hd.right hd.left, H.leftAB i hi, comp, mul_zero, zero_mul]
  · intro i
    by_cases hi : i = 2
    · subst i
      calc
        _ = star w * (d' * (w * X 2 * star w) * d') * w := by
          simp only [comp, move, mul_assoc]
        _ = 0 := by
          rw [H.mirror, mul_neg, neg_mul, ← comp, comp_in hd'.right hd'.left, z',
            neg_zero, mul_zero, zero_mul]
    rw [← comp_in hm.right hm.left, H.rightAB i hi, comp, mul_zero, zero_mul]

/-- 左乘 w 读回矩形，左乘 w* 搬回原空间。 -/
theorem move_cross_iff (H : Chart X p q w) (hd : Piece d p) (hd' : Piece d' p)
    (i : Fin 3) :
    move w d' * X i * d = 0 ↔ d' * crossOp w p X i * d = 0 := by
  constructor
  · intro h
    calc
      _ = w * star w * d' * w * X i * d := by
        rw [H.dst, hd'.left]
        simp only [crossOp, mul_assoc, hd.left]
      _ = w * (move w d' * X i * d) := by simp only [move, mul_assoc]
      _ = 0 := by rw [h, mul_zero]
  · intro h
    calc
      _ = star w * (d' * crossOp w p X i * d) := by
        simp only [move, crossOp, mul_assoc, hd.left]
      _ = 0 := by rw [h, mul_zero]

/-- 式 (1.1)。只用逐项自伴性，不要求 d 与 d' 在 pMp 中正交。 -/
theorem merge_across_iff (H : Chart X p q w) (hX : ∀ i, star (X i) = X i)
    (hd : Piece d p) (hd' : Piece d' p)
    (z : comp d (X 2) = 0) (z' : comp d' (X 2) = 0) :
    ZeroOn X (d + move w d') ↔ ∀ i, d' * crossOp w p X i * d = 0 := by
  obtain ⟨ho, _, _, zl, zr⟩ := merge_blocks H hd hd' z z'
  exact (Book.merge_iff hd.proj (move_piece H hd').proj ho hX zl zr).trans
    (forall_congr' (move_cross_iff H hd hd'))

theorem not_merge_of_third_ne (H : Chart X p q w) (hX : ∀ i, star (X i) = X i)
    (hd : Piece d p) (hd' : Piece d' p)
    (z : comp d (X 2) = 0) (z' : comp d' (X 2) = 0)
    (hne : d' * crossOp w p X 2 * d ≠ 0) : ¬ ZeroOn X (d + move w d') :=
  fun h => hne ((merge_across_iff H hX hd hd' z z').mp h 2)

/-- 第 8 页的同片情形。当 G 是角单位时，第三个矩形就是 d。 -/
theorem not_merge_same (H : Chart X p q w) (hX : ∀ i, star (X i) = X i)
    (hd : Piece d p) (z : comp d (X 2) = 0) (hne : d ≠ 0)
    (hg : crossOp w p X 2 = p) : ¬ ZeroOn X (d + move w d) :=
  not_merge_of_third_ne H hX hd hd z z (by rw [hg, hd.right, hd.proj.sq]; exact hne)

end Algebra

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {X A B : Fin 3 → M} {p q w d d' U V : M}

theorem rankBelow_of_rk {x : M} {t : ℝ} (h : F.rk x < t) : RankBelow F.tr x t :=
  ⟨F.rs x, (F.rs_spec x).proj, (F.rs_spec x).fix, by rwa [← F.rk_right]⟩

theorem rk_lt_of_rankBelow {x : M} {t : ℝ} (h : RankBelow F.tr x t) : F.rk x < t := by
  obtain ⟨r, hr, hx, ht⟩ := h
  rw [F.rk_right]
  exact lt_of_le_of_lt (F.piece_trace ((F.rs_spec x).least r hr hx) hr) ht

theorem rankBelow_iff_rk (x : M) (t : ℝ) : RankBelow F.tr x t ↔ F.rk x < t :=
  ⟨rk_lt_of_rankBelow F, rankBelow_of_rk F⟩

noncomputable def sigma (x : M) : ℝ := 2 * F.tr x

theorem sigma_eq_cornerTr (H : Chart X p q w) (x : M) : sigma F x = F.cornerTr p x :=
  (U05.half_trace F (H.trace_half F.traceFacts) x).symm

theorem sigma_unit (H : Chart X p q w) : sigma F p = 1 := by
  rw [sigma, H.trace_half F.traceFacts]
  norm_num

/-- 只需源片 U ≤ p，即可在半角内用实际右支撑计算矩形的秩。 -/
theorem rectangle_rank (H : Chart X p q w) (hU : Piece U p) (V G : M) :
    let x := V * G * U
    Piece (F.rs x) U ∧ Piece (F.rs x) p ∧ F.cornerTr p (F.rs x) = 2 * F.rk x := by
  have h := (F.rs_spec (V * G * U)).least U hU.proj (by rw [mul_assoc, hU.proj.sq])
  refine ⟨h, h.trans hU, ?_⟩
  rw [← sigma_eq_cornerTr F H, sigma, F.rk_right]

theorem sigma_small_iff (x : M) : sigma F x < 1 / 1000 ↔ F.tr x < 1 / 2000 := by
  unfold sigma
  constructor <;> intro h <;> linarith

theorem sigma_big_iff (x : M) : 46 / 100 < sigma F x ↔ 23 / 100 < F.tr x := by
  unfold sigma
  constructor <;> intro h <;> linarith

theorem sigma_rank_iff (x : M) :
    2 * F.rk x < 1 / 100 ↔ RankBelow F.tr x (1 / 200) := by
  rw [rankBelow_iff_rk]
  constructor <;> intro h <;> linarith

/-- 下册第 11 页的四项条件。A = (J₁,J₂,d)，B = (J₃,J₄,d')。
最后一项按右支撑的半角迹计秩。 -/
structure SigmaSmallPair (F : II1 M) (X : Fin 3 → M) (p w : M)
    (A B : Fin 3 → M) (U V : M) : Prop where
  l : Side X p A
  r : Side X p B
  lr : ∀ i, B 2 * crossOp w p X i * A 2 = 0
  smallL : sigma F (A 2) < 1 / 1000
  smallR : sigma F (B 2) < 1 / 1000
  leL : Piece U (A 1)
  leR : Piece V (B 0)
  bigL : 46 / 100 < sigma F U
  bigR : 46 / 100 < sigma F V
  lowRank : 2 * F.rk (V * crossOp w p X 2 * U) < 1 / 100

theorem smallPair_of_sigma (s : SigmaSmallPair F X p w A B U V) :
    SmallPair F.tr X p w A B U V :=
  ⟨s.l, s.r, (sigma_small_iff F _).mp s.smallL, (sigma_small_iff F _).mp s.smallR,
    s.lr, s.leL, s.leR, (sigma_big_iff F _).mp s.bigL, (sigma_big_iff F _).mp s.bigR,
    (sigma_rank_iff F _).mp s.lowRank⟩

theorem sigmaSmallPair_iff :
    SigmaSmallPair F X p w A B U V ↔ SmallPair F.tr X p w A B U V :=
  ⟨smallPair_of_sigma F, fun s =>
    ⟨s.l, s.r, s.lr, (sigma_small_iff F _).mpr s.smallL, (sigma_small_iff F _).mpr s.smallR,
      s.leL, s.leR, (sigma_big_iff F _).mpr s.bigL, (sigma_big_iff F _).mpr s.bigR,
      (sigma_rank_iff F _).mpr s.lowRank⟩⟩

theorem paired_of_sigma (H : Chart X p q w) (s : SigmaSmallPair F X p w A B U V) :
    Paired F.tr X :=
  ⟨p, q, w, A, B, U, V, H, smallPair_of_sigma F s⟩

theorem paired_iff_sigma :
    Paired F.tr X ↔ ∃ p q w A B U V, Chart X p q w ∧ SigmaSmallPair F X p w A B U V := by
  constructor
  · rintro ⟨p, q, w, A, B, U, V, H, s⟩
    exact ⟨p, q, w, A, B, U, V, H, (sigmaSmallPair_iff F).mpr s⟩
  · rintro ⟨_, _, _, _, _, _, _, H, s⟩
    exact paired_of_sigma F H s

/-- Side.killY 给出的压缩可以直接用于式 (1.1)。 -/
theorem merge_of_sigma (H : Chart X p q w) (hX : SymInput F.tr X)
    (s : SigmaSmallPair F X p w A B U V) : ZeroOn X (A 2 + move w (B 2)) := by
  have left : Piece (A 2) p := ⟨s.l.proj 2, s.l.right 2, s.l.left 2⟩
  have right : Piece (B 2) p := ⟨s.r.proj 2, s.r.right 2, s.r.left 2⟩
  have zl := s.l.killY 2
  have zr := s.r.killY 2
  rw [comp_in left.right left.left] at zl
  rw [comp_in right.right right.left] at zr
  exact (merge_across_iff H (fun i => (hX i).1) left right zl zr).mpr s.lr

section Mirror
variable {J G : M}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-- U12 的同一个 w 给出 T₁、T₂、G。正根由 MirrorChart 的构造保证。 -/
theorem mirror_directions (H : U12.MirrorChart F X p J w G) :
    crossOp w p X 0 = w * X 0 * p ∧ crossOp w p X 1 = w * X 1 * p ∧
    crossOp w p X 2 = G ∧ G = CFC.sqrt (p - (comp p (X 2)) ^ 2) :=
  ⟨rfl, rfl, H.third, by rw [sq]; exact H.root.sqrt⟩

theorem merge_mirror_iff (H : U12.MirrorChart F X p J w G) (hX : SymInput F.tr X)
    (hd : Piece d p) (hd' : Piece d' p)
    (z : comp d (X 2) = 0) (z' : comp d' (X 2) = 0) :
    ZeroOn X (d + move w d') ↔
      d' * (w * X 0 * p) * d = 0 ∧ d' * (w * X 1 * p) * d = 0 ∧ d' * G * d = 0 := by
  rw [merge_across_iff H.chart (fun i => (hX i).1) hd hd' z z', ← H.third]
  constructor
  · exact fun h => ⟨h 0, h 1, h 2⟩
  · rintro ⟨h₁, h₂, h₃⟩ i
    fin_cases i
    · exact h₁
    · exact h₂
    · exact h₃

theorem mirror_lowRank_iff (H : U12.MirrorChart F X p J w G) (U V : M) :
    2 * F.rk (V * G * U) < 1 / 100 ↔ RankBelow F.tr (V * crossOp w p X 2 * U) (1 / 200) := by
  rw [H.third, sigma_rank_iff]

end Mirror

/-- L01 汇总。四项条件与已有全迹记录等价，见证始终使用同一张 Chart。 -/
theorem result :
    (∀ x t, RankBelow F.tr x t ↔ F.rk x < t) ∧
    (∀ (X : Fin 3 → M) p q w d d', Chart X p q w → (∀ i, star (X i) = X i) →
      Piece d p → Piece d' p → comp d (X 2) = 0 → comp d' (X 2) = 0 →
      (ZeroOn X (d + move w d') ↔ ∀ i, d' * crossOp w p X i * d = 0)) ∧
    (∀ X p w A B U V, SigmaSmallPair F X p w A B U V ↔ SmallPair F.tr X p w A B U V) ∧
    (∀ X p q w A B U V, Chart X p q w → SigmaSmallPair F X p w A B U V → Paired F.tr X) :=
  ⟨rankBelow_iff_rk F, fun _ _ _ _ _ _ => merge_across_iff,
    fun _ _ _ _ _ _ _ => sigmaSmallPair_iff F, fun _ _ _ _ _ _ _ _ => paired_of_sigma F⟩

end Compression.Work.L01
