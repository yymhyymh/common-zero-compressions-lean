import Approved
import Nodes.L01
import Nodes.L02

/-! L03　扩大第三块且消去所有跨侧交叉（下册第 14 页 §2.4）。
两侧均在 pMp 内切片。全迹增量的总预算为 22/100，半角迹为 44/100。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L03

set_option autoImplicit false

section Algebra
variable {M : Type*} [Ring M] [StarRing M]

/-- 同一对见证的无迹条件。四个矩形按旧旧、旧新、新旧、新新排列。 -/
def Enlarged (X : Fin 3 → M) (p w : M) (A B : Fin 3 → M) (U V u v : M) : Prop :=
  Piece u U ∧ Piece v V ∧ Piece u (A 1) ∧ Piece v (B 0) ∧
  A 2 * X 2 * u = 0 ∧ B 2 * X 2 * v = 0 ∧
  Side X p ![A 0, A 1 - u, A 2 + u] ∧ Side X p ![B 0 - v, B 1, B 2 + v] ∧
  ZeroOn X (A 2 + u) ∧ ZeroOn X (B 2 + v) ∧
  (∀ i, B 2 * crossOp w p X i * A 2 = 0) ∧
  (∀ i, B 2 * crossOp w p X i * u = 0) ∧
  (∀ i, v * crossOp w p X i * A 2 = 0) ∧
  (∀ i, v * crossOp w p X i * u = 0) ∧
  (∀ i, (B 2 + v) * crossOp w p X i * (A 2 + u) = 0) ∧
  Projection ((A 2 + u) + move w (B 2 + v)) ∧
  ZeroOn X ((A 2 + u) + move w (B 2 + v))

private theorem shift_side {X A : Fin 3 → M} {p q w u : M} {i : Fin 3}
    (H : Chart X p q w) (hx : star (X 2) = X 2) (a : Side X p A)
    (hi : i ≠ 2) (hu : Piece u (A i)) (hz : A 2 * X 2 * u = 0) :
    Side X p (shift A i 2 u) := by
  have hup : p * u = u := by rw [← hu.left, ← mul_assoc, a.left]
  apply a.shift_ok hi hu (H.y_sa hx)
  rw [comp, ← mul_assoc, ← mul_assoc, a.right, mul_assoc _ p, hup, hz]

end Algebra

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {X A B : Fin 3 → M} {p q w U V : M}

/-- 保留原 U 及其子片之间的关系。右支撑只需满足 SmallPair 的上界。 -/
private theorem clean_source (s : SmallPair F.tr X p w A B U V) :
    ∃ U₀, Piece U₀ U ∧ 225 / 1000 < F.tr U₀ ∧
      (V * crossOp w p X 2 * U) * U₀ = 0 := by
  obtain ⟨r, hr, cover, trr⟩ := s.lowRank
  obtain ⟨U₀, hU₀, tU₀, hrU⟩ :=
    F.kernelSlice s.leL.proj hr 1 (F.tr U - F.tr r) (by linarith [s.bigL]) le_rfl
  rw [mul_one] at hrU
  exact ⟨U₀, hU₀, by linarith [s.bigL], by rw [← cover, mul_assoc _ r, hrU, mul_zero]⟩

/-- 全迹版。允许任一侧增量为零，另一侧仍可使用剩余预算。 -/
theorem enlarge_general (hX : SymInput F.tr X) (H : Chart X p q w)
    (s : SmallPair F.tr X p w A B U V) (tL tR : ℝ)
    (hL : F.tr (A 2) ≤ tL) (hR : F.tr (B 2) ≤ tR)
    (room : (tL - F.tr (A 2)) + (tR - F.tr (B 2)) < 22 / 100) :
    ∃ u v, Enlarged X p w A B U V u v ∧
      F.tr (A 2 + u) = tL ∧ F.tr (B 2 + v) = tR ∧
      F.tr ((A 2 + u) + move w (B 2 + v)) = tL + tR := by
  let T := crossOp w p X
  obtain ⟨U₀, hU₀, big, ker⟩ := clean_source F s
  -- 两侧的核切片直接用 X 2。shift_side 在 pMp 中读回同一等式。
  obtain ⟨c, hc, tc, oldL, oldNew⟩ :=
    avoid_four F.kernelSlice hU₀.proj big (s.l.proj 2) (s.r.proj 2)
      s.smallL s.smallR (X 2) T
  obtain ⟨d, hd, td, oldR, adj⟩ :=
    avoid_four F.kernelSlice s.leR.proj (by linarith [s.bigR]) (s.r.proj 2) (s.l.proj 2)
      s.smallR s.smallL (X 2) (fun i => star (T i))
  obtain ⟨u, v, hu, hv, tu, tv, k₀, k₁⟩ :=
    L02.two_rectangles_eq F hc.proj hd.proj (tc.trans td.symm)
      (T 0) (T 1) (sub_nonneg.mpr hL) (sub_nonneg.mpr hR) (by rw [td]; exact room)
  have hu₀ := hu.trans hc
  have huU := hu₀.trans hU₀
  have hvV := hv.trans hd
  have huA := huU.trans s.leL
  have hvB := hvV.trans s.leR
  have trL : F.tr (A 2 + u) = tL := by rw [map_add, tu, add_sub_cancel]
  have trR : F.tr (B 2 + v) = tR := by rw [map_add, tv, add_sub_cancel]

  have zu := hu.restrict oldL
  have zv := hv.restrict oldR
  have left : Side X p ![A 0, A 1 - u, A 2 + u] := by
    have e : shift A 1 2 u = ![A 0, A 1 - u, A 2 + u] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact shift_side H (hX 2).1 s.l (by decide) huA zu
  have right : Side X p ![B 0 - v, B 1, B 2 + v] := by
    have e : shift B 0 2 v = ![B 0 - v, B 1, B 2 + v] := by
      funext i
      fin_cases i <;> rfl
    rw [← e]
    exact shift_side H (hX 2).1 s.r (by decide) hvB zv
  have zl : ZeroOn X (A 2 + u) := (left.asLeft H).kill 2
  have zr : ZeroOn X (B 2 + v) := (right.asLeft H).kill 2

  have oo (i : Fin 3) : B 2 * T i * A 2 = 0 := s.lr i
  have onew (i : Fin 3) : B 2 * T i * u = 0 := hu.restrict (oldNew i)
  have nold (i : Fin 3) : v * T i * A 2 = 0 := by
    simpa only [star_mul, hv.proj.sa, (s.l.proj 2).sa, star_star, star_zero, mul_assoc]
      using congrArg star (hv.restrict (adj i))
  have nn (i : Fin 3) : v * T i * u = 0 := by
    fin_cases i
    · exact k₀
    · exact k₁
    · let G := T 2
      change v * G * u = 0
      calc
        _ = v * (V * G * U) * u := (L02.restrict_rectangle huU hvV G).symm
        _ = 0 := by rw [mul_assoc, hu₀.restrict ker, mul_zero]
  have cross (i : Fin 3) : (B 2 + v) * T i * (A 2 + u) = 0 :=
    cross_four (oo i) (onew i) (nold i) (nn i)

  have hl : Piece (A 2 + u) p := ⟨left.proj 2, left.right 2, left.left 2⟩
  have hr : Piece (B 2 + v) p := ⟨right.proj 2, right.right 2, right.left 2⟩
  have proj := (L01.merge_blocks H hl hr (zl 2) (zr 2)).2.2.1
  have merged := (L01.merge_across_iff H (fun i => (hX i).1) hl hr (zl 2) (zr 2)).mpr cross
  have moved : F.tr (move w (B 2 + v)) = F.tr (B 2 + v) :=
    H.trace_move F.traceFacts right.toPartition 2
  exact ⟨u, v, ⟨huU, hvV, huA, hvB, zu, zv, left, right, zl, zr,
    oo, onew, nold, nn, cross, proj, merged⟩, trL, trR, by rw [map_add, moved, trL, trR]⟩

/-- 纸面半角迹版。合并块在原空间中，其全迹为两侧半角迹的平均值。 -/
theorem enlarge_general_sigma (hX : SymInput F.tr X) (H : Chart X p q w)
    (s : L01.SigmaSmallPair F X p w A B U V) (σL σR : ℝ)
    (hL : L01.sigma F (A 2) ≤ σL) (hR : L01.sigma F (B 2) ≤ σR)
    (room : (σL - L01.sigma F (A 2)) + (σR - L01.sigma F (B 2)) < 44 / 100) :
    ∃ u v, Enlarged X p w A B U V u v ∧
      L01.sigma F (A 2 + u) = σL ∧ L01.sigma F (B 2 + v) = σR ∧
      F.tr ((A 2 + u) + move w (B 2 + v)) = (σL + σR) / 2 := by
  unfold L01.sigma at hL hR room ⊢
  obtain ⟨u, v, e, tl, tr, tm⟩ :=
    enlarge_general F hX H (L01.smallPair_of_sigma F s) (σL / 2) (σR / 2)
      (by linarith) (by linarith) (by linarith)
  exact ⟨u, v, e, by linarith, by linarith, by rw [tm, add_div]⟩

/-- 固定共享色。两侧第三片的全迹各为 1/10，合并块的全迹为 1/5。 -/
theorem enlarge_fifth (hX : SymInput F.tr X) (H : Chart X p q w)
    (s : SmallPair F.tr X p w A B U V) :
    ∃ u v, Enlarged X p w A B U V u v ∧
      F.tr (A 2 + u) = 1 / 10 ∧ F.tr (B 2 + v) = 1 / 10 ∧
      L01.sigma F (A 2 + u) = 1 / 5 ∧ L01.sigma F (B 2 + v) = 1 / 5 ∧
      F.tr ((A 2 + u) + move w (B 2 + v)) = 1 / 5 := by
  have budget : (1 / 10 - F.tr (A 2)) + (1 / 10 - F.tr (B 2)) ≤ 1 / 5 := by
    linarith [F.traceFacts.nonneg (s.l.proj 2), F.traceFacts.nonneg (s.r.proj 2)]
  obtain ⟨u, v, e, tl, tr, tm⟩ :=
    enlarge_general F hX H s (1 / 10) (1 / 10) (by linarith [s.smallL])
      (by linarith [s.smallR]) (budget.trans_lt (by norm_num))
  refine ⟨u, v, e, tl, tr, ?_, ?_, ?_⟩
  · norm_num [L01.sigma, tl]
  · norm_num [L01.sigma, tr]
  · norm_num [tm]

theorem enlarge_fifth_sigma (hX : SymInput F.tr X) (H : Chart X p q w)
    (s : L01.SigmaSmallPair F X p w A B U V) :
    ∃ u v, Enlarged X p w A B U V u v ∧
      F.tr (A 2 + u) = 1 / 10 ∧ F.tr (B 2 + v) = 1 / 10 ∧
      L01.sigma F (A 2 + u) = 1 / 5 ∧ L01.sigma F (B 2 + v) = 1 / 5 ∧
      F.tr ((A 2 + u) + move w (B 2 + v)) = 1 / 5 :=
  enlarge_fifth F hX H (L01.smallPair_of_sigma F s)

theorem paired_to_rawFive : Paired F.tr X → RawFive F.tr X :=
  Paired.raw F.kernelSlice

/-- L03 汇总。最后一项只要求 Paired，前两项保持原 Chart 和两组分解。 -/
theorem result (X : Fin 3 → M) :
    (∀ p q w A B U V, SymInput F.tr X → Chart X p q w → SmallPair F.tr X p w A B U V →
      ∀ tL tR : ℝ, F.tr (A 2) ≤ tL → F.tr (B 2) ≤ tR →
        (tL - F.tr (A 2)) + (tR - F.tr (B 2)) < 22 / 100 →
        ∃ u v, Enlarged X p w A B U V u v ∧
          F.tr (A 2 + u) = tL ∧ F.tr (B 2 + v) = tR ∧
          F.tr ((A 2 + u) + move w (B 2 + v)) = tL + tR) ∧
    (∀ p q w A B U V, SymInput F.tr X → Chart X p q w → SmallPair F.tr X p w A B U V →
      ∃ u v, Enlarged X p w A B U V u v ∧
        F.tr (A 2 + u) = 1 / 10 ∧ F.tr (B 2 + v) = 1 / 10 ∧
        L01.sigma F (A 2 + u) = 1 / 5 ∧ L01.sigma F (B 2 + v) = 1 / 5 ∧
        F.tr ((A 2 + u) + move w (B 2 + v)) = 1 / 5) ∧
    (Paired F.tr X → RawFive F.tr X) :=
  ⟨fun _ _ _ _ _ _ _ => enlarge_general F,
    fun _ _ _ _ _ _ _ => enlarge_fifth F, paired_to_rawFive F⟩

end Compression.Work.L03
