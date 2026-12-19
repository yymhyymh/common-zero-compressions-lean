import Approved
import Nodes.L03

/-! L04　剩余两块调迹（下册第 15 页 §2.5）。
第三块固定后，前两块之间的矩形秩给出每个目标全迹的精确下界。
第 100 页用较大块的全迹控制两个目标，即可自动满足这个下界。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L04

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {X A B : Fin 3 → M} {p q w U V : M}

private theorem reverse_rank {Y e f : M} (hy : star Y = Y)
    (he : Projection e) (hf : Projection f) :
    F.rk (e * Y * f) = F.rk (f * Y * e) := by
  rw [← F.rk_star (e * Y * f), star_mul, star_mul, he.sa, hf.sa, hy, mul_assoc]

private theorem rectangle_bound {Y e f : M} (he : Projection e) (hf : Projection f) :
    F.rk (f * Y * e) ≤ min (F.tr e) (F.tr f) := by
  rw [← F.rk_proj he, ← F.rk_proj hf]
  exact le_min (F.rk_mul_right _ _) ((F.rk_mul_left _ _).trans (F.rk_mul_left _ _))

/-- 两个对角压缩为零时，总压缩的秩为一个非对角矩形秩的两倍。 -/
private theorem double_rank {Y e f : M} (hy : star Y = Y)
    (he : Projection e) (hf : Projection f) (ho : e * f = 0)
    (ze : comp e Y = 0) (zf : comp f Y = 0) :
    F.rk (comp (e + f) Y) = 2 * F.rk (f * Y * e) := by
  let x := f * Y * e
  let y := e * Y * f
  have eq : comp (e + f) Y = x + y := by
    unfold comp at *
    rw [add_mul, add_mul, mul_add, mul_add, ze, zf, zero_add, add_zero, add_comm]
  have rev : F.rk y = F.rk x := reverse_rank F hy he hf
  rw [eq, two_mul]
  suffices h : F.rk (x + y) = F.rk x + F.rk y by rw [h, rev]
  apply le_antisymm (F.rk_add x y)
  have lx := F.ls_spec x
  have ly := F.ls_spec y
  have ls := F.ls_spec (x + y)
  have hx := lx.least f hf (by unfold x; rw [← mul_assoc, ← mul_assoc, hf.sq])
  have hy' := ly.least e he (by unfold y; rw [← mul_assoc, ← mul_assoc, he.sq])
  have sep : F.ls x * F.ls y = 0 := by
    rw [← hx.right, ← hy'.left, mul_assoc, ← mul_assoc f, rev_prod he hf ho, zero_mul, mul_zero]
  have xe : (x + y) * e = x := by
    simp only [x, y, add_mul, mul_assoc, he.sq, rev_prod he hf ho, mul_zero, add_zero]
  have yf : (x + y) * f = y := by
    simp only [x, y, add_mul, mul_assoc, hf.sq, ho, mul_zero, zero_add]
  have sx := lx.least _ ls.proj (by simpa only [mul_assoc, xe] using congrArg (fun z => z * e) ls.fix)
  have sy := ly.least _ ls.proj (by simpa only [mul_assoc, yf] using congrArg (fun z => z * f) ls.fix)
  have sub : Piece (F.ls x + F.ls y) (F.ls (x + y)) :=
    ⟨merge_proj lx.proj ly.proj sep, by rw [add_mul, sx.right, sy.right],
      by rw [mul_add, sx.left, sy.left]⟩
  simpa only [map_add] using F.piece_trace sub ls.proj

/-- 从源块中切出所需的核片，允许移片量为零。 -/
private theorem transfer (a : Side X p A) (hy : star (comp p (X 2)) = comp p (X 2))
    {i j : Fin 3} (hne : i ≠ j) {t : ℝ} (ht : t ≤ F.tr (A i))
    (hr : F.rk (A j * comp p (X 2) * A i) ≤ t) :
    ∃ u, Side X p (shift A i j u) ∧ F.tr u = F.tr (A i) - t := by
  obtain ⟨k, hk, zk, tk, _⟩ := F.kernelIn (a.proj i) (A j * comp p (X 2))
  obtain ⟨u, hu, tu⟩ := F.cuts hk.proj (F.tr (A i) - t) (sub_nonneg.mpr ht)
    (by rw [tk]; exact sub_le_sub_left hr _)
  exact ⟨u, a.shift_ok hne (hu.trans hk) hy (hu.restrict zk), tu⟩

/-- 给定全迹。核片够用的精确条件是两个目标均不小于矩形秩。 -/
theorem balance_two_keep_third (hX : SymInput F.tr X) (H : Chart X p q w)
    (a : Side X p A) (t₀ t₁ : ℝ) (hs : t₀ + t₁ = F.tr (A 0) + F.tr (A 1))
    (hr : F.rk (A 1 * comp p (X 2) * A 0) ≤ min t₀ t₁) :
    ∃ B, Side X p B ∧ B 2 = A 2 ∧ F.tr (B 0) = t₀ ∧ F.tr (B 1) = t₁ := by
  have hy := H.y_sa (hX 2).1
  rcases le_total t₀ (F.tr (A 0)) with h | h
  · obtain ⟨u, b, tu⟩ := transfer F a hy (show (0 : Fin 3) ≠ 1 by decide) h
      (hr.trans (min_le_left _ _))
    refine ⟨_, b, rfl, ?_, ?_⟩
    · change F.tr (A 0 - u) = t₀
      rw [map_sub, tu, sub_sub_cancel]
    · change F.tr (A 1 + u) = t₁
      rw [map_add, tu]
      linarith
  · rw [reverse_rank F hy (a.proj 1) (a.proj 0)] at hr
    obtain ⟨u, b, tu⟩ := transfer F a hy (show (1 : Fin 3) ≠ 0 by decide)
      (show t₁ ≤ F.tr (A 1) by linarith) (hr.trans (min_le_right _ _))
    refine ⟨_, b, rfl, ?_, ?_⟩
    · change F.tr (A 0 + u) = t₀
      rw [map_add, tu]
      linarith
    · change F.tr (A 1 - u) = t₁
      rw [map_sub, tu, sub_sub_cancel]

/-- 固定第三块也固定了余下两块之和，因而固定了非对角矩形的秩。 -/
theorem balance_two_keep_third_iff (hX : SymInput F.tr X) (H : Chart X p q w)
    (a : Side X p A) (t₀ t₁ : ℝ) (hs : t₀ + t₁ = F.tr (A 0) + F.tr (A 1)) :
    (∃ B, Side X p B ∧ B 2 = A 2 ∧ F.tr (B 0) = t₀ ∧ F.tr (B 1) = t₁) ↔
      F.rk (A 1 * comp p (X 2) * A 0) ≤ min t₀ t₁ := by
  refine ⟨?_, balance_two_keep_third F hX H a t₀ t₁ hs⟩
  rintro ⟨B, b, eq, rfl, rfl⟩
  have sum : A 0 + A 1 = B 0 + B 1 := by
    have h := a.tot.trans b.tot.symm
    rw [Fin.sum_univ_three, Fin.sum_univ_three, eq] at h
    exact add_right_cancel h
  have rank {D : Fin 3 → M} (d : Side X p D) :=
    double_rank F (H.y_sa (hX 2).1) (d.proj 0) (d.proj 1)
      (d.sep 0 1 (by decide)) (d.killY 0) (d.killY 1)
  have ra := rank a
  rw [sum, rank b] at ra
  rw [← mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) ra]
  exact rectangle_bound F (b.proj 0) (b.proj 1)

/-- 第 100 页的数值接口。任一侧的较大块覆盖两个指定全迹即可。 -/
theorem balance_two_of_max (hX : SymInput F.tr X) (H : Chart X p q w)
    (a : Side X p A) (t₀ t₁ : ℝ) (hs : t₀ + t₁ = F.tr (A 0) + F.tr (A 1))
    (hm : max t₀ t₁ ≤ max (F.tr (A 0)) (F.tr (A 1))) :
    ∃ B, Side X p B ∧ B 2 = A 2 ∧ F.tr (B 0) = t₀ ∧ F.tr (B 1) = t₁ := by
  apply balance_two_keep_third F hX H a t₀ t₁ hs
  apply (rectangle_bound F (a.proj 0) (a.proj 1)).trans
  linarith [min_add_max t₀ t₁, min_add_max (F.tr (A 0)) (F.tr (A 1))]

/-- 半角质量依次为 2/5、2/5、1/5，第三块保持为同一个投影。 -/
theorem keep_third_factor (hX : SymInput F.tr X) (H : Chart X p q w)
    (a : Side X p A) (h2 : F.tr (A 2) = 1 / 10) :
    ∃ B, Side X p B ∧ SideMass5 F.tr B ∧ B 2 = A 2 :=
  Side.keep_third F.traceFacts F.kernelSlice hX H a h2

theorem chartFive_of_smallPair (hX : SymInput F.tr X) (H : Chart X p q w)
    (s : SmallPair F.tr X p w A B U V) : ChartFive F.tr X := by
  obtain ⟨u, v, enlarged, tl, tr, _⟩ := L03.enlarge_fifth F hX H s
  obtain ⟨_, _, _, _, _, _, left, right, _, _, _, _, _, _, cross, _⟩ := enlarged
  obtain ⟨L, hL, mL, eqL⟩ := keep_third_factor F hX H left tl
  obtain ⟨R, hR, mR, eqR⟩ := keep_third_factor F hX H right tr
  change L 2 = A 2 + u at eqL
  change R 2 = B 2 + v at eqR
  refine ⟨p, q, w, L, R, H, hL, hR, mL, mR, ?_⟩
  intro i
  rw [eqL, eqR]
  exact cross i

theorem chartFive_of_sigma (hX : SymInput F.tr X) (H : Chart X p q w)
    (s : L01.SigmaSmallPair F X p w A B U V) : ChartFive F.tr X :=
  chartFive_of_smallPair F hX H (L01.smallPair_of_sigma F s)

theorem chartFive_of_paired (hX : SymInput F.tr X) (s : Paired F.tr X) :
    ChartFive F.tr X := by
  obtain ⟨_, _, _, _, _, _, _, H, z⟩ := s
  exact chartFive_of_smallPair F hX H z

theorem equalZero_five_of_paired (hX : SymInput F.tr X) (s : Paired F.tr X) :
    EqualZero F.tr X 5 := by
  obtain ⟨_, _, _, _, a, b, full, ta, tb, cross⟩ :=
    five_of_chart F.traceFacts (chartFive_of_paired F hX s)
  exact five_of_rows a b full ta tb (fun i => (hX i).1) cross

theorem target_five_of_paired (build : ∀ X, SymInput F.tr X → Paired F.tr X) :
    Target F.tr 5 :=
  target_five_of_chart F.traceFacts (fun X hX => chartFive_of_paired F hX (build X hX))

section Obstruction

/-- 两个正交等迹投影之间的交换算子。 -/
private theorem swap {e f v : M} (he : Projection e) (hf : Projection f)
    (ho : e * f = 0) (hv : EquivBy e f v) :
    let Y := v + star v
    star Y = Y ∧ Y * Y = e + f ∧ F.tr Y = 0 ∧ comp e Y = 0 ∧ comp f Y = 0 := by
  have ev : e * v = 0 := by rw [← hv.onDst, ← mul_assoc, ho, zero_mul]
  have vf : v * f = 0 := by rw [← hv.onSrc, mul_assoc, ho, mul_zero]
  have vv : v * v = 0 := by
    calc
      _ = v * e * v := by rw [hv.onSrc]
      _ = 0 := by rw [mul_assoc, ev, mul_zero]
  have ss : star v * star v = 0 := by simpa only [star_mul, star_zero] using congrArg star vv
  have se : star v * e = 0 := by simpa only [star_mul, he.sa, star_zero] using congrArg star ev
  have fs : f * star v = 0 := by simpa only [star_mul, hf.sa, star_zero] using congrArg star vf
  have es : e * star v = star v := by simpa only [star_mul, he.sa] using congrArg star hv.onSrc
  have tv : F.tr v = 0 := by rw [← hv.onSrc, F.traceFacts.cyclic, ev, map_zero]
  have ts : F.tr (star v) = 0 := by rw [← es, F.traceFacts.cyclic, se, map_zero]
  dsimp only
  refine ⟨by rw [star_add, star_star, add_comm], ?_, by rw [map_add, tv, ts, add_zero], ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, vv, ss, hv.initial, hv.final, zero_add, add_zero, add_comm]
  · rw [comp, mul_add, ev, es, zero_add, se]
  · rw [comp, mul_add, hv.onDst, fs, add_zero, vf]

/-- 将半角内的对称元 Y 与其负镜像拼成第三个对称元。 -/
private theorem chart_of_swap {Y : M} (hp : Projection p) (hq : Projection q)
    (full : p + q = 1) (hw : EquivBy q p w) (hy : star Y = Y) (sq : Y * Y = p)
    (py : p * Y = Y) :
    ∃ X, SymInput F.tr X ∧ Chart X p q w ∧ comp p (X 2) = Y := by
  have pq : p * q = 0 := by rw [eq_sub_of_add_eq' full, mul_sub, mul_one, hp.sq, sub_self]
  have qp := rev_prod hp hq pq
  have wp : w * p = 0 := by rw [← hw.onSrc, mul_assoc, qp, mul_zero]
  have ps : p * star w = 0 := by simpa only [star_mul, hp.sa, star_zero] using congrArg star wp
  have yp : Y * p = Y := by simpa only [star_mul, hp.sa, hy] using congrArg star py
  let Z := star w * Y * w
  have pz : p * Z = 0 := by unfold Z; rw [← mul_assoc, ← mul_assoc,
    ps, zero_mul, zero_mul]
  have zp : Z * p = 0 := by unfold Z; rw [mul_assoc, wp, mul_zero]
  have yz : Y * Z = 0 := by rw [← yp, mul_assoc, pz, mul_zero]
  have zy : Z * Y = 0 := by rw [← py, ← mul_assoc, zp, zero_mul]
  have zz : Z * Z = q := by
    calc
      _ = star w * (Y * (w * star w) * Y) * w := by simp only [Z, mul_assoc]
      _ = q := by rw [hw.final, yp, sq, mul_assoc, hw.onDst, hw.initial]
  have tz : F.tr Z = F.tr Y := by
    unfold Z
    rw [F.traceFacts.cyclic _ w, ← mul_assoc, hw.final, py]
  have sa : star Z = Z := by simp only [Z, star_mul, star_star, hy, mul_assoc]
  have cy : comp p (Y - Z) = Y := by rw [comp, mul_sub, py, pz, sub_zero, yp]
  have wy : w * Y = 0 := by rw [← py, ← mul_assoc, wp, zero_mul]
  have mirror : w * (Y - Z) * star w = -Y := by
    have wz : w * Z * star w = Y := by
      calc
        _ = (w * star w) * Y * (w * star w) := by simp only [Z, mul_assoc]
        _ = Y := by rw [hw.final, py, yp]
    rw [mul_sub, sub_mul, wy, zero_mul, wz, _root_.zero_sub]
  obtain ⟨hs, hs2, ts, cq, cp⟩ := swap F hq hp qp hw
  have first : star (w + star w) = w + star w ∧
      (w + star w) * (w + star w) = 1 ∧ F.tr (w + star w) = 0 :=
    ⟨hs, hs2.trans ((add_comm q p).trans full), ts⟩
  refine ⟨![w + star w, w + star w, Y - Z], ?_, ⟨hp, hq, full, hw.final, hw.initial,
    hw.onDst, hw.onSrc, ?_, ?_, ?_⟩, cy⟩
  · intro i
    fin_cases i
    · exact first
    · exact first
    · change star (Y - Z) = Y - Z ∧ (Y - Z) * (Y - Z) = 1 ∧ F.tr (Y - Z) = 0
      refine ⟨by rw [star_sub, hy, sa], ?_, by rw [map_sub, tz, sub_self]⟩
      rw [sub_mul, mul_sub, mul_sub, sq, yz, zy, zz, sub_zero, _root_.zero_sub, sub_neg_eq_add, full]
  · intro i hi
    fin_cases i
    · exact cp
    · exact cp
    · exact (hi rfl).elim
  · intro i hi
    fin_cases i
    · exact cq
    · exact cq
    · exact (hi rfl).elim
  · exact mirror.trans (congrArg Neg.neg cy.symm)

/-- 每个给定因子都有一个例子，前两块全迹均被强制为 1/4。
即使两个目标都严格正，仅有总迹相等也不足以指定它们。 -/
theorem forced_quarters :
    ∃ X p q w A, SymInput F.tr X ∧ Chart X p q w ∧ Side X p A ∧
      A 2 = 0 ∧ F.tr (A 0) = 1 / 4 ∧ F.tr (A 1) = 1 / 4 ∧
      ∀ B, Side X p B → B 2 = A 2 → F.tr (B 0) = 1 / 4 ∧ F.tr (B 1) = 1 / 4 := by
  obtain ⟨p, hp, tp⟩ := F.dimensionRange (1 / 2) (by norm_num) (by norm_num)
  let q := 1 - p
  have hq : Projection q :=
    ((show Piece p 1 from ⟨hp, mul_one _, one_mul _⟩).compl ⟨one_mul _, star_one _⟩).proj
  obtain ⟨w, hw⟩ := F.equivOfTrace hq hp (by
    change F.tr (1 - p) = _
    rw [map_sub, F.traceFacts.one, tp]
    norm_num)
  obtain ⟨e, he, te⟩ := F.cuts hp (1 / 4) (by norm_num) (by rw [tp]; norm_num)
  let f := p - e
  have hf : Piece f p := he.compl hp
  have tf : F.tr f = 1 / 4 := by unfold f; rw [map_sub, tp, te]; norm_num
  have ef : e * f = 0 := by unfold f; rw [mul_sub, he.right, he.proj.sq, sub_self]
  have total : e + f = p := add_sub_cancel _ _
  obtain ⟨v, hv⟩ := F.equivOfTrace he.proj hf.proj (te.trans tf.symm)
  let Y := v + star v
  obtain ⟨hy, yy, _, ze, zf⟩ := swap F he.proj hf.proj ef hv
  change star Y = Y at hy
  have sq : Y * Y = p := yy.trans total
  have pv : p * v = v := by rw [← hv.onDst, ← mul_assoc, hf.left]
  have vp : v * p = v := by rw [← hv.onSrc, mul_assoc, he.right]
  have ps : p * star v = star v := by simpa only [star_mul, hp.sa] using congrArg star vp
  have py : p * Y = Y := by unfold Y; rw [mul_add, pv, ps]
  obtain ⟨X, hX, H, cy⟩ := chart_of_swap F hp hq (add_sub_cancel _ _) hw hy sq py
  have a : Side X p ![e, f, 0] := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact he.proj
      · exact hf.proj
      · exact ⟨zero_mul _, star_zero _⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;>
        first | exact (hij rfl).elim | exact ef | exact rev_prod he.proj hf.proj ef |
          exact zero_mul _ | exact mul_zero _
    · rw [Fin.sum_univ_three]
      change e + f + 0 = p
      rw [add_zero, total]
    · intro i
      rw [cy]
      fin_cases i
      · exact ze
      · exact zf
      · change comp 0 Y = 0
        rw [comp, zero_mul, zero_mul]
  refine ⟨X, p, q, w, _, hX, H, a, rfl, te, tf, ?_⟩
  intro B b fixed
  change B 2 = 0 at fixed
  have sum := b.tot
  rw [Fin.sum_univ_three, fixed, add_zero] at sum
  have trsum := congrArg F.tr sum
  rw [map_add, tp] at trsum
  have r := double_rank F (H.y_sa (hX 2).1) (b.proj 0) (b.proj 1)
    (b.sep 0 1 (by decide)) (b.killY 0) (b.killY 1)
  have yp : Y * p = Y := by simpa only [star_mul, hp.sa, hy] using congrArg star py
  rw [sum, cy, comp, py, yp] at r
  have lower := F.rk_mul_left Y Y
  rw [sq, F.rk_proj hp, tp] at lower
  have bound := rectangle_bound F (Y := Y) (b.proj 0) (b.proj 1)
  obtain ⟨l, r'⟩ := le_min_iff.mp bound
  constructor <;> linarith

end Obstruction

/-- L04 汇总。第一项给出任意指定全迹的可行性判据。
标准五等块无需另加秩条件。最后一项的 Paired 构造仍为显式前提。 -/
theorem result :
    (∀ {X A : Fin 3 → M} {p q w : M}, SymInput F.tr X → Chart X p q w → Side X p A →
      ∀ t₀ t₁ : ℝ, t₀ + t₁ = F.tr (A 0) + F.tr (A 1) →
        ((∃ B, Side X p B ∧ B 2 = A 2 ∧ F.tr (B 0) = t₀ ∧ F.tr (B 1) = t₁) ↔
          F.rk (A 1 * comp p (X 2) * A 0) ≤ min t₀ t₁)) ∧
    (∀ {X A : Fin 3 → M} {p q w : M}, SymInput F.tr X → Chart X p q w → Side X p A →
      F.tr (A 2) = 1 / 10 → ∃ B, Side X p B ∧ SideMass5 F.tr B ∧ B 2 = A 2) ∧
    (∀ X, SymInput F.tr X → Paired F.tr X → ChartFive F.tr X) ∧
    (∀ X, SymInput F.tr X → Paired F.tr X → EqualZero F.tr X 5) ∧
    ((∀ X, SymInput F.tr X → Paired F.tr X) → Target F.tr 5) :=
  ⟨fun hX H a => balance_two_keep_third_iff F hX H a,
    fun hX H a => keep_third_factor F hX H a,
    fun _ => chartFive_of_paired F,
    fun _ => equalZero_five_of_paired F,
    target_five_of_paired F⟩

end Compression.Work.L04
