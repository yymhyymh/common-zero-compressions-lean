import Approved

/-! U05  角单位、迹和谱的延拓（上册第 12 页）。

角嵌入始终是到 M 的包含映射。外部单位 1 与内部单位 p 分开处理。
切迹直接用 U04 所用的 II1.cuts，谱投影只用共享的 BorelModel。
-/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U05
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] {p q x y v z : M}

/-- 双边支撑等价于在压缩映射的像中。 -/
theorem corner_iff (hp : Projection p) :
    InCorner p x ↔ ∃ a : M, x = comp p a := by
  constructor
  · intro h
    exact ⟨x, by rw [comp, h.1, h.2]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨by rw [comp, ← mul_assoc, ← mul_assoc, hp.sq],
      by rw [comp, mul_assoc, hp.sq]⟩

/-- 允许角的单位与环境单位不同。 -/
def corner (hp : Projection p) : NonUnitalStarSubalgebra ℂ M where
  carrier := {a | InCorner p a}
  zero_mem' := ⟨mul_zero _, zero_mul _⟩
  add_mem' := fun {a b} ha hb =>
    ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
  mul_mem' := fun {a b} ha hb =>
    ⟨by rw [← mul_assoc, ha.1], by rw [mul_assoc, hb.2]⟩
  smul_mem' := fun c a ha =>
    ⟨by rw [mul_smul_comm, ha.1], by rw [smul_mul_assoc, ha.2]⟩
  star_mem' := by
    intro a ha
    constructor
    · simpa only [star_mul, hp.sa] using congrArg star ha.2
    · simpa only [star_mul, hp.sa] using congrArg star ha.1

@[simp] theorem mem_corner (hp : Projection p) : x ∈ corner hp ↔ InCorner p x := Iff.rfl

theorem corner_closed (hp : Projection p) : IsClosed (corner hp : Set M) := by
  change IsClosed {a | p*a = a ∧ a*p = a}
  rw [Set.setOf_and]
  exact (isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
    (isClosed_eq (continuous_id.mul continuous_const) continuous_id)

theorem corner_unit (hp : Projection p) :
    p ∈ corner hp ∧ ∀ a ∈ corner hp, p*a = a ∧ a*p = a :=
  ⟨⟨hp.sq, hp.sq⟩, fun _ h => h⟩

/-- 支撑比较给出的部分等距无需再压缩。 -/
theorem equiv_inCorner {a b : M} (ha : Piece a p) (hb : Piece b p)
    (hv : EquivBy a b v) : InCorner p v := by
  constructor
  · calc
      p*v = p*(b*v) := by rw [hv.onDst]
      _ = v := by rw [← mul_assoc, hb.left, hv.onDst]
  · calc
      v*p = (v*a)*p := by rw [hv.onSrc]
      _ = v := by rw [mul_assoc, ha.right, hv.onSrc]

/-- 也可直接传入初、终支撑。 -/
theorem partial_isometry_inCorner (ha : Piece (star v*v) p) (hb : Piece (v*star v) p) :
    InCorner p v := by
  have fix : v*(star v*v) = v := by
    apply sub_eq_zero.mp
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    have h : star v * (v*(star v*v) - v) = 0 := by
      rw [mul_sub, ← mul_assoc, ha.proj.sq, sub_self]
    rw [star_sub, star_mul, sub_mul, mul_assoc, h, mul_zero, sub_zero]
  exact equiv_inCorner ha hb ⟨rfl, rfl, fix, (mul_assoc _ _ _).trans fix⟩

/-- 角内的自然数幂，包括局部常数项。 -/
def cornerPow (p x : M) : ℕ → M
  | 0 => p
  | n+1 => cornerPow p x n * x

@[simp] theorem cornerPow_zero (p x : M) : cornerPow p x 0 = p := rfl
theorem cornerPow_succ (p x : M) (n : ℕ) :
    cornerPow p x (n+1) = cornerPow p x n * x := rfl

theorem cornerPow_mem (hp : Projection p) (hc : InCorner p x) (n : ℕ) :
    InCorner p (cornerPow p x n) := by
  induction n with
  | zero => exact ⟨hp.sq, hp.sq⟩
  | succ n ih =>
    rw [cornerPow_succ]
    exact ⟨by rw [← mul_assoc, ih.1], by rw [mul_assoc, hc.2]⟩

theorem cornerPow_eq (hc : InCorner p x) (n : ℕ) : cornerPow p x (n+1) = x^(n+1) := by
  induction n with
  | zero => simpa [cornerPow_succ] using hc.1
  | succ n ih => rw [cornerPow_succ, ih, pow_succ x (n+1)]

variable [WStarAlgebra M] (F : II1 M)

include F in
theorem corner_diffuse (hq : Piece q p) (hne : q ≠ 0) :
    ∃ e, Piece e q ∧ Piece e p ∧ e ≠ 0 ∧ e ≠ q := by
  obtain ⟨e, he, h0, hq'⟩ := F.diffuse q hq.proj hne
  exact ⟨e, he, he.trans hq, h0, hq'⟩

include F in
theorem corner_finite (hp : Projection p) (hq : Piece q p) (hv : EquivBy p q v) :
    q = p :=
  F.piece_eq hq hp (F.trace_equiv hv).symm

include F in
/-- 两块等正迹子片之间的部分等距排除非平凡中心投影。 -/
theorem central_projection (hp : Projection p) (hz : Piece z p)
    (hcomm : ∀ a, InCorner p a → z*a = a*z) : z = 0 ∨ z = p := by
  by_cases h0 : z = 0
  · exact Or.inl h0
  right
  by_contra hne
  have hd := hz.compl hp
  let t := min (F.tr z) (F.tr (p-z))
  have ht : 0 < t := lt_min (F.proj_pos hz.proj h0)
    (F.proj_pos hd.proj (sub_ne_zero.mpr (Ne.symm hne)))
  obtain ⟨a, ha, ta⟩ := F.cuts hz.proj t ht.le (min_le_left _ _)
  obtain ⟨b, hb, tb⟩ := F.cuts hd.proj t ht.le (min_le_right _ _)
  obtain ⟨w, hw⟩ := F.equivOfTrace ha.proj hb.proj (ta.trans tb.symm)
  have hc := equiv_inCorner (ha.trans hz) (hb.trans hd) hw
  have wr : w*z = w := by
    calc
      w*z = (w*a)*z := by rw [hw.onSrc]
      _ = w := by rw [mul_assoc, ha.right, hw.onSrc]
  have wl : z*w = 0 := by
    have zb : z*b = 0 := by
      calc
        z*b = z*((p-z)*b) := by rw [hb.left]
        _ = 0 := by rw [← mul_assoc, mul_sub, hz.right, hz.proj.sq, sub_self, zero_mul]
    calc
      z*w = z*(b*w) := by rw [hw.onDst]
      _ = 0 := by rw [← mul_assoc, zb, zero_mul]
  have wz : w = 0 := by rw [← wr, ← hcomm w hc, wl]
  exact ht.ne' (by rw [← ta, ← hw.initial, wz, mul_zero, map_zero])


/-! ### 归一角迹 -/

theorem cornerTr_unit (hp : Projection p) (hne : p ≠ 0) : F.cornerTr p p = 1 := by
  rw [F.cornerTr_apply, div_self (F.proj_pos hp hne).ne']

/-- 实线性、循环、伴随不变、正性和忠实性。归一化在 p 处。 -/
theorem corner_trace (hp : Projection p) (hne : p ≠ 0) :
    F.cornerTr p p = 1 ∧
    (∀ a b, F.cornerTr p (a*b) = F.cornerTr p (b*a)) ∧
    (∀ a, F.cornerTr p (star a) = F.cornerTr p a) ∧
    (∀ a, 0 ≤ F.cornerTr p (star a*a)) ∧
    (∀ a, F.cornerTr p (star a*a) = 0 → a = 0) := by
  have ht := F.proj_pos hp hne
  refine ⟨cornerTr_unit F hp hne, ?_, ?_, ?_, ?_⟩
  · intro a b
    rw [F.cornerTr_apply, F.cornerTr_apply, F.traceFacts.cyclic]
  · intro a
    rw [F.cornerTr_apply, F.cornerTr_apply, F.tr_eq_re, F.star_eq, F.tr_eq_re]
    rfl
  · intro a
    rw [F.cornerTr_apply]
    exact div_nonneg (F.positive a) ht.le
  · intro a ha
    rw [F.cornerTr_apply, div_eq_zero_iff] at ha
    exact F.faithful a (ha.resolve_right ht.ne')

/-- 对任意非空有向投影族成立，特别适用于 p 下的族。
若 S 的每项都在 p 下，则由 hs.least 得上确界仍在 p 下。 -/
theorem cornerTr_normal (hp : Projection p) (hne : p ≠ 0) {S : Set M} (hS : S.Nonempty)
    (hd : ∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, Piece a c ∧ Piece b c) (hs : ProjSup S q) :
    IsLUB (F.cornerTr p '' S) (F.cornerTr p q) := by
  have ht := F.proj_pos hp hne
  have h : IsLUB (F.tr '' S) (F.tr q) := F.normal S q hS hd hs
  constructor
  · rintro _ ⟨a, ha, rfl⟩
    rw [F.cornerTr_apply, F.cornerTr_apply, div_le_div_iff_of_pos_right ht]
    exact h.1 ⟨a, ha, rfl⟩
  · intro b hb
    rw [F.cornerTr_apply, div_le_iff₀ ht]
    apply h.2
    rintro _ ⟨a, ha, rfl⟩
    have ha' : F.cornerTr p a ≤ b := hb ⟨a, ha, rfl⟩
    rwa [F.cornerTr_apply, div_le_iff₀ ht] at ha'

theorem half_trace (ht : F.tr p = 1/2) (a : M) : F.cornerTr p a = 2 * F.tr a := by
  rw [F.cornerTr_apply, ht]
  ring

/-- 在半角中选取非零行。r 表示半角质量，行内再除以 r。 -/
theorem row_trace (ht : F.tr p = 1/2) (he : Piece q p) (hne : q ≠ 0)
    {r : ℝ} (hr : F.cornerTr p q = r) :
    0 < r ∧ F.tr q = r/2 ∧ F.cornerTr q q = 1 ∧
      ∀ a, F.cornerTr q a = F.cornerTr p a / r := by
  rw [half_trace F ht] at hr
  have e : F.tr q = r/2 := by linarith
  refine ⟨by linarith [F.proj_pos he.proj hne], e, cornerTr_unit F he.proj hne, ?_⟩
  intro a
  rw [half_trace F ht, F.cornerTr_apply, e, div_div_eq_mul_div]
  ring

/-! ### 角内函数演算和零谱点 -/

variable {f g : ℝ → ℂ}

theorem fcCorner_mem (hp : Projection p) (x : M) (f : ℝ → ℂ) :
    InCorner p (F.fcCorner p x f) :=
  (corner_iff hp).mpr ⟨F.fc x f, rfl⟩

theorem fc_extension (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    (hf : ValidBorel x f) :
    InCorner p (F.fcCorner p x f) ∧ F.fc x f = F.fcCorner p x f + f 0 • (1-p) :=
  ⟨fcCorner_mem F hp x f, F.fc_corner hp hc hx hf⟩

/-- 非零常数项在真角中必定改变全空间的值。 -/
theorem fc_nonzero (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    (hf : ValidBorel x f) (h0 : f 0 ≠ 0) :
    F.fc x f = F.fcCorner p x f + f 0 • (1-p) ∧
      (F.fc x f = F.fcCorner p x f ↔ p = 1) := by
  have h := F.fc_corner hp hc hx hf
  refine ⟨h, ?_⟩
  rw [h, add_eq_left, smul_eq_zero, or_iff_right h0, sub_eq_zero, eq_comm]

theorem fc_one (x : M) (f : ℝ → ℂ) :
    F.fcCorner 1 x f = F.fc x f ∧ f 0 • ((1:M)-1) = 0 := by
  simp [II1.fcCorner, comp]

theorem fcCorner_const (hp : Projection p) (hx : star x = x) (c : ℂ) :
    F.fcCorner p x (fun _ => c) = c • p := by
  rw [II1.fcCorner, comp, II1.fc, F.borel.scalar hx, mul_smul_comm, mul_one,
    smul_mul_assoc, hp.sq]

theorem fcCorner_mul (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    (hf : ValidBorel x f) (hg : ValidBorel x g) :
    F.fcCorner p x (fun t => f t * g t) = F.fcCorner p x f * F.fcCorner p x g := by
  have comm : F.borel.val x f * p = p * F.borel.val x f :=
    F.fc_commute hx (hc.2.trans hc.1.symm) hf
  unfold II1.fcCorner comp II1.fc
  have e : p * F.borel.val x f * p = p * F.borel.val x f := by
    rw [mul_assoc, comm, ← mul_assoc, hp.sq]
  rw [F.borel.prod hx hf hg]
  simp only [← mul_assoc, e]

omit [WStarAlgebra M] in
private theorem validPow (x : M) (n : ℕ) : ValidBorel x (fun t => (t : ℂ)^n) := by
  refine ⟨Complex.measurable_ofReal.pow_const n, ‖x‖^n, fun t ht => ?_⟩
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) ht n

theorem fcCorner_pow (hp : Projection p) (hc : InCorner p x) (hx : star x = x) (n : ℕ) :
    F.fcCorner p x (fun t => (t : ℂ)^n) = cornerPow p x n := by
  induction n with
  | zero => simp only [pow_zero, fcCorner_const F hp hx, one_smul, cornerPow_zero]
  | succ n ih =>
    have h : ValidBorel x (fun t => (t:ℂ)) :=
      ⟨Complex.measurable_ofReal, ‖x‖, fun t ht => by simpa using ht⟩
    simp only [pow_succ]
    rw [fcCorner_mul F hp hc hx (validPow x n) h, ih, cornerPow_succ,
      II1.fcCorner, comp, II1.fc, F.borel.coord hx, hc.1, hc.2]


omit [WStarAlgebra M] in
private theorem validChi (x : M) {S : Set ℝ} (hS : MeasurableSet S) :
    ValidBorel x (chi S) := by
  classical
  refine ⟨Measurable.ite hS measurable_const measurable_const, 1, fun t _ => ?_⟩
  simp only [chi]
  split <;> simp

theorem spectral_piece (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    {S : Set ℝ} (hS : MeasurableSet S) : Piece (F.fcCorner p x (chi S)) p := by
  have h := fcCorner_mem F hp x (chi S)
  have hv := validChi x hS
  refine ⟨⟨?_, ?_⟩, h.2, h.1⟩
  · rw [← fcCorner_mul F hp hc hx hv hv]
    have e : (fun t => chi S t * chi S t) = chi S := by
      funext t
      simp only [chi]
      split <;> simp
    rw [e]
  · change star (p * F.spectral x S * p) = p * F.spectral x S * p
    rw [star_mul, star_mul, hp.sa, (F.spectral_proj hx hS).sa, mul_assoc]

/-- 角内核须从全谱的零原子减去整个补角。 -/
theorem kernel_eq (hp : Projection p) (hc : InCorner p x) (hx : star x = x) :
    F.fcCorner p x (chi {0}) = F.spectral x {0} - (1-p) := by
  have h := F.fc_corner hp hc hx (validChi x (measurableSet_singleton (0:ℝ)))
  rw [show chi {0} 0 = 1 by simp [chi], one_smul] at h
  exact (eq_sub_of_add_eq h.symm)

/-- 核投影的最大性也在角的单位下表述。 -/
theorem corner_kernel (hp : Projection p) (hc : InCorner p x) (hx : star x = x) :
    let k := F.fcCorner p x (chi {0})
    Piece k p ∧ x*k = 0 ∧ ∀ a, Piece a p → x*a = 0 → Piece a k := by
  have hs := measurableSet_singleton (0:ℝ)
  have hk := spectral_piece F hp hc hx hs
  have hv := validChi x hs
  have hcoord : ValidBorel x (fun t => (t:ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖x‖, fun t ht => by simpa using ht⟩
  have eq : (fun t : ℝ => (t:ℂ) * chi {0} t) = fun _ => (0:ℂ) := by
    funext t
    by_cases h : t = 0 <;> simp [chi, h]
  refine ⟨hk, ?_, ?_⟩
  · have e := fcCorner_mul F hp hc hx hcoord hv
    rw [eq, fcCorner_const F hp hx, zero_smul] at e
    have cx : F.fcCorner p x (fun t => (t:ℂ)) = x := by
      rw [II1.fcCorner, comp, II1.fc, F.borel.coord hx, hc.1, hc.2]
    rw [cx] at e
    exact e.symm
  · intro a ha hz
    have e : F.fc x (chi {0}) * a = a * F.fc 0 (chi {0}) :=
      F.borel.intertwine hx (star_zero M) (hz.trans (mul_zero a).symm) hv (validChi 0 hs)
    rw [F.fc_zero hv.1, show chi {0} 0 = 1 by simp [chi], one_smul, mul_one] at e
    have l : F.fcCorner p x (chi {0}) * a = a := by
      rw [II1.fcCorner, comp, mul_assoc, ha.left, mul_assoc, e, ha.left]
    exact ⟨ha.proj, by simpa only [star_mul, ha.proj.sa, hk.proj.sa] using congrArg star l, l⟩


/-! ### 从中心投影到整个中心 -/

private theorem pos_tr_zero {a : M} (h : Compression.Library.Pos a) (ht : F.tr a = 0) :
    a = 0 := by
  obtain ⟨b, rfl⟩ := h
  rw [F.faithful b ht, mul_zero]

/-- 正半轴不含零，故其全谱投影本身就落在角内。 -/
private theorem positive_cut (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    (hcomm : ∀ a, InCorner p a → x*a = a*x) :
    F.spectral x (Set.Ioi 0) = 0 ∨ F.spectral x (Set.Ioi 0) = p := by
  have hs : MeasurableSet (Set.Ioi (0:ℝ)) := measurableSet_Ioi
  have hv := validChi x hs
  have e := F.fc_corner_zero hp hc hx hv (by simp [chi])
  have he : Piece (F.spectral x (Set.Ioi 0)) p := by
    rw [II1.spectral, e]
    exact spectral_piece F hp hc hx hs
  exact central_projection F hp he fun a ha => F.fc_commute hx (hcomm a ha) hv

/-- 正部 xE 与负部 xE - x 都为正。只用 S01 的乘法、加法与正性。 -/
private theorem parts_pos (hx : star x = x) :
    let a := x * F.spectral x (Set.Ioi 0)
    Compression.Library.Pos a ∧ Compression.Library.Pos (a - x) := by
  have hi := validChi x (show MeasurableSet (Set.Ioi (0:ℝ)) from measurableSet_Ioi)
  have ht : ValidBorel x (fun t => (t:ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖x‖, fun t ht => by simpa using ht⟩
  have hm : ValidBorel x (fun _ => (-1:ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  have hu : ValidBorel x (fun t => (t:ℂ) * chi (Set.Ioi 0) t) := by
    refine ⟨ht.1.mul hi.1, ‖x‖, fun t h => ?_⟩
    by_cases h' : 0 < t
    · simpa [chi, h'] using h
    · simp [chi, h']
  have hn : ValidBorel x (fun t => (-1:ℂ) * (t:ℂ)) := by
    refine ⟨hm.1.mul ht.1, ‖x‖, fun t h => ?_⟩
    simpa using h
  have hd : ValidBorel x (fun t => (t:ℂ) * chi (Set.Ioi 0) t + (-1:ℂ) * (t:ℂ)) := by
    refine ⟨hu.1.add hn.1, ‖x‖, fun t h => ?_⟩
    by_cases h' : 0 < t
    · simp [chi, h']
    · simpa [chi, h'] using h
  have pos := F.borel.pos hx hu (by
    intro t _
    by_cases h : 0 < t
    · simp [chi, h, h.le]
    · simp [chi, h])
  have neg := F.borel.pos hx hd (by
    intro t _
    by_cases h : 0 < t
    · simp [chi, h]
    · simp [chi, h, le_of_not_gt h])
  rw [F.borel.prod hx ht hi, F.borel.coord hx] at pos
  rw [F.borel.sum hx hu hn, F.borel.prod hx ht hi, F.borel.prod hx hm ht,
    F.borel.coord hx, F.borel.scalar hx, neg_one_smul, neg_mul, one_mul,
    ← sub_eq_add_neg] at neg
  exact ⟨pos, neg⟩

private theorem central_zero (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    (hcomm : ∀ a, InCorner p a → x*a = a*x) (ht : F.tr x = 0) : x = 0 := by
  obtain ⟨pos, neg⟩ := parts_pos F hx
  rcases positive_cut F hp hc hx hcomm with e | e
  · rw [e, mul_zero, _root_.zero_sub] at neg
    exact neg_eq_zero.mp (pos_tr_zero F neg (by rw [map_neg, ht, neg_zero]))
  · rw [e, hc.2] at pos
    exact pos_tr_zero F pos ht

/-- 标量明确等于归一角迹。 -/
theorem central_selfadjoint (hp : Projection p) (hne : p ≠ 0) (hc : InCorner p z)
    (hz : star z = z) (hcomm : ∀ a, InCorner p a → z*a = a*z) :
    z = F.cornerTr p z • p := by
  apply sub_eq_zero.mp
  apply central_zero F hp
  · constructor
    · rw [mul_sub, hc.1, mul_smul_comm, hp.sq]
    · rw [sub_mul, hc.2, smul_mul_assoc, hp.sq]
  · rw [star_sub, star_smul, hz, hp.sa, star_trivial]
  · intro a ha
    rw [sub_mul, mul_sub, hcomm a ha, smul_mul_assoc, mul_smul_comm, ha.1, ha.2]
  · rw [map_sub, map_smul, smul_eq_mul, F.cornerTr_apply,
      div_mul_cancel₀ _ (F.proj_pos hp hne).ne', sub_self]

include F in
/-- 分别处理实部和虚部，得到复角的中心。 -/
theorem corner_factor (hp : Projection p) (hne : p ≠ 0) (hc : InCorner p z)
    (hcomm : ∀ a, InCorner p a → z*a = a*z) : ∃ c : ℂ, z = c • p := by
  have hs : InCorner p (star z) := star_mem (show z ∈ corner hp from hc)
  have cs (a : M) (ha : InCorner p a) : star z*a = a*star z := by
    have sa : InCorner p (star a) := star_mem (show a ∈ corner hp from ha)
    simpa only [star_mul, star_star] using congrArg star (hcomm _ sa).symm
  have hr : InCorner p (realPart z : M) := by
    rw [realPart_apply_coe]
    constructor
    · rw [mul_smul_comm, mul_add, hc.1, hs.1]
    · rw [smul_mul_assoc, add_mul, hc.2, hs.2]
  have hi : InCorner p (imaginaryPart z : M) := by
    rw [imaginaryPart_apply_coe]
    constructor
    · rw [mul_smul_comm, mul_smul_comm, mul_sub, hc.1, hs.1]
    · rw [smul_mul_assoc, smul_mul_assoc, sub_mul, hc.2, hs.2]
  have r := central_selfadjoint F hp hne hr (realPart z).property (by
    intro a ha
    rw [realPart_apply_coe, smul_mul_assoc, mul_smul_comm, add_mul, mul_add,
      hcomm a ha, cs a ha])
  have i := central_selfadjoint F hp hne hi (imaginaryPart z).property (by
    intro a ha
    rw [imaginaryPart_apply_coe, smul_mul_assoc, smul_mul_assoc, mul_smul_comm,
      mul_smul_comm, sub_mul, mul_sub, hcomm a ha, cs a ha])
  refine ⟨(F.cornerTr p (realPart z) : ℂ) + Complex.I * (F.cornerTr p (imaginaryPart z) : ℂ), ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart z, r, i]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]


/-- U05  非零角的中心、归一化及谱演算的延拓。
第二个等式判别非零常数项，最后一项单列全角。 -/
theorem result (hp : Projection p) (hne : p ≠ 0) :
    (∀ z, InCorner p z → (∀ a, InCorner p a → z*a = a*z) → ∃ c : ℂ, z = c • p) ∧
    F.cornerTr p p = 1 ∧ (∀ a, F.cornerTr p a = F.tr a / F.tr p) ∧
    (∀ x, InCorner p x → star x = x → ∀ f, ValidBorel x f →
      InCorner p (F.fcCorner p x f) ∧
      F.fc x f = F.fcCorner p x f + f 0 • (1-p) ∧
      (f 0 ≠ 0 → (F.fc x f = F.fcCorner p x f ↔ p = 1))) ∧
    (∀ x f, F.fcCorner 1 x f = F.fc x f ∧ f 0 • ((1:M)-1) = 0) := by
  refine ⟨fun _ => corner_factor F hp hne, cornerTr_unit F hp hne, F.cornerTr_apply p,
    ?_, fc_one F⟩
  intro x hc hx f hf
  obtain ⟨hm, he⟩ := fc_extension F hp hc hx hf
  exact ⟨hm, he, fun h0 => (fc_nonzero F hp hc hx hf h0).2⟩

end
end Compression.Work.U05
