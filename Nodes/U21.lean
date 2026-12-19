import Approved
import Nodes.U16
import Nodes.U17
import Nodes.U20

/-! U21 · 等质量两行的实际小秩匹配（上册第 35、43 页）。
谱尾与秩均按全迹计算。部分等距从 Y 所在的 q 行映到 X 所在的 p 行。 -/
open Compression Compression.Book Compression.Library MeasureTheory
namespace Compression.Work.U21
open U16
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {p q X Y h X₀ Y₀ : M} {B d₁ d₂ c ζ γ : ℝ} {D : ℕ}

def tailDiffPos (p X q Y : M) : ℝ := ⨆ t : ℝ, openTail F p X t - openTail F q Y t
def tailDiffNeg (p X q Y : M) : ℝ := ⨆ t : ℝ, openTail F q Y t - openTail F p X t

theorem tailDiffPos_symm (p X q Y : M) :
    tailDiffNeg F p X q Y = tailDiffPos F q Y p X := rfl

theorem tailDiffPos_le_of_forall (_hB : 0 ≤ B)
    (bound : ∀ t, openTail F p X t - openTail F q Y t ≤ B) :
    tailDiffPos F p X q Y ≤ B := ciSup_le bound

theorem tailDiffNeg_le_of_forall (hB : 0 ≤ B)
    (bound : ∀ t, openTail F q Y t - openTail F p X t ≤ B) :
    tailDiffNeg F p X q Y ≤ B := tailDiffPos_le_of_forall F hB bound

omit [WStarAlgebra M] in
private theorem validChi (X : M) {S : Set ℝ} (hs : MeasurableSet S) :
    ValidBorel X (chi S) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun s _ => ?_⟩
  unfold chi
  split <;> simp

private theorem tail_zero (p : M) (hx : star X = X) {t : ℝ} (ht : ‖X‖ < t) :
    openTail F p X t = 0 := by
  have hz : ValidBorel X (fun _ => (0 : ℂ)) :=
    ⟨measurable_const, 0, fun _ _ => norm_zero.le⟩
  have eq := F.borel.agree hx (validChi X (measurableSet_Ioi (a := t))) hz (by
    intro s hs
    have hst := ((le_abs_self s).trans hs).trans ht.le
    simp [chi, not_lt.mpr hst])
  simp [openTail, openTailProj, II1.fcCorner, comp, II1.fc, eq, F.borel.scalar hx]

private theorem common_zero (p q : M) (hx : star X = X) (hy : star Y = Y) :
    ∃ t, openTail F p X t = 0 ∧ openTail F q Y t = 0 := by
  obtain ⟨t, ht⟩ := exists_gt (max ‖X‖ ‖Y‖)
  exact ⟨t, tail_zero F p hx ((le_max_left _ _).trans_lt ht),
    tail_zero F q hy ((le_max_right _ _).trans_lt ht)⟩

section Tails
variable (hp : Projection p) (hq : Projection q) (cx : InCorner p X) (hx : star X = X)
  (cy : InCorner q Y) (hy : star Y = Y)
include hp hq cx hx cy hy

theorem tailDiffPos_bddAbove :
    BddAbove (Set.range fun t => openTail F p X t - openTail F q Y t) := by
  refine ⟨F.tr p, ?_⟩
  rintro _ ⟨t, rfl⟩
  have px := U05.spectral_piece F hp cx hx (measurableSet_Ioi (a := t))
  have py := U05.spectral_piece F hq cy hy (measurableSet_Ioi (a := t))
  exact (sub_le_self _ (F.traceFacts.nonneg py.proj)).trans (F.piece_trace px hp)

theorem tailDiffNeg_bddAbove :
    BddAbove (Set.range fun t => openTail F q Y t - openTail F p X t) :=
  tailDiffPos_bddAbove F hq hp cy hy cx hx

private theorem sub_le_posTail (t : ℝ) :
    openTail F p X t - openTail F q Y t ≤ tailDiffPos F p X q Y :=
  le_ciSup (tailDiffPos_bddAbove F hp hq cx hx cy hy) t

theorem tailDiffPos_nonneg : 0 ≤ tailDiffPos F p X q Y := by
  obtain ⟨t, tx, ty⟩ := common_zero F p q hx hy
  simpa only [tx, ty, sub_zero] using sub_le_posTail F hp hq cx hx cy hy t

theorem tailDiffNeg_nonneg : 0 ≤ tailDiffNeg F p X q Y :=
  tailDiffPos_nonneg F hq hp cy hy cx hx

end Tails

/-! ### 有限等迹对角表的开上尾 -/

/-- 标量算子的二阶中心矩为零，故其谱测度集中在该标量上。 -/
private theorem scalar_ae (a : ℝ) :
    ∀ᵐ s ∂F.borel.μ (a • (1 : M)), s = a := by
  let Z := a • (1 : M)
  have hz : star Z = Z := by simp [Z, star_smul]
  let f := fun s : ℝ => (s : ℂ) + -(a : ℂ)
  have idv : ValidBorel Z (fun s => (s : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖Z‖, fun s hs => by simpa using hs⟩
  have cv : ValidBorel Z (fun _ => -(a : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  have bd (s : ℝ) (hs : |s| ≤ ‖Z‖) : ‖f s‖ ≤ ‖Z‖ + |a| := by
    refine (norm_add_le _ _).trans ?_
    simpa using hs
  have fv : ValidBorel Z f := ⟨idv.1.add cv.1, _, bd⟩
  have sqv : ValidBorel Z (fun s => f s * f s) := by
    refine ⟨fv.1.mul fv.1, (‖Z‖ + |a|)^2, fun s hs => ?_⟩
    rw [norm_mul, ← sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (bd s hs) 2
  have zero : F.borel.val Z f = 0 := by
    unfold f
    rw [F.borel.sum hz idv cv, F.borel.coord hz, F.borel.scalar hz, neg_smul,
      Complex.coe_smul, add_neg_cancel]
  obtain ⟨hi, he⟩ := F.borel.trace hz sqv
  rw [F.borel.prod hz fv fv, zero, zero_mul, map_zero] at he
  have hr : (fun s => RCLike.re (f s * f s)) = fun s => (s - a)^2 := by
    funext s
    change (f s * f s).re = _
    simp [f, pow_two, sub_eq_add_neg]
  have hi' := hi.re
  have he' := integral_re hi
  rw [hr] at hi'
  rw [hr, ← he, map_zero] at he'
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg (s - a)) hi').mp he']
    with s hs
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hs)

private theorem scalar_cut (a t : ℝ) :
    F.spectral (a • (1 : M)) (Set.Ioi t) = if t < a then 1 else 0 := by
  let Z := a • (1 : M)
  have hz : star Z = Z := by simp [Z, star_smul]
  haveI := F.borel.prob hz
  have pr := F.spectral_proj hz (measurableSet_Ioi (a := t))
  have tr := F.spectral_mass hz (measurableSet_Ioi (a := t))
  split
  · next lt =>
    apply F.piece_eq ⟨pr, mul_one _, one_mul _⟩ ⟨one_mul _, star_one _⟩
    have eq : Set.Ioi t =ᵐ[F.borel.μ Z] Set.univ := by
      filter_upwards [scalar_ae F a] with s hs
      change (s ∈ Set.Ioi t) = (s ∈ (Set.univ : Set ℝ))
      simp [hs, lt]
    rw [tr, measureReal_def, measure_congr eq, measure_univ, ENNReal.toReal_one, F.traceFacts.one]
  · next le =>
    apply F.proj_zero pr
    have eq : Set.Ioi t =ᵐ[F.borel.μ Z] (∅ : Set ℝ) := by
      filter_upwards [scalar_ae F a] with s hs
      change (s ∈ Set.Ioi t) = (s ∈ (∅ : Set ℝ))
      simp [hs, le]
    rw [tr, measureReal_def, measure_congr eq, measure_empty, ENNReal.toReal_zero]


omit [WStarAlgebra M] in
private theorem diag_properties {r : Fin D → M} {mu : Fin D → ℝ}
    (hr : OrthogonalFamily r) (sr : ∑ i, r i = h) (diag : X₀ = ∑ i, mu i • r i) :
    InCorner h X₀ ∧ star X₀ = X₀ ∧ ∀ i, Piece (r i) h := by
  have sub (i) : Piece (r i) h := by
    rw [← sr]
    exact (U09.finite_orthogonal_sum hr Finset.univ).2 i (Finset.mem_univ _)
  refine ⟨⟨?_, ?_⟩, ?_, sub⟩
  · simp only [diag, Finset.mul_sum, mul_smul_comm, fun i => (sub i).left]
  · simp only [diag, Finset.sum_mul, smul_mul_assoc, fun i => (sub i).right]
  · simp only [diag, star_sum, star_smul, star_trivial, fun i => (hr.proj i).sa]

/-- 无需排序或正质量。等于阈值的行不计入开上尾。 -/
theorem openTail_equalRows {q : Fin D → M} {mu : Fin D → ℝ} {a : ℝ}
    (hq : OrthogonalFamily q) (sq : ∑ i, q i = h) (mass : ∀ i, F.tr (q i) = a)
    (diag : X₀ = ∑ i, mu i • q i) (t : ℝ) :
    openTail F h X₀ t = ((Finset.univ.filter fun i : Fin D => t < mu i).card : ℝ) * a := by
  obtain ⟨_, hx, sub⟩ := diag_properties hq sq diag
  have hh : Projection h := sq ▸ (U09.finite_orthogonal_sum hq Finset.univ).1
  have row (i : Fin D) :
      openTailProj F h X₀ t * q i = if t < mu i then q i else 0 := by
    have act : X₀ * q i = q i * (mu i • (1 : M)) := by
      rw [diag, Finset.sum_mul, Fintype.sum_eq_single i]
      · rw [smul_mul_assoc, (hq.proj i).sq, mul_smul_comm, mul_one]
      · intro j ji
        rw [smul_mul_assoc, hq.sep _ _ ji, smul_zero]
    have hs : star (mu i • (1 : M)) = mu i • (1 : M) := by simp [star_smul]
    have eq : F.spectral X₀ (Set.Ioi t) * q i =
        q i * F.spectral (mu i • (1 : M)) (Set.Ioi t) :=
      F.borel.intertwine hx hs act (validChi _ measurableSet_Ioi) (validChi _ measurableSet_Ioi)
    change h * F.spectral X₀ (Set.Ioi t) * h * q i = _
    rw [mul_assoc, (sub i).left, mul_assoc, eq, scalar_cut]
    split <;> simp [(sub i).left]
  have sum : openTailProj F h X₀ t = ∑ i ∈ Finset.univ.filter (fun i => t < mu i), q i := by
    calc
      _ = openTailProj F h X₀ t * h := (U05.fcCorner_mem F hh X₀ _).2.symm
      _ = _ := by rw [← sq, Finset.mul_sum, Finset.sum_filter, sq]; simp only [row]
  rw [openTail, sum, map_sum]
  simp only [mass, Finset.sum_const, nsmul_eq_mul]


/-! ### 统一分母与两向误差 -/

private theorem approx_tail {r : Fin D → M} {mu : Fin D → ℝ} {a : ℝ}
    (hp : Projection p) (cx : InCorner p X) (hx : star X = X)
    (hr : OrthogonalFamily r) (sr : ∑ i, r i = p) (mass : ∀ i, F.tr (r i) = a)
    (diag : X₀ = ∑ i, mu i • r i) (loss : F.rk (X - X₀) < γ) (t : ℝ) :
    |openTail F p X t - (U17.tailCount mu t : ℝ) * a| < γ := by
  obtain ⟨cx₀, hx₀, _⟩ := diag_properties hr sr diag
  have b := (abs_openTail_sub_le F hp cx cx₀ hx hx₀ t).trans_lt loss
  rw [openTail_equalRows F hr sr mass diag] at b
  exact b

/-- 在达到最大值的阈值估计。自然数减法截断为零的情形单列。 -/
private theorem count_bound {u v : Fin D → ℝ} {a d : ℝ}
    (hg : 0 < γ) (hd : 0 ≤ d)
    (bound : ∀ t, openTail F p X t - openTail F q Y t ≤ d)
    (tx : ∀ t, |openTail F p X t - (U17.tailCount u t : ℝ) * a| < γ)
    (ty : ∀ t, |openTail F q Y t - (U17.tailCount v t : ℝ) * a| < γ) :
    (U17.maxTailDiff u v : ℝ) * a < d + 2 * γ := by
  obtain ⟨t, ht⟩ := U17.maxTailDiff_attained u v
  rw [← ht]
  rcases le_total (U17.tailCount v t) (U17.tailCount u t) with h | h
  · rw [Nat.cast_sub h, sub_mul]
    linarith only [(abs_lt.mp (tx t)).1, (abs_lt.mp (ty t)).2, bound t]
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul]
    positivity

private theorem match_approx (hp : Projection p) (hq : Projection q) (he : F.tr p = F.tr q)
    (cx : InCorner p X) (hx : star X = X) (cy : InCorner q Y) (hy : star Y = Y)
    (hg : 0 < γ) (ax : U20.EqualRowApprox F p X γ X₀ D)
    (ay : U20.EqualRowApprox F q Y γ Y₀ D) :
    ∃ V, EquivBy q p V ∧ F.rk (X₀ - V * Y₀ * star V) <
      (tailDiffPos F p X q Y + 2 * γ) + (tailDiffNeg F p X q Y + 2 * γ) := by
  obtain ⟨_, lx, r, u, e, vX, hr, sr, tr, hu, dx, fx, te, _⟩ := ax
  obtain ⟨_, ly, s, v, _, vY, hs, ss, ts, hv, dy, _⟩ := ay
  -- 两个列组的源投影未必相同。以 X 组的 e 为共同源让 rows_match 选列。
  rw [← he] at ts
  have tx := approx_tail F hp cx hx hr sr tr dx lx
  have ty := approx_tail F hq cy hy hs ss ts dy ly
  have pos := count_bound F hg (tailDiffPos_nonneg F hp hq cx hx cy hy)
    (sub_le_posTail F hp hq cx hx cy hy) tx ty
  have neg := count_bound F hg (tailDiffNeg_nonneg F hp hq cx hx cy hy)
    (sub_le_posTail F hq hp cy hy cx hx) ty tx
  obtain ⟨V, hvp, rank⟩ := U17.rows_match F fx.proj hr hs
    (fun i => (tr i).trans te.symm) (fun i => (ts i).trans te.symm) hu hv
    (U17.maxTailDiff_le.mp le_rfl) (U17.maxTailDiff_le.mp le_rfl)
  rw [ss, sr] at hvp
  rw [← dx, ← dy, Nat.cast_add, add_mul, te] at rank
  exact ⟨V, hvp, rank.trans_lt (add_lt_add pos neg)⟩

private theorem rank_triangle (X X₀ Y Y₀ V : M) :
    F.rk (X - V * Y * star V) ≤
      F.rk (X - X₀) + F.rk (X₀ - V * Y₀ * star V) + F.rk (Y - Y₀) := by
  have split : X - V * Y * star V =
      (X - X₀) + (X₀ - V * Y₀ * star V) + V * (Y₀ - Y) * star V := by
    rw [mul_sub, sub_mul, sub_add_sub_cancel, sub_add_sub_cancel]
  have swap : F.rk (Y₀ - Y) ≤ F.rk (Y - Y₀) := by
    simpa only [neg_mul, one_mul, neg_sub] using F.rk_mul_right (-1) (Y - Y₀)
  rw [split]
  exact (F.rk_add _ _).trans (add_le_add (F.rk_add _ _)
    ((F.rk_mul_left _ _).trans ((F.rk_mul_right _ _).trans swap)))

/-- 从 q 到 p 的实际部分等距。两次近似和两向谱尾比较共用严格预算 6γ。 -/
theorem rank_match (hp : Projection p) (hq : Projection q) (he : F.tr p = F.tr q)
    (cx : InCorner p X) (hx : star X = X) (cy : InCorner q Y) (hy : star Y = Y)
    (hz : 0 < ζ) :
    ∃ V, EquivBy q p V ∧ F.rk (X - V * Y * star V) <
      tailDiffPos F p X q Y + tailDiffNeg F p X q Y + ζ := by
  rcases (F.traceFacts.nonneg hp).eq_or_lt with zero | pos
  · have p0 := F.proj_zero hp zero.symm
    have q0 := F.proj_zero hq (he.symm.trans zero.symm)
    have x0 : X = 0 := by rw [← cx.1, p0, zero_mul]
    have y0 : Y = 0 := by rw [← cy.1, q0, zero_mul]
    refine ⟨0, by constructor <;> simp [p0, q0], ?_⟩
    have loss : F.rk (X - (0 : M) * Y * star 0) = 0 := by
      simp [x0, y0, F.rk_proj (show Projection (0 : M) from ⟨zero_mul _, star_zero _⟩)]
    rw [loss]
    exact add_pos_of_nonneg_of_pos (add_nonneg (tailDiffPos_nonneg F hp hq cx hx cy hy)
      (tailDiffNeg_nonneg F hp hq cx hx cy hy)) hz
  · let γ := ζ / 6
    have hg : 0 < γ := div_pos hz (by norm_num)
    obtain ⟨X₀, D₁, ax⟩ := U20.rational_approx F hp cx hx hg
    obtain ⟨Y₀, D₂, ay⟩ := U20.rational_approx F hq cy hy hg
    have ex := (ax.multiple ay.1).equalRows
    have ey := (ay.multiple ax.1).equalRows
    rw [Nat.mul_comm D₂ D₁] at ey
    obtain ⟨V, hv, b⟩ := match_approx F hp hq he cx hx cy hy hg ex ey
    refine ⟨V, hv, (rank_triangle F X X₀ Y Y₀ V).trans_lt ?_⟩
    linarith only [ax.2.1, b, ay.2.1, show 6 * γ = ζ by unfold γ; ring]


/-- 已知逐点上界时无需计算两个上确界。 -/
theorem rank_match_of_bound (hp : Projection p) (hq : Projection q) (he : F.tr p = F.tr q)
    (cx : InCorner p X) (hx : star X = X) (cy : InCorner q Y) (hy : star Y = Y)
    (h₁ : 0 ≤ d₁) (h₂ : 0 ≤ d₂)
    (b₁ : ∀ t, openTail F p X t - openTail F q Y t ≤ d₁)
    (b₂ : ∀ t, openTail F q Y t - openTail F p X t ≤ d₂) (hz : 0 < ζ) :
    ∃ V, EquivBy q p V ∧ F.rk (X - V * Y * star V) < d₁ + d₂ + ζ := by
  obtain ⟨V, hv, rank⟩ := rank_match F hp hq he cx hx cy hy hz
  exact ⟨V, hv, rank.trans_le (add_le_add (add_le_add
    (tailDiffPos_le_of_forall F h₁ b₁) (tailDiffNeg_le_of_forall F h₂ b₂)) le_rfl)⟩

/-- 任意正倍数的迹与秩，取 c = 2 即半角尺度。上界的非负性自动成立。 -/
theorem rank_match_scaled (hp : Projection p) (hq : Projection q) (he : F.tr p = F.tr q)
    (cx : InCorner p X) (hx : star X = X) (cy : InCorner q Y) (hy : star Y = Y)
    (hc : 0 < c)
    (b₁ : ∀ t, c * openTail F p X t - c * openTail F q Y t ≤ d₁)
    (b₂ : ∀ t, c * openTail F q Y t - c * openTail F p X t ≤ d₂) (hz : 0 < ζ) :
    ∃ V, EquivBy q p V ∧ c * F.rk (X - V * Y * star V) < d₁ + d₂ + ζ := by
  obtain ⟨t, tx, ty⟩ := common_zero F p q hx hy
  have h₁ : 0 ≤ d₁ := by simpa [tx, ty] using b₁ t
  have h₂ : 0 ≤ d₂ := by simpa [tx, ty] using b₂ t
  obtain ⟨V, hv, rank⟩ := rank_match_of_bound F hp hq he cx hx cy hy
    (div_nonneg h₁ hc.le) (div_nonneg h₂ hc.le)
    (fun s => (le_div_iff₀' hc).mpr (by rw [mul_sub]; exact b₁ s))
    (fun s => (le_div_iff₀' hc).mpr (by rw [mul_sub]; exact b₂ s)) (div_pos hz hc)
  rw [← add_div, ← add_div, lt_div_iff₀' hc] at rank
  exact ⟨V, hv, rank⟩

theorem rank_match_same_corner (hp : Projection p)
    (cx : InCorner p X) (hx : star X = X) (cy : InCorner p Y) (hy : star Y = Y)
    (hz : 0 < ζ) :
    ∃ V, InCorner p V ∧ star V * V = p ∧ V * star V = p ∧
      F.rk (X - V * Y * star V) < tailDiffPos F p X p Y + tailDiffNeg F p X p Y + ζ := by
  obtain ⟨V, hv, rank⟩ := rank_match F hp hp rfl cx hx cy hy hz
  exact ⟨V, ⟨hv.onDst, hv.onSrc⟩, hv.initial, hv.final, rank⟩

/-- 上册第 35 页的匹配结论及供 U34、L11 使用的版本。 -/
theorem result :
    (∀ {p q X Y : M}, Projection p → Projection q → InCorner p X → star X = X →
      InCorner q Y → star Y = Y →
      0 ≤ tailDiffPos F p X q Y ∧ 0 ≤ tailDiffNeg F p X q Y ∧
      (F.tr p = F.tr q → ∀ {ζ : ℝ}, 0 < ζ →
        (∃ V, EquivBy q p V ∧ F.rk (X - V * Y * star V) <
          tailDiffPos F p X q Y + tailDiffNeg F p X q Y + ζ) ∧
        (∀ {d₁ d₂ : ℝ}, 0 ≤ d₁ → 0 ≤ d₂ →
          (∀ t, openTail F p X t - openTail F q Y t ≤ d₁) →
          (∀ t, openTail F q Y t - openTail F p X t ≤ d₂) →
          ∃ V, EquivBy q p V ∧ F.rk (X - V * Y * star V) < d₁ + d₂ + ζ) ∧
        (∀ {c d₁ d₂ : ℝ}, 0 < c →
          (∀ t, c * openTail F p X t - c * openTail F q Y t ≤ d₁) →
          (∀ t, c * openTail F q Y t - c * openTail F p X t ≤ d₂) →
          ∃ V, EquivBy q p V ∧ c * F.rk (X - V * Y * star V) < d₁ + d₂ + ζ))) ∧
    (∀ {p X Y : M}, Projection p → InCorner p X → star X = X →
      InCorner p Y → star Y = Y → ∀ {ζ : ℝ}, 0 < ζ →
      ∃ V, InCorner p V ∧ star V * V = p ∧ V * star V = p ∧
        F.rk (X - V * Y * star V) < tailDiffPos F p X p Y + tailDiffNeg F p X p Y + ζ) := by
  constructor
  · intro p q X Y hp hq cx hx cy hy
    refine ⟨tailDiffPos_nonneg F hp hq cx hx cy hy, tailDiffNeg_nonneg F hp hq cx hx cy hy, ?_⟩
    intro he ζ hz
    refine ⟨rank_match F hp hq he cx hx cy hy hz, ?_, ?_⟩
    · intro d₁ d₂ h₁ h₂ b₁ b₂
      exact rank_match_of_bound F hp hq he cx hx cy hy h₁ h₂ b₁ b₂ hz
    · intro c d₁ d₂ hc b₁ b₂
      exact rank_match_scaled F hp hq he cx hx cy hy hc b₁ b₂ hz
  · intro p X Y hp cx hx cy hy ζ hz
    exact rank_match_same_corner F hp cx hx cy hy hz

end
end Compression.Work.U21
