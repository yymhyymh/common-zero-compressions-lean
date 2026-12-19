import Approved
import Nodes.U21
import Nodes.U25
import Nodes.U33

/-! U34 · 上册 §10.2。格质量与秩用半角尺度，算子和部分等距始终留在 M 内。 -/
open Compression Compression.Book Compression.Library MeasureTheory Set Filter
open scoped ENNReal
namespace Compression.Work.U34
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
variable (F : II1 M) {Y e a b P Q V : M} {S T : Set ℝ} {l r : ℝ}

section Cuts

omit [WStarAlgebra M] in
private theorem valid (Y : M) (hs : MeasurableSet S) : ValidBorel Y (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun _ _ => ?_⟩
  unfold chi
  split <;> simp

private theorem cut_inter (hy : star Y = Y) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    F.spectral Y (S ∩ T) = F.spectral Y S * F.spectral Y T := by
  have eq : chi (S ∩ T) = fun t => chi S t * chi T t := by
    funext t
    by_cases h : t ∈ S <;> by_cases g : t ∈ T <;> simp [chi,h,g]
  unfold II1.spectral II1.fc
  rw [eq, F.borel.prod hy (valid Y hs) (valid Y ht)]

private theorem cut_compl (hy : star Y = Y) (hs : MeasurableSet S) :
    F.spectral Y Sᶜ = 1 - F.spectral Y S := by
  have eq : (fun t => chi Sᶜ t + chi S t) = fun _ => 1 := by
    funext t
    by_cases h : t ∈ S <;> simp [chi,h]
  apply eq_sub_iff_add_eq.mpr
  unfold II1.spectral II1.fc
  rw [← F.borel.sum hy (valid Y hs.compl) (valid Y hs), eq, F.borel.scalar hy, one_smul]

/-- 先反射半直线，再用交和补扣去有限个单点。 -/
private theorem reflect_cell (hy : star Y = Y) (k : ℕ) (W : Finset ℝ) (j : Fin (2^k)) :
    F.spectral (-Y) (U25.puncturedCell k W j) =
      F.spectral Y (Neg.neg ⁻¹' U25.puncturedCell k W j) := by
  let R := fun S : Set ℝ => F.spectral (-Y) S = F.spectral Y (Neg.neg ⁻¹' S)
  have hn : star (-Y) = -Y := by rw [star_neg, hy]
  have inter {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T)
      (a : R S) (b : R T) : R (S ∩ T) := by
    unfold R at *
    rw [cut_inter F hn hs ht, preimage_inter, cut_inter F hy (hs.preimage measurable_neg)
      (ht.preimage measurable_neg), a, b]
  have ic (t : ℝ) : R (Iic t) := by
    unfold R
    rw [U23.spectral_neg_Iic F hy, show Neg.neg ⁻¹' Iic t = Ici (-t) from
      Set.ext fun x => show -x ≤ t ↔ -t ≤ x from neg_le]
  have single (t : ℝ) : R {t} := by
    rw [← Icc_self, ← Ici_inter_Iic]
    apply inter measurableSet_Ici measurableSet_Iic _ (ic _)
    unfold R
    rw [U23.spectral_neg_Ici F hy, show Neg.neg ⁻¹' Ici t = Iic (-t) from
      Set.ext fun x => show t ≤ -x ↔ x ≤ -t from le_neg]
  induction W using Finset.induction_on with
  | empty =>
    change R (U25.puncturedCell k ∅ j)
    rw [U25.puncturedCell, Finset.coe_empty, diff_empty, U25.dyadicCell, ← Ioi_inter_Iic]
    apply inter measurableSet_Ioi measurableSet_Iic _ (ic _)
    unfold R
    rw [U23.spectral_neg_Ioi F hy, show Neg.neg ⁻¹' Ioi (j.val / (2^k : ℝ)) =
      Iio (-(j.val / (2^k : ℝ))) from Set.ext fun x => show _ < -x ↔ x < -_ from lt_neg]
  | @insert t W _ ih =>
    have eq : U25.puncturedCell k (insert t W) j = U25.puncturedCell k W j ∩ {t}ᶜ := by
      ext s
      simp [U25.puncturedCell]
      tauto
    rw [eq]
    apply inter (U25.puncturedCell_measurable k W j) (measurableSet_singleton t).compl ih
    unfold R
    rw [cut_compl F hn (measurableSet_singleton t), preimage_compl,
      cut_compl F hy ((measurableSet_singleton t).preimage measurable_neg), single t]

private theorem cut_corner (he : Projection e) (hc : InCorner e Y) (hy : star Y = Y)
    (hs : MeasurableSet S) (hz : 0 ∉ S) :
    F.fcCorner e Y (chi S) = F.spectral Y S :=
  (F.fc_corner_zero he hc hy (valid Y hs) (by simp [chi,hz])).symm

private theorem reduce_cut (hy : star Y = Y) (hs : MeasurableSet S) :
    comp (F.spectral Y S) Y = Y * F.spectral Y S := by
  have com : F.spectral Y S * Y = Y * F.spectral Y S := F.fc_commute hy rfl (valid Y hs)
  rw [comp, com, mul_assoc, (F.spectral_proj hy hs).sq]

/-- 交织后只剩与格的交集，负阈值时也不引入角外的零点质量。 -/
private theorem cut_tail (hy : star Y = Y) (hs : MeasurableSet S) (t : ℝ) :
    U16.openTailProj F (F.spectral Y S) (comp (F.spectral Y S) Y) t =
      F.spectral Y (S ∩ Ioi t) := by
  let d := F.spectral Y S
  have hd : Projection d := F.spectral_proj hy hs
  have ha : star (comp d Y) = comp d Y := by rw [comp, star_mul, star_mul, hd.sa, hy, mul_assoc]
  have h : Y * d = d * comp d Y := by
    rw [((U05.corner_iff hd).mpr ⟨Y,rfl⟩).1, reduce_cut F hy hs]
  have z : F.spectral Y (Ioi t) * d = d * F.spectral (comp d Y) (Ioi t) :=
    F.borel.intertwine hy ha h (valid _ measurableSet_Ioi) (valid _ measurableSet_Ioi)
  change d * F.spectral (comp d Y) (Ioi t) * d = _
  rw [← z, mul_assoc, hd.sq, inter_comm, cut_inter F hy measurableSet_Ioi hs]

omit [WStarAlgebra M] in
private theorem valid_mul {f g : ℝ → ℂ} (hf : ValidBorel Y f) (hg : ValidBorel Y g) :
    ValidBorel Y (fun t => f t * g t) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨b,hb⟩ := hg.2
  refine ⟨hf.1.mul hg.1, a*b, fun t ht => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha t ht) (hb t ht) (norm_nonneg _) ((norm_nonneg _).trans (ha t ht))

omit [WStarAlgebra M] in
private theorem coord (Y : M) : ValidBorel Y (fun t => (t : ℂ)) :=
  ⟨Complex.measurable_ofReal, ‖Y‖, fun t ht => by simpa using ht⟩

private theorem cut_band (hy : star Y = Y) (hs : MeasurableSet S) (hz : 0 ∉ S)
    (hb : S ⊆ Ioc l r) :
    U33.Band F (F.spectral Y S) (comp (F.spectral Y S) Y) l r := by
  let d := F.spectral Y S
  have hd : Projection d := F.spectral_proj hy hs
  have hc : InCorner d (comp d Y) := (U05.corner_iff hd).mpr ⟨Y,rfl⟩
  have cv (x : ℝ) : ValidBorel Y (fun _ => -(x : ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  have dv (x : ℝ) : ValidBorel Y (fun t => (t : ℂ) + -(x : ℂ)) :=
    ⟨(coord Y).1.add measurable_const, ‖Y‖ + |x|, fun t ht =>
      (norm_add_le _ _).trans (by simpa using ht)⟩
  have eval (x : ℝ) :
      F.borel.val Y (fun t => ((t : ℂ) + -(x : ℂ)) * chi S t) =
        comp d Y - x • d := by
    rw [F.borel.prod hy (dv x) (valid Y hs), F.borel.sum hy (coord Y) (cv x),
      F.borel.coord hy, F.borel.scalar hy, neg_smul, Complex.coe_smul, add_mul,
      neg_mul, smul_mul_assoc, one_mul, ← sub_eq_add_neg, reduce_cut F hy hs]
    rfl
  refine ⟨hc, by rw [comp, star_mul, star_mul, hd.sa, hy, mul_assoc], ?_, ?_,
    (U33.rs_iff F hd hc).mpr ?_⟩
  · rw [← eval l]
    apply F.borel.pos hy (valid_mul (dv l) (valid Y hs))
    intro t _
    by_cases ht : t ∈ S
    · simpa [chi,ht,← sub_eq_add_neg] using sub_nonneg.mpr (hb ht).1.le
    · simp [chi,ht]
  · have c : ValidBorel Y (fun _ => (-1 : ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
    have z := F.borel.pos hy (valid_mul c (valid_mul (dv r) (valid Y hs))) (by
      intro t _
      by_cases ht : t ∈ S
      · simpa [chi,ht,← sub_eq_add_neg] using (hb ht).2
      · simp [chi,ht])
    rw [F.borel.prod hy c (valid_mul (dv r) (valid Y hs)), F.borel.scalar hy,
      neg_one_smul, neg_mul, one_mul, eval r, neg_sub] at z
    exact z
  · intro x hx hzero
    rw [reduce_cut F hy hs, mul_assoc, hx.1] at hzero
    have z : d * x = x * F.fc 0 (chi S) :=
      F.borel.intertwine hy (star_zero M) (hzero.trans (mul_zero x).symm)
        (valid _ hs) (valid _ hs)
    rw [hx.1, F.fc_zero (valid Y hs).1] at z
    simpa [chi,hz] using z

private theorem cut_moment (hy : star Y = Y) (hs : MeasurableSet S) (hi : S ⊆ Ioc 0 1)
    [IsFiniteMeasure ((2 : ℝ≥0∞) • (F.borel.μ Y).restrict S)] :
    U24.quantileInt ((2 : ℝ≥0∞) • (F.borel.μ Y).restrict S) 0 1 =
      2 * F.tr (comp (F.spectral Y S) Y) := by
  have sub : S ⊆ Icc (0 : ℝ) 1 := hi.trans Ioc_subset_Icc_self
  rw [U24.quantileInt_firstMoment, Measure.restrict_smul,
    Measure.restrict_restrict measurableSet_Icc, inter_eq_self_of_subset_right sub,
    integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul, reduce_cut F hy hs]
  obtain ⟨hint, htr⟩ := F.borel.trace hy (valid_mul (coord Y) (valid Y hs))
  rw [F.borel.prod hy (coord Y) (valid Y hs), F.borel.coord hy] at htr
  have eq : (fun t : ℝ => RCLike.re ((t : ℂ) * chi S t)) = S.indicator (fun t => t) := by
    funext t
    change ((t : ℂ) * chi S t).re = _
    by_cases ht : t ∈ S <;> simp [chi,ht]
  have h := integral_re hint
  rw [eq, integral_indicator hs, ← htr] at h
  exact congrArg (fun x : ℝ => 2*x) h

end Cuts

/-! ### 格内的两行 -/

def lo (k : ℕ) (j : Fin (2^k)) : ℝ := j.val / (2^k : ℝ)
def hi (k : ℕ) (j : Fin (2^k)) : ℝ := (j.val + 1 : ℝ) / 2^k

theorem cell_width (k : ℕ) (j : Fin (2^k)) :
    hi k j - lo k j = (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [hi, lo, ← sub_div, add_sub_cancel_left, zpow_neg, zpow_natCast, one_div]

theorem endpoints (k : ℕ) (j : Fin (2^k)) :
    0 ≤ lo k j ∧ lo k j ≤ hi k j ∧ hi k j ≤ 1 := by
  refine ⟨by unfold lo; positivity, sub_nonneg.mp ?_, (div_le_one (by positivity)).mpr ?_⟩
  · rw [cell_width]; positivity
  · exact_mod_cast j.isLt

section Layer
variable (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
  (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ) (j : Fin (2^k))

def Yv := comp (U11.half F p u cols v) (X 2)
def mass := U23.posMass F X p u cols v (U25.puncturedCell k W j)
def posProj := F.fcCorner (U11.half F p u cols v) (Yv F X p u cols v)
  (chi (U25.puncturedCell k W j))
def negProj := F.fcCorner (U11.half F p u cols v) (Yv F X p u cols v)
  (chi (Neg.neg ⁻¹' U25.puncturedCell k W j))
def posAmp := comp (posProj F X p u cols k W v j) (Yv F X p u cols v)
def negAmpRaw := comp (negProj F X p u cols k W v j) (-Yv F X p u cols v)

local notation "E" => U11.half F p u cols v
local notation "Y₀" => Yv F X p u cols v
local notation "I" => U25.puncturedCell k W j
local notation "A" => posProj F X p u cols k W v j
local notation "D" => negProj F X p u cols k W v j
local notation "P₀" => posAmp F X p u cols k W v j
local notation "N" => negAmpRaw F X p u cols k W v j
local notation "H" => mass F X p u cols k W v j

/-- 单格未搬运的谱数据。两侧的尾等式均适用于所有实数。 -/
structure CellData : Prop where
  posPiece : Piece A E
  negPiece : Piece D E
  orth : A * D = 0
  reduce : A * Y₀ = Y₀ * A
  equal : F.tr A = F.tr D
  twice : 2 * F.tr A = H
  posBand : U33.Band F A P₀ (lo k j) (hi k j)
  negBand : U33.Band F D N (lo k j) (hi k j)
  tailPos : ∀ t, 2 * U16.openTail F A P₀ t = U23.upperTailPos F X p u cols v I t
  tailNeg : ∀ t, 2 * U16.openTail F D N t = U23.upperTailNeg F X p u cols v I t
  tail : ∀ t, 2 * |U16.openTail F A P₀ t - U16.openTail F D N t| ≤ 2 * H / (4^k : ℝ)
  moment : F.tr P₀ = F.tr N

variable {F X p u cols k W v} {J₀ U : M} {flag : Scale F p U}
  {Alg : NonUnitalStarSubalgebra ℂ M}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)
  (hv : U11.SignFun v) (hex : U25.LayerExact F X p u cols k W v)

include hX h hv hex in
theorem cell_data : CellData F X p u cols k W v j := by
  have he : Projection E := (h.atSign hv).proj
  have hc : InCorner E Y₀ := (U05.corner_iff he).mpr ⟨X 2,rfl⟩
  have hy : star Y₀ = Y₀ := by rw [Yv,comp,star_mul,star_mul,he.sa,(hX 2).1,mul_assoc]
  have hn : star (-Y₀) = -Y₀ := by rw [star_neg,hy]
  have hm := U25.puncturedCell_measurable k W j
  have hi' := U25.puncturedCell_subset k W j
  have hz : 0 ∉ I := fun ht => lt_irrefl _ (hi' ht).1
  have hm' := hm.preimage (measurable_neg : Measurable (Neg.neg : ℝ → ℝ))
  have hz' : 0 ∉ Neg.neg ⁻¹' I := by simpa using hz
  have ap : A = F.spectral Y₀ I := cut_corner F he hc hy hm hz
  have dn : D = F.spectral Y₀ (Neg.neg ⁻¹' I) := cut_corner F he hc hy hm' hz'
  have dp : D = F.spectral (-Y₀) I := dn.trans (reflect_cell F hy k W j).symm
  have pa : Piece A E := U05.spectral_piece F he hc hy hm
  have pd : Piece D E := U05.spectral_piece F he hc hy hm'
  have orth : A * D = 0 := by
    have dis : Disjoint I (Neg.neg ⁻¹' I) := Set.disjoint_left.mpr fun x hx hg =>
      lt_asymm (hi' hx).1 (neg_pos.mp (hi' (show -x ∈ I from hg)).1)
    rw [ap,dn,← cut_inter F hy hm hm',Set.disjoint_iff_inter_eq_empty.mp dis]
    apply F.proj_zero (F.spectral_proj hy MeasurableSet.empty)
    rw [F.spectral_mass hy MeasurableSet.empty,measureReal_empty]
  have twice : 2 * F.tr A = H := (U05.half_trace F (h.atSign hv).tr _).symm
  have same : F.tr A = F.tr D := by
    have other : 2 * F.tr D = U23.negMass F X p u cols v I :=
      (U05.half_trace F (h.atSign hv).tr _).symm
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) (twice.trans ((hex.mass j).trans other.symm))
  have bounds := U25.cellBounds hX h hv hex j
  have tailP (t : ℝ) : 2 * U16.openTail F A P₀ t = U23.upperTailPos F X p u cols v I t := by
    rw [posAmp, ap, U16.openTail, cut_tail F hy hm,
      ← cut_corner F he hc hy (hm.inter measurableSet_Ioi) (fun h => hz h.1)]
    exact (U05.half_trace F (h.atSign hv).tr _).symm
  have tailN (t : ℝ) : 2 * U16.openTail F D N t = U23.upperTailNeg F X p u cols v I t := by
    have cn : InCorner E (-Y₀) := by simp [InCorner,hc.1,hc.2]
    rw [negAmpRaw, dp, U16.openTail, cut_tail F hn hm,
      ← cut_corner F he cn hn (hm.inter measurableSet_Ioi) (fun h => hz h.1),
      U23.tr_fcCorner_neg F he hc hy (hm.inter measurableSet_Ioi)]
    exact (U05.half_trace F (h.atSign hv).tr _).symm
  have hb : I ⊆ Ioc (lo k j) (hi k j) := fun _ ht => ht.1
  refine ⟨pa,pd,orth,?_,same,twice,?_,?_,tailP,tailN,?_,?_⟩
  · rw [ap]
    exact F.fc_commute hy rfl (valid _ hm)
  · rw [posAmp,ap]
    exact cut_band F hy hm hz hb
  · rw [negAmpRaw,dp]
    exact cut_band F hn hm hz hb
  · intro t
    have b := bounds.openTail t
    rw [← tailP, ← tailN, ← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at b
    exact b
  · haveI : IsFiniteMeasure ((2 : ℝ≥0∞) • (F.borel.μ Y₀).restrict I) :=
      U24.posSpecMeasure_finite hX h hv I
    haveI : IsFiniteMeasure ((2 : ℝ≥0∞) • (F.borel.μ (-Y₀)).restrict I) := by
      rw [U23.spectralMeasure_neg F hy]
      exact U24.negSpecMeasure_finite hX h hv I
    have b := bounds.moment
    change U24.quantileInt ((2 : ℝ≥0∞) • (F.borel.μ Y₀).restrict I) 0 1 =
      U24.quantileInt ((2 : ℝ≥0∞) • ((F.borel.μ Y₀).map Neg.neg).restrict I) 0 1 at b
    rw [← U23.spectralMeasure_neg F hy, cut_moment F hy hm hi', cut_moment F hn hm hi'] at b
    rw [posAmp,negAmpRaw,ap,dp]
    exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) b
end Layer


/-! ### 搬运与同格估计 -/

section Transport
variable {F}

omit [WStarAlgebra M] in
private theorem conj_pos (V : M) (h : Library.Pos Q) : Library.Pos (V * Q * star V) := by
  obtain ⟨x,rfl⟩ := h
  exact ⟨x * star V, by simp only [star_mul,star_star,mul_assoc]⟩

/-- 从负行到正行的任意实际识别都保持谱带、无核和迹。 -/
theorem transport (ha : Projection a) (hb : Projection b) (w : EquivBy b a V)
    (hq : U33.Band F b Q l r) :
    U33.Band F a (V * Q * star V) l r ∧ F.tr (V * Q * star V) = F.tr Q := by
  have av : star V * a = star V := by
    simpa only [star_mul,ha.sa] using congrArg star w.onDst
  have bv : b * star V = star V := by
    simpa only [star_mul,hb.sa] using congrArg star w.onSrc
  have hc : InCorner a (V * Q * star V) :=
    ⟨by rw [← mul_assoc,← mul_assoc,w.onDst],by rw [mul_assoc,av]⟩
  refine ⟨⟨hc, by rw [star_mul,star_star,star_mul,hq.sa,mul_assoc], ?_, ?_,
    (U33.rs_iff F ha hc).mpr ?_⟩, ?_⟩
  · simpa only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,w.onSrc,w.final]
      using conj_pos V hq.lower
  · simpa only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,w.onSrc,w.final]
      using conj_pos V hq.upper
  · intro x hx hz
    have z : Q * (star V * x * V) = 0 := by
      have t : star V * (V * Q * star V * x) * V = 0 := by rw [hz,mul_zero,zero_mul]
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, w.initial, hq.corner.1] at t
      simpa only [mul_assoc] using t
    have c : InCorner b (star V * x * V) :=
      ⟨by rw [← mul_assoc,← mul_assoc,bv],by rw [mul_assoc,w.onSrc]⟩
    have z' := (U33.rs_iff F hb hq.corner).mp hq.full _ c z
    calc
      x = V * (star V * x * V) * star V := by
        rw [← mul_assoc,← mul_assoc,w.final,hx.1,mul_assoc,w.final,hx.2]
      _ = 0 := by rw [z',mul_zero,zero_mul]
  · rw [F.traceFacts.cyclic, ← mul_assoc, w.initial, hq.corner.1]

def v_cell (a V : M) : Fin 2 → M := ![a,star V]

omit [WStarAlgebra M] in
theorem frame (ha : Projection a) (hb : Projection b) (orth : a*b = 0)
    (red : a * Y = Y * a) (w : EquivBy b a V) :
    U07.ColFrame a (v_cell a V) ∧ U33.Q_cell (v_cell a V) = a + b ∧
    U33.Y_cell (v_cell a V) (comp a Y) (V * comp b (-Y) * star V) = comp (a+b) Y := by
  have ba : b*a = 0 := by simpa only [star_mul,ha.sa,hb.sa,star_zero] using congrArg star orth
  have va : V*a = 0 := by rw [← w.onSrc,mul_assoc,ba,mul_zero]
  have av : a * star V = 0 := by simpa only [star_mul,ha.sa,star_zero] using congrArg star va
  refine ⟨U07.ColFrame.of_gram ha ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> simp [v_cell,ha.sa,ha.sq,va,av,w.final]
  · simp [U33.Q_eq,v_cell,ha.sa,ha.sq,w.initial]
  · have ca : InCorner a (comp a Y) := (U05.corner_iff ha).mpr ⟨Y,rfl⟩
    have cb : InCorner b (comp b (-Y)) := (U05.corner_iff hb).mpr ⟨-Y,rfl⟩
    have ab' : a * Y * b = 0 := by rw [red,mul_assoc,orth,mul_zero]
    have ba' : b * Y * a = 0 := by rw [mul_assoc,← red,← mul_assoc,ba,zero_mul]
    rw [U33.Y_eq]
    change a * comp a Y * star a - star V * (V * comp b (-Y) * star V) * star (star V) = _
    rw [ha.sa,ca.1,ca.2,star_star,← mul_assoc,← mul_assoc,w.initial,cb.1,mul_assoc,
      w.initial,cb.2,comp,comp,comp,mul_neg,neg_mul,sub_neg_eq_add,add_mul,add_mul,
      mul_add,mul_add,ab',ba',add_zero,zero_add]

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

omit [WStarAlgebra M] in
private theorem nn (hx : Library.Pos a) : 0 ≤ a := by
  obtain ⟨x,rfl⟩ := hx
  exact star_mul_self_nonneg _

omit [WStarAlgebra M] in
private theorem positive (hx : 0 ≤ a) : Library.Pos a := by
  refine ⟨CFC.sqrt a, ?_⟩
  rw [(IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq,CFC.sqrt_mul_sqrt_self _ hx]

/-- 用自伴谱的两个端点估计范数，不要求两幅值交换。 -/
theorem width_bounds (ha : Projection a) (hlr : l ≤ r)
    (hp : U33.Band F a P l r) (hq : U33.Band F a Q l r) :
    Library.Pos ((r-l) • a - (P-Q)) ∧ Library.Pos ((r-l) • a + (P-Q)) ∧
    ‖P-Q‖ ≤ r-l := by
  have top : 0 ≤ (r-l) • a - (P-Q) := by
    rw [sub_smul]
    convert add_nonneg (nn hp.upper) (nn hq.lower) using 1
    abel
  have bot : 0 ≤ (r-l) • a + (P-Q) := by
    rw [sub_smul]
    convert add_nonneg (nn hq.upper) (nn hp.lower) using 1
    abel
  refine ⟨positive top, positive bot, ?_⟩
  have hw := sub_nonneg.mpr hlr
  rcases subsingleton_or_nontrivial M with he | he
  · rw [Subsingleton.elim (P-Q) 0,norm_zero]
    exact hw
  have a1 : a ≤ 1 := by
    apply sub_nonneg.mp
    exact nn ⟨1-a,by rw [star_sub,star_one,ha.sa,sub_mul,one_mul,mul_sub,mul_one,ha.sq,
      sub_self,sub_zero]⟩
  have le : (r-l) • a ≤ algebraMap ℝ M (r-l) := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact smul_le_smul_of_nonneg_left a1 hw
  have sa : IsSelfAdjoint (P-Q) := by show star (P-Q) = _; rw [star_sub,hp.sa,hq.sa]
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum sa with ht | ht
  · exact (le_algebraMap_iff_spectrum_le sa).mp ((sub_nonneg.mp top).trans le) _ ht
  · have low : algebraMap ℝ M (-(r-l)) ≤ P-Q := by
      rw [map_neg]
      exact (neg_le_neg le).trans (neg_le_iff_add_nonneg.mpr (by rw [add_comm]; exact bot))
    exact neg_le_neg_iff.mp ((algebraMap_le_iff_le_spectrum sa).mp low _ ht)

theorem square_rank (F : II1 M) (P Q : M) :
    2 * F.rk (P*P-Q*Q) ≤ 2 * (2 * F.rk (P-Q)) := by
  have eq : P*P-Q*Q = P*(P-Q)+(P-Q)*Q := by rw [mul_sub,sub_mul]; abel
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [eq,two_mul]
  exact (F.rk_add _ _).trans (add_le_add (F.rk_mul_right _ _) (F.rk_mul_left _ _))

end Transport


/-! ### 正容差和逐格实际识别 -/

def cellTol (k : ℕ) (_ : Fin (2^k)) : ℝ := 1 / (2 * (4^k : ℝ))

theorem cellTol_pos (k : ℕ) (j : Fin (2^k)) : 0 < cellTol k j := by
  unfold cellTol
  positivity

theorem cellTol_sum (k : ℕ) : ∑ j, cellTol k j = 1 / (2 * (2^k : ℝ)) := by
  simp only [cellTol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, Nat.cast_ofNat]
  rw [show (4 : ℝ) = 2*2 by norm_num, mul_pow]
  field_simp
  ring

theorem cellTol_lt (k : ℕ) : ∑ j, cellTol k j < (2 : ℝ) ^ (-(k : ℤ)) := by
  rw [cellTol_sum, zpow_neg, zpow_natCast, ← one_div]
  exact one_div_lt_one_div_of_lt (by positivity) (by linarith [show 0 < (2 : ℝ)^k by positivity])

section Match
variable (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
  (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ) (j : Fin (2^k))

def Q₀ (V : M) := V * negAmpRaw F X p u cols k W v j * star V
def ρ (V : M) := 2 * F.rk (posAmp F X p u cols k W v j - Q₀ F X p u cols k W v j V)

local notation "A" => posProj F X p u cols k W v j
local notation "D" => negProj F X p u cols k W v j
local notation "P₀" => posAmp F X p u cols k W v j
local notation "N" => negAmpRaw F X p u cols k W v j
local notation "H" => mass F X p u cols k W v j
local notation "Z" => Q₀ F X p u cols k W v j
local notation "loss" => ρ F X p u cols k W v j

/-- 所有字段都是同一个 V 的结论，包括零质量格。 -/
structure CellMatch (ζ : ℝ) (V : M) : Prop extends CellData F X p u cols k W v j where
  equiv : EquivBy D A V
  empty : H = 0 → A = 0 ∧ D = 0 ∧ V = 0 ∧ loss V = 0
  rank : loss V < 4 * H / (4^k : ℝ) + ζ
  band : U33.Band F A (Z V) (lo k j) (hi k j)
  trace : F.tr P₀ = F.tr (Z V)
  columns : U07.ColFrame A (v_cell A V)
  projection : U33.Q_cell (v_cell A V) = A + D
  compression : U33.Y_cell (v_cell A V) P₀ (Z V) = comp (A+D) (Yv F X p u cols v)
  upper : Library.Pos ((hi k j - lo k j) • A - (P₀ - Z V))
  lower : Library.Pos ((hi k j - lo k j) • A + (P₀ - Z V))
  norm : ‖P₀ - Z V‖ ≤ (2 : ℝ) ^ (-(k : ℤ))
  square : 2 * F.rk (P₀ * P₀ - Z V * Z V) ≤ 2 * loss V

variable {F X p u cols k W v j}

private theorem choose_cell (d : CellData F X p u cols k W v j) {ζ : ℝ} (hz : 0 < ζ) :
    ∃ V, CellMatch F X p u cols k W v j ζ V := by
  have ha := d.posPiece.proj
  have hb := d.negPiece.proj
  have tails (t : ℝ) :
      |2 * U16.openTail F A P₀ t - 2 * U16.openTail F D N t| ≤ 2 * H / (4^k : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact d.tail t
  obtain ⟨V,w,bound⟩ := U21.rank_match_scaled F ha hb d.equal d.posBand.corner d.posBand.sa
    d.negBand.corner d.negBand.sa (by norm_num : (0 : ℝ) < 2)
    (fun t => (abs_sub_le_iff.mp (tails t)).1) (fun t => (abs_sub_le_iff.mp (tails t)).2) hz
  obtain ⟨hq,ht⟩ := transport ha hb w d.negBand
  obtain ⟨fr,pr,cp⟩ := frame ha hb d.orth d.reduce w
  obtain ⟨top,bot,small⟩ := width_bounds ha (endpoints k j).2.1 d.posBand hq
  rw [cell_width] at small
  refine ⟨V,d,w,?_,?_,hq,d.moment.trans ht.symm,fr,pr,cp,top,bot,small,square_rank F _ _⟩
  · intro h0
    have a0 : A = 0 := F.proj_zero ha (by linarith only [d.twice,h0])
    have b0 : D = 0 := F.proj_zero hb (by rw [← d.equal,a0,map_zero])
    have v0 : V = 0 := by rw [← w.onSrc,b0,mul_zero]
    refine ⟨a0,b0,v0,?_⟩
    have p0 : P₀ = 0 := by rw [← d.posBand.corner.1,a0,zero_mul]
    simp [ρ,Q₀,p0,v0,F.rk_proj (show Projection (0 : M) from ⟨zero_mul _,star_zero _⟩)]
  · rw [← add_div,show 2*H+2*H = 4*H by ring] at bound
    exact bound

variable {J₀ U : M} {flag : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)
  (hv : U11.SignFun v) (hex : U25.LayerExact F X p u cols k W v)

include hX h hv hex

/-- 式 (10.1)。仅逐格选取时，总容差不受限制。 -/
theorem cell_matching (ζ : Fin (2^k) → ℝ) (hz : ∀ i, 0 < ζ i) :
    ∃ V : Fin (2^k) → M, ∀ i, CellMatch F X p u cols k W v i (ζ i) (V i) := by
  choose V hV using fun i => choose_cell (cell_data i hX h hv hex) (hz i)
  exact ⟨V,hV⟩

theorem total_rank_lt {ζ : Fin (2^k) → ℝ} {V : Fin (2^k) → M}
    (hm : ∀ i, CellMatch F X p u cols k W v i (ζ i) (V i))
    (hs : ∑ i, ζ i < (2 : ℝ) ^ (-(k : ℤ))) :
    ∑ i, ρ F X p u cols k W v i (V i) < 2 / (4^k : ℝ) + (2 : ℝ) ^ (-(k : ℤ)) := by
  have hb : 2 * ∑ i, mass F X p u cols k W v i ≤ 1 := U25.layer_mass_sum_le hX h hv hex
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => (hm i).rank.le
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  exact hsum.trans_lt (add_lt_add_of_le_of_lt
    (div_le_div_of_nonneg_right (by linarith only [hb]) (by positivity)) hs)

end Match


/-! ### 同层总秩与随层趋零 -/

structure LayerMatch (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ) (ζ : Fin (2^k) → ℝ) (V : Fin (2^k) → M) : Prop where
  cell : ∀ j, CellMatch F X p u cols k W v j (ζ j) (V j)
  total : ∑ j, ρ F X p u cols k W v j (V j) < 2 / (4^k : ℝ) + (2 : ℝ) ^ (-(k : ℤ))

variable {F} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {flag : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {k : ℕ} {W : Finset ℝ} {v : ℝ → ℝ}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)

private theorem budget_zero :
    Tendsto (fun n : ℕ => 2 / (4^n : ℝ) + (2 : ℝ) ^ (-(n : ℤ))) atTop (nhds 0) := by
  have t4 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num)
  have t2 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
  simpa only [div_eq_mul_inv,zpow_neg,zpow_natCast,inv_pow,mul_zero,add_zero] using
    (t4.const_mul 2).add t2

include hX h

theorem layer_matching (hv : U11.SignFun v) (hex : U25.LayerExact F X p u cols k W v)
    (ζ : Fin (2^k) → ℝ) (hz : ∀ j, 0 < ζ j) (hs : ∑ j, ζ j < (2 : ℝ) ^ (-(k : ℤ))) :
    ∃ V, LayerMatch F X p u cols k W v ζ V := by
  obtain ⟨V,hm⟩ := cell_matching hX h hv hex ζ hz
  exact ⟨V,hm,total_rank_lt hX h hv hex hm hs⟩

theorem default_matching (hv : U11.SignFun v) (hex : U25.LayerExact F X p u cols k W v) :
    ∃ V, LayerMatch F X p u cols k W v (cellTol k) V :=
  layer_matching hX h hv hex _ (cellTol_pos k) (cellTol_lt k)

/-- 同一族实际见证既逐格满足 (10.1)，又使半角总秩趋零。 -/
theorem total_rank_tendsto_zero (s : ℕ → ℝ → ℝ)
    (hs : ∀ n, U11.SignFun (s n) ∧ U25.LayerExact F X p u cols n W (s n)) :
    ∃ V : (n : ℕ) → Fin (2^n) → M,
      (∀ n, LayerMatch F X p u cols n W (s n) (cellTol n) (V n)) ∧
      Tendsto (fun n => ∑ j, ρ F X p u cols n W (s n) j (V n j)) atTop (nhds 0) := by
  choose V hm using fun n => default_matching hX h (hs n).1 (hs n).2
  refine ⟨V,hm,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds budget_zero
    (fun n => ?_) (fun n => (hm n).total.le)⟩
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (F.rk_nonneg _)

/-- U34。给定精确层后，格本身已经去掉零点，所以逐格引理也适用于任意 W。 -/
theorem result (_hW : 0 ∈ W) :
    (∀ k : ℕ, (∀ j, 0 < cellTol k j) ∧
      (∑ j, cellTol k j = 1 / (2 * (2^k : ℝ))) ∧
      (∑ j, cellTol k j < (2 : ℝ) ^ (-(k : ℤ))) ∧
      ∀ v, U11.SignFun v → U25.LayerExact F X p u cols k W v →
        (∀ ζ : Fin (2^k) → ℝ, (∀ j, 0 < ζ j) →
          ∃ V : Fin (2^k) → M,
            (∀ j, CellMatch F X p u cols k W v j (ζ j) (V j)) ∧
            (∑ j, ζ j < (2 : ℝ) ^ (-(k : ℤ)) → LayerMatch F X p u cols k W v ζ V)) ∧
        (∃ V, LayerMatch F X p u cols k W v (cellTol k) V)) ∧
    (∀ s : ℕ → ℝ → ℝ, (∀ n, U11.SignFun (s n) ∧ U25.LayerExact F X p u cols n W (s n)) →
      ∃ V : (n : ℕ) → Fin (2^n) → M,
        (∀ n, LayerMatch F X p u cols n W (s n) (cellTol n) (V n)) ∧
        Tendsto (fun n => ∑ j, ρ F X p u cols n W (s n) j (V n j)) atTop (nhds 0)) := by
  refine ⟨fun n => ⟨cellTol_pos n,cellTol_sum n,cellTol_lt n,?_⟩,total_rank_tendsto_zero hX h⟩
  intro w hw ex
  refine ⟨?_,default_matching hX h hw ex⟩
  intro ζ hz
  obtain ⟨V,hm⟩ := cell_matching hX h hw ex ζ hz
  exact ⟨V,hm,fun hs => ⟨hm,total_rank_lt hX h hw ex hm hs⟩⟩

end
end Compression.Work.U34
