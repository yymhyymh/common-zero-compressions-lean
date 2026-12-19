import Approved
import Nodes.U16
import Nodes.U23
import Mathlib.MeasureTheory.Integral.Prod

open Compression Compression.Book Compression.Library MeasureTheory Filter Set
open scoped Topology ENNReal
namespace Compression.Work.U24

noncomputable section
set_option autoImplicit false

/- All scalar formulas only see the restriction to [0,1]. In particular
   they require no support condition on the original finite measure. -/
section Scalar
variable (ν : Measure ℝ)

def totalMass : ℝ := ν.real (Icc 0 1)

def upperTail (x : ℝ) : ℝ := ν.real (Ioc x 1)

def quantile (u : ℝ) : ℝ :=
  sInf {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ upperTail ν x ≤ u}

def sliceLen (α β h y : ℝ) : ℝ := max 0 (min (β * h) y - α * h)

def quantileInt (α β : ℝ) : ℝ :=
  ∫ x in Ioo (0 : ℝ) 1, sliceLen α β (totalMass ν) (upperTail ν x)

theorem totalMass_nonneg : 0 ≤ totalMass ν := measureReal_nonneg

variable [IsFiniteMeasure ν] {x u α β γ : ℝ}

theorem upperTail_antitone : Antitone (upperTail ν) :=
  fun _ _ h => measureReal_mono (Ioc_subset_Ioc_left h)

theorem upperTail_le_totalMass (hx : 0 ≤ x) : upperTail ν x ≤ totalMass ν :=
  measureReal_mono (fun _ hy => ⟨hx.trans hy.1.le, hy.2⟩)

/-- Pointwise eventual membership handles atoms at the moving endpoint. -/
private theorem tendsto_tail {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → ℝ} {S : Set ℝ} (hs : MeasurableSet S)
    (he : ∀ t, ∀ᶠ i in l, t ∈ Ioc (f i) 1 ↔ t ∈ S) :
    Tendsto (fun i => upperTail ν (f i)) l (𝓝 (ν.real S)) := by
  unfold upperTail
  simp_rw [← integral_indicator_one (μ := ν) measurableSet_Ioc, ← integral_indicator_one hs]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    (.of_forall fun _ => (measurable_const.indicator measurableSet_Ioc).aestronglyMeasurable)
    (.of_forall fun i => .of_forall fun t => ?_) (integrable_const _) (.of_forall fun t => ?_)
  · by_cases h : t ∈ Ioc (f i) 1 <;> simp [h]
  · apply tendsto_const_nhds.congr'
    filter_upwards [he t] with i hi
    by_cases ht : t ∈ S
    · rw [indicator_of_mem ht, indicator_of_mem (hi.mpr ht)]
    · rw [indicator_of_not_mem ht, indicator_of_not_mem (mt hi.mp ht)]

theorem upperTail_rightContinuous (x : ℝ) :
    ContinuousWithinAt (upperTail ν) (Ici x) x := by
  apply tendsto_tail ν (f := id) measurableSet_Ioc
  intro t
  rcases lt_or_ge x t with ht | ht
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with y hy
    simp [ht, show y < t from hy]
  · filter_upwards [self_mem_nhdsWithin] with y hy
    simp [not_lt.mpr ht, not_lt.mpr (ht.trans hy)]

theorem upperTail_leftLimit (x : ℝ) :
    Tendsto (fun n : ℕ => upperTail ν (x - 1 / ((n : ℝ) + 1))) atTop
      (𝓝 (ν.real (Icc x 1))) := by
  apply tendsto_tail ν measurableSet_Icc
  intro t
  rcases lt_or_ge t x with ht | ht
  · filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds (sub_pos.mpr ht))] with n hn
    simp only [mem_Ioc, mem_Icc, not_le.mpr ht, false_and, iff_false]
    exact fun h => (not_le.mpr hn) (by linarith [h.1])
  · exact .of_forall fun n => and_congr_left' (iff_of_true
      ((sub_lt_self _ (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))).trans_le ht) ht)

private def cuts (u : ℝ) := {x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ upperTail ν x ≤ u}

omit [IsFiniteMeasure ν] in
private theorem one_mem_cuts (hu : 0 ≤ u) : 1 ∈ cuts ν u :=
  ⟨⟨zero_le_one, le_rfl⟩, by simpa [upperTail] using hu⟩

omit [IsFiniteMeasure ν] in
private theorem cuts_bdd (u : ℝ) : BddBelow (cuts ν u) := ⟨0, fun _ ht => ht.1.1⟩

omit [IsFiniteMeasure ν] in
theorem quantile_mem_Icc (hu : 0 ≤ u) : quantile ν u ∈ Icc (0 : ℝ) 1 :=
  ⟨le_csInf (show (cuts ν u).Nonempty from ⟨1, one_mem_cuts ν hu⟩) (fun _ ht => ht.1.1),
   csInf_le (cuts_bdd ν u) (one_mem_cuts ν hu)⟩

omit [IsFiniteMeasure ν] in
theorem quantile_antitone : AntitoneOn (quantile ν) (Ici 0) := by
  intro a ha b _ hab
  exact csInf_le_csInf (cuts_bdd ν b) (show (cuts ν a).Nonempty from ⟨1, one_mem_cuts ν ha⟩)
    (fun _ ht => ⟨ht.1, ht.2.trans hab⟩)

omit [IsFiniteMeasure ν] in
theorem quantile_measurable : Measurable (quantile ν) := by
  have hm : Antitone (fun u => quantile ν (max 0 u)) :=
    fun _ _ hab => quantile_antitone ν (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max_left _ hab)
  convert hm.measurable.indicator (measurableSet_Ici (a := (0 : ℝ))) using 1
  funext t
  by_cases ht : 0 ≤ t
  · rw [indicator_of_mem (mem_Ici.mpr ht), max_eq_right ht]
  · rw [indicator_of_not_mem (mt mem_Ici.mp ht)]
    have he : cuts ν t = ∅ :=
      subset_empty_iff.mp fun _ hx => (ht (measureReal_nonneg.trans hx.2)).elim
    change sInf (cuts ν t) = 0
    rw [he, Real.sInf_empty]

theorem upperTail_quantile_le (hu : 0 ≤ u) : upperTail ν (quantile ν u) ≤ u := by
  haveI : (𝓝[cuts ν u] (quantile ν u)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (csInf_mem_closure ⟨1, one_mem_cuts ν hu⟩ (cuts_bdd ν u))
  have hsub : cuts ν u ⊆ Ici (quantile ν u) := fun _ ht => csInf_le (cuts_bdd ν u) ht
  exact le_of_tendsto ((upperTail_rightContinuous ν _).mono hsub)
    (by filter_upwards [self_mem_nhdsWithin] with t ht using ht.2)

theorem lt_quantile_iff (hx : x ∈ Icc (0 : ℝ) 1) (hu : 0 ≤ u) :
    x < quantile ν u ↔ u < upperTail ν x := by
  constructor
  · exact fun h => lt_of_not_ge fun he => (not_le.mpr h) (csInf_le (cuts_bdd ν u) ⟨hx, he⟩)
  · exact fun h => lt_of_not_ge fun he =>
      (not_le.mpr h) ((upperTail_antitone ν he).trans (upperTail_quantile_le ν hu))

theorem quantile_cut_bounds (hu : 0 ≤ u) (hh : u ≤ totalMass ν) :
    ν.real (Ioc (quantile ν u) 1) ≤ u ∧ u ≤ ν.real (Icc (quantile ν u) 1) := by
  refine ⟨upperTail_quantile_le ν hu, ?_⟩
  obtain ⟨hl, hr⟩ := quantile_mem_Icc ν hu
  rcases hl.eq_or_lt with he | hp
  · rw [← he]
    exact hh
  apply ge_of_tendsto (upperTail_leftLimit ν _)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)] with n hn
  have lt : quantile ν u - 1 / ((n : ℝ) + 1) < quantile ν u :=
    sub_lt_self _ (by positivity)
  exact ((lt_quantile_iff ν ⟨sub_nonneg.mpr hn.le, lt.le.trans hr⟩ hu).mp lt).le

/-- Exact distribution on the open mass interval, even when its length is zero. -/
theorem quantile_map_restrict :
    (volume.restrict (Ioo 0 (totalMass ν))).map (quantile ν) = ν.restrict (Icc 0 1) := by
  let μ := ν.restrict (Icc 0 1)
  have hm : μ.real univ = totalMass ν := by
    rw [show μ = ν.restrict (Icc 0 1) from rfl, measureReal_restrict_apply MeasurableSet.univ,
      univ_inter, totalMass]
  have ht (x : ℝ) : μ.real (Ioi x) ≤ totalMass ν :=
    (measureReal_mono (subset_univ _)).trans hm.le
  have cut (x u : ℝ) (hu : u ∈ Ioo 0 (totalMass ν)) :
      x < quantile ν u ↔ u < μ.real (Ioi x) := by
    rcases lt_or_ge x 0 with hx | hx
    · have he : Ioi x ∩ Icc (0 : ℝ) 1 = Icc 0 1 :=
        inter_eq_right.mpr fun _ ht => hx.trans_le ht.1
      rw [show μ.real (Ioi x) = totalMass ν by
        unfold μ
        rw [measureReal_restrict_apply measurableSet_Ioi, he, totalMass]]
      exact iff_of_true (hx.trans_le (quantile_mem_Icc ν hu.1.le).1) hu.2
    rcases le_or_gt x 1 with hy | hy
    · have he : Ioi x ∩ Icc (0 : ℝ) 1 = Ioc x 1 :=
        Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hx.trans h.1.le, h.2⟩⟩
      unfold μ
      rw [measureReal_restrict_apply measurableSet_Ioi, he]
      exact lt_quantile_iff ν ⟨hx, hy⟩ hu.1.le
    · have he : Ioi x ∩ Icc (0 : ℝ) 1 = ∅ :=
        subset_empty_iff.mp fun _ h => (not_lt.mpr (h.2.2.trans hy.le) h.1).elim
      unfold μ
      rw [measureReal_restrict_apply measurableSet_Ioi, he, measureReal_empty]
      exact iff_of_false (not_lt.mpr ((quantile_mem_Icc ν hu.1.le).2.trans hy.le))
        (not_lt.mpr hu.1.le)
  let ρ := (volume.restrict (Ioo 0 (totalMass ν))).map (quantile ν)
  have mass : ρ univ = μ univ := by
    unfold ρ
    rw [Measure.map_apply (quantile_measurable ν) MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero, ← hm, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have tails (x : ℝ) : ρ (Ioi x) = μ (Ioi x) := by
    have he : quantile ν ⁻¹' Ioi x ∩ Ioo 0 (totalMass ν) = Ioo 0 (μ.real (Ioi x)) := by
      ext u
      refine ⟨fun h => ⟨h.2.1, (cut x u h.2).mp h.1⟩, fun h => ?_⟩
      have hu : u ∈ Ioo 0 (totalMass ν) := ⟨h.1, h.2.trans_le (ht x)⟩
      exact ⟨(cut x u hu).mpr h.2, hu⟩
    unfold ρ
    rw [Measure.map_apply (quantile_measurable ν) measurableSet_Ioi,
      Measure.restrict_apply (measurableSet_Ioi.preimage (quantile_measurable ν)),
      he, Real.volume_Ioo, sub_zero, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply Measure.ext_of_Iic ρ μ
  intro x
  rw [← compl_Ioi, measure_compl measurableSet_Ioi (measure_ne_top _ _),
    measure_compl measurableSet_Ioi (measure_ne_top _ _), mass, tails]

theorem quantile_map (hs : ν (Icc (0 : ℝ) 1)ᶜ = 0) :
    (volume.restrict (Ioo 0 (totalMass ν))).map (quantile ν) = ν :=
  (quantile_map_restrict ν).trans (Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hs))

theorem sliceLen_eq_length {h : ℝ} (hα : 0 ≤ α) (hh : 0 ≤ h) (β y : ℝ) :
    sliceLen α β h y = volume.real (Ioo (α * h) (β * h) ∩ Ioo 0 y) := by
  rw [Ioo_inter_Ioo, max_eq_left (mul_nonneg hα hh), Real.volume_real_Ioo, sliceLen, max_comm]

/-- Fubini for a bounded indicator on a finite product. The same identity
    gives the quantile representation and the first moment. -/
private theorem layers {f : ℝ → ℝ} (hf : Measurable f)
    (hb : ∀ᵐ u ∂ν, f u ∈ Icc (0 : ℝ) 1) :
    (∫ u, f u ∂ν) = ∫ x in Ioo (0 : ℝ) 1, ν.real {u | x < f u} := by
  let D := {p : ℝ × ℝ | p.2 < f p.1}
  have hd : MeasurableSet D := measurableSet_lt measurable_snd (hf.comp measurable_fst)
  let k := fun (u x : ℝ) => D.indicator (1 : ℝ × ℝ → ℝ) (u,x)
  have hi : Integrable (Function.uncurry k) (ν.prod (volume.restrict (Ioo (0 : ℝ) 1))) :=
    (integrable_const (1 : ℝ)).indicator hd
  calc
    _ = ∫ u, ∫ x in Ioo (0 : ℝ) 1, k u x ∂volume ∂ν := by
      apply integral_congr_ae
      filter_upwards [hb] with u hu
      change f u = ∫ x in Ioo (0 : ℝ) 1, (Iio (f u)).indicator (1 : ℝ → ℝ) x
      rw [integral_indicator_one measurableSet_Iio, measureReal_restrict_apply measurableSet_Iio,
        Iio_inter_Ioo, min_eq_left hu.2, Real.volume_real_Ioo, sub_zero, max_eq_left hu.1]
    _ = _ := by
      rw [integral_integral_swap hi]
      exact setIntegral_congr_fun measurableSet_Ioo fun x _ =>
        integral_indicator_one (measurableSet_lt measurable_const hf)

/-- Formula (7.1), including empty intervals and zero mass. -/
theorem quantileInt_eq_integral_quantile (hα : 0 ≤ α) (β : ℝ) :
    quantileInt ν α β =
      ∫ u in Ioo (α * totalMass ν) (β * totalMass ν), quantile ν u := by
  let J := Ioo (α * totalMass ν) (β * totalMass ν)
  have hJ (u) (hu : u ∈ J) : 0 ≤ u := (mul_nonneg hα (totalMass_nonneg ν)).trans hu.1.le
  have hb : ∀ᵐ u ∂volume.restrict J, quantile ν u ∈ Icc (0 : ℝ) 1 := by
    filter_upwards [ae_restrict_mem (show MeasurableSet J from measurableSet_Ioo)]
      with u hu using quantile_mem_Icc ν (hJ u hu)
  rw [layers _ (quantile_measurable ν) hb]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have he : {u | x < quantile ν u} ∩ J = J ∩ Iio (upperTail ν x) := by
    ext u
    have eq := lt_quantile_iff ν (u := u) (Ioo_subset_Icc_self hx)
    exact ⟨fun h => ⟨h.2, (eq (hJ u h.2)).mp h.1⟩,
      fun h => ⟨(eq (hJ u h.1)).mpr h.2, h.1⟩⟩
  dsimp only
  rw [measureReal_restrict_apply (measurableSet_lt measurable_const (quantile_measurable ν)),
    he, Ioo_inter_Iio, Real.volume_real_Ioo, max_comm]
  rfl

omit [IsFiniteMeasure ν] in
theorem quantileInt_zero_mass (hh : totalMass ν = 0) (α β : ℝ) :
    quantileInt ν α β = 0 := by
  have hz (y : ℝ) : sliceLen α β 0 y = 0 := by
    simp only [sliceLen, mul_zero, sub_zero, max_eq_left (min_le_left _ _)]
  simp [quantileInt, hh, hz]

theorem quantileInt_firstMoment :
    quantileInt ν 0 1 = ∫ x in Icc (0 : ℝ) 1, x ∂ν := by
  rw [layers (f := fun x => x) (ν.restrict (Icc 0 1)) measurable_id (ae_restrict_mem measurableSet_Icc)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have he : {t : ℝ | x < t} ∩ Icc (0 : ℝ) 1 = Ioc x 1 :=
    Set.ext fun _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, (hx.1.trans h.1).le, h.2⟩⟩
  dsimp only
  rw [measureReal_restrict_apply (measurableSet_lt measurable_const (show Measurable (fun t : ℝ => t) from measurable_id)), he,
    sliceLen, zero_mul, one_mul, sub_zero, min_eq_right (upperTail_le_totalMass ν hx.1.le),
    max_eq_right (show 0 ≤ upperTail ν x from measureReal_nonneg)]
  rfl

private theorem slice_integrable (α β : ℝ) :
    IntegrableOn (fun x => sliceLen α β (totalMass ν) (upperTail ν x)) (Ioo (0 : ℝ) 1) := by
  let f := fun x => sliceLen α β (totalMass ν) (upperTail ν x)
  have hm : Antitone f := fun _ _ h => max_le_max le_rfl
    (sub_le_sub (min_le_min le_rfl (upperTail_antitone ν h)) le_rfl)
  refine (integrable_const (f 0)).mono' hm.measurable.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  change ‖f x‖ ≤ f 0
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ f x from le_max_left _ _)]
  exact hm hx.1.le

private theorem sliceLen_sub {h : ℝ} (hh : 0 ≤ h) (hab : α ≤ β) (y : ℝ) :
    sliceLen α β h y = min (β * h) y - min (α * h) y := by
  have hle := mul_le_mul_of_nonneg_right hab hh
  unfold sliceLen
  rcases le_total (α * h) y with hj | hj
  · rw [min_eq_left hj, max_eq_right (sub_nonneg.mpr (le_min hle hj))]
  · rw [min_eq_right hj, min_eq_right (hj.trans hle), max_eq_left (sub_nonpos.mpr hj), sub_self]

theorem quantileInt_add_adjacent (hag : α ≤ γ) (hgb : γ ≤ β) :
    quantileInt ν α γ + quantileInt ν γ β = quantileInt ν α β := by
  unfold quantileInt
  rw [← integral_add (slice_integrable ν α γ) (slice_integrable ν γ β)]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x _
  dsimp only
  have hh := totalMass_nonneg ν
  rw [sliceLen_sub hh hag, sliceLen_sub hh hgb, sliceLen_sub hh (hag.trans hgb)]
  ring

theorem sliceLen_stability (hα : 0 ≤ α) (hβ : 0 ≤ β) (h h' y y' : ℝ) :
    |sliceLen α β h y - sliceLen α β h' y'| ≤ (α + β) * |h - h'| + |y - y'| := by
  unfold sliceLen
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (abs_min_sub_min_le_max _ _ _ _) le_rfl).trans ?_)
  rw [← mul_sub, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hβ, abs_of_nonneg hα, add_mul]
  rcases le_total (β * |h - h'|) |y - y'| with hy | hy
  · rw [max_eq_right hy]
    linarith only [mul_nonneg hβ (abs_nonneg (h - h'))]
  · rw [max_eq_left hy]
    linarith only [abs_nonneg (y - y')]

variable (ν' : Measure ℝ) [IsFiniteMeasure ν'] {B : ℝ}

theorem quantileInt_stability (hα : 0 ≤ α) (hab : α ≤ β)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |upperTail ν x - upperTail ν' x| ≤ B) :
    |quantileInt ν α β - quantileInt ν' α β| ≤
      (α + β) * |totalMass ν - totalMass ν'| + B := by
  unfold quantileInt
  rw [← integral_sub (slice_integrable ν α β) (slice_integrable ν' α β), ← Real.norm_eq_abs]
  have vol : volume.real (Ioo (0 : ℝ) 1) = 1 := by norm_num [Real.volume_real_Ioo]
  apply le_trans (norm_setIntegral_le_of_norm_le_const (C :=
    (α + β) * |totalMass ν - totalMass ν'| + B) measure_Ioo_lt_top ?_)
  · rw [vol, mul_one]
  intro x hx
  rw [Real.norm_eq_abs]
  exact (sliceLen_stability hα (hα.trans hab) _ _ _ _).trans (add_le_add le_rfl (hb x hx))

theorem quantileInt_stability_two (hα : 0 ≤ α) (hab : α ≤ β) (hβ : β ≤ 1)
    (hb : ∀ x ∈ Ioo (0 : ℝ) 1, |upperTail ν x - upperTail ν' x| ≤ B) :
    |quantileInt ν α β - quantileInt ν' α β| ≤ 2 * |totalMass ν - totalMass ν'| + B :=
  (quantileInt_stability ν ν' hα hab hb).trans
    (add_le_add (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)) le_rfl)

theorem quantileInt_stability_sup (hα : 0 ≤ α) (hab : α ≤ β) (hβ : β ≤ 1) :
    |quantileInt ν α β - quantileInt ν' α β| ≤ 2 * |totalMass ν - totalMass ν'| +
      ⨆ x ∈ Icc (0 : ℝ) 1, |upperTail ν x - upperTail ν' x| := by
  apply quantileInt_stability_two ν ν' hα hab hβ
  intro x hx
  have bound (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      |upperTail ν t - upperTail ν' t| ≤ totalMass ν + totalMass ν' := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (show 0 ≤ upperTail ν t from measureReal_nonneg),
      abs_of_nonneg (show 0 ≤ upperTail ν' t from measureReal_nonneg)]
    exact add_le_add (upperTail_le_totalMass ν ht.1) (upperTail_le_totalMass ν' ht.1)
  refine le_ciSup_of_le ?_ x (le_ciSup_of_le ?_ (Ioo_subset_Icc_self hx) le_rfl)
  · refine ⟨totalMass ν + totalMass ν', ?_⟩
    rintro _ ⟨t, rfl⟩
    exact Real.iSup_le (bound t) (add_nonneg (totalMass_nonneg ν) (totalMass_nonneg ν'))
  · exact ⟨_, forall_mem_range.mpr (bound x)⟩

end Scalar


section Spectral

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
variable (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)

def posSpecMeasure (v : ℝ → ℝ) (I : Set ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞) • (F.borel.μ (comp (U11.half F p u cols v) (X 2))).restrict I

def negSpecMeasure (v : ℝ → ℝ) (I : Set ℝ) : Measure ℝ :=
  (2 : ℝ≥0∞) • ((F.borel.μ (comp (U11.half F p u cols v) (X 2))).map Neg.neg).restrict I

def posQuantileInt (I : Set ℝ) (α β : ℝ) (v : ℝ → ℝ) : ℝ :=
  quantileInt (posSpecMeasure F X p u cols v I) α β

def negQuantileInt (I : Set ℝ) (α β : ℝ) (v : ℝ → ℝ) : ℝ :=
  quantileInt (negSpecMeasure F X p u cols v I) α β

def quantileDiff (I : Set ℝ) (α β : ℝ) (v : ℝ → ℝ) : ℝ :=
  posQuantileInt F X p u cols I α β v - negQuantileInt F X p u cols I α β v

variable {I S : Set ℝ} {α β : ℝ} {v w ξ : ℝ → ℝ} {r m q : ℕ}

private theorem restricted_support (μ : Measure ℝ) (hi : I ⊆ Ioc (0 : ℝ) 1) :
    ((2 : ℝ≥0∞) • μ.restrict I) (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have he : (Icc (0 : ℝ) 1)ᶜ ∩ I = ∅ :=
    subset_empty_iff.mp fun _ ht => (ht.1 (Ioc_subset_Icc_self (hi ht.2))).elim
  rw [Measure.smul_apply, Measure.restrict_apply measurableSet_Icc.compl, he,
    measure_empty, smul_zero]

theorem posSpecMeasure_support (v : ℝ → ℝ) (hi : I ⊆ Ioc (0 : ℝ) 1) :
    posSpecMeasure F X p u cols v I (Icc (0 : ℝ) 1)ᶜ = 0 :=
  restricted_support _ hi

theorem negSpecMeasure_support (v : ℝ → ℝ) (hi : I ⊆ Ioc (0 : ℝ) 1) :
    negSpecMeasure F X p u cols v I (Icc (0 : ℝ) 1)ᶜ = 0 :=
  restricted_support _ hi

variable {F X p u cols} {J₀ U : M} {flag : Scale F p U}
  {Alg : NonUnitalStarSubalgebra ℂ M}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)

include h in
theorem quantileDiff_nullInvariant (I : Set ℝ) (α β : ℝ) :
    U23.NullInvariant (quantileDiff F X p u cols I α β) := by
  intro v w hv hw he
  simp only [quantileDiff, posQuantileInt, negQuantileInt, posSpecMeasure, negSpecMeasure,
    (h.congr hv hw he).2.2.1]

private theorem twice_finite (μ : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure ((2 : ℝ≥0∞) • μ) := by
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)

private theorem twice_real (μ : Measure ℝ) (I : Set ℝ) (hs : MeasurableSet S) :
    ((2 : ℝ≥0∞) • μ.restrict I).real S = 2 * μ.real (I ∩ S) := by
  rw [measureReal_def, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
    inter_comm, ENNReal.toReal_mul, ENNReal.toReal_ofNat, measureReal_def]

private theorem inter_tail (hi : I ⊆ Ioc (0 : ℝ) 1) (x : ℝ) :
    I ∩ Ioc x 1 = I ∩ Ioi x :=
  Set.ext fun _ => ⟨fun ht => ⟨ht.1, ht.2.1⟩, fun ht => ⟨ht.1, ht.2, (hi ht.1).2⟩⟩

include hX h

private theorem compression_sa (hv : U11.SignFun v) :
    star (comp (U11.half F p u cols v) (X 2)) = comp (U11.half F p u cols v) (X 2) := by
  rw [comp, star_mul, star_mul, (h.atSign hv).proj.sa, (hX 2).1, mul_assoc]

theorem posSpecMeasure_finite (hv : U11.SignFun v) (I : Set ℝ) :
    IsFiniteMeasure (posSpecMeasure F X p u cols v I) := by
  letI := F.borel.prob (compression_sa hX h hv)
  exact twice_finite _

theorem negSpecMeasure_finite (hv : U11.SignFun v) (I : Set ℝ) :
    IsFiniteMeasure (negSpecMeasure F X p u cols v I) := by
  letI := F.borel.prob (compression_sa hX h hv)
  exact twice_finite _

/-- Away from zero the complementary kernel contributes nothing. -/
private theorem twice_mass (hv : U11.SignFun v) (hs : MeasurableSet S) (hz : 0 ∉ S) :
    2 * (F.borel.μ (comp (U11.half F p u cols v) (X 2))).real S =
      U23.posMass F X p u cols v S := by
  have hp := (h.atSign hv).proj
  have hc := (U05.corner_iff hp).mpr ⟨X 2, rfl⟩
  have hy := compression_sa hX h hv
  have valid : ValidBorel (comp (U11.half F p u cols v) (X 2)) (chi S) := by
    refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun _ _ => ?_⟩
    unfold chi
    split <;> simp
  rw [← F.spectral_mass hy hs, II1.spectral, F.fc_corner_zero hp hc hy valid (by simp [chi, hz])]
  simp only [U23.posMass, U16.cornerIntervalMass, U05.half_trace F (h.atSign hv).tr]

theorem posSpecMeasure_real (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) (hs : MeasurableSet S) :
    (posSpecMeasure F X p u cols v I).real S = U23.posMass F X p u cols v (I ∩ S) := by
  rw [posSpecMeasure, twice_real _ _ hs]
  exact twice_mass hX h hv (hm.inter hs) fun ht => (lt_irrefl _) (hi ht.1).1

theorem negSpecMeasure_real (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) (hs : MeasurableSet S) :
    (negSpecMeasure F X p u cols v I).real S = U23.negMass F X p u cols v (I ∩ S) := by
  rw [negSpecMeasure, twice_real _ _ hs, measureReal_def, Measure.map_apply measurable_neg (hm.inter hs)]
  apply twice_mass hX h hv ((hm.inter hs).preimage measurable_neg)
  intro ht
  have hn : (-(0 : ℝ)) ∈ I ∩ S := ht
  rw [neg_zero] at hn
  exact (lt_irrefl _) (hi hn.1).1

theorem totalMass_posSpecMeasure (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) :
    totalMass (posSpecMeasure F X p u cols v I) = U23.posMass F X p u cols v I := by
  rw [totalMass, posSpecMeasure_real hX h hv hi hm measurableSet_Icc,
    inter_eq_left.mpr (hi.trans Ioc_subset_Icc_self)]

theorem totalMass_negSpecMeasure (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) :
    totalMass (negSpecMeasure F X p u cols v I) = U23.negMass F X p u cols v I := by
  rw [totalMass, negSpecMeasure_real hX h hv hi hm measurableSet_Icc,
    inter_eq_left.mpr (hi.trans Ioc_subset_Icc_self)]

theorem upperTail_posSpecMeasure (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) (x : ℝ) :
    upperTail (posSpecMeasure F X p u cols v I) x = U23.upperTailPos F X p u cols v I x := by
  rw [upperTail, posSpecMeasure_real hX h hv hi hm measurableSet_Ioc, inter_tail hi, U23.upperTailPos]

theorem upperTail_negSpecMeasure (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) (x : ℝ) :
    upperTail (negSpecMeasure F X p u cols v I) x = U23.upperTailNeg F X p u cols v I x := by
  rw [upperTail, negSpecMeasure_real hX h hv hi hm measurableSet_Ioc, inter_tail hi, U23.upperTailNeg]


theorem posSpecMeasure_neg (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) :
    posSpecMeasure F X p u cols (-v) I = negSpecMeasure F X p u cols v I := by
  letI := posSpecMeasure_finite hX h hv.neg I
  letI := negSpecMeasure_finite hX h hv I
  apply Measure.ext
  intro S hs
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  exact (posSpecMeasure_real hX h hv.neg hi hm hs).trans
    ((U23.posMass_neg_eq_negMass hX h hv (hm.inter hs)).trans
      (negSpecMeasure_real hX h hv hi hm hs).symm)

theorem negSpecMeasure_neg (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) :
    negSpecMeasure F X p u cols (-v) I = posSpecMeasure F X p u cols v I := by
  simpa only [neg_neg] using (posSpecMeasure_neg hX h hv.neg hi hm).symm

theorem posQuantileInt_neg (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) (α β : ℝ) :
    posQuantileInt F X p u cols I α β (-v) = negQuantileInt F X p u cols I α β v := by
  rw [posQuantileInt, posSpecMeasure_neg hX h hv hi hm, negQuantileInt]

theorem negQuantileInt_neg (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) (α β : ℝ) :
    negQuantileInt F X p u cols I α β (-v) = posQuantileInt F X p u cols I α β v := by
  rw [negQuantileInt, negSpecMeasure_neg hX h hv hi hm, posQuantileInt]

theorem quantileDiff_neg (hv : U11.SignFun v) (hi : I ⊆ Ioc (0 : ℝ) 1)
    (hm : MeasurableSet I) (α β : ℝ) :
    quantileDiff F X p u cols I α β (-v) = -quantileDiff F X p u cols I α β v := by
  rw [quantileDiff, quantileDiff, posQuantileInt_neg hX h hv hi hm,
    negQuantileInt_neg hX h hv hi hm, neg_sub]

theorem quantileDiff_odd (hi : I ⊆ Ioc (0 : ℝ) 1) (hm : MeasurableSet I) (α β : ℝ) :
    U23.SignOdd (quantileDiff F X p u cols I α β) :=
  fun _ hv => quantileDiff_neg hX h hv hi hm α β

section Cell

variable (hi : I ⊆ Ioc (0 : ℝ) 1) (hs : U23.DisjointElemUnion r I)
  (hα : 0 ≤ α) (hab : α ≤ β) (hβ : β ≤ 1)
include hi hs hα hab hβ

theorem posQuantileInt_lipschitz (hv : U11.SignFun v) (hw : U11.SignFun w) :
    |posQuantileInt F X p u cols I α β v - posQuantileInt F X p u cols I α β w| ≤
      24 * r * (volume (U11.diffSet v w)).toReal := by
  letI := posSpecMeasure_finite hX h hv I
  letI := posSpecMeasure_finite hX h hw I
  unfold posQuantileInt
  refine (quantileInt_stability_two _ _ hα hab hβ
    (B := 8 * r * (volume (U11.diffSet v w)).toReal) ?_).trans ?_
  · intro x _
    rw [upperTail_posSpecMeasure hX h hv hi hs.measurable,
      upperTail_posSpecMeasure hX h hw hi hs.measurable]
    exact (U23.upperTail_lipschitz hX h hv hw hs x).1
  · rw [totalMass_posSpecMeasure hX h hv hi hs.measurable,
      totalMass_posSpecMeasure hX h hw hi hs.measurable]
    linarith only [U23.posMass_lipschitz hX h hv hw hs]

theorem negQuantileInt_lipschitz (hv : U11.SignFun v) (hw : U11.SignFun w) :
    |negQuantileInt F X p u cols I α β v - negQuantileInt F X p u cols I α β w| ≤
      24 * r * (volume (U11.diffSet v w)).toReal := by
  rw [← posQuantileInt_neg hX h hv hi hs.measurable, ← posQuantileInt_neg hX h hw hi hs.measurable]
  simpa only [show U11.diffSet (-v) (-w) = U11.diffSet v w by ext; simp [U11.diffSet]] using
    posQuantileInt_lipschitz hX h hi hs hα hab hβ hv.neg hw.neg

theorem quantileDiff_lipschitz (hv : U11.SignFun v) (hw : U11.SignFun w) :
    |quantileDiff F X p u cols I α β v - quantileDiff F X p u cols I α β w| ≤
      48 * r * (volume (U11.diffSet v w)).toReal := by
  rw [quantileDiff, quantileDiff, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (posQuantileInt_lipschitz hX h hi hs hα hab hβ hv hw)
    (negQuantileInt_lipschitz hX h hi hs hα hab hβ hv hw)).trans ?_)
  exact le_of_eq (by ring)

theorem quantileDiff_continuous :
    U23.SignContinuous (quantileDiff F X p u cols I α β) := by
  intro v hv ε hε
  have hp : 0 < 48 * (r : ℝ) + 1 := by positivity
  refine ⟨ε / (48 * r + 1), div_pos hε hp, ?_⟩
  intro w hw hd
  refine (quantileDiff_lipschitz hX h hi hs hα hab hβ hv hw).trans_lt ?_
  linarith only [(lt_div_iff₀ hp).mp hd, ENNReal.toReal_nonneg (a := volume (U11.diffSet v w))]

end Cell


/-- Coordinate zero balances mass. Coordinate j+1 balances slice j.
    For m = 0 there are no slice indices, so only the mass test remains. -/
theorem balance_mass_quantiles (hi : I ⊆ Ioc (0 : ℝ) 1) (hs : U23.DisjointElemUnion r I)
    (hm : m + 1 ≤ q) (hξ : U11.SignFun ξ) :
    ∃ z ∈ coordSphere q,
      U23.posMass F X p u cols (U23.sphereSign ξ z) I =
        U23.negMass F X p u cols (U23.sphereSign ξ z) I ∧
      ∀ j : Fin m,
        posQuantileInt F X p u cols I (j.val / (m : ℝ)) ((j.val + 1 : ℝ) / m)
          (U23.sphereSign ξ z) =
        negQuantileInt F X p u cols I (j.val / (m : ℝ)) ((j.val + 1 : ℝ) / m)
          (U23.sphereSign ξ z) := by
  let a := fun j : Fin m => j.val / (m : ℝ)
  let b := fun j : Fin m => (j.val + 1 : ℝ) / m
  let g : Fin (m + 1) → (ℝ → ℝ) → ℝ :=
    Fin.cons (fun v => U23.massDiff F X p u cols v I)
      (fun j => quantileDiff F X p u cols I (a j) (b j))
  have he : ∀ i, U23.NullInvariant (g i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ _ hv hw hh => U23.massDiff_ae_eq h hv hw hh I
    | succ j => simpa only [g, Fin.cons_succ] using quantileDiff_nullInvariant h I (a j) (b j)
  have ho : ∀ i, U23.SignOdd (g i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact fun _ hv => U23.massDiff_neg hX h hv hs.measurable
    | succ j => simpa only [g, Fin.cons_succ] using quantileDiff_odd hX h hi hs.measurable (a j) (b j)
  have hc : ∀ i, U23.SignContinuous (g i) := by
    intro i
    cases i using Fin.cases with
    | zero => exact U23.massDiff_continuous hX h hs
    | succ j =>
      have hm' : (0 : ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
      have hl : 0 ≤ a j := div_nonneg (Nat.cast_nonneg _) hm'.le
      have hab : a j ≤ b j := div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hm'.le
      have hr : b j ≤ 1 := (div_le_one hm').mpr (by exact_mod_cast j.isLt)
      simpa only [g, Fin.cons_succ] using quantileDiff_continuous hX h hi hs hl hab hr
  obtain ⟨z, hz, hz0⟩ := U23.balance_odd_tests hm hξ g he ho hc
  refine ⟨z, hz, sub_eq_zero.mp (hz0 0), fun j => sub_eq_zero.mp ?_⟩
  simpa only [g, Fin.cons_succ, quantileDiff, a, b] using hz0 j.succ


/-- U24, pp. 46–47. The scalar assertions hold for arbitrary finite
    measures. The sign tests use a single fixed cell and a common sphere. -/
theorem result (hi : I ⊆ Ioc (0 : ℝ) 1) (hs : U23.DisjointElemUnion r I) :
    (∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      (∀ u, 0 ≤ u → u ≤ totalMass ν →
        ν.real (Ioc (quantile ν u) 1) ≤ u ∧ u ≤ ν.real (Icc (quantile ν u) 1)) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, ∀ u, 0 ≤ u → (x < quantile ν u ↔ u < upperTail ν x)) ∧
      (∀ α β : ℝ, 0 ≤ α → quantileInt ν α β =
        ∫ u in Ioo (α * totalMass ν) (β * totalMass ν), quantile ν u) ∧
      (totalMass ν = 0 → ∀ α β, quantileInt ν α β = 0) ∧
      (∀ (ν' : Measure ℝ) [IsFiniteMeasure ν'], ∀ α β, 0 ≤ α → α ≤ β → β ≤ 1 →
        |quantileInt ν α β - quantileInt ν' α β| ≤ 2 * |totalMass ν - totalMass ν'| +
          ⨆ x ∈ Icc (0 : ℝ) 1, |upperTail ν x - upperTail ν' x|)) ∧
    (∀ α β, 0 ≤ α → α ≤ β → β ≤ 1 →
      U23.NullInvariant (quantileDiff F X p u cols I α β) ∧
      U23.SignOdd (quantileDiff F X p u cols I α β) ∧
      U23.SignContinuous (quantileDiff F X p u cols I α β) ∧
      ∀ v w, U11.SignFun v → U11.SignFun w →
        let d := (volume (U11.diffSet v w)).toReal
        |posQuantileInt F X p u cols I α β v - posQuantileInt F X p u cols I α β w| ≤ 24 * r * d ∧
        |negQuantileInt F X p u cols I α β v - negQuantileInt F X p u cols I α β w| ≤ 24 * r * d ∧
        |quantileDiff F X p u cols I α β v - quantileDiff F X p u cols I α β w| ≤ 48 * r * d) ∧
    (∀ m q : ℕ, m + 1 ≤ q → ∀ ξ, U11.SignFun ξ →
      ∃ z ∈ coordSphere q,
        U23.posMass F X p u cols (U23.sphereSign ξ z) I =
          U23.negMass F X p u cols (U23.sphereSign ξ z) I ∧
        ∀ j : Fin m,
          posQuantileInt F X p u cols I (j.val / (m : ℝ)) ((j.val + 1 : ℝ) / m)
            (U23.sphereSign ξ z) =
          negQuantileInt F X p u cols I (j.val / (m : ℝ)) ((j.val + 1 : ℝ) / m)
            (U23.sphereSign ξ z)) := by
  refine ⟨?_, ?_, fun _ _ hm _ hξ => balance_mass_quantiles hX h hi hs hm hξ⟩
  · intro ν _
    exact ⟨fun _ => quantile_cut_bounds ν, fun _ hx _ => lt_quantile_iff ν hx,
      fun _ β hα => quantileInt_eq_integral_quantile ν hα β, quantileInt_zero_mass ν,
      fun ν' _ _ _ => quantileInt_stability_sup ν ν'⟩
  · intro α β hα hab hβ
    exact ⟨quantileDiff_nullInvariant h I α β, quantileDiff_odd hX h hi hs.measurable α β,
      quantileDiff_continuous hX h hi hs hα hab hβ, fun _ _ hv hw =>
        ⟨posQuantileInt_lipschitz hX h hi hs hα hab hβ hv hw,
         negQuantileInt_lipschitz hX h hi hs hα hab hβ hv hw,
         quantileDiff_lipschitz hX h hi hs hα hab hβ hv hw⟩⟩

end Spectral
end
end Compression.Work.U24
