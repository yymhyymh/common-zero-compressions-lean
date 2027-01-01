import LowerFive.S2_Rows

/-! Transport on the surviving part of the spectrum. The endpoint of
the cut is handled using the zero singleton mass in the original corner. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {b H : M}

theorem law_cdf (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (ha : comp b (F.spectral H {0}) = 0) (x : ℝ) :
    (puncturedLaw F H).real (Iic x) = F.tr b - tailV F H x := by
  haveI := F.borel.prob hs
  haveI : IsFiniteMeasure (puncturedLaw F H) := by unfold puncturedLaw; infer_instance
  have ht : (puncturedLaw F H).real univ = F.tr b := by
    rw [← punctured_mass F hb hH hs ha MeasurableSet.univ]
    have h : chi univ = fun _ => 1 := by ext1; simp [chi]
    rw [II1.spectral,II1.fc,h,F.borel.scalar hs,one_smul,comp_id hb]
  rw [← compl_Ioi,measureReal_compl measurableSet_Ioi,ht,tailV_corner F hb hH hs ha,
    punctured_mass F hb hH hs ha measurableSet_Ioi]

theorem uniform_strict : StrictAntiOn uniformTail (Icc (0:ℝ) 1) := by
  intro x hx y hy h
  apply div_lt_div_of_pos_right _ (by positivity : 0 < 2*Real.pi)
  exact Real.arccos_lt_arccos (by linarith [hx.1]) (by linarith) (by linarith [hy.2])

variable (FT : FreeTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10 : ℝ)⁻¹ ^ 12)

theorem original_cdf {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (puncturedLaw F (v₀ FT)).real (Iic x) = 1/2 - uniformTail x := by
  have hb := originalQ_proj FT 0
  rw [law_cdf (H := v₀ FT) hb (corner_comp hb _) (v₀_sa FT) (original_atomless FT 0 1 (by decide) 0),
    originalQ_tr,original_tail FT hx]

theorem ref_cdf (x : ℝ) :
    (puncturedLaw F (refV FT e he hu)).real (Iic x) = (1-bias e)/2 - Gtail FT e he hu x := by
  obtain ⟨ha,hb,ht,_⟩ := ref_spec FT e he hu
  exact (law_cdf ha (corner_comp ha _) (sa_comp ha hb.sa) (ref_no_atoms FT e he hu 0) x).trans
    (congrArg (· - Gtail FT e he hu x) ht)

include hu in
theorem mass_balance : (1-e)*((1-bias e)/2) = 1/2-e := by
  have h : 0 < 1-e := by linarith [small_e e hu]
  unfold bias
  field_simp
  ring

theorem uniform_above {t : ℝ} (ht : t < topLevel FT e he hu) :
    e < uniformTail t := by
  obtain ⟨hs,he'⟩ := level_spec FT e he hu
  apply lt_of_eq_of_lt he'.symm
  rcases le_total t 0 with ht0|ht0
  · exact (uniform_strict ⟨le_rfl,zero_le_one⟩ ⟨hs.1.le,hs.2.le⟩ hs.1).trans_le
      (uniformTail_anti ht0)
  exact uniform_strict ⟨ht0,ht.le.trans hs.2.le⟩ ⟨hs.1.le,hs.2.le⟩ ht

theorem ψ_preimage {x : ℝ} (hx : x ∈ Ico 0 (bandEnd (bias e))) :
    ∃ v ∈ Icc (0:ℝ) 1, ψ FT e he hu ⁻¹' (Iic x) ∩ Iic (topLevel FT e he hu) = Iic v ∧
      uniformTail v = e+(1-e)*Gtail FT e he hu x := by
  let s := topLevel FT e he hu
  let G := Gtail FT e he hu
  let a := bandEnd (bias e)
  obtain ⟨hs,he'⟩ := level_spec FT e he hu
  obtain ⟨_,h0,h1,hG,_⟩ := Gtail_spec FT e he hu
  have hs' : s ∈ Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2.le⟩
  have hd : 0 < 1-e := by linarith [small_e e hu]
  have hx' : x ∈ Icc 0 a := ⟨hx.1,hx.2.le⟩
  have ha : 0 < a := lt_of_le_of_lt hx.1 hx.2
  have hg : 0 < G x := h1 ▸ hG hx' ⟨ha.le,le_rfl⟩ hx.2
  have hg' : G x ≤ (1-bias e)/2 :=
    (hG.antitoneOn ⟨le_rfl,ha.le⟩ hx' hx.1).trans h0.le
  let q := e+(1-e)*G x
  have hq : e < q := lt_add_of_pos_right _ (mul_pos hd hg)
  have hq' : q ≤ 1/2 := by
    have h := mul_le_mul_of_nonneg_left hg' hd.le
    rw [mass_balance e hu] at h
    unfold q
    linarith
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hs.1.le uniformTail_cont.continuousOn
    (show q ∈ Icc (uniformTail s) (uniformTail 0) from
      ⟨he'.le.trans hq.le,hq'.trans uniformTail_zero.ge⟩)
  have hv1 : v ∈ Icc (0:ℝ) 1 := ⟨hv.1,hv.2.trans hs'.2⟩
  obtain ⟨hm,_,_,hf⟩ := ψ_spec FT e he hu
  obtain ⟨hvx,hgv⟩ := hf v (hq.trans_eq hv'.symm)
  have heq : ψ FT e he hu v = x := by
    apply hG.injOn hvx hx'
    rw [hgv,hv']
    exact (div_eq_iff hd.ne').mpr (by unfold q G; ring)
  refine ⟨v,hv1,?_,hv'⟩
  ext1 t
  change (ψ FT e he hu t ≤ x ∧ t ≤ s) ↔ t ≤ v
  constructor
  · rintro ⟨ht,ht'⟩
    apply le_of_not_gt
    intro hvt
    have hU := uniform_strict hv1 ⟨hv.1.trans hvt.le,ht'.trans hs'.2⟩ hvt
    have htx := le_antisymm ht (heq.ge.trans (hm hvt.le))
    by_cases h : e < uniformTail t
    · have hh := (hf t h).2
      rw [htx,← heq,hgv] at hh
      exact (div_lt_div_of_pos_right (sub_lt_sub_right hU e) hd).ne hh.symm
    · have hu1 : ψ FT e he hu t = 1 := if_neg h
      have hxa := hx.2
      unfold bandEnd at hxa
      linarith [sq_nonneg (bias e)]
  · intro ht
    exact ⟨(hm ht).trans heq.le,ht.trans hv.2⟩

theorem ψ_cdf (x : ℝ) :
    let μ := puncturedLaw F (v₀ FT)
    let ν := puncturedLaw F (refV FT e he hu)
    μ.real (ψ FT e he hu ⁻¹' Iic x ∩ Iic (topLevel FT e he hu)) =
      (1-e) * ν.real (Iic x) := by
  let s := topLevel FT e he hu
  let a := bandEnd (bias e)
  let μ := puncturedLaw F (v₀ FT)
  let ν := puncturedLaw F (refV FT e he hu)
  obtain ⟨ha,hb,_,_⟩ := ref_spec FT e he hu
  have hs : star (refV FT e he hu) = refV FT e he hu := sa_comp ha hb.sa
  haveI := F.borel.prob (v₀_sa FT)
  haveI := F.borel.prob hs
  haveI : IsFiniteMeasure μ := by unfold μ puncturedLaw; infer_instance
  haveI : IsFiniteMeasure ν := by unfold ν puncturedLaw; infer_instance
  obtain ⟨_,h0,h1,_⟩ := Gtail_spec FT e he hu
  dsimp only
  rcases lt_or_ge x 0 with hx|hx
  · have hz : ν.real (Iic 0) = 0 := (ref_cdf FT e he hu 0).trans (sub_eq_zero.mpr h0.symm)
    have hzx : ν.real (Iic x) = 0 := measureReal_mono_null (Iic_subset_Iic.mpr hx.le) hz
    have hem : ψ FT e he hu ⁻¹' Iic x = ∅ := by
      ext1 t
      change (ψ FT e he hu t ≤ x) ↔ False
      rw [iff_false]
      exact fun h => not_le.mpr hx (((ψ_spec FT e he hu).2.1 t).1.trans h)
    rw [hzx,hem,empty_inter,measureReal_empty,mul_zero]
  rw [ref_cdf]
  rcases lt_or_ge x a with hu'|hu'
  · obtain ⟨v,hv,hv',he'⟩ := ψ_preimage FT e he hu ⟨hx,hu'⟩
    rw [hv',original_cdf FT hv,he',mul_sub,mass_balance e hu]
    ring
  have hGx : Gtail FT e he hu x = 0 := by
    apply le_antisymm ((tailV_antitone F hs hu').trans h1.le)
    exact F.traceFacts.nonneg (F.spectral_proj hs (measurable_cutSet x))
  obtain ⟨hsi,he'⟩ := level_spec FT e he hu
  have hz : μ.real {s} = 0 := by
    have hp := originalQ_proj FT 0
    unfold μ
    rw [← punctured_mass F (H := v₀ FT) hp (corner_comp hp _) (v₀_sa FT)
      (original_atomless FT 0 1 (by decide) 0) (measurableSet_singleton s)]
    exact (congrArg F.tr (original_atomless FT 0 1 (by decide) s)).trans (map_zero _)
  have heq : μ.real (Iio s) = μ.real (Iic s) := by
    rw [← Iio_union_right,measureReal_union (by simp) (measurableSet_singleton s),hz,add_zero]
  rw [hGx,sub_zero,mass_balance e hu]
  conv_rhs => rw [← he',← original_cdf FT ⟨hsi.1.le,hsi.2.le⟩]
  apply le_antisymm (measureReal_mono inter_subset_right)
  rw [← heq]
  refine measureReal_mono ?_
  intro t ht
  exact ⟨((ψ_spec FT e he hu).2.2.2 t (uniform_above FT e he hu ht)).1.2.trans hu',
    (mem_Iio.mp ht).le⟩

theorem transport_law :
    Measure.map (ψ FT e he hu)
      ((puncturedLaw F (v₀ FT)).restrict (Iic (topLevel FT e he hu))) =
      ENNReal.ofReal (1-e) • puncturedLaw F (refV FT e he hu) := by
  obtain ⟨ha,hb,_,_⟩ := ref_spec FT e he hu
  have hs : star (refV FT e he hu) = refV FT e he hu := sa_comp ha hb.sa
  haveI := F.borel.prob (v₀_sa FT)
  haveI := F.borel.prob hs
  haveI : IsFiniteMeasure (puncturedLaw F (v₀ FT)) := by unfold puncturedLaw; infer_instance
  haveI : IsFiniteMeasure (puncturedLaw F (refV FT e he hu)) := by unfold puncturedLaw; infer_instance
  have hm := (ψ_bounded FT e he hu).1
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply hm measurableSet_Iic,Measure.restrict_apply (hm measurableSet_Iic),
    Measure.smul_apply,smul_eq_mul]
  apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith [small_e e hu] : 0 ≤ 1-e)]
  exact ψ_cdf FT e he hu x

end Compression.LowerFive.Ch02_03_04
