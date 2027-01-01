import LowerFive.S2_Outside

/-! Scalar tail coordinates of positive compressions. All tails here
measure the punctured part, with the original trace. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {H b c : M}

def tailV (H : M) (s : ℝ) := F.tr (F.spectral H (cutSet s))

theorem tailV_antitone (hs : star H = H) : Antitone (tailV F H) := by
  intro s t h
  exact F.piece_trace (F.borel.mono hs (measurable_cutSet t) (measurable_cutSet s)
    (fun _ hu => ⟨lt_of_le_of_lt h hu.1,hu.2⟩))
      (F.spectral_proj hs (measurable_cutSet s))

theorem tailV_corner (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (ha : comp b (F.spectral H {0}) = 0) (s : ℝ) :
    tailV F H s = F.tr (comp b (F.spectral H (Ioi s))) := by
  rw [tailV,F.spectral_mass hs (measurable_cutSet _),punctured_mass F hb hH hs ha measurableSet_Ioi,
    Measure.real_def,Measure.real_def,puncturedLaw,Measure.restrict_apply measurableSet_Ioi]
  rfl

theorem tailV_sub (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (ha : comp b (F.spectral H {0}) = 0) {s t : ℝ} (hst : s ≤ t) :
    tailV F H s - tailV F H t = F.tr (comp b (F.spectral H (Ioc s t))) := by
  rw [tailV_corner F hb hH hs ha,tailV_corner F hb hH hs ha,← map_sub,← comp_sub]
  have he : F.spectral H (Ioi s) = F.spectral H (Ioc s t) + F.spectral H (Ioi t) := by
    have hh : chi (Ioi s) = fun u => chi (Ioc s t) u + chi (Ioi t) u := by
      funext u
      by_cases h : t < u
      · simp [chi,h,hst.trans_lt h,not_le.mpr h]
      simp [chi,h,le_of_not_gt h]
    unfold II1.spectral II1.fc
    rw [hh,F.borel.sum hs (validChi _ measurableSet_Ioc) (validChi _ measurableSet_Ioi)]
  rw [he,add_sub_cancel_right]

theorem tailV_continuous (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (ha : ∀ t : ℝ, comp b (F.spectral H {t}) = 0) : Continuous (tailV F H) := by
  apply cut_continuous F hs
  intro t ht
  exact (F.fc_corner_zero hb hH hs (validChi _ (measurableSet_singleton t))
    (by simp [chi,Ne.symm ht])).trans (ha t)

omit [WStarAlgebra M] in
theorem proj_norm (hb : Projection b) : ‖b‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := b)
  rw [hb.sa,hb.sq] at h
  nlinarith

theorem tailV_one (hb : Projection b) (hc : Projection c) : tailV F (comp b c) 1 = 0 := by
  have hn : ‖comp b c‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm hb)).trans ?_)
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm hc)).trans (proj_norm hb))
  have hs := sa_comp hb hc.sa
  have he := F.borel.agree hs (validChi _ (measurable_cutSet 1)) (g := fun _ => 0)
    ⟨measurable_const,_,fun _ _ => le_rfl⟩ (by
      intro t ht
      simp [chi,cutSet,not_lt.mpr ((le_abs_self t).trans (ht.trans hn))])
  rw [F.borel.scalar hs,zero_smul] at he
  rw [tailV,II1.spectral,II1.fc,he,map_zero]

theorem tailV_zero (hb : Projection b) (hc : Projection c)
    (ha : comp b (F.spectral (comp b c) {0}) = 0) : tailV F (comp b c) 0 = F.tr b := by
  let H := comp b c
  let p := F.spectral H (Iic 0)
  have hs : star H = H := sa_comp hb hc.sa
  have hp : Projection p := F.spectral_proj hs measurableSet_Iic
  have hcomm : p*H = H*p := F.fc_commute hs rfl (validChi _ measurableSet_Iic)
  have hpos : 0 ≤ F.tr (H*p) := by
    have hh := F.n2sq_nonneg (c*b*p)
    rw [II1.n2sq,star_mul,star_mul,hp.sa,hb.sa,hc.sa,← mul_assoc,mul_assoc p _ (c*b),
      ← mul_assoc (b*c) c b,mul_assoc b c c,hc.sq] at hh
    change 0 ≤ F.tr (p*H*p) at hh
    rwa [hcomm,mul_assoc,hp.sq] at hh
  have hneg : 0 ≤ F.tr (-(H*p)) := by
    have hv : ValidBorel H (fun t => -(t:ℂ)) :=
      ⟨Complex.measurable_ofReal.neg,‖H‖,fun t ht => by simpa using ht⟩
    have hv' := validChi H (S := Iic 0) measurableSet_Iic
    have hx : ValidBorel H (fun t => -(t:ℂ)*chi (Iic 0) t) := by
      refine ⟨hv.1.mul hv'.1,‖H‖,fun t ht => ?_⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (valid_chi_bound _ _)).trans (by simpa using ht)
    have h0 := F.borel.pos hs hx (by
      intro t _
      by_cases ht : t ≤ 0
      · simp [chi,ht]
      simp [chi,ht])
    have hc' : ValidBorel H (fun t => (t:ℂ)) :=
      ⟨Complex.measurable_ofReal,‖H‖,fun t ht => by simpa using ht⟩
    have hval : F.borel.val H (fun t => -(t:ℂ)) = -H := by
      have hh := F.borel.sum hs hv hc'
      simp only [neg_add_cancel,F.borel.coord hs,F.borel.scalar hs,zero_smul] at hh
      exact eq_neg_of_add_eq_zero_left hh.symm
    rw [F.borel.prod hs hv hv',hval,neg_mul] at h0
    obtain ⟨v,hv⟩ := h0
    change 0 ≤ F.tr (-(H * F.borel.val H (chi (Iic 0))))
    rw [hv]
    exact F.n2sq_nonneg _
  rw [map_neg] at hneg
  have hz : c*b*p = 0 := by
    apply F.faithful
    rw [star_mul,star_mul,hp.sa,hb.sa,hc.sa,← mul_assoc,mul_assoc p _ (c*b),
      ← mul_assoc (b*c) c b,mul_assoc b c c,hc.sq]
    change F.tr (p*H*p) = 0
    rw [hcomm,mul_assoc,hp.sq]
    linarith
  have hcp : H*p = 0 := by rw [show H=b*c*b from rfl,mul_assoc,mul_assoc,← mul_assoc c,hz,mul_zero]
  have hb0 : b*p = 0 := by
    apply no_eigen F hs 0 ha (by rw [← mul_assoc,hb.sq])
    rw [← mul_assoc,show H*b=H from (corner_comp hb c).2,hcp,Complex.ofReal_zero,zero_smul]
  have he : F.spectral H (Ioi 0) + p = 1 := by
    have he : (fun t => chi (Ioi 0) t + chi (Iic 0) t) = fun _ => (1:ℂ) := by
      funext t
      rcases le_or_gt t 0 with h|h
      · simp [chi,h,not_lt.mpr h]
      simp [chi,h,not_le.mpr h]
    have h := F.borel.sum hs (validChi _ (S := Ioi 0) measurableSet_Ioi)
      (validChi _ (S := Iic 0) measurableSet_Iic)
    rw [he,F.borel.scalar hs,one_smul] at h
    exact h.symm
  rw [tailV_corner F hb (corner_comp hb c) hs ha]
  change F.tr (comp b (F.spectral H (Ioi 0))) = _
  rw [eq_sub_of_add_eq he,comp,mul_sub,mul_one,hb0,sub_zero,hb.sq]

theorem edge_zero {σ : ℝ} (hb : Projection b) (hc : Projection c)
    (hr : F.tr b = (1-σ)/2) (hs : 0 ≤ σ) (hs' : σ < 1)
    (h : Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ)
    (ha : ∀ t : ℝ, comp b (F.spectral (comp b c) {t}) = 0) :
    tailV F (comp b c) (1-σ^2) = 0 := by
  rcases hs.eq_or_lt with he | he
  · rw [← he]
    simpa using tailV_one F hb hc
  let H := comp b c
  have ht : star H = H := sa_comp hb hc.sa
  have ha' := tailV_continuous F hb (corner_comp hb c) ht ha
  have hh : Set.EqOn (tailV F H) (fun _ => tailV F H 1) (Ioo (1-σ^2) 1) := by
    intro u hu
    apply sub_eq_zero.mp
    exact (tailV_sub F hb (corner_comp hb c) ht (ha 0) hu.2.le).trans
      (outside_mass F hb hc hr he hs' h hu.1 hu.2)
  have hv := hh.closure ha' continuous_const
  have hle : 1-σ^2 < 1 := by nlinarith
  rw [closure_Ioo hle.ne] at hv
  exact (hv (show 1-σ^2 ∈ Icc _ _ from ⟨le_rfl,hle.le⟩)).trans (tailV_one F hb hc)

theorem tail_strict {σ : ℝ} (hb : Projection b) (hc : Projection c)
    (hr : F.tr b = (1-σ)/2) (hs : 0 ≤ σ) (hs' : σ < 1)
    (h : Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ)
    (ha : comp b (F.spectral (comp b c) {0}) = 0) :
    StrictAntiOn (tailV F (comp b c)) (Icc 0 (1-σ^2)) := by
  intro s h₁ t h₂ hst
  obtain ⟨l,hsl,hlt⟩ := exists_between hst
  obtain ⟨r,hlr,hrt⟩ := exists_between hlt
  have hl := h₁.1.trans_lt hsl
  have hu := hrt.trans_le h₂.2
  have hv := sa_comp hb hc.sa
  have hm := tailV_antitone F hv
  refine lt_of_le_of_lt (hm hrt.le) (lt_of_lt_of_le ?_ (hm hsl.le))
  apply sub_pos.mp
  rw [tailV_sub F hb (corner_comp hb c) hv ha hlr.le,projection_density F hb hc hr hs hs' h hl hlr hu]
  have hsub : Icc l r ⊆ Ioo 0 (1-σ^2) :=
    fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hu⟩
  rw [← intervalIntegral.integral_of_le hlr.le]
  exact intervalIntegral.integral_pos hlr ((density_continuous hs).mono hsub)
    (fun _ ht => (density_positive hs hs' (hsub (Ioc_subset_Icc_self ht))).le)
    ⟨l,⟨le_rfl,hlr.le⟩,density_positive hs hs' ⟨hl,hlr.trans hu⟩⟩

end Compression.LowerFive.Ch02_03_04
