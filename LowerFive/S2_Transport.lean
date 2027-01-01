import LowerFive.S2_Rotation

/-! The reference measure and the transported projection are constructed
inside the original tracial algebra. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} (FT : FreeTriple F)
variable (e : ℝ) (he : 0 < e) (hu : e ≤ (10 : ℝ)⁻¹ ^ 12)

def bias := e/(1-e)

include hu in
theorem small_e : e < 1/2 := by norm_num at hu; linarith

include he hu in
theorem bias_bounds : 0 ≤ bias e ∧ bias e < 1 := by
  have h := small_e e hu
  have hd : 0 < 1-e := by linarith
  exact ⟨(div_pos he hd).le,(div_lt_one hd).mpr (by linarith)⟩

def refA := Classical.choose (reference_pair FT (bias_bounds e he hu).1 (bias_bounds e he hu).2)
def refB := Classical.choose (Classical.choose_spec
  (reference_pair FT (bias_bounds e he hu).1 (bias_bounds e he hu).2))
def refV := comp (refA FT e he hu) (refB FT e he hu)
def Gtail := tailV F (refV FT e he hu)
def ψ := shiftQuantile (Gtail FT e he hu) (bias e) e

theorem ref_spec :
    let a := refA FT e he hu
    let b := refB FT e he hu
    let p := (1-bias e)/2
    Projection a ∧ Projection b ∧ F.tr a=p ∧ F.tr b=p ∧
      Alternating F a ((2:ℝ) • b - 1) p (bias e) :=
  Classical.choose_spec (Classical.choose_spec
    (reference_pair FT (bias_bounds e he hu).1 (bias_bounds e he hu).2))

theorem ref_no_atoms (t : ℝ) :
    comp (refA FT e he hu) (F.spectral (refV FT e he hu) {t}) = 0 := by
  obtain ⟨ha,hb,ht,_,h⟩ := ref_spec FT e he hu
  obtain ⟨hs,hs'⟩ := bias_bounds e he hu
  let b := refB FT e he hu
  have hsa : star ((2:ℝ) • b - 1) = (2:ℝ) • b - 1 := by simp [b,hb.sa]
  have hx : ((2:ℝ) • b - 1)*((2:ℝ) • b - 1) = 1 := by
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hb.sq,mul_one,one_mul]
    module
  exact projection_compression_atomless F ha hb
    (compression_atomless F ha hsa hx ht hs (by linarith) (by linarith) h) t

theorem Gtail_spec :
    let G := Gtail FT e he hu
    let a := bandEnd (bias e)
    Continuous G ∧ G 0=(1-bias e)/2 ∧ G a=0 ∧ StrictAntiOn G (Icc 0 a) ∧
      ∀ t ∈ Icc 0 a, 0 ≤ uniformTail t - G t ∧ uniformTail t - G t ≤ bias e/2 := by
  obtain ⟨ha,hb,ht,_,h⟩ := ref_spec FT e he hu
  obtain ⟨hs,hs'⟩ := bias_bounds e he hu
  have hn := ref_no_atoms FT e he hu
  exact ⟨tailV_continuous F ha (corner_comp ha _) (sa_comp ha hb.sa) hn,
    (tailV_zero F ha hb (hn 0)).trans ht,edge_zero F ha hb ht hs hs' h hn,
    tail_strict F ha hb ht hs hs' h (hn 0),fun _ => tail_excess ha hb ht hs hs' h hn⟩

theorem ψ_spec :
    let f := ψ FT e he hu
    Monotone f ∧ (∀ t, f t ∈ Icc (0:ℝ) 1) ∧
    (∀ t, |theta (f t) - theta t| ≤ 2*(Real.pi*e)) ∧
    (∀ t, e < uniformTail t → f t ∈ Icc 0 (bandEnd (bias e)) ∧
      Gtail FT e he hu (f t) = (uniformTail t-e)/(1-e)) := by
  obtain ⟨h,h0,h1,hG,hc⟩ := Gtail_spec FT e he hu
  have ha := bandEnd_pos (bias_bounds e he hu).1 (bias_bounds e he hu).2
  have hu' := small_e e hu
  refine ⟨shift_mono he hu' rfl ha h h0 h1 hG,shift_range he hu' rfl ha h h0 h1,
    ?_,fun _ => shift_spec he hu' rfl ha h h0 h1⟩
  intro t
  rw [← mul_assoc]
  exact shift_angle he hu' rfl ha h h0 h1 hc t

theorem ψ_bounded : BoundedReal (ψ FT e he hu) :=
  unit_bounded (ψ_spec FT e he hu).1.measurable (ψ_spec FT e he hu).2.1

theorem level_spec :
    let s := topLevel FT e he hu
    s ∈ Ioo (0:ℝ) 1 ∧ uniformTail s = e := by
  let s := topLevel FT e he hu
  have h : tailV F (v₀ FT) s=e := (topE_spec FT e he hu).2.1
  have hm := tailV_antitone F (v₀_sa FT)
  have h0 : 0 < s := by
    apply lt_of_not_ge
    intro ht
    have h' := hm ht
    rw [h,original_tail FT (show (0:ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩),uniformTail_zero] at h'
    exact not_le.mpr (small_e e hu) h'
  have h1 : s < 1 := by
    apply lt_of_not_ge
    intro ht
    have h' := hm ht
    rw [h,original_tail FT (show (1:ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩),uniformTail_one] at h'
    exact not_le.mpr he h'
  exact ⟨⟨h0,h1⟩,(original_tail FT ⟨h0.le,h1.le⟩).symm.trans h⟩

theorem ψ_top {t : ℝ} (ht : topLevel FT e he hu ≤ t) : ψ FT e he hu t=1 := by
  have h := uniformTail_anti ht
  rw [(level_spec FT e he hu).2] at h
  exact if_neg (not_lt.mpr h)

def polarU := (F.pol (cross (originalQ FT 0) (originalQ FT 1))).v
def newB := rotate F (originalQ FT 0) (polarU FT) (v₀ FT) (ψ FT e he hu)
def rowB := newB FT e he hu - topE FT e he hu

theorem polarU_spec :
    EquivBy (originalQ FT 0) (1-originalQ FT 0) (polarU FT) ∧
    rotate F (originalQ FT 0) (polarU FT) (v₀ FT) clamp = originalQ FT 1 :=
  rotate_origin F (originalQ_proj FT 0) (originalQ_proj FT 1) (originalQ_tr FT 0)
    (original_atomless FT 0 1 (by decide))

theorem newB_spec :
    let P := newB FT e he hu
    Projection P ∧ F.tr P = 1/2 ∧
      ‖((2:ℝ) • P - 1) - FT.X₀ 1‖ < 4 * Real.pi * e := by
  have hb := originalQ_proj FT 0
  have hH : InCorner (originalQ FT 0) (v₀ FT) := corner_comp hb (originalQ FT 1)
  obtain ⟨hu',h₀⟩ := polarU_spec FT
  obtain ⟨_,hr,ha,_⟩ := ψ_spec FT e he hu
  have hf := ψ_bounded FT e he hu
  obtain ⟨hP,ht⟩ := rotate_spec F hb hu' hH (v₀_sa FT) hf hr
  have hn := rotate_norm F hb hu' hH (v₀_sa FT) hf hr (mul_pos Real.pi_pos he) ha
  rw [h₀] at hn
  refine ⟨hP,ht.trans (originalQ_tr FT 0),?_⟩
  have heq : (2:ℝ) • originalQ FT 1 - 1 = FT.X₀ 1 := positiveHalf_center _
  rw [← heq,sub_sub_sub_cancel_right,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  unfold newB
  linarith

end Compression.LowerFive.Ch02_03_04
