import LowerFive.S2_Tails

/-! Comparison with the uniform angular law and the monotone coordinate change. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable {F : II1 M} {b c : M} {σ u : ℝ}

def theta (u : ℝ) := Real.arccos (2*u-1)
def uniformTail (u : ℝ) := theta u / (2*Real.pi)
def bandEnd (σ : ℝ) := 1-σ^2

theorem uniformTail_cont : Continuous uniformTail := by
  unfold uniformTail theta
  fun_prop

theorem uniformTail_zero : uniformTail 0 = 1/2 := by
  simp only [uniformTail,theta,mul_zero,_root_.zero_sub,Real.arccos_neg_one]
  field_simp
  ring

theorem uniformTail_one : uniformTail 1 = 0 := by
  norm_num [uniformTail,theta]

theorem uniformTail_deriv (hu : u ∈ Ioo 0 1) : HasDerivAt uniformTail (-density 0 u) u := by
  have hi : 2*u-1 ∈ Ioo (-1:ℝ) 1 := ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hp : 0 < u*(1-u) := mul_pos hu.1 (sub_pos.mpr hu.2)
  have hc : Real.cos (Real.arcsin (2*u-1)) = 2*Real.sqrt (u*(1-u)) := by
    rw [Real.cos_arcsin, show 1-(2*u-1)^2 = 2^2 * (u*(1-u)) by ring,Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  have hd : HasDerivAt Real.arcsin (2*Real.sqrt (u*(1-u)))⁻¹ (2*u-1) := by
    rw [← hc]
    apply HasDerivAt.of_local_left_inverse Real.continuous_arcsin.continuousAt (sin_deriv _)
    · rw [hc]; positivity
    · filter_upwards [isOpen_Ioo.mem_nhds hi] with y hy
      exact Real.sin_arcsin hy.1.le hy.2.le
  have he := hd.comp u (((hasDerivAt_id' u).const_mul 2).sub_const 1)
  have eq := (he.const_sub (Real.pi/2)).div_const (2*Real.pi)
  convert eq using 1
  rw [density_formula (by simpa using hu : u ∈ Ioo 0 (1-(0:ℝ)^2))]
  simp only [zero_pow (by decide : 2 ≠ 0),sub_zero,mul_one]
  have hh := Real.sq_sqrt hp.le
  have h₁ := hu.1
  have h₂ := sub_pos.mpr hu.2
  rw [show 2*Real.pi*u*(1-u) = 2*Real.pi*(Real.sqrt (u*(1-u)))^2 by rw [hh]; ring]
  have h₃ := Real.sqrt_pos.mpr hp
  field_simp
  ring

theorem uniformTail_sub {l r : ℝ} (hl : 0 < l) (hr : r < 1) (hlr : l ≤ r) :
    uniformTail l - uniformTail r = ∫ t in Ioc l r, density 0 t := by
  have hsub : Icc l r ⊆ Ioo 0 (1-(0:ℝ)^2) := by
    norm_num
    exact fun t ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  have hi := ((density_continuous (σ := 0) le_rfl).mono hsub).neg
  have hderiv (t : ℝ) (ht : t ∈ uIcc l r) : HasDerivAt uniformTail (-density 0 t) t := by
    rw [uIcc_of_le hlr] at ht
    exact uniformTail_deriv ⟨hl.trans_le ht.1,ht.2.trans_lt hr⟩
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hi.intervalIntegrable_of_Icc hlr)
  rw [intervalIntegral.integral_of_le hlr,integral_neg] at h
  linarith

theorem bandEnd_pos (hs : 0 ≤ σ) (hs' : σ < 1) : 0 < bandEnd σ := by
  unfold bandEnd
  nlinarith

/-- The cumulative excess of the original unnormalized measure is
monotone, with endpoints σ/2 and the original tail at the band edge. -/
theorem tail_excess (hb : Projection b) (hc : Projection c)
    (hr : F.tr b = (1-σ)/2) (hs : 0 ≤ σ) (hs' : σ < 1)
    (h : Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ)
    (ha : ∀ t : ℝ, comp b (F.spectral (comp b c) {t}) = 0)
    (hu : u ∈ Icc 0 (bandEnd σ)) :
    0 ≤ uniformTail u - tailV F (comp b c) u ∧
      uniformTail u - tailV F (comp b c) u ≤ σ/2 := by
  let G := fun t => uniformTail t - tailV F (comp b c) t
  have hv := sa_comp hb hc.sa
  have ht := tailV_continuous F hb (corner_comp hb c) hv ha
  have hg : Continuous G := uniformTail_cont.sub ht
  have hle (l r : ℝ) (hl : 0 < l) (hu : r < bandEnd σ) (hlr : l < r) :
      G r ≤ G l := by
    have h₀ : r < 1 := by unfold bandEnd at hu; nlinarith
    have hsub : Icc l r ⊆ Ioo 0 (1-σ^2) :=
      fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt hu⟩
    have hsub' : Icc l r ⊆ Ioo 0 (1-(0:ℝ)^2) := by
      norm_num
      exact fun _ ht => ⟨hl.trans_le ht.1,ht.2.trans_lt h₀⟩
    have ha' := ((density_continuous hs).mono hsub).integrableOn_Icc (μ := volume)
    have hb' := ((density_continuous (σ := 0) le_rfl).mono hsub').integrableOn_Icc (μ := volume)
    have hi : (∫ t in Ioc l r, density σ t) ≤ ∫ t in Ioc l r, density 0 t :=
      setIntegral_mono_on (ha'.mono_set Ioc_subset_Icc_self) (hb'.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc (fun _ h => density_dominated (hsub (Ioc_subset_Icc_self h)))
    rw [← projection_density F hb hc hr hs hs' h hl hlr hu,
      ← tailV_sub F hb (corner_comp hb c) hv (ha 0) hlr.le,
      ← uniformTail_sub hl h₀ hlr.le] at hi
    unfold G
    linarith
  have ha₀ : G 0 = σ/2 := by
    unfold G
    rw [uniformTail_zero,tailV_zero F hb hc (ha 0),hr]; ring
  have ha₁ : 0 ≤ G (bandEnd σ) := by
    unfold G bandEnd uniformTail theta
    rw [edge_zero F hb hc hr hs hs' h ha,sub_zero]
    exact div_nonneg (Real.arccos_nonneg _) (by positivity)
  have hpos := bandEnd_pos hs hs'
  suffices ht : Icc (0:ℝ) (bandEnd σ) ⊆ {v | 0 ≤ G v ∧ G v ≤ σ/2} from ht hu
  rw [← closure_Ioo hpos.ne]
  apply closure_minimal _ ((isClosed_le continuous_const hg).inter (isClosed_le hg continuous_const))
  intro t ht
  have hlo : Icc 0 t ⊆ {s | G t ≤ G s} := by
    rw [← closure_Ioo ht.1.ne]
    exact closure_minimal (fun s hs => hle s t hs.1 ht.2 hs.2)
      (isClosed_le continuous_const hg)
  have hhi : Icc t (bandEnd σ) ⊆ {s | G s ≤ G t} := by
    rw [← closure_Ioo ht.2.ne]
    exact closure_minimal (fun s hs => hle t s ht.1 hs.2 hs.1)
      (isClosed_le hg continuous_const)
  exact ⟨ha₁.trans (hhi ⟨ht.2.le,le_rfl⟩), (show G t ≤ G 0 from hlo ⟨le_rfl,ht.1.le⟩).trans_eq ha₀⟩

theorem original_tail (FT : FreeTriple F) (hu : u ∈ Icc (0:ℝ) 1) :
    tailV F (v₀ FT) u = uniformTail u := by
  have hb := originalQ_proj FT 0
  have hc := originalQ_proj FT 1
  have h : Alternating F (originalQ FT 0) ((2:ℝ) • originalQ FT 1 - 1)
      (↑((1-(0:ℝ))/2):ℂ) 0 := by
    rw [show (2:ℝ) • originalQ FT 1 - 1 = FT.X₀ 1 from positiveHalf_center _]
    simpa [originalQ] using original_pair FT 0 1 (by decide)
  have he := tail_excess hb hc (σ := (0:ℝ)) (by rw [originalQ_tr]; norm_num)
    le_rfl zero_lt_one (by simpa using h) (original_atomless FT 0 1 (by decide))
    (u := u) (by simpa [bandEnd] using hu)
  unfold v₀
  linarith [he.1,he.2]

def quantile (G : ℝ → ℝ) (a q : ℝ) : ℝ := by
  classical
  exact if h : ∃ v ∈ Icc (0:ℝ) a, G v = q then Classical.choose h else 0

theorem quantile_spec {G : ℝ → ℝ} {a q : ℝ} (ha : 0 ≤ a) (hc : Continuous G)
    (hq : q ∈ Icc (G a) (G 0)) :
    quantile G a q ∈ Icc (0:ℝ) a ∧ G (quantile G a q) = q := by
  have h : ∃ v ∈ Icc (0:ℝ) a, G v = q := intermediate_value_Icc' ha hc.continuousOn hq
  unfold quantile
  rw [dif_pos h]
  exact Classical.choose_spec h

def shiftQuantile (G : ℝ → ℝ) (σ e t : ℝ) :=
  if e < uniformTail t then quantile G (bandEnd σ) ((uniformTail t-e)/(1-e)) else 1

theorem uniformTail_range (u : ℝ) : uniformTail u ∈ Icc (0:ℝ) (1/2) := by
  unfold uniformTail theta
  exact ⟨div_nonneg (Real.arccos_nonneg _) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr (by linarith [Real.arccos_le_pi (2*u-1)])⟩

theorem uniformTail_anti : Antitone uniformTail := by
  intro x y h
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Real.arccos_le_arccos (by linarith)

variable {G : ℝ → ℝ} {e : ℝ}

theorem rescaled_range (he : 0 < e) (hu : e < 1/2) (hσ : σ = e/(1-e))
    (ht : e < uniformTail u) :
    (uniformTail u-e)/(1-e) ∈ Icc (0:ℝ) ((1-σ)/2) := by
  have h1 : 0 < 1-e := by linarith
  refine ⟨(div_pos (sub_pos.mpr ht) h1).le,(div_le_iff₀ h1).mpr ?_⟩
  rw [hσ,show (1-e/(1-e))/2*(1-e)=1/2-e by field_simp;ring]
  linarith [(uniformTail_range u).2]

theorem shift_spec (he : 0 < e) (hu : e < 1/2) (hσ : σ = e/(1-e)) (ha : 0 < bandEnd σ)
    (hc : Continuous G) (h0 : G 0 = (1-σ)/2) (h1 : G (bandEnd σ) = 0)
    (ht : e < uniformTail u) :
    shiftQuantile G σ e u ∈ Icc 0 (bandEnd σ) ∧
      G (shiftQuantile G σ e u) = (uniformTail u-e)/(1-e) := by
  rw [shiftQuantile,if_pos ht]
  exact quantile_spec ha.le hc (by rw [h0,h1]; exact rescaled_range he hu hσ ht)

theorem shift_mono (he : 0 < e) (hu : e < 1/2) (hσ : σ = e/(1-e)) (ha : 0 < bandEnd σ)
    (hc : Continuous G) (h0 : G 0 = (1-σ)/2) (h1 : G (bandEnd σ) = 0)
    (hG : StrictAntiOn G (Icc 0 (bandEnd σ))) :
    Monotone (shiftQuantile G σ e) := by
  intro x y hxy
  by_cases hy : e < uniformTail y
  · have hx := hy.trans_le (uniformTail_anti hxy)
    obtain ⟨hsx,hgx⟩ := shift_spec he hu hσ ha hc h0 h1 hx
    obtain ⟨hsy,hgy⟩ := shift_spec he hu hσ ha hc h0 h1 hy
    by_contra! h
    have hlt := hG hsy hsx h
    rw [hgx,hgy] at hlt
    exact (not_lt_of_ge (div_le_div_of_nonneg_right
      (sub_le_sub_right (uniformTail_anti hxy) e) (by linarith : 0 ≤ 1-e))) hlt
  · rw [show shiftQuantile G σ e y = 1 by rw [shiftQuantile,if_neg hy]]
    by_cases hx : e < uniformTail x
    · exact (shift_spec he hu hσ ha hc h0 h1 hx).1.2.trans (sub_le_self _ (sq_nonneg σ))
    rw [shiftQuantile,if_neg hx]

theorem shift_range (he : 0 < e) (hu : e < 1/2) (hσ : σ = e/(1-e)) (ha : 0 < bandEnd σ)
    (hc : Continuous G) (h0 : G 0 = (1-σ)/2) (h1 : G (bandEnd σ) = 0) (u : ℝ) :
    shiftQuantile G σ e u ∈ Icc (0:ℝ) 1 := by
  by_cases hx : e < uniformTail u
  · have h := (shift_spec he hu hσ ha hc h0 h1 hx).1
    exact ⟨h.1,h.2.trans (sub_le_self _ (sq_nonneg σ))⟩
  rw [shiftQuantile,if_neg hx]
  exact ⟨zero_le_one,le_rfl⟩

theorem shift_angle (he : 0 < e) (hu : e < 1/2) (hσ : σ = e/(1-e)) (ha : 0 < bandEnd σ)
    (hc : Continuous G) (h0 : G 0 = (1-σ)/2) (h1 : G (bandEnd σ) = 0)
    (hcomp : ∀ t ∈ Icc (0:ℝ) (bandEnd σ),
      0 ≤ uniformTail t - G t ∧ uniformTail t - G t ≤ σ/2) (u : ℝ) :
    |theta (shiftQuantile G σ e u) - theta u| ≤ 2*Real.pi*e := by
  have hp : 0 < 1-e := by linarith
  have hs : σ/2 ≤ e := by
    rw [hσ,div_le_iff₀ (by norm_num : (0:ℝ)<2),div_le_iff₀ hp]
    nlinarith
  have heq : |uniformTail (shiftQuantile G σ e u) - uniformTail u| ≤ e := by
    by_cases ht : e < uniformTail u
    · obtain ⟨hr,hg⟩ := shift_spec he hu hσ ha hc h0 h1 ht
      obtain ⟨hl,hh⟩ := hcomp _ hr
      have hx := (eq_div_iff hp.ne').mp hg
      have hnn : 0 ≤ G (shiftQuantile G σ e u) := by
        rw [hg];exact (rescaled_range he hu hσ ht).1
      have hle : G (shiftQuantile G σ e u) ≤ 1 := by
        linarith [(uniformTail_range (shiftQuantile G σ e u)).2]
      rw [abs_le]
      constructor <;> nlinarith
    · rw [shiftQuantile,if_neg ht,uniformTail_one,_root_.zero_sub,abs_neg,
        abs_of_nonneg (uniformTail_range u).1]
      exact le_of_not_gt ht
  unfold uniformTail at heq
  rw [← sub_div,abs_div,abs_of_pos (by positivity : 0 < 2*Real.pi),
    div_le_iff₀ (by positivity : 0 < 2*Real.pi),mul_comm e] at heq
  exact heq

end Compression.LowerFive.Ch02_03_04
