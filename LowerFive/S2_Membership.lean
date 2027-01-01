import LowerFive.S2_Borel
import LowerFive.S2_PairLaw

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} (FT : FreeTriple F) {u H : M}

def regInv (n : ℕ) (t : ℝ) := t/max ((n:ℝ)+1)⁻¹ (t*t)

theorem regInv_cont (n : ℕ) : Continuous (regInv n) := by
  unfold regInv
  exact continuous_id.div (continuous_const.max (continuous_id.mul continuous_id))
    (fun t => ne_of_gt (lt_max_of_lt_left (by positivity)))

theorem regInv_bound (n : ℕ) (t : ℝ) : t*regInv n t ∈ Icc (0:ℝ) 1 := by
  rw [regInv,← mul_div_assoc]
  have hp : 0 < max ((n:ℝ)+1)⁻¹ (t*t) := lt_max_of_lt_left (by positivity)
  exact ⟨div_nonneg (mul_self_nonneg _) hp.le,(div_le_one hp).mpr (le_max_right _ _)⟩

theorem regInv_limit (t : ℝ) :
    Tendsto (fun n => ((t*regInv n t:ℝ):ℂ)) atTop (𝓝 (chi {0}ᶜ t)) := by
  apply tendsto_const_nhds.congr'
  by_cases h : t = 0
  · subst t; simp [chi]
  have hp := mul_self_pos.mpr h
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (t*t)⁻¹)]
    with n hn
  have h' : ((n:ℝ)+1)⁻¹ ≤ t*t := (inv_le_comm₀ (by positivity) hp).mpr (by linarith)
  simp [chi,h,regInv,max_eq_right h',← mul_div_assoc,div_self hp.ne']

theorem D₀_division (hs : star H = H) (hm : H ∈ D₀ FT) (hx : u*H ∈ D₀ FT) :
    u*F.spectral H {0}ᶜ ∈ D₀ FT := by
  let g := fun n t => ((t*regInv n t:ℝ):ℂ)
  have hfc (n) : u*F.fc H (g n) ∈ D₀ FT := by
    have hc := validContinuous H (regInv_cont n)
    have ht : ValidBorel H (fun t => (t:ℂ)) := validContinuous H (continuous_id : Continuous (fun t : ℝ => t))
    unfold g
    simp only [Complex.ofReal_mul]
    rw [II1.fc,F.borel.prod hs ht hc,F.borel.coord hs,← mul_assoc]
    exact (D₀ FT).mul_mem hx ((D₀_closed FT)
      (fc_continuous_mem F _ hm hs (regInv_cont n)))
  have hh : InL2Closure F (Set.range (fun n => F.fc H (g n))) (F.spectral H {0}ᶜ) := by
    have h := fc_limit F hs (validChi H (measurableSet_singleton (0:ℝ)).compl)
      (fun n => (unit_bounded (f:=fun t => t*regInv n t) (measurable_id.mul (regInv_cont n).measurable)
        (regInv_bound n)).valid H)
      (fun n t => by
        have he : ‖((t*regInv n t:ℝ):ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (regInv_bound n t).1]
          exact (regInv_bound n t).2
        exact (norm_sub_le _ _).trans (by linarith [valid_chi_bound {0}ᶜ t]))
      regInv_limit
    intro ε hε
    obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
    exact ⟨_,⟨n,rfl⟩,hn⟩
  intro a ha
  rw [mul_assoc,F.cyclic,mul_assoc]
  apply trace_test_limit hh
  rintro _ ⟨n,rfl⟩
  rw [← mul_assoc,F.cyclic,← mul_assoc]
  exact hfc n a ha

theorem originalQ_mem (i : Fin 3) (h : 2 ≠ i) : originalQ FT i ∈ D₀ FT := by
  unfold originalQ positiveHalf
  rw [← Complex.coe_smul]
  exact (D₀ FT).smul_mem ((D₀ FT).add_mem (D₀ FT).one_mem
    (traceSpan_of_mem F (words_mem FT h))) _

theorem v₀_mem_D₀ : v₀ FT ∈ D₀ FT := by
  have hb := originalQ_mem FT 0 (by decide)
  exact (D₀ FT).mul_mem ((D₀ FT).mul_mem hb (originalQ_mem FT 1 (by decide))) hb

theorem eval₀_mem {f : ℝ → ℝ} (hf : Measurable f) (hr : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    eval₀ FT f ∈ D₀ FT :=
  (D₀_closed FT).read (originalQ_mem FT 0 (by decide)) (v₀_mem_D₀ FT) (v₀_sa FT) hf hr

theorem off_range {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : off x ∈ Icc (0:ℝ) 1 := by
  refine ⟨Real.sqrt_nonneg _,?_⟩
  nlinarith [off_sq hx,hx.2]

theorem polarU_mem : polarU FT ∈ D₀ FT := by
  let b := originalQ FT 0
  let c := originalQ FT 1
  let x := cross b c
  let k := eval₀ FT (fun t => off (clamp t))
  have hk : k ∈ D₀ FT := eval₀_mem FT (off_bounded clamp_bounded).1
    (fun t => off_range (clamp_range t))
  have sk : star k = k := read_sa F (originalQ_proj FT 0) (v₀_sa FT)
    (off_bounded clamp_bounded)
  have hb := originalQ_mem FT 0 (by decide)
  have hx : x ∈ D₀ FT := (D₀ FT).mul_mem ((D₀ FT).mul_mem
    ((D₀ FT).sub_mem (D₀ FT).one_mem hb) (originalQ_mem FT 1 (by decide))) hb
  have h : polarU FT * k = x := (polar_cross FT).symm
  let p := F.spectral k {0}
  have hp := F.spectral_proj sk (measurableSet_singleton (0:ℝ))
  have hkp : k*p = 0 := by
    rw [show p = F.spectral k {0} from rfl,spectral_eigen F sk,Complex.ofReal_zero,zero_smul]
  have hxp : x*p = 0 := by rw [← h,mul_assoc,hkp,mul_zero]
  have hpx : p*star x = 0 := by simpa [p,hp.sa] using congrArg star hxp
  have hU := (polarU_spec FT).1
  have he : F.ls (star x) = b := (F.ls_star x).trans hU.initial
  have hpb : p*b=0 := he ▸ kill_ls F hpx
  have hbp := rev_prod hp (originalQ_proj FT 0) hpb
  have h' := D₀_division FT sk hk (u:=polarU FT) (h.symm ▸ hx)
  rw [spectral_compl F sk (measurableSet_singleton _),mul_sub,mul_one,
    show polarU FT * F.spectral k {0} = 0 by
      rw [← hU.onSrc,mul_assoc,hbp,mul_zero],sub_zero] at h'
  exact h'

variable (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

theorem rowB_mem : rowB FT e he hu ∈ D₀ FT := by
  let A := D₀ FT
  have hf := ψ_bounded FT e he hu
  have hr := (ψ_spec FT e he hu).2.1
  have hv := eval₀_mem FT hf.1 hr
  have hk := eval₀_mem FT (off_bounded hf).1 (fun t => off_range (hr t))
  have hU := polarU_mem FT
  have hU' := A.star_mem' hU
  have hb := originalQ_mem FT 0 (by decide)
  exact A.sub_mem (A.add_mem (A.add_mem (A.add_mem hv (A.mul_mem hU hk)) (A.mul_mem hk hU'))
    (A.mul_mem (A.mul_mem hU (A.sub_mem hb hv)) hU')) (firstPair_span FT (topE_mem FT e he hu))

theorem rows_free : FreeInCorner F (cornerW FT e he hu)
    (projectionSpaces (cornerW FT e he hu) (rows FT e he hu)) :=
  triple_free FT e he hu _ (rowB_mem FT e he hu) (rows_pair_free FT e he hu)

theorem rows_pair_f (i j : Fin 3) (hij : i ≠ j) :
    let w := cornerW FT e he hu
    let q := rows FT e he hu
    ∃ f : M, Piece f w ∧ F.tr f = e ∧ q i*f=0 ∧ q j*f=0 ∧
      ∀ u : M, Piece u w → q i*u=0 → q j*u=0 → Piece u f :=
  pair_f F (cornerW_spec FT e he hu).1 (cornerW_spec FT e he hu).2 he hu
    (fun k => (rows_spec FT e he hu k).1) (fun k => (rows_spec FT e he hu k).2)
    (rows_free FT e he hu) i j hij

end Compression.LowerFive.Ch02_03_04
