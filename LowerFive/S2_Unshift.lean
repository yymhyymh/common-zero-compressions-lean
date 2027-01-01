import LowerFive.S2_ClosedAlgebra

/-! Inverting the monotone change of coordinates on the lower fiber. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {A : StarSubalgebra ℂ M} {b H : M} {g : ℝ → ℝ}

theorem bounded_compact (hg : Measurable g) (hr : ∀ t, g t ∈ Icc (0:ℝ) 1)
    {f : ℝ → ℝ} (hf : Continuous f) : BoundedReal (fun t => f (g t)) := by
  obtain ⟨R,hR⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨hf.measurable.comp hg,R,fun t => hR _ (hr t)⟩

theorem read_polynomial_mem (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (h₀ : b ∈ A) (hg : BoundedReal g) (hr : ∀ t, g t ∈ Icc (0:ℝ) 1)
    (hm : readReal F b H g ∈ A) (p : Polynomial ℝ) :
    readReal F b H (fun t => p.eval (g t)) ∈ A := by
  have hp (n : ℕ) : readReal F b H (fun t => g t ^ n) ∈ A := by
    cases n with
    | zero =>
      simp only [pow_zero,read_const F hb hs,one_smul]
      exact h₀
    | succ n =>
      rw [read_pow hb hH hs hg hr]
      exact A.pow_mem hm _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add]
    rw [read_add F b hs (bounded_compact hg.1 hr p.continuous)
      (bounded_compact hg.1 hr q.continuous)]
    exact A.add_mem hp hq
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    rw [read_mul F hb hH hs (BoundedReal.const c) (unit_pow hg hr n),
      read_const F hb hs,← Complex.coe_smul]
    exact A.mul_mem (A.smul_mem h₀ _) (hp n)

theorem Closed₂.read_compose (h : Closed₂ F A)
    (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (h₀ : b ∈ A) (hg : BoundedReal g) (hr : ∀ t, g t ∈ Icc (0:ℝ) 1)
    (hm : readReal F b H g ∈ A) {f : ℝ → ℝ} (hf : Continuous f) :
    readReal F b H (fun t => f (g t)) ∈ A := by
  apply h
  intro ε hε
  obtain ⟨p,hp⟩ := exists_polynomial_near_of_continuousOn 0 1 f hf.continuousOn
    (ε/2) (half_pos hε)
  refine ⟨_,read_polynomial_mem hb hH hs h₀ hg hr hm p,lt_of_le_of_lt (n2_le F _) ?_⟩
  have hf' := bounded_compact hg.1 hr hf
  have hp' := bounded_compact hg.1 hr p.continuous
  rw [norm_sub_rev,← read_sub F b hs hp' hf']
  exact (read_bound F hb hs (hp'.sub hf') (R:=ε/2) (fun t => (hp _ (hr t)).le)).trans_lt
    (half_lt_self hε)

variable (FT : FreeTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

def restore (v : ℝ) := (Real.cos (2*Real.pi*(e+(1-e)*Gtail FT e he hu v))+1)/2

theorem restore_continuous : Continuous (restore FT e he hu) := by
  have hc := (Gtail_spec FT e he hu).1
  unfold restore
  fun_prop

theorem restore_ψ {t : ℝ} (ht : t ≤ topLevel FT e he hu) :
    restore FT e he hu (ψ FT e he hu t) = clamp t := by
  have hd : 0 < 1-e := by linarith [small_e e hu]
  have h : e+(1-e)*Gtail FT e he hu (ψ FT e he hu t) = uniformTail t := by
    rcases lt_or_eq_of_le ht with ht|rfl
    · rw [((ψ_spec FT e he hu).2.2.2 t (uniform_above FT e he hu ht)).2,
        mul_div_cancel₀ _ hd.ne',add_sub_cancel]
    · rw [ψ_top FT e he hu le_rfl,(level_spec FT e he hu).2]
      obtain ⟨ha,hb,_⟩ := ref_spec FT e he hu
      rw [Gtail,refV,tailV_one F ha hb,mul_zero,add_zero]
  have hc := (trig_theta (clamp_range t)).1
  rw [theta_clamp] at hc
  rw [restore,h,uniformTail,mul_div_cancel₀ _ (by positivity : 2*Real.pi ≠ 0),hc]
  ring

theorem rowA_eval (f g : ℝ → ℝ) (hf : BoundedReal f) (hg : BoundedReal g)
    (h : ∀ t, t ≤ topLevel FT e he hu → f t = g t) :
    rowA FT e he hu * eval₀ FT f = rowA FT e he hu * eval₀ FT g := by
  let s := topLevel FT e he hu
  have hs := (level_spec FT e he hu).1.1
  have heq : (fun t => f t - cutValue s t * f t) = fun t => g t - cutValue s t * g t := by
    ext1 t
    rcases le_or_gt t s with ht|ht
    · rw [h t ht]
    · have h' : t ∈ cutSet s := ⟨ht,(hs.trans ht).ne'⟩
      simp [cutValue,h']
  have hr : rowA FT e he hu = originalQ FT 0 - topE FT e he hu := by
    rw [← (rowA_spec FT e he hu).2.2.1,add_sub_cancel_left]
  rw [hr,sub_mul,sub_mul,(eval₀_corner FT f).1,(eval₀_corner FT g).1,
    ← eval₀_cut FT e he hu,← eval₀_mul FT (cut_bounded _) hf,← eval₀_mul FT (cut_bounded _) hg]
  unfold eval₀
  rw [← read_sub F _ (v₀_sa FT) hf ((cut_bounded _).mul hf),
    ← read_sub F _ (v₀_sa FT) hg ((cut_bounded _).mul hg),heq]

def pairAlgebra := closureAlg F (StarAlgebra.adjoin ℂ
  ({cornerW FT e he hu,rowA FT e he hu,rowB FT e he hu} : Set M))

theorem pairAlgebra_closed : Closed₂ F (pairAlgebra FT e he hu) :=
  closureAlg_closed F _

theorem pairAlgebra_mem :
    let A := pairAlgebra FT e he hu
    topE FT e he hu ∈ A ∧ rowA FT e he hu ∈ A ∧ rowB FT e he hu ∈ A ∧
      originalQ FT 0 ∈ A ∧ newB FT e he hu ∈ A ∧ eval₀ FT (ψ FT e he hu) ∈ A := by
  let A := pairAlgebra FT e he hu
  have hw : cornerW FT e he hu ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hq : rowA FT e he hu ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hr : rowB FT e he hu ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hE : topE FT e he hu ∈ A := by
    simpa only [cornerW,sub_sub_cancel] using A.sub_mem A.one_mem hw
  have hb : originalQ FT 0 ∈ A := by
    rw [← (rowA_spec FT e he hu).2.2.1]; exact A.add_mem hE hq
  have hc : newB FT e he hu ∈ A := by
    rw [← (rowB_spec FT e he hu).2.2.1]; exact A.add_mem hE hr
  refine ⟨hE,hq,hr,hb,hc,?_⟩
  rw [← comp_newB]; exact A.mul_mem (A.mul_mem hb hc) hb

theorem pairAlgebra_original {f : ℝ → ℝ} (hf : Continuous f) :
    rowA FT e he hu * eval₀ FT (fun t => f (clamp t)) ∈ pairAlgebra FT e he hu := by
  obtain ⟨_,hq,_,hb,_,hv⟩ := pairAlgebra_mem FT e he hu
  have hg := hf.comp (restore_continuous FT e he hu)
  have hH : InCorner (originalQ FT 0) (v₀ FT) := corner_comp (originalQ_proj FT 0) _
  have hr := (ψ_spec FT e he hu).2.1
  have h := (pairAlgebra_closed FT e he hu).read_compose (originalQ_proj FT 0) hH
    (v₀_sa FT) hb (ψ_bounded FT e he hu) hr hv hg
  rw [rowA_eval FT e he hu _ _ (bounded_compact clamp_bounded.1 clamp_range hf)
    (bounded_compact (ψ_bounded FT e he hu).1 hr hg) (fun t ht => by
      simp [restore_ψ FT e he hu ht])]
  exact (pairAlgebra FT e he hu).mul_mem hq h

end Compression.LowerFive.Ch02_03_04
