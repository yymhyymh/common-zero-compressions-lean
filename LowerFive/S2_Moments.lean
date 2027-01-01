import LowerFive.S2_Law

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {b H : M} {g : ℝ → ℝ}

theorem unit_pow (hg : BoundedReal g) (hr : ∀ t, g t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    BoundedReal (fun t => g t ^ n) :=
  unit_bounded (hg.1.pow_const n) (fun t =>
    ⟨pow_nonneg (hr t).1 _,pow_le_one₀ (hr t).1 (hr t).2⟩)

theorem read_pow (hb : Projection b) (hH : InCorner b H) (hs : star H=H)
    (hg : BoundedReal g) (hr : ∀ t, g t ∈ Icc (0:ℝ) 1) (n : ℕ) :
    readReal F b H (fun t => g t ^ (n+1)) = (readReal F b H g)^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ _ (n+1),← ih,← read_mul F hb hH hs (unit_pow hg hr _) hg]
    simp only [pow_succ]

omit [WStarAlgebra M] in
theorem pow_sub_piece {p x : M} (hp : Projection p) (hx : p*x=p) (hy : x*p=p) (n : ℕ) :
    (x-p)^(n+1) = x^(n+1) - p := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1)*p=p := by
      clear ih
      induction n with
      | zero => simpa using hy
      | succ n ih => rw [pow_succ,mul_assoc,hy,ih]
    rw [pow_succ _ (n+1),ih,pow_succ _ (n+1),sub_mul,mul_sub,he,mul_sub,hx,hp.sq,sub_self,sub_zero]

variable (FT : FreeTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10 : ℝ)⁻¹ ^ 12)

theorem comp_newB :
    comp (originalQ FT 0) (newB FT e he hu) = eval₀ FT (ψ FT e he hu) := by
  have hb := originalQ_proj FT 0
  have hU := (polarU_spec FT).1
  let g := ψ FT e he hu
  let k := fun t => off (g t)
  have h : newB FT e he hu * originalQ FT 0 = eval₀ FT g + polarU FT * eval₀ FT k :=
    matrixP_first hb hU (eval₀_corner FT g) (eval₀_corner FT k)
  rw [comp,mul_assoc,h,mul_add,(eval₀_corner FT _).1,← mul_assoc,cross_zero hU,zero_mul,add_zero]

theorem comp_rows :
    comp (rowA FT e he hu) (rowB FT e he hu) =
      eval₀ FT (ψ FT e he hu) - topE FT e he hu := by
  have hE := (topE_spec FT e he hu).1
  have hp := (newB_top FT e he hu).1
  have hA : rowA FT e he hu = originalQ FT 0 - topE FT e he hu := by
    rw [← (rowA_spec FT e he hu).2.2.1,add_sub_cancel_left]
  rw [hA,rowB,← comp_newB,comp,comp,sub_mul (originalQ FT 0),mul_sub (originalQ FT 0),hE.left,
    mul_sub (topE FT e he hu),hp.right,hE.proj.sq,sub_self,sub_zero,sub_mul,mul_sub,mul_assoc _ (newB FT e he hu) (topE FT e he hu),hp.left,hE.left,
    mul_sub,hE.right,hE.proj.sq,sub_self,sub_zero]

theorem comp_rows_pow (n : ℕ) :
    (comp (rowA FT e he hu) (rowB FT e he hu))^(n+1) =
      eval₀ FT (fun t => ψ FT e he hu t ^ (n+1) - cutValue (topLevel FT e he hu) t) := by
  have hf := ψ_bounded FT e he hu
  have hr := (ψ_spec FT e he hu).2.1
  have hh : eval₀ FT (ψ FT e he hu) * topE FT e he hu = topE FT e he hu := by
    simpa only [one_smul] using eval₀_top FT e he hu hf (a:=1)
      (fun _ ht => ψ_top FT e he hu ht.le)
  have h' := (eval₀_commute FT e he hu hf).symm.trans hh
  rw [comp_rows,pow_sub_piece (topE_spec FT e he hu).1.proj h' hh]
  unfold eval₀
  rw [read_sub F _ (v₀_sa FT) (unit_pow hf hr _) (cut_bounded _),
    read_pow (H:=v₀ FT) (originalQ_proj FT 0) (corner_comp (originalQ_proj FT 0) _)
      (v₀_sa FT) hf hr]
  exact congrArg (fun x => (eval₀ FT (ψ FT e he hu))^(n+1) - x) (eval₀_cut FT e he hu).symm

theorem compression_moments (n : ℕ) :
    F.tau ((comp (rowA FT e he hu) (rowB FT e he hu))^(n+1)) =
      (↑(1-e):ℂ) * F.tau ((refV FT e he hu)^(n+1)) := by
  let s := topLevel FT e he hu
  let g := ψ FT e he hu
  let f := fun t => ((clamp t ^ (n+1) : ℝ):ℂ)
  have hf := unit_pow clamp_bounded clamp_range (n+1)
  have hf' := (unit_pow (ψ_bounded FT e he hu) (ψ_spec FT e he hu).2.1 (n+1)).sub
    (cut_bounded s)
  have heq : (fun t => ((g t ^ (n+1) - cutValue s t : ℝ):ℂ)) =
      (Iic s).indicator (fun t => f (g t)) := by
    ext1 t
    have hs := (level_spec FT e he hu).1.1
    rcases le_or_gt t s with ht|ht
    · have h : t ∉ cutSet s := fun h => not_lt.mpr ht h.1
      rw [indicator_of_mem (mem_Iic.mpr ht)]
      simp [f,cutValue,h,clamp_eq ((ψ_spec FT e he hu).2.1 t),g]
    · have h : t ∈ cutSet s := ⟨ht,ne_of_gt (lt_trans hs ht)⟩
      have hnt : t ∉ Iic s := not_le.mpr ht
      simp only [Set.indicator,hnt,if_false]
      simp [g,ψ_top FT e he hu ht.le,cutValue,h]
  have hb := originalQ_proj FT 0
  obtain ⟨ha,hc,_,_⟩ := ref_spec FT e he hu
  have hs : star (refV FT e he hu) = refV FT e he hu := sa_comp ha hc.sa
  have hR : InCorner (refA FT e he hu) (refV FT e he hu) := corner_comp ha _
  have hr := read_pow (F:=F) ha hR hs clamp_bounded clamp_range n
  have heq' : readReal F (refA FT e he hu) (refV FT e he hu) clamp = refV FT e he hu :=
    read_clamp F ha hc (ref_no_atoms FT e he hu 0)
  rw [heq'] at hr
  rw [comp_rows_pow,eval₀,readReal,punctured_trace F (H:=v₀ FT) hb (corner_comp hb _)
    (v₀_sa FT) (original_atomless FT 0 1 (by decide) 0) (hf'.valid _)]
  rw [heq,integral_indicator measurableSet_Iic,
    ← integral_map (f:=f) (ψ_bounded FT e he hu).1.aemeasurable
      (hf.valid (refV FT e he hu)).1.aestronglyMeasurable,
    transport_law,integral_smul_measure,
    ENNReal.toReal_ofReal (by linarith [small_e e hu] : 0 ≤ 1-e),← Complex.coe_smul,
    smul_eq_mul,← hr,readReal,punctured_trace F ha hR hs (ref_no_atoms FT e he hu 0) (hf.valid _)]

end Compression.LowerFive.Ch02_03_04
