import LowerFive.S2_Unshift

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {q k H b u : M}

theorem off_support (hq : Projection q) (hk : InCorner q k) (sk : star k=k)
    (hH : InCorner q H) (hs : star H=H) (he : k*k=H-H*H)
    (ha : ∀ t : ℝ, comp q (F.spectral H {t}) = 0) : F.spectral k {0}ᶜ = q := by
  let p := F.spectral k {0}
  have hp : Projection p := F.spectral_proj sk (measurableSet_singleton _)
  have hkp : k*p=0 := by
    rw [show p = F.spectral k {0} from rfl,spectral_eigen F sk,Complex.ofReal_zero,zero_smul]
  have hh : H*(q*p-H*p) = 0 := by
    rw [mul_sub,← mul_assoc,hH.2,← mul_assoc,← sub_mul,← he,mul_assoc,hkp,mul_zero]
  have hhp := no_eigen F hs 0 (ha 0) (y:=q*p-H*p)
    (by rw [mul_sub,← mul_assoc,hq.sq,← mul_assoc,hH.1])
    (by simpa only [Complex.ofReal_zero,zero_smul] using hh)
  have hq0 := no_eigen F hs 1 (ha 1) (y:=q*p) (by rw [← mul_assoc,hq.sq])
    (by rw [← mul_assoc,hH.2,Complex.ofReal_one,one_smul,sub_eq_zero.mp hhp])
  have hfix : p*(1-q)=1-q := by
    apply spectral_fixes F sk 0
    rw [mul_sub,mul_one,hk.2,sub_self,Complex.ofReal_zero,zero_smul]
  rw [mul_sub,mul_one,rev_prod hq hp hq0,sub_zero] at hfix
  unfold p at hfix
  rw [spectral_compl F sk (measurableSet_singleton _),hfix,sub_sub_cancel]

variable (FT : FreeTriple F)
variable (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

theorem rowA_sub : rowA FT e he hu = originalQ FT 0 - topE FT e he hu := by
  rw [← (rowA_spec FT e he hu).2.2.1,add_sub_cancel_left]

theorem rows_compression_atomless (i j : Fin 3) (hij : i ≠ j) :
    let q := rows FT e he hu
    ∀ t : ℝ, comp (q i) (F.spectral (comp (q i) (q j)) {t}) = 0 := by
  obtain ⟨hw,htw⟩ := cornerW_spec FT e he hu
  have hw' : 0 < F.tr (cornerW FT e he hu) := by linarith [small_e e hu]
  have hh : 0 < 1/2-e := sub_pos.mpr (small_e e hu)
  exact free_pair_atomless F hw hw' (div_pos hh hw') ((div_le_iff₀ hw').mpr (by linarith))
    (fun i => (rows_spec FT e he hu i).1)
    (fun k => by rw [(rows_spec FT e he hu k).2,div_mul_cancel₀ _ hw'.ne'])
    (rows_free FT e he hu) hij

def newK := eval₀ FT (fun t => off (ψ FT e he hu t))
def lowerU := polarU FT * rowA FT e he hu

theorem newK_spec :
    let q := rowA FT e he hu
    let H := comp q (rowB FT e he hu)
    let k := newK FT e he hu
    InCorner q k ∧ star k=k ∧ Pos k ∧ k*k=H-H*H := by
  let g := ψ FT e he hu
  let k := fun t => off (g t)
  let V := eval₀ FT g
  let E := topE FT e he hu
  have hf := ψ_bounded FT e he hu
  have hr := (ψ_spec FT e he hu).2.1
  have hE := (topE_spec FT e he hu).1
  have hb := originalQ_proj FT 0
  have hk : eval₀ FT k * E = 0 := by
    simpa only [zero_smul] using eval₀_top FT e he hu (off_bounded hf)
      (a:=0) (fun _ ht => by simp [ψ_top FT e he hu ht.le,off])
  have h' := (eval₀_commute FT e he hu (off_bounded hf)).symm.trans hk
  have hv : V * E = E := by
    simpa only [one_smul] using eval₀_top FT e he hu hf (a:=1)
      (fun _ ht => ψ_top FT e he hu ht.le)
  have hv' := (eval₀_commute FT e he hu hf).symm.trans hv
  have hsq : eval₀ FT k * eval₀ FT k = V-V*V :=
    read_off_sq F hb (corner_comp hb _) (v₀_sa FT) hf hr
  refine ⟨?_,read_sa F hb (v₀_sa FT) (off_bounded hf),
    read_pos F hb (v₀_sa FT) (off_bounded hf) (fun _ => Real.sqrt_nonneg _),?_⟩
  · change InCorner (rowA FT e he hu) (eval₀ FT k)
    rw [rowA_sub]
    exact ⟨by rw [sub_mul,(eval₀_corner FT k).1,h',sub_zero],
      by rw [mul_sub,(eval₀_corner FT k).2,hk,sub_zero]⟩
  · dsimp only
    have hh := pow_sub_piece hE.proj hv' hv 1
    norm_num only [show (1:ℕ)+1=2 from rfl,pow_two] at hh
    rw [comp_rows,hh,sub_sub_sub_cancel_right]
    exact hsq

theorem lowerU_mem : lowerU FT e he hu ∈ pairAlgebra FT e he hu := by
  let A := pairAlgebra FT e he hu
  let k := newK FT e he hu
  have hc := pairAlgebra_closed FT e he hu
  obtain ⟨_,hq,hr,hb,hP,hv⟩ := pairAlgebra_mem FT e he hu
  obtain ⟨hk,sk,hp,hsq⟩ := newK_spec FT e he hu
  have ha := (rowA_spec FT e he hu).1.proj
  have hd := (rowB_spec FT e he hu).1.proj
  have hH := A.mul_mem (A.mul_mem hq hr) hq
  have hm : k ∈ A := hc.pos_root hp sk (by rw [hsq]; exact A.sub_mem hH (A.mul_mem hH hH))
  have heq : newB FT e he hu*originalQ FT 0 = eval₀ FT (ψ FT e he hu) + polarU FT*k :=
    matrixP_first (originalQ_proj FT 0) (polarU_spec FT).1 (eval₀_corner FT _) (eval₀_corner FT _)
  have hm' : polarU FT*k ∈ A := by
    rw [← add_sub_cancel_left (eval₀ FT (ψ FT e he hu)) (polarU FT*k),← heq]
    exact A.sub_mem (A.mul_mem hP hb) hv
  have hs := off_support ha hk sk (corner_comp ha (rowB FT e he hu)) (sa_comp ha hd.sa) hsq
    (rows_compression_atomless FT e he hu 0 1 (by decide))
  have h := hc.division sk hm hm'
  rwa [hs] at h

theorem topF_conjugate :
    topF FT e he hu = polarU FT * topE FT e he hu * star (polarU FT) := by
  let b := originalQ FT 0
  let c := originalQ FT 1
  let E := topE FT e he hu
  let u := polarU FT
  let k := eval₀ FT (fun t => off (clamp t))
  have hE := (topE_spec FT e he hu).1
  have hU := (polarU_spec FT).1
  have hp : Projection (u*E*star u) := by
    constructor
    · rw [mul_assoc (u*E) (star u),← mul_assoc (star u),← mul_assoc (star u),hU.initial,
        hE.left,← mul_assoc,mul_assoc u E,hE.proj.sq]
    · rw [star_mul,star_star,star_mul,hE.proj.sa,← mul_assoc]
  have hx : (1-b)*c*E=u*E*k := by
    have h : (1-b)*c*E = cross b c * E := by rw [cross,mul_assoc ((1-b)*c),hE.left]
    rw [h,polar_cross,mul_assoc (polarU FT),eval₀_commute FT e he hu (off_bounded clamp_bounded),
      ← mul_assoc]
  have hp' : Piece (topF FT e he hu) (u*E*star u) := by
    exact (F.ls_spec ((1-b)*c*E)).least _ hp (by
      rw [hx,mul_assoc (u*E) (star u),← mul_assoc (star u),← mul_assoc (star u),hU.initial,
        hE.left,← mul_assoc,mul_assoc u E,hE.proj.sq])
  apply F.piece_eq hp' hp
  rw [(topL_spec FT e he hu).2.2.1,F.traceFacts.cyclic,← mul_assoc,hU.initial,hE.left,
    (topE_spec FT e he hu).2.1]

theorem rest_decomp :
    let q := rowA FT e he hu
    let v := lowerU FT e he hu
    rest FT e he hu = q+v*star v := by
  let u := polarU FT
  let b := originalQ FT 0
  have hU := (polarU_spec FT).1
  have hp := (rowA_spec FT e he hu).1.proj
  dsimp only [lowerU]
  rw [star_mul,hp.sa,← mul_assoc,mul_assoc (polarU FT) (rowA FT e he hu),hp.sq,
    rowA_sub,mul_sub,hU.onSrc,sub_mul (polarU FT),hU.final,rest,topL,topF_conjugate]
  abel

theorem rest_mem : rest FT e he hu ∈ pairAlgebra FT e he hu := by
  let A := pairAlgebra FT e he hu
  have hv := lowerU_mem FT e he hu
  rw [rest_decomp]
  exact A.add_mem (pairAlgebra_mem FT e he hu).2.1 (A.mul_mem hv (A.star_mem' hv))

theorem eval₀_commutes_rowA {f : ℝ → ℝ} (hf : BoundedReal f) :
    eval₀ FT f * rowA FT e he hu = rowA FT e he hu * eval₀ FT f := by
  rw [rowA_sub,mul_sub,sub_mul,(eval₀_corner FT f).1,(eval₀_corner FT f).2,
    eval₀_commute FT e he hu hf]

theorem originalB_rest_mem : originalQ FT 1 * rest FT e he hu ∈ pairAlgebra FT e he hu := by
  let A := pairAlgebra FT e he hu
  let q := rowA FT e he hu
  let u := polarU FT
  let v := lowerU FT e he hu
  let b := originalQ FT 0
  let c := originalQ FT 1
  let D := eval₀ FT clamp
  let K := eval₀ FT (fun t => off (clamp t))
  have hv := lowerU_mem FT e he hu
  have hq := (pairAlgebra_mem FT e he hu).2.1
  have hq' := (rowA_spec FT e he hu).1.proj
  have hD : q*D ∈ A := pairAlgebra_original FT e he hu (f:=fun t => t) continuous_id
  have hK : q*K ∈ A := pairAlgebra_original FT e he hu (f:=off) (by unfold off; fun_prop)
  have hU := (polarU_spec FT).1
  have hb := originalQ_proj FT 0
  have h₁ : c*b=D+u*K := by
    unfold c
    rw [← (polarU_spec FT).2]
    exact matrixP_first hb hU (eval₀_corner FT _) (eval₀_corner FT _)
  have h₂ : c*u=K+u*(b-D) := by
    unfold c
    rw [← (polarU_spec FT).2]
    exact matrixP_second hb hU (eval₀_corner FT _) (eval₀_corner FT _)
  have hbq : b*q=q := by
    rw [show q = _ from rowA_sub FT e he hu,mul_sub,hb.sq,(topE_spec FT e he hu).1.left]
  have hD' : D*q=q*D := eval₀_commutes_rowA FT e he hu clamp_bounded
  have hK' : K*q=q*K := eval₀_commutes_rowA FT e he hu (off_bounded clamp_bounded)
  have hm (x : M) : u*(q*x) = v*(q*x) := by
    unfold v lowerU
    rw [← mul_assoc (polarU FT * _),mul_assoc (polarU FT),hq'.sq,mul_assoc]
  have h₃ : c*q ∈ A := by
    have ht : c*q = q*D+v*(q*K) := by
      calc
        _ = c*b*q := by rw [mul_assoc,hbq]
        _ = _ := by rw [h₁,add_mul,hD',mul_assoc,hK',hm]
    rw [ht]
    exact A.add_mem hD (A.mul_mem hv hK)
  have h₄ : c*v ∈ A := by
    change c*(u*q) ∈ A
    rw [← mul_assoc,h₂,add_mul,hK',mul_assoc u,sub_mul,hbq,hD',mul_sub u,hm]
    exact A.add_mem hK (A.sub_mem hv (A.mul_mem hv hD))
  rw [rest_decomp,mul_add,← mul_assoc]
  exact A.add_mem h₃ (A.mul_mem h₄ (A.star_mem' hv))

end Compression.LowerFive.Ch02_03_04
