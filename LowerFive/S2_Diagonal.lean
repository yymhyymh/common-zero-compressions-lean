import LowerFive.S2_LowerFiber

/-! Description of the closed algebra on the first color after the cut.
The adjoining algebras are unital in M, so the assertion is restricted to w. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {A : StarSubalgebra ℂ M} {x y z f : M}

theorem Closed₂.polar (h : Closed₂ F A) (hx : x ∈ A) : (F.pol x).v ∈ A := by
  let k := F.modulus x
  let p := F.spectral k {0}
  let u := (F.pol x).v
  have hs : star k=k := (F.pol x).sa
  have hm : k ∈ A := h.pos_root (F.pol x).pos hs (by
    rw [show k*k=star x*x from (F.pol x).sq]
    exact A.mul_mem (A.star_mem' hx) hx)
  have hp : Projection p := F.spectral_proj hs (measurableSet_singleton _)
  have hkp : k*p = 0 := by
    rw [show p = F.spectral k {0} from rfl,spectral_eigen F hs,Complex.ofReal_zero,zero_smul]
  have hpk : p*k=0 := by simpa only [star_mul,hp.sa,hs,star_zero] using congrArg star hkp
  have hl : F.ls k = star u*u := left_unique (F.ls_spec _) (F.pol x).absSupport
  have hk := kill_ls F hpk
  rw [hl] at hk
  have hu : u*p=0 := by
    apply zero_star_mul
    rw [star_mul,hp.sa,← mul_assoc,mul_assoc p (star u),hk,zero_mul]
  have he : u*k=x := (F.pol x).fac
  have hall := h.division hs hm (u:=u) (he.symm ▸ hx)
  rw [spectral_compl F hs (measurableSet_singleton _),mul_sub,mul_one,hu,sub_zero] at hall
  exact hall

theorem closureAlg_mono {B : StarSubalgebra ℂ M} (h : Closed₂ F B) (hA : A ≤ B)
    (hx : x ∈ closureAlg F A) : x ∈ B := by
  apply h
  exact closure_trans (T:=(A:Set M)) hx (fun _ ha => mem_closure₂ F (hA ha))

theorem scalar_closed {S : Set M} (ht : F.tau f ≠ 0)
    (hx : InL2Closure F S x) (hS : ∀ y ∈ S, ∃ c : ℂ, y = c • f) :
    x = (F.tau x / F.tau f) • f := by
  have hh (a : M) : F.tau ((x - (F.tau x / F.tau f) • f)*a) = 0 := by
    let r := F.tau (f*a) / F.tau f
    have hz : F.tau (f*(a-r • 1)) = 0 := by
      unfold r
      rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self]
    have h := trace_test_limit hx (a-r • 1) (by
      intro y hy
      obtain ⟨c,rfl⟩ := hS _ hy
      rw [smul_mul_assoc,map_smul,hz,smul_zero])
    rw [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,smul_eq_mul] at h
    rw [sub_mul,smul_mul_assoc,map_sub,map_smul,smul_eq_mul,sub_eq_zero.mp h]
    unfold r
    ring
  apply sub_eq_zero.mp
  apply F.faithful
  rw [F.cyclic,hh,Complex.zero_re]

theorem scalar_block (hf : Projection f) (ht : F.tau f ≠ 0)
    (hA : ∀ y ∈ A, ∃ c : ℂ, y*f=c • f)
    (hx : x ∈ closureAlg F A) : ∃ c : ℂ, x*f=c • f ∧ f*x=c • f := by
  have h (y : M) (hy : y ∈ closureAlg F A) : ∃ c : ℂ, y*f=c • f := by
    refine ⟨_,scalar_closed (F:=F) (S:=(·*f) '' (A:Set M)) ht ?_ ?_⟩
    · exact closure₂_mul_right (S:=(A:Set M)) hy (fun z hz =>
        mem_closure₂ F ⟨z,hz,rfl⟩)
    rintro _ ⟨z,hz,rfl⟩
    exact hA _ hz
  obtain ⟨c,hc⟩ := h _ hx
  obtain ⟨d,hd⟩ := h _ ((closureAlg F A).star_mem' hx)
  have he : f*x = star d • f := by
    simpa only [star_mul,star_star,hf.sa,star_smul] using congrArg star hd
  refine ⟨c,hc,?_⟩
  calc
    f*x = (f*x)*f := by rw [he,smul_mul_assoc,hf.sq]
    _ = c • f := by rw [mul_assoc,hc,mul_smul_comm,hf.sq]

variable (FT : FreeTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

def originalAlgebra := closureAlg F (StarAlgebra.adjoin ℂ ({FT.X₀ 0,FT.X₀ 1} : Set M))

theorem pair_in_original :
    pairAlgebra FT e he hu ≤ originalAlgebra FT := by
  let B := originalAlgebra FT
  have hB : Closed₂ F B := closureAlg_closed F _
  have hQ (i) (hi : i=0 ∨ i=1) : originalQ FT i ∈ B := by
    have hx : FT.X₀ i ∈ B := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _
      (by rcases hi with rfl|rfl <;> simp))
    unfold originalQ positiveHalf
    rw [← Complex.coe_smul]
    exact B.smul_mem (B.add_mem B.one_mem hx) _
  have hb := hQ 0 (.inl rfl)
  have hc := hQ 1 (.inr rfl)
  have hE : topE FT e he hu ∈ B := topE_mem FT e he hu
  have hU : polarU FT ∈ B := hB.polar (B.mul_mem (B.mul_mem (B.sub_mem B.one_mem hb) hc) hb)
  have hV : v₀ FT ∈ B := B.mul_mem (B.mul_mem hb hc) hb
  have hf := ψ_bounded FT e he hu
  have hr := (ψ_spec FT e he hu).2.1
  have hv := hB.read hb hV (v₀_sa FT) hf.1 hr
  have hk := hB.read hb hV (v₀_sa FT) (off_bounded hf).1 (fun t => off_range (hr t))
  have hU' := B.star_mem' hU
  have hP : newB FT e he hu ∈ B := B.add_mem
    (B.add_mem (B.add_mem hv (B.mul_mem hU hk)) (B.mul_mem hk hU'))
    (B.mul_mem (B.mul_mem hU (B.sub_mem hb hv)) hU')
  have h₁ : rowA FT e he hu ∈ B := by rw [rowA_sub]; exact B.sub_mem hb hE
  have h₂ : rowB FT e he hu ∈ B := B.sub_mem hP hE
  have h₃ : cornerW FT e he hu ∈ B := B.sub_mem B.one_mem hE
  intro x hx
  unfold pairAlgebra at hx
  refine closureAlg_mono hB (A:=StarAlgebra.adjoin ℂ
    ({cornerW FT e he hu,rowA FT e he hu,rowB FT e he hu} : Set M)) ?_ hx
  apply StarAlgebra.adjoin_le
  rintro _ (rfl|rfl|rfl)
  · exact h₃
  · exact h₁
  · exact h₂

theorem rest_compress (hx : x ∈ originalAlgebra FT) :
    x*rest FT e he hu ∈ pairAlgebra FT e he hu := by
  let z := rest FT e he hu
  let A := pairAlgebra FT e he hu
  have hz : Projection z := ((piece_one (topL_spec FT e he hu).1).compl proj_one).proj
  have hm : z ∈ A := rest_mem FT e he hu
  have hQ (i : Fin 3) (hi : i=0 ∨ i=1) :
      originalQ FT i*z=z*originalQ FT i ∧ originalQ FT i*z ∈ A := by
    obtain ⟨_,_,_,h₁,h₂,h₃,_⟩ := topL_spec FT e he hu
    rcases hi with rfl|rfl
    · have heq : originalQ FT 0*z = z*originalQ FT 0 := by
        unfold z rest
        rw [mul_sub,sub_mul,one_mul,mul_one,h₁,h₂]
      exact ⟨heq,heq.symm ▸ (show z*originalQ FT 0 ∈ A from (pairAlgebra_mem FT e he hu).2.1)⟩
    · refine ⟨?_,originalB_rest_mem FT e he hu⟩
      unfold z rest
      rw [mul_sub,sub_mul,one_mul,mul_one,h₃]
  have h (y) (hy : y ∈ StarAlgebra.adjoin ℂ ({FT.X₀ 0,FT.X₀ 1} : Set M)) :
      y*z=z*y ∧ y*z ∈ A := by
    induction hy using StarAlgebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i,hi,rfl⟩ : ∃ i : Fin 3, (i=0 ∨ i=1) ∧ y=FT.X₀ i := by
        rcases hy with rfl|hy
        · exact ⟨0,.inl rfl,rfl⟩
        · exact ⟨1,.inr rfl,hy⟩
      have heq : (2:ℝ) • originalQ FT i - 1 = FT.X₀ i := positiveHalf_center _
      rw [← heq,sub_mul,mul_sub,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,← (hQ i hi).1]
      exact ⟨rfl,A.sub_mem (by rw [← Complex.coe_smul]; exact A.smul_mem (hQ i hi).2 _) hm⟩
    | algebraMap r =>
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      exact ⟨rfl,A.smul_mem hm _⟩
    | add x y _ _ hx hy =>
      rw [add_mul,mul_add]
      exact ⟨by rw [hx.1,hy.1],A.add_mem hx.2 hy.2⟩
    | mul x y _ _ hx hy =>
      have heq : x*z*(y*z) = x*y*z := by
        rw [mul_assoc,← mul_assoc z,← hy.1,mul_assoc y,hz.sq,mul_assoc]
      exact ⟨by rw [mul_assoc,hy.1,← mul_assoc,hx.1,mul_assoc],heq ▸ A.mul_mem hx.2 hy.2⟩
    | star y _ hy =>
      have hs : star y*z=z*star y := by
        simpa only [star_mul,hz.sa] using congrArg star hy.1.symm
      exact ⟨hs,by rw [hs,← hz.sa,← star_mul]; exact A.star_mem' hy.2⟩
  apply pairAlgebra_closed FT e he hu
  exact closure₂_mul_right (S:=firstPair FT) hx (fun y hy => mem_closure₂ F (h y hy).2)

theorem topF_mem : topF FT e he hu ∈ pairAlgebra FT e he hu := by
  let A := pairAlgebra FT e he hu
  have hw : cornerW FT e he hu ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have h : topF FT e he hu = cornerW FT e he hu - rest FT e he hu := by
    unfold cornerW rest topL; abel
  rw [h]
  exact A.sub_mem hw (rest_mem FT e he hu)

theorem pair_scalar (hx : x ∈ pairAlgebra FT e he hu) :
    let f := topF FT e he hu
    ∃ c : ℂ, x*f=c • f ∧ f*x=c • f := by
  let f := topF FT e he hu
  let w := cornerW FT e he hu
  have hf := (topL_spec FT e he hu).2.1
  have ht : F.tau f ≠ 0 := by
    rw [tau_sa F hf.proj.sa,(topL_spec FT e he hu).2.2.1]
    exact_mod_cast he.ne'
  let B := StarAlgebra.adjoin ℂ ({w,rowA FT e he hu,rowB FT e he hu} : Set M)
  have h (y) (hy : y ∈ B) : ∃ c : ℂ, y*f=c • f ∧ f*y=c • f := by
    unfold B at hy
    induction hy using StarAlgebra.adjoin_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl|rfl
      · exact ⟨1,by rw [one_smul]; exact hf.left,by rw [one_smul]; exact hf.right⟩
      · have ha := rowA_kill FT e he hu
        exact ⟨0,by rw [zero_smul]; exact ha,by rw [zero_smul]; exact rev_prod (rowA_spec FT e he hu).1.proj hf.proj ha⟩
      · have hb := (rowB_spec FT e he hu).2.2.2.1
        exact ⟨0,by rw [zero_smul]; exact hb,by rw [zero_smul]; exact rev_prod (rowB_spec FT e he hu).1.proj hf.proj hb⟩
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
      exact ⟨c,rfl,rfl⟩
    | add y z _ _ hy hz =>
      obtain ⟨c,h₁,h₂⟩ := hy
      obtain ⟨d,h₃,h₄⟩ := hz
      exact ⟨c+d,by rw [add_mul,h₁,h₃,add_smul],by rw [mul_add,h₂,h₄,add_smul]⟩
    | mul y z _ _ hy hz =>
      obtain ⟨c,h₁,h₂⟩ := hy
      obtain ⟨d,h₃,h₄⟩ := hz
      exact ⟨c*d,by rw [mul_assoc,h₃,mul_smul_comm,h₁,smul_smul,mul_comm d],
        by rw [← mul_assoc,h₂,smul_mul_assoc,h₄,smul_smul]⟩
    | star y _ hy =>
      obtain ⟨c,h₁,h₂⟩ := hy
      exact ⟨star c,by simpa only [star_mul,star_smul,f,hf.proj.sa] using congrArg star h₂,
        by simpa only [star_mul,star_smul,f,hf.proj.sa] using congrArg star h₁⟩
  exact scalar_block hf.proj ht (A:=B) (fun y hy => (h y hy).imp (fun _ hh => hh.1)) hx

theorem pair_algebra_split (hx : InCorner (cornerW FT e he hu) x) :
    x ∈ pairAlgebra FT e he hu ↔
      ∃ y ∈ originalAlgebra FT, InCorner (rest FT e he hu) y ∧
        ∃ c : ℂ, x = y + c • topF FT e he hu := by
  let A := pairAlgebra FT e he hu
  let B := originalAlgebra FT
  constructor
  · intro h
    obtain ⟨c,h₁,h₂⟩ := pair_scalar FT e he hu h
    have hf := (topL_spec FT e he hu).2.1
    have hB : x ∈ B := pair_in_original FT e he hu h
    have hB' : topF FT e he hu ∈ B := pair_in_original FT e he hu (topF_mem FT e he hu)
    refine ⟨_,B.sub_mem hB (B.smul_mem hB' c),?_,c,(sub_add_cancel _ _).symm⟩
    unfold cornerW at hx
    rw [rest,topL,← sub_sub]
    constructor
    · rw [sub_mul,mul_sub,hx.1,mul_smul_comm,hf.left,mul_sub,h₂,mul_smul_comm,hf.proj.sq,
        sub_self,sub_zero]
    · rw [mul_sub,sub_mul,hx.2,smul_mul_assoc,hf.right,sub_mul,h₁,smul_mul_assoc,hf.proj.sq,
        sub_self,sub_zero]
  · rintro ⟨y,hy,hz,c,rfl⟩
    exact A.add_mem (by simpa only [hz.2] using rest_compress FT e he hu hy)
      (A.smul_mem (topF_mem FT e he hu) c)

end Compression.LowerFive.Ch02_03_04
