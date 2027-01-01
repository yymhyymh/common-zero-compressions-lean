import LowerFive.S2_PairGenerated
import LowerFive.S2_Structure

/-! The pair commutant on the support complementary to the common kernel. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {w b c f y : M} {A : StarSubalgebra ℂ M}

theorem zero_piece_mem (hA : Closed₂ F A) (hw : Projection w) (hb : Piece b w) (hc : Piece c w)
    (hf : Piece f w) (hbf : b*f=0) (hcf : c*f=0)
    (hdis : DisjointRange b c) (ht : F.tr f=F.tr w-F.tr b-F.tr c)
    (hw' : w ∈ A) (hb' : b ∈ A) (hc' : c ∈ A) : f ∈ A := by
  let d := w-b
  let l := F.ls (d*c)
  have hd := hb.compl hw
  have hl : Piece l d := ls_piece F hd.proj c
  have hp : Piece f d := piece_of_left hf.proj hd.proj (by
    rw [sub_mul,hf.left,hbf,sub_zero])
  have hk : F.tr l = F.tr c := by
    change F.rk ((w-b)*c) = _
    rw [show (w-b)*c = (1-b)*c by rw [sub_mul,sub_mul,hc.left,one_mul]]
    exact disjoint_complement_rank F hc.proj hdis.symm
  have hul : f*l = 0 := ls_annihilate F hf.proj (x:=d*c)
    (by rw [← mul_assoc,hp.right,rev_prod hc.proj hf.proj hcf])
  have hle : Piece f (d-l) := piece_of_left hf.proj (hl.compl hd.proj).proj
    (by rw [sub_mul,hp.left,rev_prod hf.proj hl.proj hul,sub_zero])
  have he := F.piece_eq hle (hl.compl hd.proj).proj
    (by rw [ht,map_sub,hk,show d=w-b from rfl,map_sub])
  rw [he]
  exact A.sub_mem (A.sub_mem hw' hb') (hA.ls (A.mul_mem (A.sub_mem hw' hb') hc'))

omit [WStarAlgebra M] in
theorem corner_symmetry (hw : Projection w) (hb : Piece b w) :
    let u := (2:ℝ) • b-w
    star u=u ∧ u*u=w ∧ u*w=u ∧ w*u=u := by
  dsimp only
  refine ⟨by simp [hb.proj.sa,hw.sa],?_,?_,?_⟩
  · rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hb.proj.sq,smul_mul_assoc,hb.right,
      mul_sub,mul_smul_comm,hb.left,hw.sq]
    module
  · rw [sub_mul,smul_mul_assoc,hb.right,hw.sq]
  · rw [mul_sub,mul_smul_comm,hb.left,hw.sq]

omit [WStarAlgebra M] in
theorem commutes_real (hw : Projection w) (hb : Piece b w) (hc : Piece c w)
    (hy : InCorner w y)
    (h : y*(((2:ℝ) • b - w)*((2:ℝ) • c - w)) = ((2:ℝ) • b - w)*((2:ℝ) • c - w)*y) :
    pairReal w b c * y = y * pairReal w b c := by
  let u := (2:ℝ) • b-w
  let v := (2:ℝ) • c-w
  let R := u*v
  obtain ⟨s₁,h₁,_,h₁'⟩ := corner_symmetry hw hb
  obtain ⟨s₂,h₂,_,h₂'⟩ := corner_symmetry hw hc
  have h₃ : star R*R=w := by
    unfold R u v
    rw [star_mul,s₁,s₂,mul_assoc,← mul_assoc _ _ ((2:ℝ) • c - w),h₁,h₂',h₂]
  have h₄ : R*star R=w := by
    unfold R u v
    rw [star_mul,s₁,s₂,mul_assoc,← mul_assoc _ _ ((2:ℝ) • b - w),h₂,h₁',h₁]
  change y*R=R*y at h
  have h' : star R*y = y*star R := by
    calc
      _ = star R*(y*R)*star R := by rw [mul_assoc (star R),mul_assoc y,h₄,hy.2]
      _ = _ := by rw [h,← mul_assoc,h₃,hy.1]
  change (1/2:ℝ) • (R+star R)*y = y*((1/2:ℝ) • (R+star R))
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,h,h']

omit [WStarAlgebra M] in
theorem pairT_mem (hb : Piece b w) (hc : Piece c w) (hw : Projection w)
    (ha : w ∈ A) (h₁ : b ∈ A) (h₂ : c ∈ A) (hf : f ∈ A) :
    pairT w f b c ∈ A := by
  rw [pairT,pairReal_formula hw hb hc,← Complex.coe_smul]
  have hd := A.sub_mem ha hf
  exact A.mul_mem (A.mul_mem hd (A.add_mem (A.smul_mem
    (A.sub_mem (A.sub_mem (A.add_mem (A.mul_mem h₁ h₂) (A.mul_mem h₂ h₁)) h₁) h₂) _) ha)) hd

variable (FT : FreeTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

theorem rows_pair_commutant (i j : Fin 3) (hij : i ≠ j) (f : M)
    (hf : Piece f (cornerW FT e he hu)) (ht : F.tr f=e)
    (h₁ : rows FT e he hu i*f=0) (h₂ : rows FT e he hu j*f=0)
    (y : M) (hy : InCorner (cornerW FT e he hu-f) y)
    (h : let w := cornerW FT e he hu
         let u := (2:ℝ) • rows FT e he hu i-w
         let v := (2:ℝ) • rows FT e he hu j-w
         y*(u*v)=u*v*y) :
    let w := cornerW FT e he hu
    let q := rows FT e he hu
    InL2Closure F (StarAlgebra.adjoin ℂ ({w,q i,q j} : Set M)) y := by
  let w := cornerW FT e he hu
  let q := rows FT e he hu
  let b := q i
  let c := q j
  let A := closureAlg F (StarAlgebra.adjoin ℂ ({w,b,c} : Set M))
  have hA : Closed₂ F A := closureAlg_closed F _
  obtain ⟨hw,htw⟩ := cornerW_spec FT e he hu
  obtain ⟨hb,htb⟩ := rows_spec FT e he hu i
  obtain ⟨hc,htc⟩ := rows_spec FT e he hu j
  have hw' : w ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hb' : b ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hc' : c ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hdis : DisjointRange b c := (compression_disjoint F hb.proj hc.proj
    (rows_compression_atomless FT e he hu i j hij)).1
  have hf' := zero_piece_mem hA hw hb hc hf h₁ h₂ hdis
    (by rw [ht,htw,htb,htc];ring) hw' hb' hc'
  have hz := hf.compl hw
  have hyw : InCorner w y :=
    ⟨by rw [← hy.1,← mul_assoc,hz.left],by rw [← hy.2,mul_assoc,hz.right]⟩
  have hR := commutes_real hw hb hc hyw h
  have hT : pairT w f b c*y=y*pairT w f b c := by
    change (w-f)*pairReal w b c*(w-f)*y=y*((w-f)*pairReal w b c*(w-f))
    change (w-f)*y=y ∧ y*(w-f)=y at hy
    change pairReal w b c*y=y*pairReal w b c at hR
    rw [mul_assoc _ (w-f),hy.1,mul_assoc,hR,← mul_assoc,hy.1,
      ← mul_assoc y,← mul_assoc y,hy.2,← hR,mul_assoc,hy.2]
  have hs := pairT_sa hw hf b c
  have hm := pairT_mem hb hc hw hw' hb' hc' hf'
  have hk : InCorner (w-f) (pairT w f b c) := corner_comp hz.proj _
  exact diffuse_intertwiner hA hz.proj (A.sub_mem hw' hf') hs hs hm hm (hk.1.trans hk.2.symm)
    (diffuse_of_mass F hs (rows_T_atomless FT e he hu i j hij hf ht h₁ h₂))
    hy.1 hT (pair_generated FT e he hu i j hyw)

end Compression.LowerFive.Ch02_03_04
