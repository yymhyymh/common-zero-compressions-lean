import LowerFive.S2_Polar
import LowerFive.S2_CornerPair
import LowerFive.S2_Branch

/-! The top spectral fiber and the outer two rows, constructed in the given triple. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable {F : II1 M} (FT : FreeTriple F)

def originalQ (i : Fin 3) := positiveHalf (FT.X₀ i)

theorem originalQ_proj (i : Fin 3) : Projection (originalQ FT i) :=
  positiveHalf_proj (FT.hX₀ i).1 (FT.hX₀ i).2.1

theorem originalQ_tr (i : Fin 3) : F.tr (originalQ FT i) = 1/2 :=
  positiveHalf_trace F (FT.hX₀ i).2.2

def v₀ := comp (originalQ FT 0) (originalQ FT 1)

theorem v₀_sa : star (v₀ FT) = v₀ FT :=
  sa_comp (originalQ_proj FT 0) (originalQ_proj FT 1).sa

theorem v₀_mem : v₀ FT ∈ StarAlgebra.adjoin ℂ ({FT.X₀ 0,FT.X₀ 1} : Set M) := by
  let A := StarAlgebra.adjoin ℂ ({FT.X₀ 0,FT.X₀ 1} : Set M)
  have h (i : Fin 3) (hi : FT.X₀ i ∈ ({FT.X₀ 0,FT.X₀ 1} : Set M)) : originalQ FT i ∈ A := by
    unfold originalQ positiveHalf
    rw [← Complex.coe_smul]
    exact A.smul_mem (A.add_mem A.one_mem (StarAlgebra.subset_adjoin ℂ _ hi)) _
  have hA := h 0 (by simp)
  exact A.mul_mem (A.mul_mem hA (h 1 (by simp))) hA

variable (e : ℝ) (he : 0 < e) (hu : e ≤ (10 : ℝ)⁻¹ ^ 12)

include he hu in
theorem top_exists :
    ∃ s : ℝ, Piece (F.spectral (v₀ FT) (cutSet s)) (originalQ FT 0) ∧
      F.tr (F.spectral (v₀ FT) (cutSet s)) = e ∧
      v₀ FT * F.spectral (v₀ FT) (cutSet s) = F.spectral (v₀ FT) (cutSet s) * v₀ FT :=
  exists_cut F (originalQ_proj FT 0) (corner_comp (originalQ_proj FT 0) _) (v₀_sa FT)
    (original_atomless FT 0 1 (by decide)) he.le
    (by rw [originalQ_tr]; norm_num at hu; linarith)

def topLevel := Classical.choose (top_exists FT e he hu)
def topE := F.spectral (v₀ FT) (cutSet (topLevel FT e he hu))
def topF := F.ls ((1-originalQ FT 0)*originalQ FT 1*topE FT e he hu)
def topL := topE FT e he hu + topF FT e he hu
def rest := 1-topL FT e he hu
def rowA := rest FT e he hu * originalQ FT 0
def rowC := meetComplement F (topE FT e he hu) (originalQ FT 2)

theorem topE_spec :
    Piece (topE FT e he hu) (originalQ FT 0) ∧ F.tr (topE FT e he hu) = e ∧
    v₀ FT * topE FT e he hu = topE FT e he hu * v₀ FT :=
  Classical.choose_spec (top_exists FT e he hu)

theorem topE_mem : InL2Closure F (firstPair FT) (topE FT e he hu) :=
  cut_mem F _ (v₀_mem FT) (v₀_sa FT) _

theorem topL_spec :
    let E := topE FT e he hu
    let f := topF FT e he hu
    let L := topL FT e he hu
    Projection L ∧ Piece f (1-E) ∧ F.tr f = e ∧
    L * originalQ FT 0 = E ∧ originalQ FT 0 * L = E ∧
    L * originalQ FT 1 = originalQ FT 1 * L ∧ F.tr L = 2*e := by
  have hb := originalQ_proj FT 0
  have hc := originalQ_proj FT 1
  obtain ⟨hp,hn⟩ := compression_disjoint F hb hc (original_atomless FT 0 1 (by decide))
  obtain ⟨hE,ht,hV⟩ := topE_spec FT e he hu
  obtain ⟨hL,hf,htf,h₁,h₂,h₃⟩ := paired_cut F hb hc hp hn hE hV
  refine ⟨hL,hf,htf.trans ht,h₁,h₂,h₃,?_⟩
  change F.tr (topE FT e he hu + topF FT e he hu) = 2*e
  rw [map_add,ht,show F.tr (topF FT e he hu) = e from htf.trans ht,two_mul]

theorem rowA_spec :
    let E := topE FT e he hu
    let q := rowA FT e he hu
    Piece q (1-E) ∧ F.tr q = 1/2-e ∧ E + q = originalQ FT 0 ∧
    (2:ℝ) • (E + q) - 1 = FT.X₀ 0 := by
  have hp := topL_spec FT e he hu
  obtain ⟨hE,ht,_⟩ := topE_spec FT e he hu
  have hq : rowA FT e he hu = originalQ FT 0 - topE FT e he hu := by
    rw [rowA,rest,sub_mul,one_mul,hp.2.2.2.1]
  dsimp only
  rw [hq,add_sub_cancel,map_sub,ht,originalQ_tr]
  refine ⟨piece_of_left (hE.compl (originalQ_proj FT 0)).proj
    ((piece_one hE.proj).compl proj_one).proj ?_,rfl,rfl,positiveHalf_center _⟩
  rw [sub_mul,one_mul,mul_sub,hE.right,hE.proj.sq,sub_self,sub_zero]

theorem rowC_spec :
    let E := topE FT e he hu
    let Q := originalQ FT 2
    let q := rowC FT e he hu
    let Y := (2:ℝ) • (E+q) - 1
    DisjointRange E Q ∧ DisjointRange E (1-Q) ∧ F.rk (Q*E) = e ∧
    Piece q (1-E) ∧ Piece q Q ∧ (∀ u, Piece u (1-E) → Piece u Q → Piece u q) ∧
    F.tr q = 1/2-e ∧ F.n2 (Y-FT.X₀ 2) = 2*Real.sqrt e ∧ F.rk (Y-FT.X₀ 2) = 2*e := by
  obtain ⟨hE,ht,_⟩ := topE_spec FT e he hu
  have ha := third_alternating FT (topE_mem FT e he hu) hE.proj
  rw [ht] at ha
  exact third_row F FT hE.proj ht he hu ha

end Compression.LowerFive.Ch02_03_04
