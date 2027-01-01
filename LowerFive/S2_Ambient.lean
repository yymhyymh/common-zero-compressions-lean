import LowerFive.S2_Small

/-! Apply the alternating-path calculation to the two original colors.
The second color has two scalar blocks. The first has just one extra
block, supported by the discarded fiber. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} (FT : FreeTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

def ambientColors : Colors M
  | false => originalAlgebra FT
  | true => closureAlg F (D₁ FT (topE FT e he hu))

def smallColors : Colors M
  | false => pairAlgebra FT e he hu
  | true => StarAlgebra.adjoin ℂ ({cornerW FT e he hu,rowC FT e he hu} : Set M)

def rowsAlg (w : M) (q : Fin 3 → M) :=
  StarAlgebra.adjoin ℂ ({w,q 0,q 1,q 2} : Set M)

def cornerAlg := closureAlg F (rowsAlg (cornerW FT e he hu) (rows FT e he hu))

theorem ambient_diagonal : Diagonal F (topE FT e he hu) (ambientColors FT e he hu) := by
  obtain ⟨hE,ht,_⟩ := topE_spec FT e he hu
  obtain ⟨hw,hw'⟩ := cornerW_spec FT e he hu
  refine ⟨hE.proj,?_,?_,?_⟩
  · rw [tau_sa F hE.proj.sa,ht];exact_mod_cast he.ne'
  · change F.tau (cornerW FT e he hu) ≠ 0
    rw [tau_sa F hw.sa,hw']
    exact_mod_cast (by linarith [small_e e hu] : (1-e:ℝ) ≠ 0)
  rintro (_|_)
  · exact topE_mem FT e he hu
  exact mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))

theorem ambient_relative : Relative F (topE FT e he hu) (ambientColors FT e he hu) := by
  obtain ⟨hE,ht,_⟩ := topE_spec FT e he hu
  intro i j x hx
  exact relative_freeness_L2 FT hE.proj (topE_mem FT e he hu) (by rwa [ht])
    (by rw [ht];linarith [small_e e hu]) hx.toAlternating

theorem ambient_dense (x : M) : x ∈ closureAlg F (colorsAlg (ambientColors FT e he hu)) := by
  let D := ambientColors FT e he hu
  have hX (i : Fin 3) : FT.X₀ i ∈ colorsAlg D := by
    fin_cases i
    · exact color_mem (D:=D) (i:=false) (mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp)))
    · exact color_mem (D:=D) (i:=false) (mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp)))
    · exact color_mem (D:=D) (i:=true) (mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp)))
  have hword (l : List (Fin 3)) : (l.map FT.X₀).prod ∈ colorsAlg D := by
    induction l with
    | nil => exact (colorsAlg D).one_mem
    | cons i l ih => rw [List.map_cons,List.prod_cons]; exact (colorsAlg D).mul_mem (hX i) ih
  intro ε hε
  obtain ⟨s,c,h⟩ := FT.dense x ε hε
  exact ⟨_,(colorsAlg D).sum_mem (fun l _ => (colorsAlg D).smul_mem (hword l) (c l)),h⟩

theorem small_le_ambient (i : Bool) : smallColors FT e he hu i ≤ ambientColors FT e he hu i := by
  cases i with
  | false => exact pair_in_original FT e he hu
  | true =>
    let E := topE FT e he hu
    let B := closureAlg F (D₁ FT E)
    have hE : E ∈ B := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp [D₁]))
    have hc : FT.X₀ 2 ∈ B := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp [D₁]))
    have hQ : originalQ FT 2 ∈ B := by
      unfold originalQ positiveHalf
      rw [← Complex.coe_smul]
      exact B.smul_mem (B.add_mem B.one_mem hc) _
    change StarAlgebra.adjoin ℂ _ ≤ B
    apply StarAlgebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact B.sub_mem B.one_mem hE
    exact B.sub_mem hQ ((closureAlg_closed F _).ls (B.mul_mem hQ hE))

theorem rest_central {x : M} (hx : x ∈ originalAlgebra FT) :
    x*rest FT e he hu=rest FT e he hu*x := by
  have hL := topL_spec FT e he hu
  have hz := ((piece_one hL.1).compl proj_one).proj
  apply closure_comm (U:=firstPair FT) _ hx
  intro y hy
  apply adjoin_comm hz _ hy
  have h (i : Fin 3) (h : originalQ FT i * topL FT e he hu =
      topL FT e he hu * originalQ FT i) :
      FT.X₀ i * rest FT e he hu = rest FT e he hu * FT.X₀ i := by
    rw [← show (2:ℝ) • originalQ FT i-1=FT.X₀ i from positiveHalf_center _,
      rest,sub_mul,mul_sub _ _ (1:M),one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
      mul_sub,sub_mul,mul_one,one_mul,h]
  intro z hz'
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz'
  rcases hz' with rfl|rfl
  · exact h 0 (hL.2.2.2.2.1.trans hL.2.2.2.1.symm)
  exact h 1 hL.2.2.2.2.2.1.symm

theorem first_color_split {x : M} (hx : x ∈ originalAlgebra FT) :
    comp (cornerW FT e he hu) x ∈ oneColor F (topE FT e he hu)
      (ambientColors FT e he hu) (smallColors FT e he hu) false := by
  let E := topE FT e he hu
  let f := topF FT e he hu
  let z := rest FT e he hu
  let L := oneColor F E (ambientColors FT e he hu) (smallColors FT e he hu) false
  have hh := topL_spec FT e he hu
  have hf : Piece f (cornerW FT e he hu) := hh.2.1
  have ht : F.tau f ≠ 0 := by
    rw [tau_sa F hf.proj.sa,hh.2.2.1]
    exact_mod_cast he.ne'
  have hsc : ScalarOn (smallColors FT e he hu false) f := fun _ => pair_scalar FT e he hu
  have hf' := topF_mem FT e he hu
  have h₁ : f*x*f ∈ L := atom_block hf hf hsc hsc hf' hf' (small_le_ambient FT e he hu false)
    hx ht (Or.inl rfl)
  have h₂ : x*z ∈ L := Submodule.subset_span (Or.inl (rest_compress FT e he hu hx))
  have hZ : z*z=z := ((piece_one hh.1).compl proj_one).proj.sq
  have hw : cornerW FT e he hu=z+f := by unfold cornerW z rest topL f;abel
  have hzf : z*f=0 := by
    rw [show z=cornerW FT e he hu-f by rw [hw,add_sub_cancel_right],sub_mul,hf.left,hf.proj.sq,sub_self]
  have hfz : f*z=0 := by
    rw [show z=cornerW FT e he hu-f by rw [hw,add_sub_cancel_right],mul_sub,hf.right,hf.proj.sq,sub_self]
  have hc : x*z=z*x := rest_central FT e he hu hx
  have hzz : z*x*z=x*z := by rw [← hc,mul_assoc,hZ]
  have hf'₀ : f*x*z=0 := by rw [mul_assoc,hc,← mul_assoc,hfz,zero_mul]
  have hz'₀ : z*x*f=0 := by rw [← hc,mul_assoc,hzf,mul_zero]
  rw [comp,hw,add_mul,mul_add,add_mul,add_mul,hzz,hf'₀,hz'₀,add_zero,zero_add]
  exact L.add_mem h₂ h₁

theorem ambient_compatible :
    Compatible F (topE FT e he hu) (ambientColors FT e he hu) (smallColors FT e he hu) := by
  have hw := (cornerW_spec FT e he hu).1
  have ha := (rowA_spec FT e he hu).1
  have hb := (rowB_spec FT e he hu).1
  have hc : Piece (rowC FT e he hu) (cornerW FT e he hu) := (rowC_spec FT e he hu).2.2.2.1
  refine ⟨small_le_ambient FT e he hu,?_,?_,?_⟩
  · intro i
    cases i
    · exact (pairAlgebra_mem FT e he hu).1
    · exact unit_complement_mem (StarAlgebra.subset_adjoin ℂ _ (Or.inl rfl))
  · intro i x hx
    cases i
    · apply closure_comm (F:=F) (U:=StarAlgebra.adjoin ℂ
        ({cornerW FT e he hu,rowA FT e he hu,rowB FT e he hu} : Set M)) _ hx
      intro y hy
      apply adjoin_comm hw _ hy
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl|rfl|rfl
      · rfl
      · exact ha.right.trans ha.left.symm
      · exact hb.right.trans hb.left.symm
    · exact corner_generator_comm hw hc hx
  intro i x hx
  cases i
  · exact first_color_split FT e he hu hx
  apply two_atoms hw hc rfl (small_le_ambient FT e he hu true) hx
  · rw [tau_sa F hc.proj.sa,(rowC_spec FT e he hu).2.2.2.2.2.2.1]
    exact_mod_cast (sub_pos.mpr (small_e e hu)).ne'
  · change F.tau (cornerW FT e he hu-rowC FT e he hu) ≠ 0
    rw [tau_sa F (hc.compl hw).proj.sa,map_sub,(cornerW_spec FT e he hu).2,
      (rowC_spec FT e he hu).2.2.2.2.2.2.1]
    exact_mod_cast (by linarith : (1-e)-(1/2-e) ≠ 0)

theorem small_le_corner : colorsAlg (smallColors FT e he hu) ≤ cornerAlg FT e he hu := by
  let w := cornerW FT e he hu
  let q := rows FT e he hu
  let N := cornerAlg FT e he hu
  have hn : Closed₂ F N := closureAlg_closed F _
  have h : rowsAlg w q ≤ N := sub_closure F _
  have hw : w ∈ N := h (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hq (i : Fin 3) : q i ∈ N := h (StarAlgebra.subset_adjoin ℂ _ (by fin_cases i <;> simp))
  apply colors_le
  intro i
  cases i
  · apply closed_le hn
    apply StarAlgebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl|rfl
    · exact hw
    · exact hq 0
    · exact hq 1
  · apply StarAlgebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact hw
    · exact hq 2

theorem corner_le_small :
    cornerAlg FT e he hu ≤ closureAlg F (colorsAlg (smallColors FT e he hu)) := by
  apply closed_le (closureAlg_closed F _)
  apply le_trans _ (sub_closure F _)
  apply StarAlgebra.adjoin_le
  obtain ⟨hE,ha,hb,_⟩ := pairAlgebra_mem FT e he hu
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact color_mem (i:=false) ((pairAlgebra FT e he hu).sub_mem
      (pairAlgebra FT e he hu).one_mem hE)
  · exact color_mem (i:=false) ha
  · exact color_mem (i:=false) hb
  · exact color_mem (i:=true) (StarAlgebra.subset_adjoin ℂ _ (by simp [rows,tripleQ]))

theorem ambient_generated {x : M} (hx : InCorner (cornerW FT e he hu) x) :
    Generated F (cornerAlg FT e he hu) x := by
  have h := generated_compression (ambient_compatible FT e he hu)
    (ambient_diagonal FT e he hu) (ambient_relative FT e he hu)
    (small_le_corner FT e he hu) (corner_le_small FT e he hu) (ambient_dense FT e he hu x)
  unfold cornerW at hx
  rwa [comp,hx.1,hx.2] at h

theorem rows_antidiag_perp_zero (g H y : M) (I : Set ℝ)
    (hg : Piece g (cornerW FT e he hu)) (_hH : InCorner g H) (hs : star H=H)
    (hm : H ∈ cornerAlg FT e he hu) (hI : IsOpen I)
    (ha : ∀ t ∈ I, F.tr (F.spectral H {t})=0)
    (hy : InCorner g y)
    (ho : L2OrthogonalTo F (rowsAlg (cornerW FT e he hu) (rows FT e he hu)) y)
    (heq : H*y = -y*H) :
    F.spectral H I*y=0 := by
  have hw : InCorner (cornerW FT e he hu) y :=
    ⟨by rw [← hy.1,← mul_assoc,hg.left],by rw [← hy.2,mul_assoc,hg.right]⟩
  exact antidiagonal_zero hI.measurableSet hs hm ha (ambient_generated FT e he hu hw) ho heq

end Compression.LowerFive.Ch02_03_04
