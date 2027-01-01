import LowerFive.S2_Scalar

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {D S : Colors M} {A : StarSubalgebra ℂ M} {E x p w : M} {i : Bool}

omit [WStarAlgebra M] in
theorem corner_scalar (hw : Projection w) (hp : Piece p w) :
    ScalarOn (StarAlgebra.adjoin ℂ ({w,p} : Set M)) p ∧
      ScalarOn (StarAlgebra.adjoin ℂ ({w,p} : Set M)) (w-p) := by
  have hq := hp.compl hw
  constructor
  · apply scalar_on_adjoin hp.proj
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact scalar_piece hp
    · exact scalar_piece ⟨hp.proj,hp.proj.sq,hp.proj.sq⟩
  apply scalar_on_adjoin hq.proj
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl
  · exact scalar_piece hq
  · exact scalar_kill hq.proj hp.proj (by rw [mul_sub,hp.right,hp.proj.sq,sub_self])

theorem two_atoms (hw : Projection (1-E)) (hp : Piece p (1-E))
    (hS : S i = StarAlgebra.adjoin ℂ ({1-E,p} : Set M))
    (hle : S i ≤ D i) (hx : x ∈ D i)
    (ht : F.tau p ≠ 0) (ht' : F.tau (1-E-p) ≠ 0) :
    comp (1-E) x ∈ oneColor F E D S i := by
  let w := 1-E
  let q := w-p
  have hw' : w ∈ S i := by rw [hS];exact StarAlgebra.subset_adjoin ℂ _ (Or.inl rfl)
  have hp' : p ∈ S i := by rw [hS];exact StarAlgebra.subset_adjoin ℂ _ (by simp)
  have hq' : q ∈ S i := (S i).sub_mem hw' hp'
  have hq := hp.compl hw
  have h : ScalarOn (S i) p ∧ ScalarOn (S i) q := by rw [hS];exact corner_scalar hw hp
  have h₁ := atom_block hp hp h.1 h.1 hp' hp' hle hx ht (Or.inl rfl)
  have h₂ := atom_block hp hq h.1 h.2 hp' hq' hle hx ht
    (Or.inr (by rw [sub_mul,hp.left,hp.proj.sq,sub_self]))
  have h₃ := atom_block hq hp h.2 h.1 hq' hp' hle hx ht'
    (Or.inr (by rw [mul_sub,hp.right,hp.proj.sq,sub_self]))
  have h₄ := atom_block hq hq h.2 h.2 hq' hq' hle hx ht' (Or.inl rfl)
  let L := oneColor F E D S i
  have he := L.add_mem (L.add_mem h₁ h₂) (L.add_mem h₃ h₄)
  rwa [← mul_add,← mul_add,add_sub_cancel,← add_mul,← add_mul,add_sub_cancel] at he

theorem only_scalars (hw : Projection (1-E)) (ht : F.tau (1-E) ≠ 0)
    (hS : S i = StarAlgebra.adjoin ℂ ({1-E} : Set M))
    (hle : S i ≤ D i) (hx : x ∈ D i) :
    comp (1-E) x ∈ oneColor F E D S i := by
  have hw' : 1-E ∈ S i := by rw [hS];exact StarAlgebra.subset_adjoin ℂ _ rfl
  have ha : ScalarOn (S i) (1-E) := by
    rw [hS]
    apply scalar_on_adjoin hw
    rintro _ rfl
    exact scalar_piece ⟨hw,hw.sq,hw.sq⟩
  exact atom_block ⟨hw,hw.sq,hw.sq⟩ ⟨hw,hw.sq,hw.sq⟩ ha ha hw' hw' hle hx ht (Or.inl rfl)

omit [WStarAlgebra M] in
theorem unit_complement_mem (h : 1-E ∈ A) : E ∈ A := by
  simpa only [sub_sub_cancel] using A.sub_mem A.one_mem h

omit [WStarAlgebra M] in
theorem colors_le (h : ∀ i, S i ≤ A) : colorsAlg S ≤ A := by
  apply StarAlgebra.adjoin_le
  intro x hx
  exact hx.elim (fun ha => h false ha) (fun ha => h true ha)

theorem closed_le {B : StarSubalgebra ℂ M} (h : Closed₂ F B) (hle : A ≤ B) :
    closureAlg F A ≤ B :=
  fun _ hx => closureAlg_mono h hle hx

theorem sub_closure (F : II1 M) (A : StarSubalgebra ℂ M) : A ≤ closureAlg F A :=
  fun _ hx => mem_closure₂ F hx

theorem ChainWord.toAlternating (h : ChainWord F E D i j x) :
    AlternatingProduct {a | colorZero F E D false a} {a | colorZero F E D true a} i x := by
  induction h with
  | @single i x hx =>
    cases i
    · exact .first hx
    · exact .second hx
  | @cons i j x y h k ih =>
    cases i
    · exact .prependFirst h ih
    · exact .prependSecond h ih

omit [WStarAlgebra M] in
theorem corner_generator_comm (hw : Projection w) (hp : Piece p w)
    (hx : x ∈ StarAlgebra.adjoin ℂ ({w,p} : Set M)) : x*w=w*x := by
  apply adjoin_comm hw _ hx
  intro y hy
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
  rcases hy with rfl|rfl
  · rfl
  · rw [hp.left,hp.right]

end Compression.LowerFive.Ch02_03_04
