import LowerFive.S2_Extra

/-! Strip small prefixes from a path. A crossing edge and a centered
extra letter both separate the two trace variables at the next change
of color. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {D S : Colors M} {E x y z : M} {i j : Bool}

def oneColor (F : II1 M) (E : M) (D S : Colors M) (i : Bool) :=
  Submodule.span ℂ ((S i : Set M) ∪ {x | Extra F E D S i x ∧ (1-E)*x=x})

def Compatible (F : II1 M) (E : M) (D S : Colors M) :=
  (∀ i, S i ≤ D i) ∧ (∀ i, E ∈ S i) ∧
  (∀ i, ∀ x ∈ S i, x*(1-E)=(1-E)*x) ∧
  (∀ i, ∀ x ∈ D i, comp (1-E) x ∈ oneColor F E D S i)

def ready (F : II1 M) (E : M) (D S : Colors M) (i : Bool) :=
  Submodule.span ℂ ({x | x ∈ colorsAlg S ∧ (1-E)*x=x} ∪
    {x | EndAction F E D S i x ∧ (1-E)*x ∈ rankSpan F (colorsAlg S)} : Set M)

theorem Compatible.diagonal (h : Compatible F E D S) (hd : Diagonal F E D) :
    Diagonal F E S := ⟨hd.1,hd.2.1,hd.2.2.1,h.2.1⟩

theorem Compatible.crossing (h : Compatible F E D S) (hd : Diagonal F E D)
    (hx : x ∈ D i) : Edge F E D S i (E*x*(1-E)) := by
  have w := (D i).sub_mem (D i).one_mem (hd.2.2.2 i)
  have h₀ := (D i).mul_mem ((D i).mul_mem (hd.2.2.2 i) hx) w
  refine ⟨h₀,fun a ha => ⟨(D i).mul_mem h₀ (h.1 i ha),?_⟩⟩
  have hw : (1-E)*E=0 := by rw [sub_mul,one_mul,hd.1.sq,sub_self]
  have ht : F.tau (E*x*(1-E)*a) = 0 := by
    rw [mul_assoc (E*x),← h.2.2.1 i a ha,← mul_assoc,F.cyclic _ (1-E),
      ← mul_assoc,← mul_assoc,hw,zero_mul,zero_mul,map_zero]
  exact ⟨ht,by rw [← mul_assoc,← mul_assoc,← mul_assoc,hd.1.sq,ht]⟩

theorem ready_left (h : Compatible F E D S) (hd : Diagonal F E D)
    (hr : Relative F E D) (hx : x ∈ D i) (hy : y ∈ colorsAlg S) (hw : (1-E)*y=y) :
    x*y ∈ ready F E D S i := by
  let L := ready F E D S i
  have h₁ : comp (1-E) x*y ∈ L := by
    have h' := h.2.2.2 i x hx
    unfold oneColor at h'
    generalize comp (1-E) x = z at h' ⊢
    induction h' using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ha|⟨ha,he⟩
      · exact Submodule.subset_span (Or.inl
          ⟨(colorsAlg S).mul_mem (color_mem (i:=i) ha) hy,
            by rw [← mul_assoc,← h.2.2.1 i a ha,mul_assoc,hw]⟩)
      · have ht := ha.direct_edge.action hd (h.diagonal hd) h.1
        refine Submodule.subset_span (Or.inr ⟨ht.right hy,?_⟩)
        rw [← mul_assoc,he]
        exact rank_right hy (rank_factor (ha.factors hd (h.diagonal hd) h.1 hr))
    | zero => rw [zero_mul]; exact L.zero_mem
    | add _ _ _ _ h k => rw [add_mul];exact L.add_mem h k
    | smul c _ _ h => rw [smul_mul_assoc];exact L.smul_mem c h
  have h₂ : E*x*(1-E)*y ∈ L := by
    have he := (h.crossing hd hx).action hd (h.diagonal hd) h.1
    refine Submodule.subset_span (Or.inr ⟨he.right hy,?_⟩)
    rw [← mul_assoc,← mul_assoc,← mul_assoc,sub_mul,one_mul,hd.1.sq,sub_self,
      zero_mul,zero_mul,zero_mul]
    exact (rankSpan F (colorsAlg S)).zero_mem
  have he : comp (1-E) x*y + E*x*(1-E)*y = x*y := by
    rw [comp,mul_assoc _ (1-E),mul_assoc _ (1-E),hw,← add_mul,← add_mul,sub_add_cancel,one_mul]
  rw [← he]
  exact L.add_mem h₁ h₂

theorem ready_more (h : Compatible F E D S) (hd : Diagonal F E D)
    (hr : Relative F E D) (hx : colorZero F E D i x) (hy : EndAction F E D S (!i) y)
    (hw : (1-E)*y ∈ rankSpan F (colorsAlg S)) :
    x*y ∈ ready F E D S i := by
  refine Submodule.subset_span (Or.inr ⟨hy.prepend hd hx,?_⟩)
  let L := rankSpan F (colorsAlg S)
  have h₁ : comp (1-E) x*((1-E)*y) ∈ L := by
    have h' := h.2.2.2 i x hx.1
    unfold oneColor at h'
    generalize comp (1-E) x = z at h' ⊢
    induction h' using Submodule.span_induction with
    | mem a ha =>
      rcases ha with ha|⟨ha,_⟩
      · exact rank_left (color_mem (i:=i) ha) hw
      · rw [← mul_assoc,mul_sub,mul_one,ha.2.1,sub_zero]
        exact rank_factor (ends_factor hd hr
          ((ha.edge hd).action hd (h.diagonal hd) h.1) hy (.inr ha.2.1))
    | zero => rw [zero_mul]; exact L.zero_mem
    | add _ _ _ _ h k => rw [add_mul];exact L.add_mem h k
    | smul c _ _ h => rw [smul_mul_assoc];exact L.smul_mem c h
  have h₂ : (1-E)*x*E*y ∈ L := by
    apply rank_factor
    apply ends_factor hd hr _ hy (.inl (by rw [mul_assoc,hd.1.sq]))
    rw [star_mul,star_mul,star_sub,hd.1.sa,star_one,← mul_assoc]
    exact (h.crossing hd ((D i).star_mem' hx.1)).action hd (h.diagonal hd) h.1
  have he : comp (1-E) x*((1-E)*y)+(1-E)*x*E*y=(1-E)*(x*y) := by
    have hp := ((piece_one hd.1).compl proj_one).proj
    rw [comp,← mul_assoc,mul_assoc ((1-E)*x),hp.sq,← add_mul,← mul_add,sub_add_cancel,
      mul_one,mul_assoc]
  rw [← he]
  exact L.add_mem h₁ h₂

theorem ready_step (h : Compatible F E D S) (hd : Diagonal F E D)
    (hr : Relative F E D) (hx : colorZero F E D i x) (hy : y ∈ ready F E D S (!i)) :
    x*y ∈ ready F E D S i := by
  unfold ready at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨ha,hb⟩|⟨ha,hb⟩
    · exact ready_left h hd hr hx.1 ha hb
    · exact ready_more h hd hr hx ha hb
  | zero => rw [mul_zero];exact (ready F E D S i).zero_mem
  | add _ _ _ _ h k => rw [mul_add];exact (ready F E D S i).add_mem h k
  | smul c _ _ h => rw [mul_smul_comm];exact (ready F E D S i).smul_mem c h

theorem path_ready (h : Compatible F E D S) (hd : Diagonal F E D)
    (hr : Relative F E D) (hx : ChainWord F E D i j x) :
    x*(1-E) ∈ ready F E D S i := by
  induction hx with
  | single hx =>
    exact ready_left h hd hr hx.1
      ((colorsAlg S).sub_mem (colorsAlg S).one_mem (color_mem (h.2.1 false)))
      ((piece_one hd.1).compl proj_one).proj.sq
  | cons hx _ ih => rw [mul_assoc];exact ready_step h hd hr hx ih

theorem path_factor (h : Compatible F E D S) (hd : Diagonal F E D)
    (hr : Relative F E D) (hx : ChainWord F E D i j x) :
    comp (1-E) x ∈ rankSpan F (colorsAlg S) := by
  have ht := path_ready h hd hr hx
  unfold ready at ht
  rw [comp,mul_assoc]
  generalize x*(1-E)=a at ht ⊢
  induction ht using Submodule.span_induction with
  | mem a ha =>
    rcases ha with ⟨h₁,h₂⟩|⟨_,h₂⟩
    · rw [h₂];exact rank_small F h₁
    · exact h₂
  | zero => rw [mul_zero];exact (rankSpan F _).zero_mem
  | add _ _ _ _ h k => rw [mul_add];exact (rankSpan F _).add_mem h k
  | smul c _ _ h => rw [mul_smul_comm];exact (rankSpan F _).smul_mem c h

theorem compressed_path_span (h : Compatible F E D S) (hd : Diagonal F E D)
    (hr : Relative F E D) (hx : x ∈ colorsAlg D) :
    comp (1-E) x ∈ rankSpan F (colorsAlg S) := by
  have hi : 1-E ∈ colorsAlg S := (colorsAlg S).sub_mem (colorsAlg S).one_mem
    (color_mem (h.2.1 false))
  have hv := normal_span hd hx
  clear hx
  induction hv using Submodule.span_induction with
  | mem a ha =>
    rcases ha with rfl|rfl|⟨i,j,ha⟩
    · rw [comp_id ((piece_one hd.1).compl proj_one).proj];exact rank_small F hi
    · rw [comp,sub_mul,one_mul,hd.1.sq,sub_self,zero_mul];exact (rankSpan F _).zero_mem
    exact path_factor h hd hr ha
  | zero => rw [comp,mul_zero,zero_mul];exact (rankSpan F _).zero_mem
  | add _ _ _ _ h k => rw [comp,mul_add,add_mul];exact (rankSpan F _).add_mem h k
  | smul c _ _ h => rw [comp,mul_smul_comm,smul_mul_assoc];exact (rankSpan F _).smul_mem c h

theorem generated_compression (h : Compatible F E D S) (hd : Diagonal F E D)
    (hr : Relative F E D) {A : StarSubalgebra ℂ M} (hA : colorsAlg S ≤ A)
    (ha : A ≤ closureAlg F (colorsAlg S)) (hx : x ∈ closureAlg F (colorsAlg D)) :
    Generated F A (comp (1-E) x) := by
  unfold Generated comp
  refine closure₂_mul_right (S:=((1-E)*·) '' (colorsAlg D:Set M)) ?_ ?_
  · exact closure₂_mul_left (S:=(colorsAlg D:Set M)) hx
      (fun a hm => mem_closure₂ F ⟨a,hm,rfl⟩)
  rintro _ ⟨a,hm,rfl⟩
  exact mem_closure₂ F (rank_extend hA (fun _ h => h.closed.restrict ha)
    (compressed_path_span h hd hr hm))

end Compression.LowerFive.Ch02_03_04
