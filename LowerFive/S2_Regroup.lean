import LowerFive.S2_Ambient

/-! Regrouping a freely independent family of projections. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {w E x y : M} {p : ℂ} {q X : Fin 3 → M} {α β : Set (Fin 3)}

def letters (w : M) (q : Fin 3 → M) (p : ℂ) (i : Fin 3) := q i - p • w
def alphabetAlg (w : M) (q : Fin 3 → M) (α : Set (Fin 3)) :=
  StarAlgebra.adjoin ℂ (insert w (q '' α))

def runs (X : Fin 3 → M) (α : Set (Fin 3)) : Set M :=
  {x | ∃ l : List (Fin 3), l ≠ [] ∧ l.Chain' (· ≠ ·) ∧ (∀ i ∈ l, i ∈ α) ∧
    x = (l.map X).prod}

def runSpan (w : M) (X : Fin 3 → M) (α : Set (Fin 3)) :=
  Submodule.span ℂ ({1-w,w} ∪ runs X α)

omit [WStarAlgebra M] in
theorem run_left (hX : ∀ i, w * X i=X i) (l : List (Fin 3)) (h : l ≠ []) :
    w*(l.map X).prod=(l.map X).prod := by
  cases l with
  | nil => contradiction
  | cons i l => rw [List.map_cons,List.prod_cons,← mul_assoc,hX i]

omit [WStarAlgebra M] in
theorem run_w (hw : Projection w) (hX : ∀ i, w * X i=X i)
    (hx : x ∈ runSpan w X α) : w*x ∈ runSpan w X α := by
  let L := runSpan w X α
  unfold runSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have hh : x ∈ L := Submodule.subset_span hx
    rcases hx with h|⟨l,hn,_,_,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl
      · rw [mul_sub,mul_one,hw.sq,sub_self];exact L.zero_mem
      rw [hw.sq]; exact hh
    rw [run_left hX _ hn]; exact hh
  | zero => rw [mul_zero];exact L.zero_mem
  | add _ _ _ _ h k => rw [mul_add];exact L.add_mem h k
  | smul c _ _ h => rw [mul_smul_comm];exact L.smul_mem c h

omit [WStarAlgebra M] in
theorem letter_corner (hw : Projection w) (hq : ∀ i, Piece (q i) w) (p : ℂ) (i : Fin 3) :
    InCorner w (letters w q p i) :=
  ⟨by rw [letters,mul_sub,(hq i).left,mul_smul_comm,hw.sq],
   by rw [letters,sub_mul,(hq i).right,smul_mul_assoc,hw.sq]⟩

omit [WStarAlgebra M] in
theorem run_letter (hw : Projection w) (hq : ∀ i, Piece (q i) w) {i : Fin 3} (hi : i ∈ α)
    (hx : x ∈ runSpan w (letters w q p) α) :
    letters w q p i*x ∈ runSpan w (letters w q p) α := by
  let X := letters w q p
  let L := runSpan w X α
  have h₁ : 1 ∈ L := by
    have h := L.add_mem (show 1-w ∈ L from Submodule.subset_span (Or.inl (Or.inl rfl)))
      (Submodule.subset_span (Or.inl (Or.inr rfl)))
    rwa [sub_add_cancel] at h
  have hX : X i ∈ L := Submodule.subset_span (Or.inr
    ⟨[i],by simp,List.chain'_singleton _,by simpa using hi,by simp⟩)
  have hi' := (letter_corner hw hq p i).2
  unfold runSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with h|⟨l,hn,hc,ha,rfl⟩
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl
      · rw [mul_sub,mul_one,hi',sub_self];exact L.zero_mem
      rw [hi'];exact hX
    cases l with
    | nil => contradiction
    | cons j l =>
      by_cases he : i=j
      · subst j
        have htail : (l.map X).prod ∈ L := by
          by_cases h : l=[]
          · simpa [h] using h₁
          exact Submodule.subset_span (Or.inr
            ⟨l,h,hc.tail,fun a h => ha a (List.mem_cons_of_mem _ h),rfl⟩)
        have hfull : X i*(l.map X).prod ∈ L := Submodule.subset_span (Or.inr
          ⟨i::l,hn,hc,ha,by simp only [List.map_cons,List.prod_cons]⟩)
        have hsq : X i*X i = (1-2*p) • X i + (p*(1-p)) • w := centered_sq hw (hq i) p
        change X i*((i::l).map X).prod ∈ L
        rw [List.map_cons,List.prod_cons,← mul_assoc,hsq,add_mul,smul_mul_assoc,smul_mul_assoc]
        exact L.add_mem (L.smul_mem _ hfull)
          (L.smul_mem _ (run_w hw (fun i => (letter_corner hw hq p i).1) htail))
      exact Submodule.subset_span (Or.inr ⟨i::j::l,by simp,List.chain'_cons.mpr ⟨he,hc⟩,
        by simpa only [List.forall_mem_cons] using And.intro hi ha,
        by simp only [List.map_cons,List.prod_cons]⟩)
  | zero => rw [mul_zero];exact L.zero_mem
  | add _ _ _ _ h k => rw [mul_add];exact L.add_mem h k
  | smul c _ _ h => rw [mul_smul_comm];exact L.smul_mem c h

omit [WStarAlgebra M] in
theorem alphabet_normal (hw : Projection w) (hq : ∀ i, Piece (q i) w) (p : ℂ)
    (hx : x ∈ alphabetAlg w q α) : x ∈ runSpan w (letters w q p) α := by
  let X := letters w q p
  let L := runSpan w X α
  let P := fun a : M => ∀ y ∈ L, a*y ∈ L
  have h₁ : 1 ∈ L := by
    have h := L.add_mem (show 1-w ∈ L from Submodule.subset_span (Or.inl (Or.inl rfl)))
      (Submodule.subset_span (Or.inl (Or.inr rfl)))
    rwa [sub_add_cancel] at h
  have hW : P w := fun _ h => run_w hw (fun i => (letter_corner hw hq p i).1) h
  have hQ (i : Fin 3) (hi : i ∈ α) : P (q i) := by
    intro y hy
    have h := L.add_mem (run_letter hw hq hi hy) (L.smul_mem p (hW _ hy))
    rwa [letters,sub_mul,smul_mul_assoc,sub_add_cancel] at h
  have h : P x ∧ P (star x) := by
    unfold alphabetAlg at hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl|⟨i,hi,rfl⟩
      · rw [hw.sa];exact ⟨hW,hW⟩
      rw [(hq i).proj.sa];exact ⟨hQ i hi,hQ i hi⟩
    | algebraMap c =>
      have h' (r : ℂ) : P (r • 1) := fun y hy => by
        rw [smul_mul_assoc,one_mul];exact L.smul_mem r hy
      rw [Algebra.algebraMap_eq_smul_one,star_smul,star_one];exact ⟨h' c,h' _⟩
    | add a b _ _ h k =>
      rw [star_add]
      exact ⟨fun y hy => by rw [add_mul]; exact L.add_mem (h.1 y hy) (k.1 y hy),
        fun y hy => by rw [add_mul];exact L.add_mem (h.2 y hy) (k.2 y hy)⟩
    | mul a b _ _ h k =>
      rw [star_mul]
      exact ⟨fun y hy => by rw [mul_assoc];exact h.1 _ (k.1 _ hy),
        fun y hy => by rw [mul_assoc];exact k.2 _ (h.2 _ hy)⟩
    | star a _ h => rw [star_star];exact h.symm
  simpa only [mul_one] using h.1 1 h₁

def starts (X : Fin 3 → M) (α : Set (Fin 3)) : Set M :=
  {x | ∃ i ∈ α, ∃ l : List (Fin 3), (i::l).Chain' (· ≠ ·) ∧
    x = ((i::l).map X).prod}

omit [WStarAlgebra M] in
theorem runs_starts : runs X α ⊆ starts X α := by
  rintro _ ⟨l,hl,hc,ha,rfl⟩
  cases l with
  | nil => contradiction
  | cons i l => exact ⟨i,ha i (by simp),l,hc,rfl⟩

omit [WStarAlgebra M] in
theorem runs_mul_starts (h : Disjoint α β) (hx : x ∈ runs X α) (hy : y ∈ starts X β) :
    x*y ∈ starts X α := by
  obtain ⟨l,hl,hc,ha,rfl⟩ := hx
  obtain ⟨j,hj,r,hk,rfl⟩ := hy
  have hv (m : List (Fin 3)) (hm : m.Chain' (· ≠ ·)) (hu : ∀ i ∈ m, i ∈ α) :
      (m++j::r).Chain' (· ≠ ·) := by
    induction m with
    | nil => exact hk
    | cons i l ih =>
      have ht := ih hm.tail (fun k h => hu k (List.mem_cons_of_mem _ h))
      cases l with
      | nil =>
        have hi : i ≠ j := by
          intro he;subst j;exact Set.disjoint_left.mp h (hu i (by simp)) hj
        exact List.chain'_cons.mpr ⟨hi,ht⟩
      | cons k l => exact List.chain'_cons.mpr ⟨(List.chain'_cons.mp hm).1,ht⟩
  cases l with
  | nil => contradiction
  | cons i l =>
    refine ⟨i,ha i (by simp),l++j::r,hv _ hc ha,?_⟩
    rw [← List.prod_append,← List.map_append,List.cons_append]

omit [WStarAlgebra M] in
theorem starts_prod (h : Disjoint α β)
    (hx : x ∈ Submodule.span ℂ (runs X α)) (hy : y ∈ Submodule.span ℂ (starts X β)) :
    x*y ∈ Submodule.span ℂ (starts X α) := by
  let L := Submodule.span ℂ (starts X α)
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem _ hy => exact Submodule.subset_span (runs_mul_starts h hx hy)
    | zero => rw [mul_zero];exact L.zero_mem
    | add _ _ _ _ h k => rw [mul_add];exact L.add_mem h k
    | smul c _ _ h => rw [mul_smul_comm];exact L.smul_mem c h
  | zero => rw [zero_mul];exact L.zero_mem
  | add _ _ _ _ h k => rw [add_mul];exact L.add_mem h k
  | smul c _ _ h => rw [smul_mul_assoc];exact L.smul_mem c h

theorem starts_trace (hX : ∀ i, w*X i=X i)
    (ht : ∀ l : List (Fin 3), l ≠ [] → l.Chain' (· ≠ ·) → F.tau (l.map X).prod=0)
    (hx : x ∈ Submodule.span ℂ (starts X α)) : CenteredOver F (1-w) x := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,_,l,hc,rfl⟩ := hx
    exact ⟨ht (i::l) (by simp) hc,by
      rw [sub_mul,one_mul,run_left hX _ (List.cons_ne_nil _ _),sub_self,map_zero]⟩
  | zero => exact ⟨map_zero _,by rw [mul_zero,map_zero]⟩
  | add _ _ _ _ h k =>
    exact ⟨by rw [map_add,h.1,k.1,add_zero],by rw [mul_add,map_add,h.2,k.2,add_zero]⟩
  | smul c _ _ h =>
    exact ⟨by rw [map_smul,h.1,smul_zero],by rw [mul_smul_comm,map_smul,h.2,smul_zero]⟩

omit [WStarAlgebra M] in
theorem run_split (hx : x ∈ runSpan w X α) :
    ∃ c d : ℂ, ∃ z ∈ Submodule.span ℂ (runs X α), x=c • (1-w)+d • w+z := by
  let L := Submodule.span ℂ (runs X α)
  unfold runSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    rcases hx with h|h
    · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with rfl|rfl
      · exact ⟨1,0,0,L.zero_mem,by simp⟩
      · exact ⟨0,1,0,L.zero_mem,by simp⟩
    exact ⟨0,0,x,Submodule.subset_span h,by simp⟩
  | zero => exact ⟨0,0,0,L.zero_mem,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨a,b,y,hy,rfl⟩ := h
    obtain ⟨c,d,z,hz,rfl⟩ := k
    exact ⟨a+c,b+d,y+z,L.add_mem hy hz,by rw [add_smul,add_smul];abel⟩
  | smul c _ _ h =>
    obtain ⟨a,b,y,hy,rfl⟩ := h
    exact ⟨c*a,c*b,c • y,L.smul_mem c hy,by rw [smul_add,smul_add,smul_smul,smul_smul]⟩

theorem centered_run (hw : Projection w) (h₁ : F.tau (1-w) ≠ 0) (h₂ : F.tau w ≠ 0)
    (hX : ∀ i, w*X i=X i)
    (ht : ∀ l : List (Fin 3), l ≠ [] → l.Chain' (· ≠ ·) → F.tau (l.map X).prod=0)
    (hx : x ∈ runSpan w X α) (hc : CenteredOver F (1-w) x) :
    x ∈ Submodule.span ℂ (runs X α) := by
  obtain ⟨c,d,z,hz,rfl⟩ := run_split hx
  have he := starts_trace hX ht (Submodule.span_mono (R:=ℂ) runs_starts hz)
  have hE := ((piece_one hw).compl proj_one).proj
  obtain ⟨h₀,h⟩ := hc
  have hwe : (1-w)*w=0 := by rw [sub_mul,one_mul,hw.sq,sub_self]
  rw [mul_add,mul_add,mul_smul_comm,mul_smul_comm,hE.sq,hwe,smul_zero,add_zero,
    map_add,he.2,add_zero,map_smul,smul_eq_mul] at h
  obtain rfl := (mul_eq_zero.mp h).resolve_right h₁
  rw [zero_smul,zero_add,map_add,he.1,add_zero,map_smul,smul_eq_mul] at h₀
  obtain rfl := (mul_eq_zero.mp h₀).resolve_right h₂
  simpa only [zero_smul,zero_add] using hz

def alphabetPartition (α : Set (Fin 3)) : Bool → Set (Fin 3)
  | false => α
  | true => αᶜ

def grouped (w : M) (q : Fin 3 → M) (α : Set (Fin 3)) : Colors M :=
  fun i => alphabetAlg w q (alphabetPartition α i)

theorem group_relative (hw : Projection w) (h₁ : F.tau (1-w) ≠ 0) (h₂ : F.tau w ≠ 0)
    (hq : ∀ i, Piece (q i) w) (ht : ∀ i, (F.tr (q i):ℂ) = p*F.tr w)
    (hf : FreeInCorner F w (projectionSpaces w q)) (α : Set (Fin 3)) :
    Relative F (1-w) (grouped w q α) := by
  let X := letters w q p
  let L := alphabetPartition α
  have hX (i) : w * X i=X i := (letter_corner hw hq p i).1
  have htrace (l) := free_list F hf X (centered_letters F hw hq ht) l
  have hd (i : Bool) : Disjoint (L i) (L (!i)) := by
    cases i
    · exact disjoint_compl_right
    · exact disjoint_compl_left
  have hrun {i z} (h : colorZero F (1-w) (grouped w q α) i z) :
      z ∈ Submodule.span ℂ (runs X (L i)) :=
    centered_run hw h₁ h₂ hX htrace (alphabet_normal hw hq p h.1) h.2
  intro i j x hx
  have h : x ∈ Submodule.span ℂ (starts X (L i)) := by
    induction hx with
    | single h => exact Submodule.span_mono runs_starts (hrun h)
    | cons h _ ih => exact starts_prod (hd _) (hrun h) ih
  exact starts_trace hX htrace h

end Compression.LowerFive.Ch02_03_04
