import LowerFive.S2_Amalgamation

/-! Grouping adjacent first-pair factors to pass from two colors to three. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable {F : II1 M} {E w x : M}

abbrev Letter (M : Type*) := Fin 3 × M

def lettersValue (l : List (Letter M)) := (l.map Prod.snd).prod

def ValidLetter (F : II1 M) (w : M) (q : Fin 3 → M) (a : Letter M) :=
  a.2 ∈ projectionSpaces w q a.1 ∧ InCorner w a.2 ∧ F.tau a.2 = 0

def PairFree (F : II1 M) (w : M) (q : Fin 3 → M) :=
  ∀ l : List (Letter M), l ≠ [] → l.Chain' (fun a b => a.1 ≠ b.1) →
    (∀ a ∈ l, ValidLetter F w q a ∧ a.1 ≠ 2) → F.tau (lettersValue l) = 0

omit [WStarAlgebra M] in
theorem group_letters (P : Letter M → Prop) (A B : Set M)
    (hA : ∀ l : List (Letter M), l ≠ [] → l.Chain' (fun a b => a.1 ≠ b.1) →
      (∀ a ∈ l, P a ∧ a.1 ≠ 2) → lettersValue l ∈ A)
    (hB : ∀ a : Letter M, P a → a.1 = 2 → a.2 ∈ B)
    (l : List (Letter M)) (hl : l ≠ []) (hc : l.Chain' (fun a b => a.1 ≠ b.1))
    (hv : ∀ a ∈ l, P a) :
    AlternatingProduct A B (decide ((l.head hl).1 = 2)) (lettersValue l) := by
  induction l using WellFounded.induction (measure (fun l : List (Letter M) => l.length)).wf with
  | h l ih =>
    by_cases h : (l.head hl).1 = 2
    · rw [decide_eq_true h]
      cases l with
      | nil => contradiction
      | cons a l =>
        have ha := hB a (hv a (by simp)) h
        by_cases hn : l = []
        · subst l
          simpa [lettersValue] using (AlternatingProduct.second (A := A) ha)
        have ht := ih l (show l.length < (a::l).length by simp) hn hc.tail (fun b hb => hv b (List.mem_cons_of_mem _ hb))
        have hne : (l.head hn).1 ≠ 2 := by
          have hk := (List.chain'_cons'.mp hc).1 (l.head hn) (by simp [List.head?_eq_head hn])
          change a.1 = 2 at h
          rw [h] at hk
          exact Ne.symm hk
        rw [decide_eq_false hne] at ht
        exact AlternatingProduct.prependSecond ha ht
    · rw [decide_eq_false h]
      let p := fun a : Letter M => decide (a.1 ≠ 2)
      let u := l.takeWhile p
      let v := l.dropWhile p
      have he : u ++ v = l := List.takeWhile_append_dropWhile
      have hu : u ≠ [] := by
        unfold u
        cases l with
        | nil => contradiction
        | cons a l =>
          change a.1 ≠ 2 at h
          rw [List.takeWhile_cons_of_pos (show p a = true from decide_eq_true h)]
          simp
      have hchain := List.chain'_append.mp (he.symm ▸ hc :
        (u++v).Chain' (fun a b => a.1 ≠ b.1))
      have hmem : ∀ a ∈ u++v, P a := by rw [he]; exact hv
      have hua := hA u hu hchain.1 fun a ha =>
        ⟨hmem a (List.mem_append_left _ ha),of_decide_eq_true (show p a = true from List.mem_takeWhile_imp ha)⟩
      by_cases hn : v = []
      · rw [hn,List.append_nil] at he
        rw [← he]
        exact .first hua
      have hlt : v.length < l.length := by
        have hel := congrArg List.length he
        rw [List.length_append] at hel
        have hu' := List.length_pos_iff.mpr hu
        omega
      have ht := ih v hlt hn hchain.2.1 (fun b hb => hmem b (List.mem_append_right _ hb))
      have hhead : (v.head hn).1 = 2 := by
        have he' := List.head_dropWhile_not p (l := l) hn
        exact not_not.mp (of_decide_eq_false he')
      rw [decide_eq_true hhead] at ht
      rw [← he,lettersValue,List.map_append,List.prod_append]
      exact .prependFirst hua ht

variable (FT : FreeTriple F)

theorem corner_centered (hw : w = 1-E) (hc : InCorner w x) (ht : F.tau x = 0) :
    CenteredOver F E x := by
  have h := hc.1
  rw [hw,sub_mul,one_mul] at h
  exact ⟨ht,by rw [sub_eq_self.mp h,map_zero]⟩

theorem free_from_pair {q : Fin 3 → M} (hp : Projection E) (hE : E ∈ D₀ FT)
    (he : 0 < F.tr E) (hu : F.tr E < 1) (hw : w = 1-E)
    (hpair : PairFree F w q) (hq : ∀ i, i ≠ 2 → q i ∈ D₀ FT)
    (hthird : TraceSpan F (D₁ FT E) (q 2)) :
    FreeInCorner F w (projectionSpaces w q) := by
  have hA (l : List (Letter M)) (hn : l ≠ []) (hc : l.Chain' (fun a b => a.1 ≠ b.1))
      (hv : ∀ a ∈ l, ValidLetter F w q a ∧ a.1 ≠ 2) : lettersValue l ∈ centeredFirst FT E := by
    have hmem (a : Letter M) (ha : a ∈ l) : a.2 ∈ D₀ FT := by
      obtain ⟨c,d,h⟩ := (hv a ha).1.1
      rw [h,hw]
      exact (D₀ FT).add_mem ((D₀ FT).smul_mem ((D₀ FT).sub_mem (D₀ FT).one_mem hE) _)
        ((D₀ FT).smul_mem (hq _ (hv _ ha).2) _)
    refine ⟨(D₀ FT).list_prod_mem ?_,hpair l hn hc hv,?_⟩
    · rintro y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      exact hmem a ha
    cases l with
    | nil => contradiction
    | cons a l =>
      have h := (hv a (by simp)).1.2.1.1
      rw [hw,sub_mul,one_mul] at h
      rw [lettersValue,List.map_cons,List.prod_cons,← mul_assoc,sub_eq_self.mp h,zero_mul,map_zero]
  have hB (a : Letter M) (ha : ValidLetter F w q a) (h : a.1 = 2) :
      a.2 ∈ centeredSecond FT E := by
    refine ⟨?_,corner_centered hw ha.2.1 ha.2.2⟩
    obtain ⟨c,d,hx⟩ := ha.1
    rw [hx,h,hw]
    have he' : E ∈ D₁ FT E := StarAlgebra.subset_adjoin ℂ _ (by simp)
    exact traceSpan_add (traceSpan_smul _ (traceSpan_of_mem _ ((D₁ FT E).sub_mem
      (D₁ FT E).one_mem he'))) (traceSpan_smul _ hthird)
  intro k idx a hk hidx ha
  let y := fun i => (idx i,a i)
  have hn : List.ofFn y ≠ [] := List.length_pos_iff.mp (by simpa)
  have hc : (List.ofFn y).Chain' (fun a b => a.1 ≠ b.1) := by
    rw [List.chain'_iff_get]
    intro i hi
    rw [List.length_ofFn] at hi
    simp only [List.get_ofFn,y]
    exact hidx _ (by simp; omega)
  have ht := group_letters (ValidLetter F w q) _ _ hA hB (List.ofFn y) hn hc (by
    intro b hb
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb
    exact ha i)
  have hh := (relative_freeness FT hp hE he hu ht).1
  rw [lettersValue,List.map_ofFn] at hh
  exact hh

theorem rowC_span (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12) :
    TraceSpan F (D₁ FT (topE FT e he hu)) (rowC FT e he hu) := by
  let A := D₁ FT (topE FT e he hu)
  let Q := originalQ FT 2
  let y := Q*topE FT e he hu
  have hE : topE FT e he hu ∈ A := StarAlgebra.subset_adjoin ℂ _ (by simp)
  have hc : FT.X₀ 2 ∈ A := StarAlgebra.subset_adjoin ℂ _ (by simp)
  have hQ : Q ∈ A := by
    unfold Q originalQ positiveHalf
    rw [← Complex.coe_smul]
    exact A.smul_mem (A.add_mem A.one_mem hc) _
  have hy : y ∈ A := A.mul_mem hQ hE
  have hl : InL2Closure F A (F.ls y) := by
    rw [support_spectral]
    exact cut_mem F A (A.mul_mem hy (A.star_mem' hy)) (by simp) _
  change TraceSpan F A (Q-F.ls y)
  intro a ha
  rw [sub_mul,map_sub,ha _ hQ,trace_test_limit hl a ha,sub_zero]

def tripleQ (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12) (qB : M) : Fin 3 → M :=
  ![rowA FT e he hu,qB,rowC FT e he hu]

theorem triple_free (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12) (qB : M)
    (hB : qB ∈ D₀ FT)
    (hp : PairFree F (1-topE FT e he hu) (tripleQ FT e he hu qB)) :
    FreeInCorner F (1-topE FT e he hu)
      (projectionSpaces (1-topE FT e he hu) (tripleQ FT e he hu qB)) := by
  have hE : topE FT e he hu ∈ D₀ FT := firstPair_span FT (topE_mem FT e he hu)
  obtain ⟨h,ht,_⟩ := topE_spec FT e he hu
  have hu' : e < 1 := by norm_num at hu; linarith
  refine free_from_pair FT h.proj hE (by rwa [ht]) (by rwa [ht]) rfl hp ?_ (rowC_span FT e he hu)
  intro i hi
  fin_cases i
  · change rowA FT e he hu ∈ D₀ FT
    have hQ : originalQ FT 0 ∈ D₀ FT := by
      unfold originalQ positiveHalf
      rw [← Complex.coe_smul]
      exact (D₀ FT).smul_mem ((D₀ FT).add_mem (D₀ FT).one_mem
        (traceSpan_of_mem F (words_mem FT (by decide : (2:Fin 3) ≠ 0)))) _
    have heq := (rowA_spec FT e he hu).2.2.1
    rw [show rowA FT e he hu = originalQ FT 0 - topE FT e he hu by
      rw [← heq,add_sub_cancel_left]]
    exact (D₀ FT).sub_mem hQ hE
  · exact hB
  · exact (hi rfl).elim

end Compression.LowerFive.Ch02_03_04
