import LowerFive.S2_Intersection

/-! Reduction to scalar centered words by duality against bounded trace tests. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable {F : II1 M} {x y : M} {S : Set M}

def TraceSpan (F : II1 M) (S : Set M) (x : M) :=
  ∀ a : M, (∀ y ∈ S, F.tau (y*a) = 0) → F.tau (x*a) = 0

theorem traceSpan_of_mem (F : II1 M) (h : x ∈ S) : TraceSpan F S x :=
  fun _ ha => ha _ h

theorem traceSpan_add (h : TraceSpan F S x) (k : TraceSpan F S y) :
    TraceSpan F S (x+y) := by
  intro a ha
  rw [add_mul,map_add,h a ha,k a ha,add_zero]

theorem traceSpan_smul (c : ℂ) (h : TraceSpan F S x) : TraceSpan F S (c • x) := by
  intro a ha
  rw [smul_mul_assoc,map_smul,h a ha,smul_zero]

theorem traceSpan_mul (hm : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S)
    (h : TraceSpan F S x) (k : TraceSpan F S y) : TraceSpan F S (x*y) := by
  intro a ha
  rw [mul_assoc]
  apply h
  intro u hu
  rw [F.cyclic, mul_assoc]
  apply k
  intro v hv
  rw [← mul_assoc, F.cyclic, ← mul_assoc]
  exact ha _ (hm _ hu _ hv)

theorem traceSpan_star (hs : ∀ x ∈ S, star x ∈ S) (h : TraceSpan F S x) :
    TraceSpan F S (star x) := by
  intro a ha
  have he : F.tau (x*star a) = 0 := by
    apply h
    intro v hv
    have ht := congrArg star (ha _ (hs _ hv))
    rwa [← F.star_eq,star_mul,star_star,F.cyclic,star_zero] at ht
  have ht := congrArg star he
  rwa [← F.star_eq,star_mul,star_star,F.cyclic,star_zero] at ht

theorem trace_test_limit (hx : InL2Closure F S x) (a : M)
    (ha : ∀ y ∈ S, F.tau (y*a) = 0) : F.tau (x*a) = 0 := by
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  have hm : 0 ≤ F.n2 a := Real.sqrt_nonneg _
  obtain ⟨y,hy,he⟩ := hx (‖F.tau (x*a)‖ / (F.n2 a + 1)) (by positivity)
  have hc := F.traceCS (star (x-y)) a
  rw [star_star,sub_mul,map_sub,ha y hy,sub_zero, II1.n2sq,star_star,F.traceFacts.cyclic,
    ← II1.n2sq,← F.n2_sq,← F.n2_sq,← mul_pow] at hc
  have h0 : 0 ≤ F.n2 (x-y) := Real.sqrt_nonneg _
  have ht := (lt_div_iff₀ (by linarith : 0 < F.n2 a + 1)).mp he
  have htt : F.n2 (x-y)*F.n2 a < ‖F.tau (x*a)‖ := by linarith
  exact (not_lt.mpr hc) (pow_lt_pow_left₀ htt (by positivity) (by decide))

theorem traceSpan_closed {T : Set M} (hx : InL2Closure F T x)
    (h : ∀ y ∈ T, TraceSpan F S y) : TraceSpan F S x :=
  fun a ha => trace_test_limit hx a (fun y hy => h y hy a ha)

theorem traceSpan_adjoin {T : Set M} (h : T ⊆ S) (h1 : 1 ∈ S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S) (hs : ∀ x ∈ S, star x ∈ S)
    (hx : x ∈ StarAlgebra.adjoin ℂ T) : TraceSpan F S x := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem y hy => exact traceSpan_of_mem F (h hy)
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one]
    exact traceSpan_smul _ (traceSpan_of_mem F h1)
  | add _ _ _ _ h₁ h₂ => exact traceSpan_add h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact traceSpan_mul hm h₁ h₂
  | star _ _ h₁ => exact traceSpan_star hs h₁

variable (FT : FreeTriple F)

def evalWord (l : List (Fin 3)) := (l.map FT.X₀).prod

def wordsAvoid (i : Fin 3) : Set M :=
  {a | ∃ l : List (Fin 3), i ∉ l ∧ evalWord FT l = a}

def firstPair : Set M := StarAlgebra.adjoin ℂ ({FT.X₀ 0, FT.X₀ 1} : Set M)

theorem word_append (l m : List (Fin 3)) :
    evalWord FT (l ++ m) = evalWord FT l * evalWord FT m := by simp [evalWord]

theorem word_reverse (l : List (Fin 3)) :
    evalWord FT l.reverse = star (evalWord FT l) := by
  induction l with
  | nil => simp [evalWord]
  | cons i l ih =>
    rw [List.reverse_cons,word_append,ih]
    simp [evalWord,(FT.hX₀ i).1]

theorem reduced_word {i : Fin 3} (l : List (Fin 3)) (hl : i ∉ l) :
    ∃ m : List (Fin 3), i ∉ m ∧ m.Chain' (· ≠ ·) ∧ evalWord FT m = evalWord FT l := by
  induction l with
  | nil => exact ⟨[],by simp,by simp,rfl⟩
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at hl
    obtain ⟨m,hm,hc,he⟩ := ih hl.2
    cases m with
    | nil => exact ⟨[j],by simp [hl.1],List.chain'_singleton _,by
        simp only [evalWord,List.map_cons,List.prod_cons] at *
        rw [he]⟩
    | cons k m =>
      by_cases h : j = k
      · subst k
        refine ⟨m,fun h => hm (List.mem_cons_of_mem _ h),hc.tail,?_⟩
        simp only [evalWord,List.map_cons,List.prod_cons] at he ⊢
        rw [← he,← mul_assoc,(FT.hX₀ j).2.1,one_mul]
      · refine ⟨j::k::m,by simpa only [List.mem_cons,not_or] using And.intro hl.1 hm,
          List.chain'_cons.mpr ⟨h,hc⟩,?_⟩
        change FT.X₀ j * evalWord FT (k::m) = FT.X₀ j * evalWord FT l
        rw [he]

theorem words_mem {i j : Fin 3} (h : i ≠ j) : FT.X₀ j ∈ wordsAvoid FT i :=
  ⟨[j], by simp [h], by simp [evalWord]⟩

theorem firstPair_span (hx : InL2Closure F (firstPair FT) x) :
    TraceSpan F (wordsAvoid FT 2) x := by
  refine traceSpan_closed hx fun _ hy => traceSpan_adjoin ?_ ?_ ?_ ?_ hy
  · rintro a (rfl|ha)
    · exact words_mem FT (by decide : (2:Fin 3) ≠ 0)
    · rw [Set.mem_singleton_iff] at ha
      exact ha ▸ words_mem FT (by decide : (2:Fin 3) ≠ 1)
  · exact ⟨[],by simp,rfl⟩
  · rintro a ⟨l,hl,rfl⟩ b ⟨m,hm,rfl⟩
    exact ⟨l++m,by simp [hl,hm],word_append FT l m⟩
  · rintro a ⟨l,hl,rfl⟩
    exact ⟨l.reverse,by simp [hl],word_reverse FT l⟩

variable {i : Fin 3}

theorem centered_test (hx : TraceSpan F (wordsAvoid FT i) x) (ht : F.tau x = 0)
    (a : M) (ha : ∀ l : List (Fin 3), i ∉ l → l ≠ [] → l.Chain' (· ≠ ·) →
      F.tau (evalWord FT l * a) = 0) : F.tau (x*a) = 0 := by
  have he : F.tau (x * (a - F.tau a • (1:M))) = 0 := by
    apply hx
    rintro y ⟨l,hl,rfl⟩
    obtain ⟨m,hm,hc,he⟩ := reduced_word FT l hl
    rw [← he]
    by_cases hn : m = []
    · simp [hn,evalWord,F.one]
    · rw [mul_sub,mul_smul_comm,mul_one,map_sub,ha _ hm hn hc,map_smul,
        show F.tau (evalWord FT m) = 0 from FT.free_words m hn hc,smul_zero,sub_zero]
  rwa [mul_sub,mul_smul_comm,mul_one,map_sub,map_smul,ht,smul_zero,sub_zero] at he

/-- Orthogonality to every prefix that can precede a letter i. -/
def Tail (i : Fin 3) (y : M) := ∀ l : List (Fin 3), (l ++ [i]).Chain' (· ≠ ·) →
    F.tau (evalWord FT l * y) = 0

theorem tail_initial (i : Fin 3) : Tail FT i (FT.X₀ i) := by
  intro l hl
  have ht := FT.free_words (l++[i]) (by simp) hl
  simpa [evalWord] using ht

theorem tail_trace (h : Tail FT i y) : F.tau y = 0 := by
  simpa [evalWord] using h [] (by simp)

theorem append_letter {l : List (Fin 3)} (hl : l.Chain' (· ≠ ·)) (hn : i ∉ l) :
    (l++[i]).Chain' (· ≠ ·) := by
  apply hl.append (List.chain'_singleton _)
  intro a ha b hb
  have he : i = b := by simpa using hb
  rintro rfl
  exact hn (he.symm ▸ List.mem_of_mem_getLast? ha)

theorem tail_centered (hx : TraceSpan F (wordsAvoid FT i) x) (ht : F.tau x = 0)
    (hy : Tail FT i y) : F.tau (x*y) = 0 :=
  centered_test FT hx ht y fun l hl _ hc => hy l (append_letter hc hl)

theorem tail_step (hx : TraceSpan F (wordsAvoid FT i) x) (ht : F.tau x = 0)
    (hy : Tail FT i y) : Tail FT i (FT.X₀ i * x * y) := by
  intro l hl
  rw [← mul_assoc,← mul_assoc,mul_assoc _ x,F.cyclic,mul_assoc]
  apply centered_test FT hx ht
  intro m hm hn hc
  have hm' := append_letter hc hm
  have he : (l++[i]++m++[i]).Chain' (· ≠ ·) := by
    rw [List.append_assoc (l++[i])]
    apply hl.append hm'
    intro a ha b hb
    have hai : i = a := by simpa using ha
    rw [List.head?_append_of_ne_nil m hn] at hb
    rintro rfl
    exact hm (hai.symm ▸ List.mem_of_mem_head? hb)
  have hh := hy (l++[i]++m) he
  rw [word_append, word_append, show evalWord FT [i] = FT.X₀ i by simp [evalWord],
    mul_assoc _ (evalWord FT m), F.cyclic] at hh
  rwa [← mul_assoc]

theorem alternating_of_span (hx : TraceSpan F (wordsAvoid FT i) x) {r : ℂ}
    (hr : F.tau x = r) : Alternating F x (FT.X₀ i) r 0 := by
  let D := x - r • (1:M)
  have hd : TraceSpan F (wordsAvoid FT i) D := by
    rw [show D = x + (-r) • (1:M) by simp [D,sub_eq_add_neg]]
    exact traceSpan_add hx (traceSpan_smul _ (traceSpan_of_mem F ⟨[],by simp,rfl⟩))
  have ht : F.tau D = 0 := by simp [D,hr,F.one]
  have htail (n : ℕ) : Tail FT i (FT.X₀ i * (D*FT.X₀ i)^n) := by
    induction n with
    | zero => simpa using tail_initial FT i
    | succ n ih =>
      rw [pow_succ']
      simpa only [mul_assoc] using tail_step FT hd ht ih
  intro n
  simp only [zero_smul,add_zero,pow_succ',mul_assoc]
  exact ⟨tail_centered FT hd ht (htail n),tail_trace FT (htail n)⟩

theorem third_alternating (hx : InL2Closure F (firstPair FT) x)
    (hp : Projection x) : Alternating F x (FT.X₀ 2) (F.tr x) 0 :=
  alternating_of_span FT (firstPair_span FT hx) (tau_sa F hp.sa)

theorem original_pair (i j : Fin 3) (h : j ≠ i) :
    Alternating F (positiveHalf (FT.X₀ i)) (FT.X₀ j) (1/2) 0 := by
  apply alternating_of_span FT
  · unfold positiveHalf
    rw [← Complex.coe_smul]
    exact traceSpan_smul _ (traceSpan_add (traceSpan_of_mem F ⟨[],by simp,rfl⟩)
      (traceSpan_of_mem F (words_mem FT h)))
  · obtain ⟨hs,hx,ht⟩ := FT.hX₀ i
    rw [tau_sa F (positiveHalf_proj hs hx).sa,positiveHalf_trace F ht]
    norm_num

theorem original_atomless (i j : Fin 3) (h : j ≠ i) :
    let b := positiveHalf (FT.X₀ i)
    let c := positiveHalf (FT.X₀ j)
    ∀ t : ℝ, comp b (F.spectral (comp b c) {t}) = 0 := by
  obtain ⟨hs,hx,ht⟩ := FT.hX₀ i
  obtain ⟨hs',hx',_⟩ := FT.hX₀ j
  have hb := positiveHalf_proj hs hx
  apply projection_compression_atomless F hb (positiveHalf_proj hs' hx')
  rw [positiveHalf_center]
  exact compression_atomless F (σ := 0) hb hs' hx' (positiveHalf_trace F ht) le_rfl
    (by norm_num) (by norm_num) (by simpa using original_pair FT i j h)

end Compression.LowerFive.Ch02_03_04
