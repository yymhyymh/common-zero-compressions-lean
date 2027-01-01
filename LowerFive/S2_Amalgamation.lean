import LowerFive.S2_Top

/-! Relative freeness over the diagonal algebra spanned by 1 and E.
A centered word from the second algebra retains at least one occurrence
of the third original generator. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable {F : II1 M} (FT : FreeTriple F) {x y z d E u v : M}

def D₀ (FT : FreeTriple F) : StarSubalgebra ℂ M where
  carrier := {x | TraceSpan F (wordsAvoid FT 2) x}
  zero_mem' := by intro a _; rw [zero_mul,map_zero]
  one_mem' := traceSpan_of_mem F ⟨[],by simp,rfl⟩
  add_mem' := traceSpan_add
  mul_mem' := traceSpan_mul (by
    rintro _ ⟨l,hl,rfl⟩ _ ⟨m,hm,rfl⟩
    exact ⟨l++m,by simp [hl,hm],word_append FT l m⟩)
  algebraMap_mem' := fun c => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact traceSpan_smul _ (traceSpan_of_mem F ⟨[],by simp,rfl⟩)
  star_mem' := traceSpan_star (by
    rintro _ ⟨l,hl,rfl⟩
    exact ⟨l.reverse,by simp [hl],word_reverse FT l⟩)

def D₁ (E : M) := StarAlgebra.adjoin ℂ ({E,FT.X₀ 2} : Set M)

def CenteredOver (F : II1 M) (E x : M) := F.tau x = 0 ∧ F.tau (E*x) = 0

def EndCoeff (E x : M) := x = 1 ∨ x = E

def Core (x : M) : Prop :=
  Tail FT 2 x ∧
    ∀ d ∈ D₀ FT, F.tau d = 0 → ∀ y, Tail FT 2 y → Tail FT 2 (x*d*y)

def blocks (E : M) : Set M := {z | ∃ u a v, EndCoeff E u ∧ Core FT a ∧
  EndCoeff E v ∧ z = u*a*v}

theorem core_gen : Core FT (FT.X₀ 2) :=
  ⟨tail_initial FT _,fun _ hd ht _ hy => tail_step FT hd ht hy⟩

theorem core_join (hx : Core FT x) (hd : d ∈ D₀ FT) (ht : F.tau d = 0)
    (hy : Core FT y) : Core FT (x*d*y) := by
  refine ⟨hx.2 d hd ht y hy.1,?_⟩
  intro a ha hat b hb
  simpa only [mul_assoc] using hx.2 d hd ht _ (hy.2 a ha hat b hb)

theorem core_trace (hx : Core FT x) (hd : d ∈ D₀ FT) : F.tau (d*x) = 0 := by
  have he : d - F.tau d • (1:M) ∈ D₀ FT :=
    (D₀ FT).sub_mem hd ((D₀ FT).smul_mem (D₀ FT).one_mem _)
  have ht : F.tau (d - F.tau d • (1:M)) = 0 := by simp [F.one]
  have h := tail_centered FT he ht hx.1
  rwa [sub_mul,smul_mul_assoc,one_mul,map_sub,map_smul,tail_trace FT hx.1,smul_zero,sub_zero] at h

theorem end_mem (hE : E ∈ D₀ FT) (h : EndCoeff E u) : u ∈ D₀ FT := by
  rcases h with rfl|rfl
  · exact (D₀ FT).one_mem
  · exact hE

theorem block_trace (hE : E ∈ D₀ FT) (hx : x ∈ blocks FT E) (hd : d ∈ D₀ FT) :
    F.tau (x*d) = 0 := by
  obtain ⟨u,a,v,hu,ha,hv,rfl⟩ := hx
  rw [mul_assoc,F.cyclic,← mul_assoc]
  exact core_trace FT ha ((D₀ FT).mul_mem
    ((D₀ FT).mul_mem (end_mem FT hE hv) hd) (end_mem FT hE hu))

theorem centered_end (hp : Projection E) (hu : EndCoeff E u) (hv : EndCoeff E v)
    (hd : CenteredOver F E d) : F.tau (u*d*v) = 0 := by
  rw [F.cyclic,← mul_assoc]
  rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;>
    simp only [one_mul,mul_one,hp.sq,hd.1,hd.2]

theorem block_join (hp : Projection E) (hE : E ∈ D₀ FT)
    (hx : x ∈ blocks FT E) (hd : d ∈ D₀ FT) (ht : CenteredOver F E d)
    (hy : y ∈ blocks FT E) : x*d*y ∈ blocks FT E := by
  obtain ⟨u,a,v,hu,ha,hv,rfl⟩ := hx
  obtain ⟨p,b,q,hp',hb,hq,rfl⟩ := hy
  have hmid := (D₀ FT).mul_mem ((D₀ FT).mul_mem (end_mem FT hE hv) hd)
    (end_mem FT hE hp')
  exact ⟨u,_,q,hu,core_join FT ha hmid (centered_end hp hv hp' ht) hb,hq,
    by simp only [mul_assoc]⟩

theorem span_join (hp : Projection E) (hE : E ∈ D₀ FT)
    (hx : TraceSpan F (blocks FT E) x) (hd : d ∈ D₀ FT) (ht : CenteredOver F E d)
    (hy : TraceSpan F (blocks FT E) y) : TraceSpan F (blocks FT E) (x*d*y) := by
  intro a ha
  rw [mul_assoc,mul_assoc]
  apply hx
  intro b hb
  rw [← mul_assoc,F.cyclic,mul_assoc]
  apply hy
  intro c hc
  rw [← mul_assoc,F.cyclic,← mul_assoc]
  exact ha _ (block_join FT hp hE hb hd ht hc)

def mids (E : M) : ℕ → M
  | 0 => FT.X₀ 2
  | n+1 => FT.X₀ 2 * (E - F.tau E • (1:M)) * mids E n

theorem mids_core (hE : E ∈ D₀ FT) (n : ℕ) : Core FT (mids FT E n) := by
  induction n with
  | zero => exact core_gen FT
  | succ n ih =>
    exact core_join FT (core_gen FT)
      ((D₀ FT).sub_mem hE ((D₀ FT).smul_mem (D₀ FT).one_mem _)) (by simp [F.one]) ih

def tokens (E : M) : Set M := {z | EndCoeff E z ∨
  ∃ u n v, EndCoeff E u ∧ EndCoeff E v ∧ z = u * mids FT E n * v}

theorem token_end (hu : EndCoeff E u) : u ∈ tokens FT E := Or.inl hu

theorem token_mid (n : ℕ) (hv : EndCoeff E v) : mids FT E n * v ∈ tokens FT E :=
  Or.inr ⟨1,n,v,Or.inl rfl,hv,by rw [one_mul]⟩

theorem token_E (hp : Projection E) (hx : x ∈ tokens FT E) : E*x ∈ tokens FT E := by
  rcases hx with (h|⟨u,n,v,hu,hv,rfl⟩)
  · have he : E*x = E := by rcases h with rfl|rfl; exact mul_one _; exact hp.sq
    exact Or.inl (Or.inr he)
  · have he : E*u = E := by rcases hu with rfl|rfl; exact mul_one _; exact hp.sq
    exact Or.inr ⟨E,n,v,Or.inr rfl,hv,by rw [← mul_assoc,← mul_assoc,he]⟩

theorem token_C_mid (n : ℕ) (hv : EndCoeff E v) :
    TraceSpan F (tokens FT E) (FT.X₀ 2 * (mids FT E n * v)) := by
  cases n with
  | zero =>
    rw [mids,← mul_assoc,(FT.hX₀ 2).2.1,one_mul]
    exact traceSpan_of_mem _ (token_end FT hv)
  | succ n =>
    rw [mids,← mul_assoc,← mul_assoc,← mul_assoc,(FT.hX₀ 2).2.1,one_mul,sub_mul,
      smul_mul_assoc,one_mul,sub_mul,smul_mul_assoc,sub_eq_add_neg,← neg_smul]
    exact traceSpan_add (traceSpan_of_mem _ (Or.inr ⟨E,n,v,Or.inr rfl,hv,rfl⟩))
      (traceSpan_smul _ (traceSpan_of_mem _ (token_mid FT n hv)))

theorem token_C (hx : x ∈ tokens FT E) :
    TraceSpan F (tokens FT E) (FT.X₀ 2 * x) := by
  rcases hx with (h|⟨u,n,v,hu,hv,rfl⟩)
  · exact traceSpan_of_mem _ (token_mid FT 0 h)
  · rcases hu with rfl|hu
    · rw [one_mul]
      exact token_C_mid FT n hv
    · rw [hu]
      have he : FT.X₀ 2 * (E * mids FT E n * v) =
          mids FT E (n+1)*v + F.tau E • (FT.X₀ 2 * (mids FT E n * v)) := by
        rw [mids,mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,sub_mul,smul_mul_assoc,
          mul_assoc,mul_assoc,mul_assoc,mul_assoc,sub_add_cancel]
      rw [he]
      exact traceSpan_add (traceSpan_of_mem _ (token_mid FT _ hv))
        (traceSpan_smul _ (token_C_mid FT n hv))

theorem span_action {S : Set M} (h : ∀ y ∈ S, TraceSpan F S (x*y))
    (hy : TraceSpan F S y) : TraceSpan F S (x*y) := by
  intro a ha
  rw [mul_assoc,F.cyclic,mul_assoc]
  apply hy
  intro z hz
  rw [← mul_assoc,F.cyclic,← mul_assoc]
  exact h _ hz a ha

theorem token_span (hp : Projection E) (hx : x ∈ D₁ FT E) : TraceSpan F (tokens FT E) x := by
  let A := fun u : M => ∀ y ∈ tokens FT E, TraceSpan F (tokens FT E) (u*y)
  have hadd {u v : M} (hu : A u) (hv : A v) : A (u+v) := by
    intro t ht
    rw [add_mul]
    exact traceSpan_add (hu _ ht) (hv _ ht)
  have hmul {u v : M} (hu : A u) (hv : A v) : A (u*v) := by
    intro t ht
    rw [mul_assoc]
    exact span_action hu (hv _ ht)
  have hscalar (c : ℂ) : A (algebraMap ℂ M c) := by
    intro t ht
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact traceSpan_smul _ (traceSpan_of_mem _ ht)
  have h : A x ∧ A (star x) := by
    unfold D₁ at hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem y hy =>
      rcases hy with rfl | h
      · rw [hp.sa]
        exact ⟨fun _ ht => traceSpan_of_mem _ (token_E FT hp ht),
          fun _ ht => traceSpan_of_mem _ (token_E FT hp ht)⟩
      · rw [Set.mem_singleton_iff] at h
        rw [h,(FT.hX₀ 2).1]
        exact ⟨fun _ ht => token_C FT ht,fun _ ht => token_C FT ht⟩
    | algebraMap c =>
      rw [show star (algebraMap ℂ M c) = algebraMap ℂ M (star c) by
        simp [Algebra.algebraMap_eq_smul_one]]
      exact ⟨hscalar _,hscalar _⟩
    | add _ _ _ _ h₁ h₂ =>
      rw [star_add]
      exact ⟨hadd h₁.1 h₂.1,hadd h₁.2 h₂.2⟩
    | mul _ _ _ _ h₁ h₂ =>
      rw [star_mul]
      exact ⟨hmul h₁.1 h₂.1,hmul h₂.2 h₁.2⟩
    | star _ _ h =>
      rw [star_star]
      exact ⟨h.2,h.1⟩
  simpa only [mul_one] using h.1 1 (token_end FT (Or.inl rfl))

theorem centered_blocks (hp : Projection E) (hE : E ∈ D₀ FT)
    (he : 0 < F.tr E) (hu : F.tr E < 1)
    (hx : TraceSpan F (D₁ FT E) x) (ht : CenteredOver F E x) :
    TraceSpan F (blocks FT E) x := by
  have hw := ((piece_one hp).compl proj_one).proj
  let w := 1-E
  have hw' : 0 < F.tr w := by rw [show w = 1-E from rfl,map_sub,F.traceFacts.one]; linarith
  have he' : F.tau E ≠ 0 := by rw [tau_sa F hp.sa]; exact_mod_cast he.ne'
  have hw0 : F.tau w ≠ 0 := by rw [tau_sa F hw.sa]; exact_mod_cast hw'.ne'
  have hwD : w ∈ D₀ FT := (D₀ FT).sub_mem (D₀ FT).one_mem hE
  intro a ha
  let α := F.tau (E*a) / F.tau E
  let β := F.tau (w*a) / F.tau w
  let t := a - α • E - β • w
  have htw : F.tau (w*t) = 0 := by
    have hwe : w*E=0 := by rw [show w = 1-E from rfl,sub_mul,one_mul,hp.sq,sub_self]
    rw [show t = a - α • E - β • w from rfl,mul_sub,mul_sub,mul_smul_comm,hwe,
      smul_zero,sub_zero,mul_smul_comm,show w*w=w from hw.sq,map_sub,map_smul,
      smul_eq_mul]
    unfold β
    rw [div_mul_cancel₀ _ hw0,sub_self]
  have hte : F.tau (E*t) = 0 := by
    have hew : E*w=0 := by rw [show w = 1-E from rfl,mul_sub,mul_one,hp.sq,sub_self]
    rw [show t = a - α • E - β • w from rfl,mul_sub,mul_sub,mul_smul_comm,hp.sq,
      mul_smul_comm,hew,smul_zero,sub_zero,map_sub,map_smul,smul_eq_mul]
    unfold α
    rw [div_mul_cancel₀ _ he',sub_self]
  have hs : TraceSpan F (tokens FT E) x :=
    fun b hb => hx _ (fun _ hy => token_span FT hp hy b hb)
  have hxt : F.tau (x*t) = 0 := by
    apply hs
    rintro y (h|⟨u,n,v,hu,hv,rfl⟩)
    · rcases h with rfl|rfl
      · rw [one_mul,← one_mul t,show (1:M) = E+w by unfold w; abel,add_mul,map_add,hte,htw,
          add_zero]
      exact hte
    · have hz : u*mids FT E n*v ∈ blocks FT E := ⟨u,_,v,hu,mids_core FT hE n,hv,rfl⟩
      rw [show t = a - α • E - β • w from rfl,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,
        map_sub,map_sub,map_smul,map_smul,ha _ hz,block_trace FT hE hz hE,
        block_trace FT hE hz hwD,smul_zero,smul_zero,sub_zero,sub_zero]
  have hxe := (F.cyclic x E).trans ht.2
  have hxw : F.tau (x*w) = 0 := by
    rw [show w = 1-E from rfl,mul_sub,mul_one,map_sub,ht.1,hxe,sub_zero]
  rwa [show t = a - α • E - β • w from rfl,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,
    map_sub,map_sub,map_smul,map_smul,hxe,hxw,smul_zero,smul_zero,sub_zero,sub_zero] at hxt

/-- All nonempty alternating products. The Boolean records their first color. -/
inductive AlternatingProduct (A B : Set M) : Bool → M → Prop
  | first {a} (ha : a ∈ A) : AlternatingProduct A B false a
  | second {b} (hb : b ∈ B) : AlternatingProduct A B true b
  | prependFirst {a y} (ha : a ∈ A) (hy : AlternatingProduct A B true y) :
      AlternatingProduct A B false (a*y)
  | prependSecond {b y} (hb : b ∈ B) (hy : AlternatingProduct A B false y) :
      AlternatingProduct A B true (b*y)

def centeredFirst (E : M) : Set M := {x | x ∈ D₀ FT ∧ CenteredOver F E x}
def centeredSecond (E : M) : Set M :=
  {x | TraceSpan F (D₁ FT E) x ∧ CenteredOver F E x}

def beginsSecond (E x : M) := ∃ z d : M, TraceSpan F (blocks FT E) z ∧ d ∈ D₀ FT ∧ x = z*d

theorem begins_trace (hE : E ∈ D₀ FT) (hx : beginsSecond FT E x)
    (hd : d ∈ D₀ FT) : F.tau (x*d) = 0 := by
  obtain ⟨z,b,hz,hb,rfl⟩ := hx
  rw [mul_assoc]
  exact hz _ fun _ ha => block_trace FT hE ha ((D₀ FT).mul_mem hb hd)

/-- Vanishing against both basis projections of the diagonal algebra follows
from the two equations in CenteredOver. -/
theorem relative_freeness (hp : Projection E) (hE : E ∈ D₀ FT)
    (he : 0 < F.tr E) (hu : F.tr E < 1) {k : Bool}
    (hx : AlternatingProduct (centeredFirst FT E) (centeredSecond FT E) k x) :
    CenteredOver F E x := by
  have hh : if k then beginsSecond FT E x else x ∈ centeredFirst FT E ∨
      ∃ d ∈ centeredFirst FT E, ∃ z, beginsSecond FT E z ∧ x = d*z := by
    induction hx with
    | first h => exact Or.inl h
    | second h =>
      exact ⟨_,1,centered_blocks FT hp hE he hu h.1 h.2,(D₀ FT).one_mem,(mul_one _).symm⟩
    | prependFirst h _ ih => exact Or.inr ⟨_,h,_,ih,rfl⟩
    | prependSecond h _ ih =>
      have hs := centered_blocks FT hp hE he hu h.1 h.2
      simp only [Bool.false_eq_true,↓reduceIte] at ih
      rcases ih with ha|⟨d,hd,z,⟨v,b,hv,hb,rfl⟩,rfl⟩
      · exact ⟨_,_,hs,ha.1,rfl⟩
      · exact ⟨_,b,span_join FT hp hE hs hd.1 hd.2 hv,hb,by simp only [mul_assoc]⟩
  cases k with
  | true =>
    change beginsSecond FT E x at hh
    exact ⟨by simpa only [mul_one] using begins_trace FT hE hh (D₀ FT).one_mem,
      (F.cyclic E x).trans (begins_trace FT hE hh hE)⟩
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte] at hh
    rcases hh with h|⟨d,hd,z,hz,rfl⟩
    · exact h.2
    · refine ⟨(F.cyclic _ _).trans (begins_trace FT hE hz hd.1),?_⟩
      rw [← mul_assoc,F.cyclic]
      exact begins_trace FT hE hz ((D₀ FT).mul_mem hE hd.1)

theorem relative_freeness_L2 (hp : Projection E) (hE : InL2Closure F (firstPair FT) E)
    (he : 0 < F.tr E) (hu : F.tr E < 1) {k : Bool}
    (hx : AlternatingProduct {a | InL2Closure F (firstPair FT) a ∧ CenteredOver F E a}
      {a | InL2Closure F (D₁ FT E) a ∧ CenteredOver F E a} k x) :
    CenteredOver F E x := by
  apply relative_freeness FT hp (firstPair_span FT hE) he hu (k := k)
  induction hx with
  | first h => exact .first ⟨firstPair_span FT h.1,h.2⟩
  | second h => exact .second ⟨trace_test_limit h.1,h.2⟩
  | prependFirst h _ ih => exact .prependFirst ⟨firstPair_span FT h.1,h.2⟩ ih
  | prependSecond h _ ih => exact .prependSecond ⟨trace_test_limit h.1,h.2⟩ ih

end Compression.LowerFive.Ch02_03_04
