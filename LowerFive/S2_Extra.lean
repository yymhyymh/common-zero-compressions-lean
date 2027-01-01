import LowerFive.S2_Ends

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {D S : Colors M} {A B : StarSubalgebra ℂ M} {E x y z a b : M} {i j : Bool}

def Extra (F : II1 M) (E : M) (D S : Colors M) (i : Bool) (x : M) :=
  colorZero F E D i x ∧ x*E=0 ∧
  ∀ a ∈ S i, (∃ c : ℂ, a*x=c • x) ∧ (∃ d : ℂ, x*a=d • x)

theorem Extra.star_right (hx : Extra F E D S i x) (ha : a ∈ S i) :
    ∃ c : ℂ, star x*a=c • star x := by
  obtain ⟨c,hc⟩ := (hx.2.2 _ ((S i).star_mem' ha)).1
  exact ⟨star c,by simpa only [star_mul,star_star,star_smul] using congrArg star hc⟩

theorem Extra.star_left (hx : Extra F E D S i x) (ha : a ∈ S i) :
    ∃ c : ℂ, a*star x=c • star x := by
  obtain ⟨c,hc⟩ := (hx.2.2 _ ((S i).star_mem' ha)).2
  exact ⟨star c,by simpa only [star_mul,star_star,star_smul] using congrArg star hc⟩

theorem Extra.edge (hd : Diagonal F E D) (hx : Extra F E D S i x) :
    Edge F E D S i (star x) := by
  have h := hx.1.star hd.1
  refine ⟨h.1,fun a ha => ?_⟩
  obtain ⟨c,hc⟩ := hx.star_right ha
  rw [hc]
  exact ⟨(D i).smul_mem h.1 _,by rw [map_smul,h.2.1,smul_zero],
    by rw [mul_smul_comm,map_smul,h.2.2,smul_zero]⟩

theorem Extra.middle (hd : Diagonal F E D) (hs : Diagonal F E S) (hle : ∀ i, S i ≤ D i)
    (hr : Relative F E D) (hx : Extra F E D S i x)
    (hu : ChainWord F E D (!i) (!i) y) (hb : b ∈ colorsAlg S) :
    F.tau (star x*y*x*b) = 0 := by
  have hz := opposite_ends (hx.1.star hd.1) hu hx.1
  have h := normal_span hs hb
  clear hb
  induction h using Submodule.span_induction with
  | mem b h =>
    rcases normal_sandwich hs i h with h|⟨l,v,r,hl,hv,hr',rfl⟩
    · obtain ⟨c,hc⟩ := (hx.2.2 b h).2
      rw [mul_assoc _ x b,hc,mul_smul_comm,map_smul,(hr hz).1,smul_zero]
    obtain ⟨c,hc⟩ := (hx.2.2 l hl).2
    obtain ⟨d,hd'⟩ := hx.star_left hr'
    have he := (hr (hz.append (hv.mono hle))).1
    rw [← mul_assoc _ _ r,F.cyclic _ r,← mul_assoc r,← mul_assoc r,← mul_assoc r,
      hd',smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,map_smul,← mul_assoc _ l v,
      mul_assoc _ x l,hc,mul_smul_comm,smul_mul_assoc,map_smul,he,smul_zero,smul_zero]
  | zero => rw [mul_zero,map_zero]
  | add _ _ _ _ h k => rw [mul_add,map_add,h,k,add_zero]
  | smul c _ _ h => rw [mul_smul_comm,map_smul,h,smul_zero]

theorem factors_of_identity
    (h : ∀ a ∈ A, ∀ b ∈ A, F.tau (star x*a*x*b)*F.tau (star x*x) =
      F.tau (star x*a*x)*F.tau (star x*x*b)) : Factors F A x := by
  by_cases he : F.tau (star x*x) = 0
  · have hx := F.faithful x (by rw [he,Complex.zero_re])
    subst x
    exact ⟨fun _ => 0,fun _ => 0,by simp⟩
  refine ⟨fun a => F.tau (star x*a*x),fun b => F.tau (star x*x*b)/F.tau (star x*x),
    fun a ha b hb => ?_⟩
  rw [← mul_div_assoc,eq_div_iff he,h _ ha _ hb]

theorem Extra.factors (hd : Diagonal F E D) (hs : Diagonal F E S)
    (hle : ∀ i, S i ≤ D i) (hr : Relative F E D) (hx : Extra F E D S i x) :
    Factors F (colorsAlg S) x := by
  apply factors_of_identity
  intro a ha b hb
  have h := normal_span hs ha
  clear ha
  induction h using Submodule.span_induction with
  | mem a h =>
    rcases normal_sandwich hs i h with h|⟨l,u,r,hl,hu,hr',rfl⟩
    · obtain ⟨c,hc⟩ := hx.star_right h
      rw [hc,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
      ring
    obtain ⟨c,hc⟩ := hx.star_right hl
    obtain ⟨d,hd'⟩ := (hx.2.2 r hr').1
    have hz := (hr (opposite_ends (hx.1.star hd.1) (hu.mono hle) hx.1)).1
    have he := hx.middle hd hs hle hr (hu.mono hle) hb
    rw [← mul_assoc (star x) _ r,← mul_assoc (star x) l,mul_assoc _ r x,hc,hd']
    simp only [smul_mul_assoc,mul_smul_comm,map_smul,hz,he,smul_zero,zero_mul]
  | zero => simp
  | add _ _ _ _ h k =>
    simp only [mul_add,add_mul,map_add,h,k]
  | smul c _ _ h =>
    simp only [mul_smul_comm,smul_mul_assoc,map_smul,smul_eq_mul,mul_assoc c,h]

theorem trace_bilinear_limit {U : Set M} (hx : InL2Closure F U x) (a b : M)
    (c d : ℂ) (h : ∀ z ∈ U, F.tau (z*a)*c=F.tau (z*b)*d) :
    F.tau (x*a)*c=F.tau (x*b)*d := by
  have h' := trace_test_limit hx (c • a-d • b) (by
    intro z hz
    rw [mul_sub,mul_smul_comm,mul_smul_comm,map_sub,map_smul,map_smul,smul_eq_mul,
      smul_eq_mul,mul_comm c,mul_comm d,h z hz,sub_self])
  rwa [mul_sub,mul_smul_comm,mul_smul_comm,map_sub,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,mul_comm c,mul_comm d,sub_eq_zero] at h'

theorem Factors.closed (h : Factors F A x) : Factors F (closureAlg F A) x := by
  apply factors_of_identity
  intro a ha b hb
  rw [F.cyclic _ b,F.cyclic (star x*x) b,mul_comm (F.tau (star x*a*x))]
  apply trace_bilinear_limit (U:=(A:Set M)) hb
  intro v hv
  have ht (u : M) : F.tau (star x*u*x*v) = F.tau (u*(x*v*star x)) := by
    rw [mul_assoc (star x),mul_assoc (star x),F.cyclic (star x)]
    simp only [mul_assoc]
  have ht' (u : M) : F.tau (star x*u*x) = F.tau (u*(x*star x)) := by
    rw [mul_assoc,F.cyclic (star x),mul_assoc]
  rw [F.cyclic v,F.cyclic v,mul_comm (F.tau (star x*x*v)),ht,ht']
  apply trace_bilinear_limit (U:=(A:Set M)) ha
  intro u hu
  rw [← ht,← ht']
  exact h.identity hu hv

theorem Extra.direct_edge (hx : Extra F E D S i x) : Edge F E D S i x := by
  refine ⟨hx.1.1,fun a ha => ?_⟩
  obtain ⟨c,hc⟩ := (hx.2.2 _ ha).2
  rw [hc]
  exact ⟨(D i).smul_mem hx.1.1 _,by rw [map_smul,hx.1.2.1,smul_zero],
    by rw [mul_smul_comm,map_smul,hx.1.2.2,smul_zero]⟩

theorem rank_extend (hle : A ≤ B)
    (h : ∀ x, Factors F A x → Factors F B x)
    (hx : x ∈ rankSpan F A) : x ∈ rankSpan F B := by
  refine Submodule.span_mono ?_ hx
  intro y hy
  rcases hy with hy|hy
  · exact Or.inl (hle hy)
  · exact Or.inr (h y hy)

theorem rank_closed (hx : x ∈ rankSpan F A) : x ∈ rankSpan F (closureAlg F A) :=
  rank_extend (fun _ h => mem_closure₂ F h) (fun _ h => h.closed) hx

theorem rank_small (F : II1 M) (hx : x ∈ A) : x ∈ rankSpan F A :=
  Submodule.subset_span (Or.inl hx)

theorem rank_factor (hx : Factors F A x) : x ∈ rankSpan F A :=
  Submodule.subset_span (Or.inr hx)

end Compression.LowerFive.Ch02_03_04
