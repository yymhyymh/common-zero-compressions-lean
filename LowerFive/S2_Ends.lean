import LowerFive.S2_Words

/-! Trace pairing at a change of color. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {D S : Colors M} {E x y z a b : M} {i j : Bool}

def ends (F : II1 M) (E : M) (D : Colors M) (i : Bool) : Set M :=
  {x | x=E ∨ x=1-E ∨ ChainWord F E D i i x}

def sameEnds (F : II1 M) (E : M) (D : Colors M) (i : Bool) :=
  Submodule.span ℂ (ends F E D i)

theorem ChainWord.sameEnds (h : ChainWord F E D i i x) :
    x ∈ Ch02_03_04.sameEnds F E D i :=
  Submodule.subset_span (Or.inr (Or.inr h))

theorem mono_ends (hd : Diagonal F E D) (hx : x ∈ D i) : x ∈ sameEnds F E D i := by
  let L := sameEnds F E D i
  obtain ⟨z,hz,a,b,rfl⟩ := centered_decomp hd hx
  exact L.add_mem (L.add_mem (ChainWord.single hz).sameEnds
    (L.smul_mem a (Submodule.subset_span (Or.inl rfl))))
    (L.smul_mem b (Submodule.subset_span (Or.inr (Or.inl rfl))))

theorem relative_sandwich (hd : Diagonal F E D) (h : Relative F E D)
    (hx : x ∈ D i) (hy : ChainWord F E D (!i) (!i) y) :
    F.tau (x*y)=0 := by
  obtain ⟨z,hz,a,b,rfl⟩ := centered_decomp hd hx
  rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul,one_mul,map_add,map_add,map_smul,map_smul,map_sub,(h (.cons hz hy)).1,(h hy).2,(h hy).1]
  simp

theorem centered_w (h : CenteredOver F E x) : F.tau ((1-E)*x)=0 := by
  rw [sub_mul,one_mul,map_sub,h.1,h.2,sub_zero]

def diagPair (F : II1 M) (E x y : M) :=
  F.tau (E*x)*F.tau (E*y)/F.tau E +
    F.tau ((1-E)*x)*F.tau ((1-E)*y)/F.tau (1-E)

theorem diagPair_E (hd : Diagonal F E D) (y : M) :
    F.tau (E*y) = diagPair F E E y := by
  rw [diagPair,sub_mul,one_mul,hd.1.sq,sub_self,map_zero,zero_mul,zero_div,add_zero]
  exact (mul_div_cancel_left₀ _ hd.2.1).symm

theorem diagPair_w (hd : Diagonal F E D) (y : M) :
    F.tau ((1-E)*y) = diagPair F E (1-E) y := by
  have hw := ((piece_one hd.1).compl proj_one).proj
  rw [diagPair,hw.sq,mul_sub E,mul_one,hd.1.sq,sub_self,map_zero,zero_mul,zero_div,zero_add]
  exact (mul_div_cancel_left₀ _ hd.2.2.1).symm

theorem diagPair_swap (F : II1 M) (E x y : M) : diagPair F E x y = diagPair F E y x := by
  unfold diagPair; ring

theorem on_ends (hd : Diagonal F E D) (hr : Relative F E D)
    (hx : x ∈ ends F E D i) (hy : y ∈ ends F E D (!i)) :
    F.tau (x*y) = diagPair F E x y := by
  rcases hx with rfl|rfl|hx
  · exact diagPair_E hd _
  · exact diagPair_w hd _
  rcases hy with rfl|rfl|hy
  · rw [F.cyclic,diagPair_swap];exact diagPair_E hd _
  · rw [F.cyclic,diagPair_swap];exact diagPair_w hd _
  rw [(hr (hx.append hy)).1,diagPair,(hr hx).2,centered_w (hr hx)]
  simp

theorem ends_pairing (hd : Diagonal F E D) (hr : Relative F E D)
    (hx : x ∈ sameEnds F E D i) (hy : y ∈ sameEnds F E D (!i)) :
    F.tau (x*y) = diagPair F E x y := by
  unfold sameEnds at hx hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact on_ends hd hr hx hy
    | zero => simp [diagPair]
    | add y z _ _ h k =>
      rw [mul_add,map_add,h,k]
      simp only [diagPair,mul_add,map_add];ring
    | smul c y _ h =>
      rw [mul_smul_comm,map_smul,h]
      simp only [diagPair,mul_smul_comm,map_smul,smul_eq_mul];ring
  | zero => simp [diagPair]
  | add x z _ _ h k =>
    rw [add_mul,map_add,h,k]
    simp only [diagPair,mul_add,map_add];ring
  | smul c x _ h =>
    rw [smul_mul_assoc,map_smul,h]
    simp only [diagPair,mul_smul_comm,map_smul,smul_eq_mul];ring

theorem opposite_ends (hx : colorZero F E D i x) (hy : ChainWord F E D (!i) (!i) y)
    (hz : colorZero F E D i z) : ChainWord F E D i i (x*y*z) :=
  (ChainWord.cons hx hy).append (by simpa using ChainWord.single hz)

def EndAction (F : II1 M) (E : M) (D S : Colors M) (i : Bool) (x : M) :=
  ∀ a ∈ colorsAlg S, x*a*star x ∈ sameEnds F E D i

theorem EndAction.prepend (hd : Diagonal F E D) (hx : colorZero F E D i x)
    (hy : EndAction F E D S (!i) y) : EndAction F E D S i (x*y) := by
  intro a ha
  rw [star_mul, mul_assoc x y a,← mul_assoc _ _ (star x),mul_assoc x]
  have h := hy a ha
  generalize y*a*star y = u at h ⊢
  unfold sameEnds at h
  induction h using Submodule.span_induction with
  | mem z hz =>
    rcases hz with rfl|rfl|hz
    · exact mono_ends hd ((D i).mul_mem ((D i).mul_mem hx.1 (hd.2.2.2 i)) ((D i).star_mem' hx.1))
    · exact mono_ends hd ((D i).mul_mem ((D i).mul_mem hx.1 ((D i).sub_mem (D i).one_mem
        (hd.2.2.2 i))) ((D i).star_mem' hx.1))
    · exact (opposite_ends hx hz (hx.star hd.1)).sameEnds
  | zero => rw [mul_zero,zero_mul];exact (sameEnds F E D i).zero_mem
  | add _ _ _ _ h k => rw [mul_add,add_mul];exact (sameEnds F E D i).add_mem h k
  | smul c _ _ h => rw [mul_smul_comm,smul_mul_assoc];exact (sameEnds F E D i).smul_mem c h

theorem EndAction.right (hx : EndAction F E D S i x) (ha : a ∈ colorsAlg S) :
    EndAction F E D S i (x*a) := by
  intro b hb
  have h := hx _ ((colorsAlg S).mul_mem ((colorsAlg S).mul_mem ha hb) ((colorsAlg S).star_mem' ha))
  simpa only [star_mul,mul_assoc] using h

def Edge (F : II1 M) (E : M) (D S : Colors M) (i : Bool) (x : M) :=
  x ∈ D i ∧ ∀ a ∈ S i, colorZero F E D i (x*a)

theorem Edge.action (hd : Diagonal F E D) (hs : Diagonal F E S) (hle : ∀ i, S i ≤ D i)
    (hx : Edge F E D S i x) : EndAction F E D S i x := by
  intro a ha
  have h := normal_span hs ha
  clear ha
  induction h using Submodule.span_induction with
  | mem a h =>
    rcases normal_sandwich hs i h with h|⟨l,u,r,hl,hu,hr,rfl⟩
    · exact mono_ends hd ((D i).mul_mem ((D i).mul_mem hx.1 (hle _ h)) ((D i).star_mem' hx.1))
    have h₁ := hx.2 l hl
    have h₂ := (hx.2 _ ((S i).star_mem' hr)).star hd.1
    rw [star_mul,star_star] at h₂
    rw [← mul_assoc x (l*u) r,← mul_assoc x l u,mul_assoc _ r (star x)]
    exact (opposite_ends h₁ (hu.mono hle) h₂).sameEnds
  | zero => rw [mul_zero,zero_mul];exact (sameEnds F E D i).zero_mem
  | add _ _ _ _ h k => rw [mul_add,add_mul];exact (sameEnds F E D i).add_mem h k
  | smul c _ _ h => rw [mul_smul_comm,smul_mul_assoc];exact (sameEnds F E D i).smul_mem c h

theorem ends_factor (hd : Diagonal F E D) (hr : Relative F E D)
    (hx : EndAction F E D S i (star x)) (hy : EndAction F E D S (!i) y)
    (he : x*E=x ∨ x*E=0) : Factors F (colorsAlg S) (x*y) := by
  have h (a b) (ha : a ∈ colorsAlg S) (hb : b ∈ colorsAlg S) :
      F.tau (star (x*y)*a*(x*y)*b) = diagPair F E (star x*a*x) (y*b*star y) := by
    have hh := hx _ ha
    rw [star_star] at hh
    rw [← ends_pairing hd hr hh (hy _ hb),star_mul,
      mul_assoc (star y),mul_assoc (star y),mul_assoc (star y),F.cyclic (star y)]
    simp only [mul_assoc]
  have he' := hd.1.sa
  rcases he with he|he
  · have hz : E*star x=star x := by simpa only [star_mul,he'] using congrArg star he
    refine ⟨fun a => F.tau (star x*a*x),fun b => F.tau (E*(y*b*star y))/F.tau E,
      fun a ha b hb => ?_⟩
    rw [h a b ha hb,diagPair,sub_mul (1:M),one_mul,← mul_assoc E,← mul_assoc E,hz]
    simp only [sub_self,map_zero,zero_mul,zero_div,add_zero,mul_div_assoc]
  · have hz : E*star x=0 := by simpa only [star_mul,he',star_zero] using congrArg star he
    refine ⟨fun a => F.tau (star x*a*x),fun b => F.tau ((1-E)*(y*b*star y))/F.tau (1-E),
      fun a ha b hb => ?_⟩
    rw [h a b ha hb,diagPair,sub_mul (1:M),one_mul,← mul_assoc E,← mul_assoc E,hz]
    simp only [zero_mul,sub_zero,map_zero,zero_div,zero_add,mul_div_assoc]

end Compression.LowerFive.Ch02_03_04
