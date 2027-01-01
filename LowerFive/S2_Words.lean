import LowerFive.S2_Intertwiner

/-! Alternating products of two colors over the two diagonal projections. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


abbrev Colors (M : Type*) [CStarAlgebra M] := Bool → StarSubalgebra ℂ M

variable {F : II1 M} {D S : Colors M} {E x y z : M} {i j k : Bool}

def colorsAlg (D : Colors M) :=
  StarAlgebra.adjoin ℂ ((D false:Set M) ∪ (D true:Set M))

def Diagonal (F : II1 M) (E : M) (D : Colors M) :=
  Projection E ∧ F.tau E ≠ 0 ∧ F.tau (1-E) ≠ 0 ∧ ∀ i, E ∈ D i

def colorZero (F : II1 M) (E : M) (D : Colors M) (i : Bool) (x : M) :=
  x ∈ D i ∧ CenteredOver F E x

inductive ChainWord (F : II1 M) (E : M) (D : Colors M) : Bool → Bool → M → Prop where
  | single {i x} : colorZero F E D i x → ChainWord F E D i i x
  | cons {i j x y} : colorZero F E D i x → ChainWord F E D (!i) j y →
      ChainWord F E D i j (x*y)

def Relative (F : II1 M) (E : M) (D : Colors M) :=
  ∀ ⦃i j x⦄, ChainWord F E D i j x → CenteredOver F E x

omit [WStarAlgebra M] in
theorem color_mem (hx : x ∈ D i) : x ∈ colorsAlg D := by
  apply StarAlgebra.subset_adjoin
  cases i
  · exact Or.inl hx
  · exact Or.inr hx

theorem colorZero.star (h : colorZero F E D i x) (he : Projection E) :
    colorZero F E D i (star x) := by
  exact ⟨(D i).star_mem' h.1,by rw [F.star_eq,h.2.1,star_zero],
    by rw [F.cyclic,← he.sa,← star_mul,F.star_eq,h.2.2,star_zero]⟩

theorem colorZero.diag_left (h : colorZero F E D i x) (hd : Diagonal F E D) :
    colorZero F E D i (E*x) :=
  ⟨(D i).mul_mem (hd.2.2.2 i) h.1,h.2.2,by rw [← mul_assoc,hd.1.sq,h.2.2]⟩

theorem ChainWord.diag_left (h : ChainWord F E D i j x) (hd : Diagonal F E D) :
    ChainWord F E D i j (E*x) := by
  cases h with
  | single h => exact .single (h.diag_left hd)
  | cons h k => rw [← mul_assoc]; exact .cons (h.diag_left hd) k

theorem ChainWord.append (h : ChainWord F E D i j x) (g : ChainWord F E D (!j) k y) :
    ChainWord F E D i k (x*y) := by
  induction h with
  | single h => exact .cons h g
  | cons h _ ih => rw [mul_assoc]; exact .cons h (ih g)

theorem ChainWord.mono (h : ChainWord F E S i j x) (hS : ∀ k, S k ≤ D k) :
    ChainWord F E D i j x := by
  induction h with
  | single h => exact .single ⟨hS _ h.1,h.2⟩
  | cons h _ ih => exact .cons ⟨hS _ h.1,h.2⟩ ih

theorem ChainWord.mem (h : ChainWord F E D i j x) : x ∈ colorsAlg D := by
  induction h with
  | single h => exact color_mem h.1
  | cons h _ ih => exact (colorsAlg D).mul_mem (color_mem h.1) ih

theorem centered_decomp (hd : Diagonal F E D) (hx : x ∈ D i) :
    ∃ z : M, colorZero F E D i z ∧ ∃ a b : ℂ, x=z+a • E+b • (1-E) := by
  let a := F.tau (E*x)/F.tau E
  let b := F.tau ((1-E)*x)/F.tau (1-E)
  let z := x-a • E-b • (1-E)
  have hE := hd.2.2.2 i
  have hw := (D i).sub_mem (D i).one_mem hE
  have h₁ : F.tau (E*z)=0 := by
    unfold z a
    rw [mul_sub,mul_sub E,mul_smul_comm,hd.1.sq,mul_smul_comm,mul_sub,mul_one,hd.1.sq,
      sub_self,smul_zero,sub_zero,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hd.2.1,sub_self]
  have h₂ : F.tau z=0 := by
    unfold z a b
    rw [map_sub,map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,div_mul_cancel₀ _ hd.2.1,
      div_mul_cancel₀ _ hd.2.2.1,sub_mul,one_mul,map_sub,sub_self]
  exact ⟨z,⟨(D i).sub_mem ((D i).sub_mem hx ((D i).smul_mem hE a))
    ((D i).smul_mem hw b),h₂,h₁⟩,a,b,by unfold z;abel⟩

def normalWord (F : II1 M) (E : M) (D : Colors M) : Set M :=
  {x | x=1 ∨ x=E ∨ ∃ i j, ChainWord F E D i j x}

theorem normal_mul (hd : Diagonal F E D) (hx : x ∈ D i)
    (hy : y ∈ normalWord F E D) :
    x*y ∈ Submodule.span ℂ (normalWord F E D) := by
  let L := Submodule.span ℂ (normalWord F E D)
  have h1 : (1:M) ∈ L := Submodule.subset_span (Or.inl rfl)
  have hE : E ∈ L := Submodule.subset_span (Or.inr (Or.inl rfl))
  have hword {i j x} (h : ChainWord F E D i j x) : x ∈ L :=
    Submodule.subset_span (Or.inr (Or.inr ⟨i,j,h⟩))
  have hmem {x} (h : x ∈ D i) : x ∈ L := by
    obtain ⟨z,hz,a,b,rfl⟩ := centered_decomp hd h
    exact L.add_mem (L.add_mem (hword (.single hz)) (L.smul_mem a hE))
      (L.smul_mem b (L.sub_mem h1 hE))
  have hcons {x y j} (h : x ∈ D i) (k : ChainWord F E D (!i) j y) : x*y ∈ L := by
    obtain ⟨z,hz,a,b,rfl⟩ := centered_decomp hd h
    rw [add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,sub_mul,one_mul]
    have he := hword (k.diag_left hd)
    exact L.add_mem (L.add_mem (hword (.cons hz k)) (L.smul_mem a he))
      (L.smul_mem b (L.sub_mem (hword k) he))
  rcases hy with rfl|rfl|⟨k,j,h⟩
  · rw [mul_one]; exact hmem hx
  · exact hmem ((D i).mul_mem hx (hd.2.2.2 i))
  by_cases hk : k=i
  · subst k
    cases h with
    | single h => exact hmem ((D i).mul_mem hx h.1)
    | cons h k => rw [← mul_assoc]; exact hcons ((D i).mul_mem hx h.1) k
  · have he : k=(!i) := by cases k <;> cases i <;> first | rfl | exact (hk rfl).elim
    exact hcons hx (he ▸ h)

theorem normal_span (hd : Diagonal F E D) (hx : x ∈ colorsAlg D) :
    x ∈ Submodule.span ℂ (normalWord F E D) := by
  let L := Submodule.span ℂ (normalWord F E D)
  let P := fun a : M => ∀ y ∈ L, a*y ∈ L
  have hcol {a i} (ha : a ∈ D i) : P a := by
    intro z hz
    change z ∈ Submodule.span ℂ _ at hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact normal_mul hd ha hz
    | zero => rw [mul_zero];exact L.zero_mem
    | add _ _ _ _ h k => rw [mul_add];exact L.add_mem h k
    | smul c _ _ h => rw [mul_smul_comm];exact L.smul_mem c h
  have ha : P x ∧ P (star x) := by
    unfold colorsAlg at hx
    induction hx using StarAlgebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h|h
      · exact ⟨hcol (i:=false) h,hcol ((D false).star_mem' h)⟩
      · exact ⟨hcol (i:=true) h,hcol ((D true).star_mem' h)⟩
    | algebraMap c =>
      have he := (D false).algebraMap_mem c
      exact ⟨hcol he,hcol ((D false).star_mem' he)⟩
    | add a b _ _ h k =>
      rw [star_add]
      exact ⟨fun y hy => by rw [add_mul]; exact L.add_mem (h.1 y hy) (k.1 y hy),
        fun y hy => by rw [add_mul];exact L.add_mem (h.2 y hy) (k.2 y hy)⟩
    | mul a b _ _ h k =>
      rw [star_mul]
      exact ⟨fun y hy => by rw [mul_assoc];exact h.1 _ (k.1 _ hy),
        fun y hy => by rw [mul_assoc];exact k.2 _ (h.2 _ hy)⟩
    | star a _ h => rw [star_star]; exact h.symm
  simpa only [mul_one] using ha.1 1 (Submodule.subset_span (Or.inl rfl))

theorem ChainWord.snoc (h : ChainWord F E D i j x) :
    (i=j ∧ x ∈ D j) ∨
      ∃ y z, ChainWord F E D i (!j) y ∧ z ∈ D j ∧ x=y*z := by
  induction h with
  | single h => exact Or.inl ⟨rfl,h.1⟩
  | @cons i j x y h k ih =>
    rcases ih with ⟨rfl,hy⟩|⟨a,b,ha,hb,rfl⟩
    · simp only [Bool.not_not]
      exact Or.inr ⟨x,y,.single h,hy,rfl⟩
    exact Or.inr ⟨_,b,.cons h ha,hb,(mul_assoc _ _ _).symm⟩

theorem ChainWord.middle (i : Bool) (h : ChainWord F E D (!i) j x) :
    ∃ a r, ChainWord F E D (!i) (!i) a ∧ r ∈ D i ∧ x=a*r := by
  by_cases he : j=i
  · subst j
    rcases h.snoc with ⟨hf,_⟩|h'
    · cases i <;> contradiction
    exact h'
  have he' : j=(!i) := by cases i <;> cases j <;> first | rfl | exact (he rfl).elim
  exact ⟨_,1,he' ▸ h,(D i).one_mem,(mul_one _).symm⟩

theorem normal_sandwich (hd : Diagonal F E D) (i : Bool) (h : x ∈ normalWord F E D) :
    x ∈ D i ∨ ∃ l u r, l ∈ D i ∧ ChainWord F E D (!i) (!i) u ∧ r ∈ D i ∧ x=l*u*r := by
  rcases h with rfl|rfl|⟨k,j,h⟩
  · exact Or.inl (D i).one_mem
  · exact Or.inl (hd.2.2.2 i)
  by_cases he : k=i
  · subst k
    cases h with
    | single h => exact Or.inl h.1
    | cons h k =>
      obtain ⟨u,r,hu,hr,rfl⟩ := ChainWord.middle i k
      exact Or.inr ⟨_,u,r,h.1,hu,hr,(mul_assoc _ _ _).symm⟩
  have he' : k=(!i) := by cases i <;> cases k <;> first | rfl | exact (he rfl).elim
  subst k
  obtain ⟨u,r,hu,hr,rfl⟩ := ChainWord.middle i h
  exact Or.inr ⟨1,u,r,(D i).one_mem,hu,hr,by rw [one_mul]⟩

end Compression.LowerFive.Ch02_03_04
