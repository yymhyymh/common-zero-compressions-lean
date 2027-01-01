import LowerFive.S2_Paths

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {D S : Colors M} {A B : StarSubalgebra ℂ M} {E x y p q w : M} {i : Bool}

def ScalarOn (A : StarSubalgebra ℂ M) (p : M) : Prop :=
  ∀ x ∈ A, ∃ c : ℂ, x*p=c • p ∧ p*x=c • p

omit [WStarAlgebra M] in
theorem scalar_on_adjoin (hp : Projection p) {U : Set M}
    (h : ∀ x ∈ U, ∃ c : ℂ, x*p=c • p ∧ p*x=c • p) :
    ScalarOn (StarAlgebra.adjoin ℂ U) p := by
  intro x hx
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
    exact ⟨c,rfl,rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨c,h₁,h₂⟩ := hy
    obtain ⟨d,h₃,h₄⟩ := hz
    exact ⟨c+d,by rw [add_mul,h₁,h₃,add_smul],by rw [mul_add,h₂,h₄,add_smul]⟩
  | mul y z _ _ hy hz =>
    obtain ⟨c,h₁,h₂⟩ := hy
    obtain ⟨d,h₃,h₄⟩ := hz
    exact ⟨c*d,by rw [mul_assoc,h₃,mul_smul_comm,h₁,smul_smul,mul_comm d],
      by rw [← mul_assoc,h₂,smul_mul_assoc,h₄,smul_smul]⟩
  | star y _ hy =>
    obtain ⟨c,h₁,h₂⟩ := hy
    exact ⟨star c,by simpa only [star_mul,star_smul,hp.sa] using congrArg star h₂,
      by simpa only [star_mul,star_smul,hp.sa] using congrArg star h₁⟩

omit [WStarAlgebra M] in
theorem scalar_kill (hp : Projection p) (hx : Projection x) (h : x*p=0) :
    ∃ c : ℂ, x*p=c • p ∧ p*x=c • p :=
  ⟨0,by rw [zero_smul];exact h,by rw [zero_smul];exact rev_prod hx hp h⟩

omit [WStarAlgebra M] in
theorem scalar_piece (h : Piece p x) :
    ∃ c : ℂ, x*p=c • p ∧ p*x=c • p :=
  ⟨1,by rw [one_smul,h.left],by rw [one_smul,h.right]⟩

omit [WStarAlgebra M] in
theorem adjoin_comm (hp : Projection p) {U : Set M}
    (h : ∀ x ∈ U, x*p=p*x) (hx : x ∈ StarAlgebra.adjoin ℂ U) : x*p=p*x := by
  induction hx using StarAlgebra.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  | add _ _ _ _ h k => rw [add_mul,mul_add,h,k]
  | mul _ _ _ _ h k => rw [mul_assoc,k,← mul_assoc,h,mul_assoc]
  | star _ _ h => simpa only [star_mul,hp.sa] using congrArg star h.symm

theorem closure_comm {U : Set M} (h : ∀ a ∈ U, a*p=p*a) (hx : InL2Closure F U x) :
    x*p=p*x := by
  have ht (b : M) : F.tau ((x*p-p*x)*b)=0 := by
    have he := trace_test_limit hx (p*b-b*p) (by
      intro a ha
      rw [mul_sub,← mul_assoc,← mul_assoc,h a ha,map_sub,F.cyclic _ p,mul_assoc,sub_self])
    rwa [mul_sub,map_sub,← mul_assoc,← mul_assoc,F.cyclic _ p,← mul_assoc,← map_sub,← sub_mul] at he
  apply sub_eq_zero.mp
  apply F.faithful
  rw [F.cyclic,ht,Complex.zero_re]

theorem atom_extra (hp : Piece p (1-E)) (hq : Piece q (1-E)) (h₁ : p*x=x) (h₂ : x*q=x)
    (ha : ScalarOn (S i) p) (hb : ScalarOn (S i) q) (hm : x ∈ D i) (ht : F.tau x=0) :
    x ∈ oneColor F E D S i := by
  have hw : (1-E)*x=x := by rw [← h₁,← mul_assoc,hp.left]
  have hE : E*x=0 := by rw [sub_mul,one_mul] at hw;exact sub_eq_self.mp hw
  refine Submodule.subset_span (Or.inr ⟨⟨⟨hm,ht,by rw [hE,map_zero]⟩,
    ?_,fun a h => ?_⟩,hw⟩)
  · have hz := hq.right
    rw [mul_sub,mul_one] at hz
    rw [← h₂,mul_assoc,sub_eq_self.mp hz,mul_zero]
  · obtain ⟨c,hc,_⟩ := ha a h
    obtain ⟨d,_,hd⟩ := hb a h
    exact ⟨⟨c,by rw [← h₁,← mul_assoc,hc,smul_mul_assoc,h₁]⟩,
      ⟨d,by rw [← h₂,mul_assoc,hd,mul_smul_comm,h₂]⟩⟩

theorem atom_block (hp : Piece p (1-E)) (hq : Piece q (1-E))
    (ha : ScalarOn (S i) p) (hb : ScalarOn (S i) q)
    (hp' : p ∈ S i) (hq' : q ∈ S i) (hle : S i ≤ D i)
    (hx : x ∈ D i) (ht : F.tau p ≠ 0) (h : p=q ∨ q*p=0) :
    p*x*q ∈ oneColor F E D S i := by
  have hm := (D i).mul_mem ((D i).mul_mem (hle hp') hx) (hle hq')
  have h₁ : p*(p*x*q)=p*x*q := by rw [← mul_assoc,← mul_assoc,hp.proj.sq]
  have h₂ : p*x*q*q=p*x*q := by rw [mul_assoc,hq.proj.sq]
  rcases h with h|h
  · subst q
    let c := F.tau (p*x*p)/F.tau p
    have he : p*x*p-c • p ∈ oneColor F E D S i := by
      apply atom_extra hp hp _ _ ha hb ((D i).sub_mem hm ((D i).smul_mem (hle hp') c))
      · unfold c
        rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ ht,sub_self]
      · rw [mul_sub,h₁,mul_smul_comm,hp.proj.sq]
      · rw [sub_mul,h₂,smul_mul_assoc,hp.proj.sq]
    have h' := (oneColor F E D S i).add_mem he
      ((oneColor F E D S i).smul_mem c (Submodule.subset_span (Or.inl hp')))
    rwa [sub_add_cancel] at h'
  exact atom_extra hp hq h₁ h₂ ha hb hm (by rw [F.cyclic,← mul_assoc,h,zero_mul,map_zero])

end Compression.LowerFive.Ch02_03_04
