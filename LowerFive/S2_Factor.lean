import LowerFive.S2_Diagonal

/-! The correlation identity for an elementary tensor.  It suffices
to work with vectors in the tracial algebra throughout. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {A B : StarSubalgebra ℂ M} {x y z p q : M}

def Factors (F : II1 M) (A : StarSubalgebra ℂ M) (x : M) :=
  ∃ l r : M → ℂ, ∀ a ∈ A, ∀ b ∈ A, F.tau (star x*a*x*b) = l a * r b

theorem Factors.restrict (h : Factors F B x) (hA : A ≤ B) : Factors F A x := by
  obtain ⟨l,r,h⟩ := h
  exact ⟨l,r,fun _ ha _ hb => h _ (hA ha) _ (hA hb)⟩

theorem Factors.left (h : Factors F A x) (hy : y ∈ A) : Factors F A (y*x) := by
  obtain ⟨l,r,h⟩ := h
  refine ⟨fun a => l (star y*a*y),r,fun a ha b hb => ?_⟩
  rw [← h _ (A.mul_mem (A.mul_mem (A.star_mem' hy) ha) hy) _ hb,star_mul]
  simp only [mul_assoc]

theorem Factors.right (h : Factors F A x) (hy : y ∈ A) : Factors F A (x*y) := by
  obtain ⟨l,r,h⟩ := h
  refine ⟨l,fun b => r (y*b*star y),fun a ha b hb => ?_⟩
  rw [← h _ ha _ (A.mul_mem (A.mul_mem hy hb) (A.star_mem' hy)),star_mul,
    mul_assoc (star y),mul_assoc (star y),mul_assoc (star y),F.cyclic (star y)]
  simp only [mul_assoc]

theorem Factors.identity (h : Factors F A x) (hp : p ∈ A) (hq : q ∈ A) :
    F.tau (star x*p*x*q)*F.tau (star x*x) = F.tau (star x*p*x)*F.tau (star x*x*q) := by
  obtain ⟨l,r,h⟩ := h
  have h₀ := h 1 A.one_mem 1 A.one_mem
  have h₁ := h _ hp 1 A.one_mem
  have h₂ := h 1 A.one_mem _ hq
  simp only [mul_one] at h₀ h₁ h₂
  rw [h _ hp _ hq,h₀,h₁,h₂]
  ring

theorem n2_tau (F : II1 M) (x : M) : F.tau (star x*x) = (F.n2 x:ℂ)^2 := by
  rw [tau_sa F (by simp),← Complex.ofReal_pow,F.n2_sq]
  rfl

theorem n2_compress_tau (F : II1 M) (hp : Projection p) (hq : Projection q) (x : M) :
    F.tau (star x*p*x*q) = (F.n2 (p*x*q):ℂ)^2 := by
  rw [← n2_tau,star_mul,star_mul,hp.sa,hq.sa,mul_assoc q,F.cyclic q]
  simp only [← mul_assoc,hq.sq]
  rw [mul_assoc (star x) p p,hp.sq,mul_assoc _ q q,hq.sq]

theorem Factors.norm_eq (h : Factors F A x) (hp : Projection p) (hq : Projection q)
    (ha : p ∈ A) (hb : q ∈ A) :
    F.n2 (p*x*q)^2 * F.n2 x^2 = F.n2 (p*x)^2 * F.n2 (x*q)^2 := by
  have ht := h.identity ha hb
  have h₁ := n2_compress_tau F hp proj_one x
  have h₂ := n2_compress_tau F proj_one hq x
  simp only [mul_one,one_mul] at h₁ h₂
  rw [n2_compress_tau F hp hq,n2_tau,h₁,h₂] at ht
  exact_mod_cast ht

theorem n2_proj_sq (F : II1 M) (hp : Projection p) : F.n2 p^2 = F.tr p := by
  rw [F.n2_sq,II1.n2sq,hp.sa,hp.sq]

theorem Factors.bound (h : Factors F A x) (hp : Projection p) (hq : Projection q)
    (ha : p ∈ A) (hb : q ∈ A) :
    F.n2 (p*x*q)^2 * F.n2 x^2 ≤ F.tr p * ‖x‖^2 * F.n2 (x*q)^2 := by
  rw [h.norm_eq hp hq ha hb,← n2_proj_sq F hp,mul_comm (F.n2 p^2),← mul_pow ‖x‖ (F.n2 p)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (n2_mul' F p x) 2) (sq_nonneg _)

theorem n2_orthogonal (F : II1 M) (h : star x*y=0) :
    F.n2 (x+y)^2 = F.n2 x^2 + F.n2 y^2 := by
  have h' : star y*x=0 := by simpa only [star_mul,star_star,star_zero] using congrArg star h
  rw [F.n2_sq,F.n2_sq,F.n2_sq,II1.n2sq,II1.n2sq,II1.n2sq,star_add,add_mul,
    mul_add,mul_add,h,h',zero_add,add_zero,map_add]

theorem n2_right_split (F : II1 M) (x : M) (hp : Projection p) (hq : Piece q p) :
    F.n2 (x*q)^2 + F.n2 (x*(p-q))^2 = F.n2 (x*p)^2 := by
  have h : star (q*star x)*((p-q)*star x) = 0 := by
    rw [star_mul,star_star,hq.proj.sa,mul_assoc,← mul_assoc q,mul_sub,hq.right,hq.proj.sq,
      sub_self,zero_mul,mul_zero]
  have he := n2_orthogonal F h
  rw [← add_mul,add_sub_cancel] at he
  rw [← n2_star F (x*q),← n2_star F (x*(p-q)),← n2_star F (x*p),
    star_mul,star_mul,star_mul,hq.proj.sa,(hq.compl hp).proj.sa,hp.sa]
  exact he.symm

def rankSpan (F : II1 M) (A : StarSubalgebra ℂ M) : Submodule ℂ M :=
  Submodule.span ℂ ((A:Set M) ∪ {x | Factors F A x})

def Generated (F : II1 M) (A : StarSubalgebra ℂ M) (x : M) :=
  InL2Closure F (rankSpan F A) x

theorem generated_of_mem (F : II1 M) (hx : x ∈ A) : Generated F A x :=
  mem_closure₂ F (Submodule.subset_span (Or.inl hx))

theorem Factors.generated (hx : Factors F A x) : Generated F A x :=
  mem_closure₂ F (Submodule.subset_span (Or.inr hx))

theorem Generated.trans (hB : ∀ b ∈ B, Generated F A b) (hA : A ≤ B)
    (hx : Generated F B x) : Generated F A x := by
  refine closure_trans hx ?_
  intro y hy
  change y ∈ Submodule.span ℂ _ at hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    rcases hy with h|h
    · exact hB y h
    · exact (Factors.restrict h hA).generated
  | zero => exact generated_of_mem F A.zero_mem
  | add y z _ _ hy hz =>
    intro ε hε
    obtain ⟨a,ha,he⟩ := hy _ (half_pos hε)
    obtain ⟨b,hb,hf⟩ := hz _ (half_pos hε)
    refine ⟨_,(rankSpan F A).add_mem ha hb,?_⟩
    rw [show y+z-(a+b)=y-a+(z-b) by abel]
    exact (n2_add F _ _).trans_lt (by linarith)
  | smul c y _ hy =>
    rw [Algebra.smul_def]
    refine closure₂_mul_left (S:=(rankSpan F A:Set M)) hy ?_
    intro a ha
    rw [Algebra.algebraMap_eq_smul_one,smul_mul_assoc,one_mul]
    exact mem_closure₂ F ((rankSpan F A).smul_mem c ha)

theorem rank_left {a : M} (ha : a ∈ A) (hx : x ∈ rankSpan F A) :
    a*x ∈ rankSpan F A := by
  unfold rankSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rcases hx with h|h
    · exact Or.inl (A.mul_mem ha h)
    · exact Or.inr (Factors.left h ha)
  | zero => rw [mul_zero]; exact (rankSpan F A).zero_mem
  | add _ _ _ _ h g => rw [mul_add]; exact (rankSpan F A).add_mem h g
  | smul c _ _ h => rw [mul_smul_comm]; exact (rankSpan F A).smul_mem c h

theorem rank_right {a : M} (ha : a ∈ A) (hx : x ∈ rankSpan F A) :
    x*a ∈ rankSpan F A := by
  unfold rankSpan at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    apply Submodule.subset_span
    rcases hx with h|h
    · exact Or.inl (A.mul_mem h ha)
    · exact Or.inr (Factors.right h ha)
  | zero => rw [zero_mul]; exact (rankSpan F A).zero_mem
  | add _ _ _ _ h g => rw [add_mul]; exact (rankSpan F A).add_mem h g
  | smul c _ _ h => rw [smul_mul_assoc]; exact (rankSpan F A).smul_mem c h

end Compression.LowerFive.Ch02_03_04
