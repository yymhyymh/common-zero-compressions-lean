import Facts.Trace
noncomputable section
namespace Compression.Library
open Compression.Book Filter Topology
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

/-- Projections indexed by an arbitrary type, with no countability hypothesis. -/
structure OrthogonalFamily {ι : Type v} (e : ι → M) : Prop where
  proj : ∀ i, Projection (e i)
  sep : ∀ i j, i ≠ j → e i * e j = 0

namespace II1

/-- Bounded convergence on the dense vectors of the trace GNS representation.
This is the strong topology on bounded sets, not the norm topology. -/
def BoundedStrong (F : II1 M) {α : Type v} (l : Filter α) (x : α → M) (y : M) : Prop :=
  (∃ C : ℝ, ∀ i, ‖x i‖ ≤ C) ∧
    ∀ z : M, Tendsto (fun i => F.n2 ((x i - y)*z)) l (𝓝 0)

/-- T03. Orthogonal sums are strong limits of the net of finite partial sums. -/
axiom orthogonalSum (F : II1 M) {ι : Type v} (e : ι → M) (he : OrthogonalFamily e) :
    ∃ p : M, ProjSup (Set.range e) p ∧
      HasSum (fun i => F.tr (e i)) (F.tr p) ∧
      F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, e i) p

/-- T04. A bounded diagonal direct sum, with BOTH action formulas. -/
axiom diagonalSum (F : II1 M) {ι : Type v} (e a : ι → M) (he : OrthogonalFamily e)
    (ha : ∀ i, InCorner (e i) (a i)) (C : ℝ) (hc : 0 ≤ C) (hb : ∀ i, ‖a i‖ ≤ C) :
    ∃ b : M, ‖b‖ ≤ C ∧ (∀ i, e i*b = a i ∧ b*e i = a i) ∧
      F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, a i) b

/-- T05. Multiplication is jointly strong-continuous on bounded sets. -/
axiom strongMul (F : II1 M) {α : Type v} {l : Filter α} {a b : α → M} {x y : M}
    (ha : F.BoundedStrong l a x) (hb : F.BoundedStrong l b y) :
    F.BoundedStrong l (fun i => a i * b i) (x*y)

/-- T06. Continuity of a finite normal trace on bounded strong limits. -/
axiom strongTrace (F : II1 M) {α : Type v} {l : Filter α} {a : α → M} {x : M}
    (ha : F.BoundedStrong l a x) : Tendsto (fun i => F.tau (a i)) l (𝓝 (F.tau x))

variable (F : II1 M)
include F in
theorem sup_annihilates {S : Set M} {p y : M} (hs : ProjSup S p)
    (h : ∀ a ∈ S, a * y = 0) : p * y = 0 := by
  have h1 : Projection (1:M) := ⟨one_mul _,star_one _⟩
  have below (e : M) (he : Projection e) : Piece e 1 := ⟨he,mul_one _,one_mul _⟩
  let s := F.ls y
  have hl : Left y s := F.ls_spec _
  have hq := (below _ hl.proj).compl h1
  have k : Piece p (1-s) := by
    apply hs.least _ hq.proj
    intro a ha
    have hap := (hs.upper a ha).proj
    have hr := hl.least (1-a) ((below a hap).compl h1).proj (by rw [sub_mul, one_mul, h a ha, sub_zero])
    have hsa : s*a=0 := by
      have u := hr.right
      rw [mul_sub,mul_one] at u
      exact sub_eq_self.mp u
    have has : a*s=0 := by
      simpa only [star_mul,star_zero,hap.sa,hl.proj.sa] using congrArg star hsa
    exact ⟨hap,by rw [mul_sub,mul_one,has,sub_zero],by rw [sub_mul,one_mul,hsa,sub_zero]⟩
  have hy : (1-s)*y=0 := by rw [sub_mul,one_mul,hl.fix,sub_self]
  calc
    p*y = p*((1-s)*y) := by rw [← mul_assoc,k.right]
    _ = 0 := by rw [hy,mul_zero]

include F in
/-- The two joins need not be identical, nor the families orthogonal. -/
theorem sup_cross {S T : Set M} {p q x : M} (hs : ProjSup S p) (ht : ProjSup T q)
    (h : ∀ a ∈ S, ∀ b ∈ T, a*x*b=0) : p*x*q=0 := by
  have first : ∀ b ∈ T, p*x*b=0 := by
    intro b hb
    rw [mul_assoc]
    apply F.sup_annihilates hs
    intro a ha
    rw [← mul_assoc]
    exact h a ha b hb
  have hstar : q * star (p*x)=0 := by
    apply F.sup_annihilates ht
    intro b hb
    simpa only [star_mul,star_zero,(ht.upper b hb).proj.sa] using congrArg star (first b hb)
  simpa only [star_mul,star_star,ht.proj.sa,star_zero] using congrArg star hstar

include F in
theorem sup_zero {ι : Type v} {e : ι → M} {p x : M} (hp : ProjSup (Set.range e) p)
    (h : ∀ i j, e i*x*e j=0) : comp p x = 0 := by
  apply F.sup_cross hp hp
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  exact h i j
end II1
end Compression.Library
end
