import LowerFive.S2_Moments
import LowerFive.S2_Grouping
import LowerFive.S2_Joined

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {w b c x y z : M} {p : ℂ} {q : Fin 3 → M}

def Reduced (x y z : M) : Prop :=
  ∃ (r : ℂ) (n : ℕ), z = r • ((x*y)^(n+1)) ∨ z = r • (x*(y*x)^n)

omit [WStarAlgebra M] in
theorem reduced_cons (a : ℂ) (h : Reduced y x z) : Reduced x y (a • x * z) := by
  obtain ⟨r,n,rfl|rfl⟩ := h
  · exact ⟨a*r,n+1,Or.inr (by rw [smul_mul_assoc,mul_smul_comm,smul_smul])⟩
  · exact ⟨a*r,n,Or.inl (by rw [smul_mul_assoc,mul_smul_comm,smul_smul,← mul_assoc,pow_succ'])⟩

omit [WStarAlgebra M] in
theorem shift_power (x y : M) (n : ℕ) : x*(y*x)^n = (x*y)^n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ (x*y),← mul_assoc,ih]
    simp only [mul_assoc]

theorem even_swap (h : ∀ n : ℕ, F.tau ((x*y)^(n+1)) = 0) (n : ℕ) :
    F.tau ((y*x)^(n+1)) = 0 := by
  rw [pow_succ',mul_assoc,F.cyclic,shift_power,mul_assoc,← pow_succ,h]

omit [WStarAlgebra M] in
theorem centered_sq (hw : Projection w) (hb : Piece b w) (p : ℂ) :
    let X := b-p • w
    X*X = (1-2*p) • X + (p*(1-p)) • w := by
  dsimp only
  rw [sub_mul,mul_sub b,mul_smul_comm,hb.proj.sq,hb.right,smul_mul_assoc,mul_sub,
    hb.left,mul_smul_comm,hw.sq]
  module

theorem odd_step (hX : x*x = (1-2*p) • x + (p*(1-p)) • w) (hY : w*y=y)
    (h : ∀ n : ℕ, F.tau ((x*y)^(n+1)) = 0) {n : ℕ}
    (hh : F.tau (y*(x*y)^n) = 0) :
    F.tau (x*(y*x)^(n+1)) = 0 := by
  rw [shift_power,pow_succ',F.cyclic _ x,← mul_assoc x,← mul_assoc x,hX,
    add_mul,smul_mul_assoc,smul_mul_assoc,hY,add_mul,smul_mul_assoc,smul_mul_assoc,
    map_add,map_smul,map_smul,← pow_succ',h,hh,smul_zero,smul_zero,add_zero]

theorem odd_both (hw : Projection w) (hb : Piece b w) (hc : Piece c w)
    (h0 : F.tau (b-p • w) = 0) (h1 : F.tau (c-p • w) = 0)
    (h : ∀ n : ℕ, F.tau (((b-p • w)*(c-p • w))^(n+1)) = 0) (n : ℕ) :
    let x := b-p • w
    let y := c-p • w
    F.tau (x*(y*x)^n)=0 ∧ F.tau (y*(x*y)^n)=0 := by
  induction n with
  | zero => simpa using And.intro h0 h1
  | succ n ih =>
    exact ⟨odd_step (centered_sq hw hb p) (by rw [mul_sub,hc.left,mul_smul_comm,hw.sq]) h ih.2,
      odd_step (centered_sq hw hc p) (by rw [mul_sub,hb.left,mul_smul_comm,hw.sq]) (even_swap h) ih.1⟩

theorem letter_scalar (hw : Projection w) (htw : 0 < F.tr w) {a : Letter M}
    (hq : Piece (q a.1) w) (ht : (F.tr (q a.1):ℂ) = p * F.tr w)
    (ha : ValidLetter F w q a) : ∃ r : ℂ, a.2 = r • (q a.1-p • w) := by
  obtain ⟨⟨r,t,he⟩,_,h⟩ := ha
  rw [he,map_add,map_smul,map_smul,tau_sa F hw.sa,tau_sa F hq.proj.sa,ht,smul_eq_mul,
    smul_eq_mul,← mul_assoc,← add_mul] at h
  have hr := (mul_eq_zero.mp h).resolve_right (by exact_mod_cast htw.ne')
  rw [eq_neg_of_add_eq_zero_left hr] at he
  exact ⟨t,by rw [he]; module⟩

omit [WStarAlgebra M] in
theorem reduced_letters (X : Fin 3 → M) (l : List (Letter M)) (a : Letter M)
    (hc : (a::l).Chain' (fun a b => a.1 ≠ b.1))
    (h : ∀ u ∈ a::l, (∃ r : ℂ, u.2 = r • X u.1) ∧ u.1 ≠ 2)
    (j : Fin 3) (hj : j ≠ 2) (hne : a.1 ≠ j) :
    Reduced (X a.1) (X j) (lettersValue (a::l)) := by
  obtain ⟨⟨r,hr⟩,ha⟩ := h a (by simp)
  induction l generalizing a j r with
  | nil =>
    refine ⟨r,0,Or.inr ?_⟩
    simp [lettersValue,hr]
  | cons u l ih =>
    obtain ⟨hne',hc'⟩ := List.chain'_cons.mp hc
    have h' := fun v (hv : v ∈ u::l) => h v (List.mem_cons_of_mem _ hv)
    obtain ⟨⟨t,ht⟩,hu⟩ := h' u (by simp)
    have heq : j = u.1 := by omega
    subst j
    have hh := ih u hc' h' a.1 ha hne'.symm hu t ht
    rw [lettersValue,List.map_cons,List.prod_cons,hr]
    exact reduced_cons r hh

theorem pairfree_of_even (hw : Projection w) (htw : 0 < F.tr w)
    (hq : ∀ i, Piece (q i) w) (ht : ∀ i, (F.tr (q i):ℂ) = p * F.tr w)
    (h : ∀ n : ℕ, F.tau (((q 0-p • w)*(q 1-p • w))^(n+1)) = 0) :
    PairFree F w q := by
  let X := fun i => q i-p • w
  have hh := centered_letters F hw hq ht
  have ho := odd_both hw (hq 0) (hq 1) (hh 0).2.2 (hh 1).2.2 h
  have hz {u v t : M} (he : ∀ n : ℕ, F.tau ((u*v)^(n+1)) = 0)
      (ho' : ∀ n : ℕ, F.tau (u*(v*u)^n) = 0) (hr : Reduced u v t) :
      F.tau t = 0 := by
    obtain ⟨r,n,rfl|rfl⟩ := hr
    · rw [map_smul,he,smul_zero]
    · rw [map_smul,ho',smul_zero]
  rintro (_|⟨a,l⟩) hn hc ha
  · contradiction
  have hl (u) (hu : u ∈ a::l) : (∃ r : ℂ, u.2 = r • X u.1) ∧ u.1 ≠ 2 :=
    ⟨letter_scalar hw htw (hq _) (ht _) (ha u hu).1,(ha u hu).2⟩
  have hne := (hl a (by simp)).2
  rcases (show a.1 = 0 ∨ a.1 = 1 by omega) with h₀|h₁
  · have hr := reduced_letters X l a hc hl 1 (by decide) (by omega)
    rw [h₀] at hr
    exact hz h (fun n => (ho n).1) hr
  · have hr := reduced_letters X l a hc hl 0 (by decide) (by omega)
    rw [h₁] at hr
    exact hz (even_swap h) (fun n => (ho n).2) hr

end Compression.LowerFive.Ch02_03_04
