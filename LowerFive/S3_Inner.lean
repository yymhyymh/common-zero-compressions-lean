import LowerFive.S3_Spectral
import LowerFive.S3_Deriv
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}
open StarPoly MulOpposite
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)

open scoped Classical

inductive Rule (M : Type u) where
  | product (x y : M)
  | plus (x y : M)
  | scale (r : ℝ) (x : M)
  | unit

def tests (d : M → B.MN) : Rule M → Prop
  | .product x y => d (x*y) = Rop B y * d x + L B x * d y
  | .plus x y => d (x+y) = d x + d y
  | .scale r x => d (r • x) = r • d x
  | .unit => d 1 = 0

def Checks (d : M → B.MN) (s : Finset (Rule M)) := ∀ r ∈ s, tests B d r
def Pinned (d : M → B.MN) := ∀ x, pin B*d x=d x

def innerJet (v : B.MN) (x : M) := Rop B x * v - L B x * v
def adjust (d : M → B.MN) (v : B.MN) (x : M) := d x - innerJet B v x

theorem l_scale (t : ℝ) (x : M) : L B (t • x) = t • L B x := by
  simp only [L,← Complex.coe_smul,map_smul]
theorem r_scale (t : ℝ) (x : M) : Rop B (t • x) = t • Rop B x := by
  simp only [Rop,← Complex.coe_smul,op_smul,map_smul]

theorem inner_check (v : B.MN) (r : Rule M) : tests B (innerJet B v) r := by
  cases r with
  | unit => simp [tests,innerJet,l_one,r_one]
  | plus x y => simp only [tests,innerJet,Rop,L,map_add,op_add,add_mul]; abel
  | scale t x => simp only [tests,innerJet,l_scale,r_scale,smul_mul_assoc,smul_sub]
  | product x y =>
    simp only [tests,innerJet,r_mul,l_mul,mul_sub,← mul_assoc,lr]
    abel

theorem adjust_check {d : M → B.MN} (v : B.MN) {s : Finset (Rule M)} (h : Checks B d s) :
    Checks B (adjust B d v) s := by
  intro r hr
  have h1 := h r hr
  have h2 := inner_check B v r
  cases r <;> simp only [tests,adjust] at h1 h2 ⊢ <;>
    simp only [h1,h2,mul_sub,smul_sub] <;> abel

theorem adjust_pin {d : M → B.MN} (h : Pinned B d) {v : B.MN} (hv : pin B*v=v) :
    Pinned B (adjust B d v) := by
  intro x
  rw [adjust,innerJet,mul_sub,mul_sub,h,← mul_assoc,pinR,mul_assoc,hv,
    ← mul_assoc (pin B),pinL,mul_assoc (L B _),hv]

theorem adjust_add (d : M → B.MN) (u v : B.MN) :
    adjust B (adjust B d u) v = adjust B d (u+v) := by
  funext x
  simp only [adjust,innerJet,mul_add]
  abel

theorem adjust_right {d : M → B.MN} {s : Finset (Rule M)} (h : Checks B d s) (y : B.MN) :
    Checks B (fun x => d x*y) s := by
  intro r hr
  have h' := h r hr
  cases r <;> simp only [tests] at h' ⊢ <;> rw [h'] <;>
    simp only [add_mul,mul_assoc,smul_mul_assoc,zero_mul]

section Split
variable {n : ℕ} {x : M} {δ : ℝ} {p q : Fin n → M} {d : M → B.MN}

def transport (d : M → B.MN) (p : Fin n → M) := ∑ i, Rop B (p i)*d (p i)

theorem transport_pin (h : Pinned B d) (p : Fin n → M) : pin B*transport B d p=transport B d p := by
  rw [transport,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,pinR,mul_assoc,h]

def freezeRules (x : M) (p : Fin n → M) (t : Fin n → ℝ) : Finset (Rule M) :=
  Finset.univ.biUnion fun i => {.product x (p i),.product (p i) x,.scale (t i) (p i)}

theorem diagonal_part (hp : Window F x δ p) {t : Fin n → ℝ}
    (h : Checks B d (freezeRules x p t)) :
    adjust B d (transport B d p) x = ∑ i, box B (p i) (p i) * d x := by
  have he (i) : innerJet B (Rop B (p i)*d (p i)) x =
      Rop B (p i)*d x - box B (p i) (p i)*d x := by
    have a := h (.product x (p i)) (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩)
    have b := h (.product (p i) x) (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,by simp⟩)
    rw [tests,hp.commute i,b] at a
    have ht := congrArg (Rop B (p i) * ·) a
    dsimp only at ht
    simp only [mul_add,← mul_assoc,← lr] at ht
    rw [← r_mul B (p i) (p i),(hp.parts.proj i).sq,← r_mul B x (p i),hp.commute,r_mul] at ht
    simp only [box,innerJet,← mul_assoc]
    linear_combination (norm := abel) ht
  have hs : ∑ i, Rop B (p i)=1 := by
    have hop : ∑ i, op (p i) = op (1:M) :=
      (map_sum (opAddEquiv : M ≃+ Mᵐᵒᵖ) p Finset.univ).symm.trans (congrArg op hp.parts.tot)
    simp only [Rop,← map_sum,hop,op_one,map_one]
  have hu : innerJet B (transport B d p) x = ∑ i, innerJet B (Rop B (p i)*d (p i)) x := by
    simp only [innerJet,transport,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [adjust,hu]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,hs,one_mul,sub_sub_cancel]


end Split
