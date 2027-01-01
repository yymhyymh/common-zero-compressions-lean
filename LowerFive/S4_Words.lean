import LowerFive.S4_Series

/-! Finite words with uniformly bounded letters. The parameter type is arbitrary. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work
open scoped ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} {T : Pullback W}
variable {ι : Type} {a b d x y z : ι → M} {r : ι → ℂ} {m n : ℕ}

def fixed {A : Type*} (x : A) : ι → A := fun _ => x

def Bd {A : Type*} [Norm A] (x : ι → A) := ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖x i‖ ≤ C

namespace Bd
variable {A : Type*} [NormedRing A] {f g : ι → A}

theorem const (x : A) : Bd (fixed (ι:=ι) x) := ⟨‖x‖,norm_nonneg _,fun _ => le_rfl⟩
theorem add (h : Bd f) (k : Bd g) : Bd (f+g) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  exact ⟨C+D,add_nonneg hc hd,fun i => (norm_add_le _ _).trans (add_le_add (h i) (k i))⟩
theorem sub (h : Bd f) (k : Bd g) : Bd (f-g) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  exact ⟨C+D,add_nonneg hc hd,fun i => (norm_sub_le _ _).trans (add_le_add (h i) (k i))⟩
theorem mul (h : Bd f) (k : Bd g) : Bd (f*g) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  exact ⟨C*D,mul_nonneg hc hd,fun i =>
    (norm_mul_le _ _).trans (mul_le_mul (h i) (k i) (norm_nonneg _) hc)⟩
theorem smul (h : Bd r) (k : Bd x) : Bd (r • x) := by
  obtain ⟨C,hc,h⟩ := h
  obtain ⟨D,hd,k⟩ := k
  exact ⟨C*D,mul_nonneg hc hd,fun i =>
    (norm_smul_le _ _).trans (mul_le_mul (h i) (k i) (norm_nonneg _) hc)⟩
theorem adj (h : Bd x) : Bd (star x) := by
  obtain ⟨C,hc,h⟩ := h
  exact ⟨C,hc,fun i => by change ‖star (x i)‖ ≤ _; rw [norm_star]; exact h i⟩
end Bd

def av (W : CommonPieceWitness F e) (x : ι → M) := fun i => ν W (x i)
theorem av_add (W : CommonPieceWitness F e) (x y : ι → M) :
    av W (x+y) = av W x + av W y := funext fun _ => map_add _ _ _
theorem av_sub (W : CommonPieceWitness F e) (x y : ι → M) :
    av W (x-y) = av W x - av W y := funext fun _ => map_sub _ _ _
theorem av_mul (W : CommonPieceWitness F e) (x y : ι → M) :
    av W (x*y) = av W (y*x) := funext fun _ => ν_cyc W _ _
theorem av_smul (W : CommonPieceWitness F e) (r : ι → ℂ) (x : ι → M) :
    av W (r • x) = r * av W x := funext fun _ => map_smul _ _ _

theorem Bd.av_bd (hx : Bd x) (W : CommonPieceWitness F e) : Bd (av W x) := by
  obtain ⟨C,hc,h⟩ := hx
  exact ⟨C / F.tr W.w,div_nonneg hc (tw_pos W).le,fun i => by
    change ‖U08.cornerTau F W.w (x i)‖ ≤ _
    rw [U08.norm_cornerTau F (w_proj W) (w_ne W)]
    apply div_le_div_of_nonneg_right _ (tw_pos W).le
    exact (F.tau_rank _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (F.rk_le_one _)).trans (h i))⟩

structure Col (T : Pullback W) (a : ι → M) : Prop where
  bd : Bd a
  val : ∀ i, T.Color (a i)

structure Ctr (T : Pullback W) (a : ι → M) : Prop extends T.Col a where
  zero : ∀ i, ν W (a i) = 0

variable (T) in
theorem unit_col : T.Col (fixed (ι:=ι) W.w) := ⟨.const _,fun _ => T.color_w⟩

theorem Col.mul (h : T.Col a) (k : T.Col b) : T.Col (a*b) :=
  ⟨h.bd.mul k.bd,fun i => (h.val i).mul (k.val i)⟩
theorem Col.add (h : T.Col a) (k : T.Col b) : T.Col (a+b) :=
  ⟨h.bd.add k.bd,fun i => (h.val i).add (k.val i)⟩
theorem Col.sub (h : T.Col a) (k : T.Col b) : T.Col (a-b) :=
  ⟨h.bd.sub k.bd,fun i => (h.val i).sub (k.val i)⟩
theorem Col.adj (h : T.Col a) : T.Col (star a) := ⟨h.bd.adj, fun i => (h.val i).adj⟩
theorem Col.smul (h : T.Col a) (k : Bd r) : T.Col (r • a) :=
  ⟨k.smul h.bd,fun i => (h.val i).smul _⟩
theorem Col.ctr (h : T.Col a) : T.Ctr (a - av W a • fixed W.w) :=
  ⟨h.sub (T.unit_col.smul (h.bd.av_bd W)), fun i => (h.val i).ctr.zero⟩
theorem Col.left (h : T.Col a) : fixed W.w * a = a := funext fun i => (h.val i).left
theorem Col.right (h : T.Col a) : a * fixed W.w = a := funext fun i => (h.val i).right
theorem Ctr.center (h : T.Ctr a) (i : ι) : T.Centered (a i) := ⟨h.val i,h.zero i⟩

theorem X_left (T : Pullback W) : fixed W.w * fixed T.X₀ = fixed (ι:=ι) T.X₀ :=
  funext fun _ => (X_corner W _).1
theorem X_right (T : Pullback W) : fixed T.X₀ * fixed W.w = fixed (ι:=ι) T.X₀ :=
  funext fun _ => (X_corner W _).2
theorem X_square (T : Pullback W) :
    fixed (ι:=ι) T.X₀ * fixed T.X₀ =
      fixed (ι:=ι) ((variance W):ℂ) • fixed (ι:=ι) W.w + fixed (ι:=ι) ((2*s W:ℝ):ℂ) • fixed (ι:=ι) T.X₀ :=
  funext fun _ => T.X_sq'

/-- Words indexed by their number of letters of the third color. -/
inductive Raw (T : Pullback W) : ℕ → (ι → M) → Prop where
  | base {a} : T.Col a → T.Raw 0 a
  | cons {a x n} : T.Col a → T.Raw n x → T.Raw (n+1) (a*fixed T.X₀*x)

theorem Raw.bd (h : T.Raw n x) : Bd x := by
  induction h with
  | base h => exact h.bd
  | cons h _ ih => exact (h.bd.mul (.const _)).mul ih
theorem Raw.pre (h : T.Raw n x) (k : T.Col a) : T.Raw n (a*x) := by
  cases h with
  | base h => exact .base (k.mul h)
  | cons h g => rw [← mul_assoc,← mul_assoc]; exact .cons (k.mul h) g
theorem Raw.post (h : T.Raw n x) (k : T.Col a) : T.Raw n (x*a) := by
  induction h with
  | base h => exact .base (h.mul k)
  | cons h _ ih => rw [mul_assoc]; exact .cons h ih
theorem Raw.mul (h : T.Raw m x) (k : T.Raw n y) : T.Raw (n+m) (x*y) := by
  induction h with
  | base h => rw [Nat.add_zero]; exact k.pre h
  | cons h _ ih => rw [mul_assoc]; exact .cons h ih
theorem Raw.Xpre (h : T.Raw n x) : T.Raw (n+1) (fixed T.X₀*x) := by
  simpa only [X_left] using Raw.cons T.unit_col h
theorem Raw.Xpost (h : T.Raw n x) : T.Raw (n+1) (x*fixed T.X₀) := by
  have ha := (Raw.base (T.unit_col (ι:=ι))).Xpre
  rw [X_right] at ha
  simpa only [Nat.add_comm] using h.mul ha

inductive Poly (T : Pullback W) : (ι → M) → Prop where
  | raw {x n} : T.Raw n x → T.Poly x
  | add {x y} : T.Poly x → T.Poly y → T.Poly (x+y)
  | scale {r : ι → ℂ} {x} : Bd r → T.Poly x → T.Poly (r • x)

theorem Poly.bd (h : T.Poly x) : Bd x := by
  induction h with
  | raw h => exact h.bd
  | add _ _ g k => exact g.add k
  | scale h _ k => exact h.smul k

theorem Poly.mul (h : T.Poly x) (k : T.Poly y) : T.Poly (x*y) := by
  induction h with
  | raw h =>
    induction k with
    | raw k => exact .raw (h.mul k)
    | add _ _ a b => rw [mul_add]; exact .add a b
    | scale u _ a => rw [mul_smul_comm]; exact .scale u a
  | add _ _ a b => rw [add_mul]; exact .add a b
  | scale u _ a => rw [smul_mul_assoc]; exact .scale u a

theorem Col.poly (h : T.Col a) : T.Poly a := .raw (.base h)
theorem poly_X (T : Pullback W) : T.Poly (fixed (ι:=ι) T.X₀) := by
  have k := (Raw.base (T.unit_col (ι:=ι))).Xpre
  rw [X_right] at k
  exact .raw k
theorem Raw.adj (h : T.Raw n x) : T.Raw n (star x) := by
  have e : star (fixed (ι:=ι) T.X₀) = fixed T.X₀ := funext fun _ => X_star W _
  induction h with
  | base h => exact .base h.adj
  | cons h _ ih =>
    rw [star_mul,star_mul,e,← mul_assoc]
    exact ih.Xpost.post h.adj

/-- A nonempty reduced separator, starting and ending in the paired color. -/
inductive Sep (T : Pullback W) : (ι → M) → Prop where
  | first {d} : T.Ctr d → T.Sep d
  | snoc {a d} : T.Sep a → T.Ctr d → T.Sep (a*fixed T.X₀*d)

theorem Sep.poly (h : T.Sep a) : T.Poly a := by
  induction h with
  | first h => exact h.toCol.poly
  | snoc _ h ih => exact (ih.mul T.poly_X).mul h.toCol.poly

theorem Sep.right (h : T.Sep a) : a * fixed W.w = a := by
  cases h with
  | first h => exact h.toCol.right
  | snoc _ h => rw [mul_assoc,h.toCol.right]

theorem Sep.join (h : T.Sep a) (i : ι) {u v : M} (hu : T.Run u) (hv : T.Run v) :
    T.Run (u*a i*v) := by
  induction h generalizing v with
  | first h => exact hu.join (h.center i) hv
  | snoc _ h ih =>
    simpa only [Pi.mul_apply,fixed,mul_assoc] using ih (Run.step (h.center i) hv)

/-- Eliminating the two endpoints suffices for an arbitrary finite word. -/
structure Test (T : Pullback W) (P : (ι → M) → Prop) : Prop where
  add : ∀ {a b}, P a → P b → P (a+b)
  scale : ∀ {r : ι → ℂ} {a}, Bd r → P a → P (r • a)
  unit : P (fixed W.w)
  sep : ∀ {a}, T.Sep a → P a
  left : ∀ {x}, T.Poly x → (∀ {a}, T.Col a → P (a*x)) → P (fixed T.X₀*x)
  right : ∀ {x}, T.Poly x → (∀ {a}, T.Col a → P (x*a)) → P (x*fixed T.X₀)

namespace Test
variable {P : (ι → M) → Prop} (h : T.Test P)
include h

theorem col (ha : T.Col a) : P a := by
  simpa only [sub_add_cancel] using h.add (h.sep (.first ha.ctr))
    (h.scale (ha.bd.av_bd W) h.unit)

theorem raw (hx : T.Raw n x) : P x := by
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    have aux {m k : ℕ} {a y : ι → M} (ha : T.Raw m a) (hs : T.Sep a)
        (hy : T.Raw k y) (hle : m+k+1 ≤ n) : P (a*fixed T.X₀*y) := by
      induction hy generalizing a m with
      | base hd =>
        have u := h.sep (hs.snoc hd.ctr)
        have v := h.right (.raw ha) (fun hb => ih _ (by omega) (ha.post hb))
        rw [mul_sub,mul_smul_comm,mul_assoc a _ (fixed W.w),X_right] at u
        simpa only [sub_add_cancel] using h.add u (h.scale (hd.bd.av_bd W) v)
      | @cons d y k hd hy step =>
        have next := step ((ha.Xpost.post hd.ctr.toCol)) (hs.snoc hd.ctr) (by omega)
        have low := h.add (h.scale (Bd.const ((variance W):ℂ))
            (ih _ (by omega) (ha.mul hy)))
          (h.scale (Bd.const ((2*s W:ℝ):ℂ)) (ih _ (by omega) (ha.Xpost.mul hy)))
        have val : P (a*fixed T.X₀*fixed T.X₀*y) := by
          rw [mul_assoc a, X_square, mul_add,mul_smul_comm,mul_smul_comm,
            add_mul,smul_mul_assoc,smul_mul_assoc]
          rw [hs.right]
          exact low
        rw [mul_sub,mul_smul_comm,mul_assoc a _ (fixed W.w),X_right,
          sub_mul,smul_mul_assoc,sub_mul,smul_mul_assoc] at next
        rw [← mul_assoc,← mul_assoc]
        simpa only [sub_add_cancel] using h.add next (h.scale (hd.bd.av_bd W) val)
    cases hx with
    | base h₀ => exact h.col h₀
    | cons hd hy =>
      have u := aux (.base hd.ctr.toCol) (.first hd.ctr) hy (by omega)
      have v := h.left (.raw hy) (fun hb => ih _ (by omega) (hy.pre hb))
      rw [sub_mul,smul_mul_assoc,X_left,sub_mul,smul_mul_assoc] at u
      simpa only [sub_add_cancel] using h.add u (h.scale (hd.bd.av_bd W) v)

theorem poly (hx : T.Poly x) : P x := by
  induction hx with
  | raw k => exact h.raw k
  | add _ _ i j => exact h.add i j
  | scale k _ i => exact h.scale k i
end Test
end Pullback
end Compression.LowerFive.Ch12_14
