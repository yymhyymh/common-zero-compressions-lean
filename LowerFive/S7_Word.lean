import LowerFive.S7_Limit

/-! A first variation for arbitrary finite words. The two flags insert H on
the left and subtract H on the right, respectively, at the selected letters. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate


variable {α : Type} {n : ℕ}

def word (F : α → U n) : List α → U n
  | [] => 1
  | a :: t => F a * word F t

@[simp] lemma word_nil (F : α → U n) : word F [] = 1 := rfl
lemma word_cons (F : α → U n) (a : α) (t : List α) :
    word F (a :: t) = F a * word F t := rfl
@[simp] lemma word_one (F : α → U n) (a : α) : word F [a] = F a := by
  rw [word_cons, word_nil, mul_one]

lemma word_append (F : α → U n) (u v : List α) :
    word F (u ++ v) = word F u * word F v := by
  induction u <;> simp [word_cons, *, mul_assoc]

lemma word_cont {X : Type} [TopologicalSpace X] {F : X → α → U n}
    (h : ∀ a, Continuous fun x => F x a) (l : List α) :
    Continuous (fun x => word (F x) l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih => exact (h a).mul ih

def letterD (p q : Bool) (H : M n) (u : U n) : M n :=
  (if p then H * (u : M n) else 0) - (if q then (u : M n) * H else 0)

variable (p q : α → Bool)

def dword (F : α → U n) (H : M n) : List α → M n
  | [] => 0
  | a :: t => letterD (p a) (q a) H (F a) * (word F t : M n) +
      (F a : M n) * dword F H t

lemma dword_add (F : α → U n) (H K : M n) (l : List α) :
    dword p q F (H + K) l = dword p q F H l + dword p q F K l := by
  induction l with
  | nil => simp [dword]
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp only [dword, ih, letterD, hp, hq, Bool.false_eq_true, ↓reduceIte,
        add_mul, mul_add, sub_mul, zero_mul] <;> abel

lemma dword_smul (F : α → U n) (z : ℂ) (H : M n) (l : List α) :
    dword p q F (z • H) l = z • dword p q F H l := by
  induction l with
  | nil => simp [dword]
  | cons a t ih =>
    cases hp : p a <;> cases hq : q a <;>
      simp only [dword, ih, letterD, hp, hq, Bool.false_eq_true, ↓reduceIte,
        smul_add, sub_mul, smul_sub, smul_zero, smul_mul_assoc, mul_smul_comm, zero_mul]

lemma dword_cont {X : Type} [TopologicalSpace X] {F : X → α → U n}
    (h : ∀ a, Continuous fun x => F x a) (H : M n) (l : List α) :
    Continuous (fun x => dword p q (F x) H l) := by
  induction l with
  | nil => exact continuous_const
  | cons a t ih =>
    have hu := continuous_subtype_val.comp (h a)
    have hd : Continuous (fun x => letterD (p a) (q a) H (F x a)) := by
      unfold letterD
      split_ifs <;> exact Continuous.sub (by first | exact continuous_const | exact continuous_const.mul hu)
        (by first | exact continuous_const | exact hu.mul continuous_const)
    exact (hd.mul (continuous_subtype_val.comp (word_cont h t))).add (hu.mul ih)

lemma word_deriv {F : ℝ → α → U n} {H : M n} {t : ℝ}
    (hd : ∀ a, HasDerivAt (fun s => (F s a : M n)) (letterD (p a) (q a) H (F t a)) t)
    (l : List α) : HasDerivAt (fun s => (word (F s) l : M n))
      (dword p q (F t) H l) t := by
  induction l with
  | nil => exact hasDerivAt_const _ _
  | cons a t ih => exact (hd a).mul ih

def cut (W A B : U n) := loop W (fun H => (A : M n) * H * (B : M n))

def scan (W L : U n) (F : α → U n) (l : List α) :=
  loop W (fun H => (L : M n) * dword p q F H l)

@[simp] lemma scan_nil (W L : U n) (F : α → U n) : scan p q W L F [] = 0 := by
  simp [scan, dword]

lemma scan_cons (W L : U n) (F : α → U n) (a : α) (t : List α) :
    scan p q W L F (a :: t) =
      ((if p a then cut W L (word F (a :: t)) else 0) -
       (if q a then cut W (L * F a) (word F t) else 0)) +
       scan p q W (L * F a) F t := by
  cases hp : p a <;> cases hq : q a <;>
    simp only [scan, dword, cut, letterD, word_cons, val_mul, hp, hq,
      Bool.false_eq_true, ↓reduceIte, mul_add, mul_sub, sub_mul, mul_zero, zero_mul,
      ← mul_assoc, loop_add, loop_sub, loop_zero]

section
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X] [BorelSpace X]

theorem scan_mean_zero (μ : Measure X) [IsProbabilityMeasure μ]
    (T : ∀ H : M n, star H = -H → ℝ → X → X)
    (hc : ∀ H h t, Continuous (T H h t)) (h0 : ∀ H h x, T H h 0 x = x)
    (hm : ∀ H h t, MeasurePreserving (T H h t) μ μ)
    {F : X → α → U n} (hf : ∀ a, Continuous fun x => F x a)
    (hd : ∀ H h t x a, HasDerivAt (fun s => (F (T H h s x) a : M n))
      (letterD (p a) (q a) H (F (T H h t x) a)) t)
    (l : List α) :
    ∫ x, scan p q (word (F x) l) 1 (F x) l ∂μ = 0 := by
  simp only [scan, val_one, one_mul]
  exact loop_mean_zero μ T hc h0 hm (D := fun x H => dword p q (F x) H l)
    (word_cont hf l) (fun H => dword_cont p q hf H l)
    (fun _ H K => dword_add p q _ H K l) (fun _ H => dword_smul p q _ _ H l)
    (fun H h t x => word_deriv p q (hd H h t x) l)
end

end Compression.LowerFive.S7
