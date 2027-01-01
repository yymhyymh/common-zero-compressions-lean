import LowerFive.S7_Power

/-! Product Haar measures and changes of a single coordinate. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {d n : ℕ}

abbrev samples (d n : ℕ) := Fin d → U n
abbrev law (d n : ℕ) : Measure (samples d n) := Measure.pi fun _ => μU n

lemma marginal (i : Fin d) :
    MeasurePreserving (fun x : samples d n => x i) (law d n) (μU n) := by
  let e := (Pi.evalMonoidHom (fun _ : Fin d => U n) i).toMulHom
  have he : Measurable e := measurable_pi_apply i
  refine ⟨he, ?_⟩
  haveI := isMulLeftInvariant_map (μ := law d n) e he (fun u => ⟨fun _ => u, rfl⟩)
  haveI := isProbabilityMeasure_map (μ := law d n) he.aemeasurable
  exact haar_unique (Measure.map e (law d n))

def mask (i : Fin d) (v : U n) : samples d n := fun a => if a = i then v else 1

/-- Left translation for reflection parameters, conjugation for unitary parameters. -/
def move (both : Bool) (i : Fin d) (v : U n) (x : samples d n) :=
  mask i v * x * (if both then (mask i v)⁻¹ else 1)

lemma move_cont (both : Bool) (i : Fin d) (v : U n) : Continuous (move both i v) :=
  (continuous_const.mul continuous_id).mul continuous_const

lemma move_preserves (both : Bool) (i : Fin d) (v : U n) :
    MeasurePreserving (move both i v) (law d n) (law d n) :=
  (measurePreserving_mul_right _ _).comp (measurePreserving_mul_left _ _)

@[simp] lemma move_one (both : Bool) (i : Fin d) (x : samples d n) :
    move both i 1 x = x := by
  have hm : mask i (1 : U n) = 1 := by ext; simp [mask]
  simp [move, hm]

lemma move_true (i : Fin d) (v : U n) (x : samples d n) (a : Fin d) :
    move true i v x a = if a = i then act v (x a) else x a := by
  by_cases h : a = i <;> simp [move, mask, act, h]

lemma move_false (i : Fin d) (v : U n) (x : samples d n) (a : Fin d) :
    move false i v x a = if a = i then v * x a else x a := by
  by_cases h : a = i <;> simp [move, mask, h]

variable {α : Type}

def chosen (c : α → Fin d) (i : Fin d) (a : α) := decide (c a = i)

/-- Covariance of a whole block under the action, including negative powers. -/
def Covariant (both : Bool) (c : α → Fin d) (F : samples d n → α → U n) : Prop :=
  ∀ i v x a, F (move both i v x) a =
    if c a = i then act v (F x a) else F x a

lemma product_mean_zero {both : Bool} {c : α → Fin d} {F : samples d n → α → U n}
    (hf : ∀ a, Continuous fun x => F x a) (he : Covariant both c F)
    (i : Fin d) (l : List α) :
    ∫ x, scan (chosen c i) (chosen c i) (word (F x) l) 1 (F x) l ∂law d n = 0 := by
  refine scan_mean_zero _ _ _ (fun H h t => move both i (rot H h t))
    (fun _ _ _ => move_cont _ _ _) (by simp)
    (fun _ _ _ => move_preserves _ _ _) hf ?_ _
  intro H h t x a
  unfold Covariant at he
  by_cases ha : c a = i
  · simp only [he, ha, ↓reduceIte, letterD, chosen, decide_true]
    exact act_deriv h (F x a) t
  · simp only [he, ha, ↓reduceIte, letterD, chosen, decide_false, Bool.false_eq_true, sub_zero]
    exact hasDerivAt_const _ _

variable {N : ℕ → ℕ} {F : ∀ j, samples d (N j) → α → U (N j)}
  {both : Bool} {c : α → Fin d}

lemma cyclic_step [∀ j, NeZero (N j)] (hN : Tendsto N atTop atTop)
    (hf : ∀ j a, Continuous fun x => F j x a)
    (he : ∀ j, Covariant both c (F j))
    (a b : α) (m : List α) (hne : c b ≠ c a)
    (hshort : ∀ u v, a :: (m ++ [b]) = u ++ v → u ≠ [] → v ≠ [] →
      Vanish (fun j => law d (N j)) (words F u)) :
    Vanish (fun j => law d (N j)) (words F (a :: (m ++ [b]))) := by
  refine vanish_scan (chosen c (c a)) (chosen c (c a)) hN hf _ _
    (by simp [chosen]) ?_ hshort (fun j => product_mean_zero (hf j) (he j) _ _)
  intro u z hz
  have eq : [b] = [z] :=
    List.append_inj_right' (show (a :: m) ++ [b] = u ++ [z] from hz) rfl
  have : b = z := by simpa using eq
  subst z
  simp [chosen, hne]

end Compression.LowerFive.S7
