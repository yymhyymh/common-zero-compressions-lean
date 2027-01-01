import LowerFive.S7_Word

/-! Isolating the leading cut and disposing of all proper prefix contributions. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {α : Type} {Ω : ℕ → Type} [∀ j, MeasurableSpace (Ω j)]
  [∀ j, TopologicalSpace (Ω j)] [∀ j, CompactSpace (Ω j)] [∀ j, BorelSpace (Ω j)]
  {μ : ∀ j, Measure (Ω j)} [∀ j, IsProbabilityMeasure (μ j)]
  {N : ℕ → ℕ} {F : ∀ j, Ω j → α → U (N j)}

def words (F : ∀ j, Ω j → α → U (N j)) (l : List α) (j : ℕ) (x : Ω j) :=
  word (F j x) l

variable (p q : α → Bool)

lemma small_tail (hN : Tendsto N atTop atTop)
    (hf : ∀ j a, Continuous fun x => F j x a)
    (l : List α)
    (hshort : ∀ u v, l = u ++ v → u ≠ [] → v ≠ [] → Vanish μ (words F u))
    (hlast : ∀ u a, l = u ++ [a] → q a = false)
    (pre rest : List α) (he : l = pre ++ rest) (hne : pre ≠ []) :
    Small μ (fun j x =>
      scan p q (word (F j x) l) (word (F j x) pre) (F j x) rest) := by
  induction rest generalizing pre with
  | nil => simp only [scan_nil]; exact small_zero
  | cons a t ih =>
    have he' : l = (pre ++ [a]) ++ t := by simpa using he
    have hn : pre ++ [a] ≠ [] := by simp
    simp only [scan_cons]
    apply Small.add
    · apply Small.sub
      · cases hp : p a
        · exact small_zero
        · exact small_insert hN (fun j => word_cont (hf j) l)
            (fun j => word_cont (hf j) pre) (fun j => word_cont (hf j) (a :: t))
            (hshort _ _ he hne (List.cons_ne_nil _ _))
      · cases hq : q a
        · exact small_zero
        · have ht : t ≠ [] := by
            intro h
            subst t
            exact Bool.noConfusion (hq.symm.trans (hlast pre a he))
          have hv := hshort _ _ he' hn ht
          unfold words at hv
          simp only [word_append, word_one] at hv
          exact small_insert hN (fun j => word_cont (hf j) l)
            (fun j => (word_cont (hf j) pre).mul (hf j a))
            (fun j => word_cont (hf j) t) hv
    · simpa only [word_append, word_one] using ih (pre ++ [a]) he' hn

theorem vanish_scan [∀ j, NeZero (N j)] (hN : Tendsto N atTop atTop)
    (hf : ∀ j a, Continuous fun x => F j x a) (a : α) (t : List α)
    (hp : p a = true)
    (hlast : ∀ u b, a :: t = u ++ [b] → q b = false)
    (hshort : ∀ u v, a :: t = u ++ v → u ≠ [] → v ≠ [] → Vanish μ (words F u))
    (hz : ∀ j, ∫ x, scan p q (word (F j x) (a :: t)) 1 (F j x) (a :: t) ∂μ j = 0) :
    Vanish μ (words F (a :: t)) := by
  have hfull := small_of_mean_zero (μ := μ) (f :=
      fun j x => scan p q (word (F j x) (a :: t)) 1 (F j x) (a :: t))
    (by
      simp only [scan, val_one, one_mul]
      exact fun j => cin_loop (D := fun x H => dword p q (F j x) H (a :: t))
        (word_cont (hf j) _) (fun H => dword_cont p q (hf j) H _)) hz
  have ht := small_tail p q hN hf (a :: t) hshort hlast [a] t rfl (by simp)
  have hn : Small μ (fun j x => if q a then
      cut (word (F j x) (a :: t)) (F j x a) (word (F j x) t) else 0) := by
    cases hq : q a
    · exact small_zero
    · have hne : t ≠ [] := by
        intro h
        subst t
        exact Bool.noConfusion (hq.symm.trans (hlast [] a rfl))
      have hv := hshort [a] t rfl (by simp) hne
      unfold words at hv
      simp only [word_one] at hv
      exact small_insert hN (fun j => word_cont (hf j) (a :: t)) (fun j => hf j a)
        (fun j => word_cont (hf j) t) hv
  apply vanish_of_leading hN (fun j => word_cont (hf j) _)
  have h := (hfull.sub ht).add hn
  simpa only [scan_cons, hp, ↓reduceIte, one_mul, word_one, add_sub_cancel_right,
    sub_add_cancel, cut, val_one, words] using h

end Compression.LowerFive.S7
