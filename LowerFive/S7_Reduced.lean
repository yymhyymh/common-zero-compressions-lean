import LowerFive.S7_Product

/-! Length induction for reduced block words, with cyclic cancellation or merging. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {d : ℕ} {α : Type} {N : ℕ → ℕ}
  {F : ∀ j, samples d (N j) → α → U (N j)}
  {both : Bool} {c : α → Fin d}

lemma rotate_word {n : ℕ} (f : α → U n) (a b : α) (m : List α) :
    τ (word f (a :: (m ++ [b]))) = τ (f b * f a * word f m) := by
  rw [word_cons, word_append, word_one, ← mul_assoc, tr_mul, ← mul_assoc]

lemma reduced_induction [∀ j, NeZero (N j)] (hN : Tendsto N atTop atTop)
    (hf : ∀ j a, Continuous fun x => F j x a)
    (he : ∀ j, Covariant both c (F j))
    (ok : α → Prop)
    (hs : ∀ a, ok a → Vanish (fun j => law d (N j)) (fun j x => F j x a))
    (hm : ∀ a b, ok a → ok b → c b = c a →
       (∀ j x, F j x b * F j x a = 1) ∨
       ∃ z, ok z ∧ c z = c a ∧ ∀ j x, F j x b * F j x a = F j x z)
    (l : List α) (hne : l ≠ []) (ho : ∀ a ∈ l, ok a)
    (hr : l.Chain' (fun a b => c a ≠ c b)) :
    Vanish (fun j => law d (N j)) (words F l) := by
  induction k : l.length using Nat.strong_induction_on generalizing l with
  | h k ih =>
    cases l with
    | nil => contradiction
    | cons a t =>
      have ha := ho a (List.mem_cons_self ..)
      rcases List.eq_nil_or_concat t with h | ⟨m, b, h⟩
      · subst t
        unfold words
        simpa only [word_one] using hs a ha
      rw [List.concat_eq_append] at h
      subst t
      by_cases hb : c b = c a
      · have hob := ho b (by simp)
        have hmid : m ≠ [] := by
          intro e
          subst m
          exact hr.rel_head hb.symm
        have hom : ∀ z ∈ m, ok z := fun z hz =>
          ho z (List.mem_cons_of_mem _ (List.mem_append_left _ hz))
        have hrm : m.Chain' (fun a b => c a ≠ c b) :=
          List.Chain'.left_of_append (l₂ := [b]) hr.tail
        have hra : (a :: m).Chain' (fun a b => c a ≠ c b) :=
          List.Chain'.left_of_append (l₂ := [b]) hr
        simp only [List.length_cons, List.length_append, List.length_singleton] at *
        rcases hm a b ha hob hb with hc | ⟨z, hz, hzc, hc⟩
        · have hi := ih m.length (by omega) m hmid hom hrm rfl
          unfold Vanish words
          simp only [rotate_word, hc, one_mul]
          exact hi
        · have hrz : (z :: m).Chain' (fun a b => c a ≠ c b) :=
            hrm.cons' fun u hu => by
              rw [hzc]
              exact hra.rel_head? hu
          have hoz : ∀ y ∈ z :: m, ok y := by
            intro y hy
            rcases List.mem_cons.mp hy with rfl | h
            · exact hz
            · exact hom y h
          have hi := ih (z :: m).length (by simp; omega) (z :: m) (by simp) hoz hrz rfl
          unfold Vanish words
          simp only [rotate_word, hc]
          exact hi
      · apply cyclic_step hN hf he a b m hb
        intro u v h hu hv
        have hlen := shorter_left (u := u) hv
        rw [← h] at hlen
        rw [h] at hr ho
        apply ih u.length (by omega) u hu _ hr.left_of_append rfl
        exact fun z hz => ho z (List.mem_append_left _ hz)

end Compression.LowerFive.S7
