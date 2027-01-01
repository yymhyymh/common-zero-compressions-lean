import LowerFive.S6_Leibniz
import LowerFive.S6_Splits

/-! Induction by word length, with cyclic cancellation before applying
the Haar identity. The alphabet may have self-inverse letters. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
open MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
variable {ι : Type u} {n : ℕ}

variable {L : Type v}
open scoped Classical

abbrev Letters (ι : Type u) (L : Type v) := ∀ j : ℕ, L → Obs ι (j+j)
def words (x : Letters ι L) (w : List L) : Series ι := fun j => readWord (x j) w

variable {x : Letters ι L} {a r : L} {w : List L}

def GoodLetters (x : Letters ι L) := ∀ j b, x j b ∈ unitary (Obs ι (j+j))

theorem GoodLetters.word (hx : GoodLetters x) (w : List L) : IsUnitSeries (words x w) :=
  fun j => read_unit (hx j) w

def Shorter (x : Letters ι L) (w : List L) :=
  ∀ p t, w = p++t → p ≠ [] → t ≠ [] → Vanishes (words x p)

theorem cut_right (hx : GoodLetters x) (hs : Shorter x w)
    (he : ∀ p, w ≠ p ++ [r]) (p : List L) (b : L) (t : List L)
    (hw : w = p ++ b :: t) :
    Negligible (words x w) (fun j =>
      if b = r then insertion (readWord (x j) p * x j b) (readWord (x j) t) else 0) := by
  by_cases h : b = r
  · subst b
    have ht : t ≠ [] := by
      rintro rfl
      exact he p hw
    have h' := split_small (hx.word w) (hx.word (p++[r])) (hx.word t)
      (hs _ _ (by simpa using hw : w = (p++[r])++t) (by simp) ht)
    simpa only [words,read_append,read_cons,read_nil,mul_one,if_true] using h'
  · simp only [if_neg h]
    exact negligible_zero _

theorem sweep_tail (hx : GoodLetters x) (hs : Shorter x w)
    (he : ∀ p, w ≠ p ++ [r]) (a : L) (p t : List L) (hw : w = p++t) (hp : p ≠ []) :
    Negligible (words x w) (fun j => sweep (x j) a r (readWord (x j) p) t) := by
  induction t generalizing p with
  | nil =>
    simp only [sweep]
    exact negligible_zero _
  | cons b t ih =>
    have h₁ : Negligible (words x w) (fun j =>
        if b = a then insertion (readWord (x j) p) (x j b * readWord (x j) t) else 0) := by
      by_cases hb : b = a
      · simp only [if_pos hb]
        exact split_small (hx.word w) (hx.word p) (hx.word (b::t)) (hs _ _ hw hp (by simp))
      · simp only [if_neg hb]
        exact negligible_zero _
    have h₂ := cut_right hx hs he p b t hw
    have h₃ := ih (p++[b]) (by simpa using hw) (by simp)
    simp only [read_append,read_cons,read_nil,mul_one] at h₃
    simp only [sweep]
    exact (h₁.minus h₂).plus h₃

theorem cyclic_word (hx : GoodLetters x) (hr : ∀ j, Rotates (x j) a r)
    (t : List L) (hs : Shorter x (a::t)) (he : ∀ p, a::t ≠ p ++ [r]) :
    Vanishes (words x (a::t)) := by
  have hw : Negligible (words x (a::t)) (fun j => sweep (x j) a r 1 (a::t)) := by
    unfold Negligible words
    simp only [word_equation (hx _) (hr _)]
    exact tendsto_const_nhds
  have h₂ := cut_right hx hs he [] a t rfl
  have h₃ := sweep_tail hx hs he a [a] t rfl (by simp)
  apply initial_split (hx.word (a::t))
  unfold Negligible at *
  have hm {n : ℕ} (X : Obs ι n) (D E : Variation ι n) :
      contraction X (D - E) = contraction X D - contraction X E :=
    map_sub (contraction X) D E
  simp only [sweep,if_true,map_add,hm] at hw
  simp only [read_nil,read_cons,mul_one] at h₂ h₃
  have h := (hw.sub h₃).add h₂
  simpa only [words,read_cons,sub_zero,add_zero,one_mul,add_sub_cancel_right,
    sub_add_cancel] using h

theorem cyclic_reduce (hx : GoodLetters x) (hinv : ∀ j, x j r = star (x j a))
    (u : List L) (h : Vanishes (words x u)) : Vanishes (words x (a :: (u++[r]))) := by
  have he : ∀ j q, trn (words x (a :: (u++[r])) j q) = trn (words x u j q) := by
    intro j q
    simp only [words,read_cons,read_append,read_nil,mul_one,hinv,ContinuousMap.mul_apply,
      ContinuousMap.star_apply,trn]
    rw [Matrix.trace_mul_comm, mul_assoc, (obs_unit (hx j a) q).1, mul_one]
  unfold Vanishes MeanSquare at *
  simp only [he]
  exact h

theorem haar_words (hx : GoodLetters x) (rev : L → L)
    (hinv : ∀ j b, x j (rev b) = star (x j b))
    (hr : ∀ j b, Rotates (x j) b (rev b))
    (hfix : ∀ b, b = rev b → Vanishes (words x [b]))
    (w : List L) (hw : w ≠ []) (hc : w.Chain' (fun b c => rev b ≠ c)) :
    Vanishes (words x w) := by
  induction w using WellFounded.induction (measure List.length).wf with
  | h w ih =>
    cases w with
    | nil => exact (hw rfl).elim
    | cons a t =>
      have hs : Shorter x (a::t) := by
        intro p z he hp hz
        have hc' := he ▸ hc
        exact ih p (show p.length < (a::t).length by
          rw [he,List.length_append]
          exact Nat.lt_add_of_pos_right (List.length_pos_iff.mpr hz)) hp
          (List.Chain'.left_of_append hc')
      by_cases he : ∀ p, a::t ≠ p ++ [rev a]
      · exact cyclic_word hx (fun j => hr j a) t hs he
      push_neg at he
      obtain ⟨p,hp⟩ := he
      cases p with
      | nil =>
        have e := List.cons.inj hp
        rw [e.2]
        exact hfix a e.1
      | cons b u =>
        obtain ⟨rfl,rfl⟩ := List.cons.inj hp
        have hn : u ≠ [] := by
          rintro rfl
          exact (List.chain'_cons.mp hc).1 rfl
        have hm : ([a] ++ (u++[rev a])).Chain' (fun b c => rev b ≠ c) := hc
        apply cyclic_reduce hx (fun j => hinv j a)
        exact ih u (show u.length < (a :: (u++[rev a])).length by simp; omega) hn
          hm.right_of_append.left_of_append


end Compression.LowerFive.Ch06
