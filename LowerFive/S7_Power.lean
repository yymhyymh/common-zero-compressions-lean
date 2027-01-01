import LowerFive.S7_Induction

/-! Single Haar powers. A constant alphabet records each of the k left variations. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {n : ℕ}

theorem val_zpow (u : U n) (k : ℤ) :
    (↑(u ^ k) : M n) = (u : M n) ^ k := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [zpow_natCast, zpow_natCast, SubmonoidClass.coe_pow]
  · rw [_root_.zpow_neg, zpow_natCast, val_inv, Matrix.zpow_neg_natCast,
      ← SubmonoidClass.coe_pow, Matrix.inv_eq_left_inv (star_val_mul _)]

lemma word_pow (u : U n) (l : List Unit) :
    word (fun _ => u) l = u ^ l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [word_cons, ih, List.length_cons, pow_succ']

lemma shorter_left {α : Type} {u v : List α} (hv : v ≠ []) :
    u.length < (u ++ v).length := by
  rw [List.length_append]
  exact Nat.lt_add_of_pos_right (List.length_pos_of_ne_nil hv)

theorem haar_nat_power (k : ℕ) (hk : k ≠ 0) :
    Vanish (fun j => μU (j + 1)) (fun _ u => u ^ k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      let F := fun (j : ℕ) (u : U (j + 1)) (_ : Unit) => u
      have hv : Vanish (fun j => μU (j + 1)) (words F (() :: List.replicate k ())) := by
        refine vanish_scan (fun _ => true) (fun _ => false) (tendsto_add_atTop_nat 1)
          (fun _ _ => continuous_id) _ _ rfl (fun _ _ _ => rfl) ?_ ?_
        · intro u v he hu hv
          have hlen := shorter_left (u := u) hv
          rw [← he, List.length_cons, List.length_replicate] at hlen
          unfold words F
          simp only [word_pow]
          exact ih _ hlen (List.length_pos_of_ne_nil hu).ne'
        · intro j
          refine scan_mean_zero _ _ _ (fun H h t u => rot H h t * u)
            (fun _ _ _ => continuous_const.mul continuous_id) (by simp)
            (fun _ _ _ => measurePreserving_mul_left _ _)
            (fun _ => continuous_id) ?_ _
          intro H h t u a
          simpa only [F, letterD, Bool.false_eq_true, ↓reduceIte, sub_zero]
            using left_deriv h u t
      unfold words F at hv
      simpa only [word_pow, List.length_cons, List.length_replicate] using hv

lemma haar_int_power (k : ℤ) (hk : k ≠ 0) :
    Vanish (fun j => μU (j + 1)) (fun _ u => u ^ k) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp only [zpow_natCast]
    exact haar_nat_power m (by rintro rfl; simp at hk)
  · unfold Vanish
    simp only [_root_.zpow_neg, zpow_natCast, tr_inv, Complex.norm_conj]
    exact haar_nat_power m (by rintro rfl; simp at hk)

theorem haarUnitary_pow_trace_tendsto (k : ℤ) (hk : k ≠ 0) :
    Tendsto (fun n : ℕ => ∫ u : unitaryGroup (Fin (n + 1)) ℂ,
      ‖trN (n + 1) ((u : Matrix _ _ ℂ) ^ k)‖ ^ 2 ∂(μU (n + 1)))
      atTop (𝓝 0) := by
  simp only [← val_zpow]
  exact haar_int_power k hk

end Compression.LowerFive.S7
