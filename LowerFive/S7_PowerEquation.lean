import LowerFive.S7_Power

/-! The finite-dimensional equation for a positive power. The second trace
contributes exactly one copy of 1/n² per position, with a minus sign. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {n : ℕ} [NeZero n]

lemma commuting_cut (w A B : U n) (h : w = A * B) (hr : w = B * A) :
    cut w A B = τ A * τ B * τ w⁻¹ - ((n : ℂ)^2)⁻¹ := by
  have hb : B * w⁻¹ = A⁻¹ := by rw [h, _root_.mul_inv_rev, mul_inv_cancel_left]
  have ha : w⁻¹ * A = B⁻¹ := by rw [h, _root_.mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  rw [cut, loop_insert, mul_assoc (B * w⁻¹) _ A, hb, ha, ← _root_.mul_inv_rev, ← hr,
    mul_inv_cancel, tr_one, mul_one]

lemma scan_power (u w : U n) (i k : ℕ) (hw : w = u ^ (i + k)) :
    scan (fun _ : Unit => true) (fun _ => false) w (u ^ i)
        (fun _ => u) (List.replicate k ()) =
      (∑ m ∈ Finset.range k, τ (u ^ (i + m)) * τ (u ^ (k - m)) * τ w⁻¹) -
        (k : ℂ) / (n : ℂ)^2 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    have he : w = u ^ i * u ^ (k + 1) := by rw [← pow_add]; exact hw
    have hr : w = u ^ (k + 1) * u ^ i := by rw [pow_mul_comm]; exact he
    have ht : w = u ^ (i + 1 + k) := by rw [hw, show i + 1 + k = i + k.succ by omega]
    rw [List.replicate_succ, scan_cons]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, word_pow, List.length_cons,
      List.length_replicate, commuting_cut w _ _ he hr, ← pow_succ, ih (i + 1) ht]
    rw [Finset.sum_range_succ']
    simp only [Nat.add_zero, Nat.sub_zero, Nat.succ_sub_succ_eq_sub,
      show ∀ m, i + 1 + m = i + (m + 1) from fun _ => by omega, Nat.cast_succ]
    ring

/-- The finite-n Schwinger–Dyson equation, including the cut at m = 0. -/
theorem haar_power_equation (n k : ℕ) [NeZero n] :
    ∫ u : U n, ((∑ m ∈ Finset.range k, τ (u ^ m) * τ (u ^ (k - m)) * τ (u ^ k)⁻¹)
        - (k : ℂ) / (n : ℂ)^2) ∂μU n = 0 := by
  have hz : ∫ u : U n, scan (fun _ : Unit => true) (fun _ => false)
      (word (fun _ => u) (List.replicate k ())) 1 (fun _ => u) (List.replicate k ()) ∂μU n = 0 := by
    refine scan_mean_zero _ _ _ (fun H h t u => rot H h t * u)
      (fun _ _ _ => continuous_const.mul continuous_id) (by simp)
      (fun _ _ _ => measurePreserving_mul_left _ _) (fun _ => continuous_id) ?_ _
    intro H h t u a
    simpa only [letterD, Bool.false_eq_true, ↓reduceIte, sub_zero] using left_deriv h u t
  have e (u : U n) := scan_power u (u ^ k) 0 k (by simp)
  simp only [pow_zero, zero_add] at e
  simpa only [word_pow, List.length_replicate, e] using hz

theorem power_correction_norm (n k : ℕ) :
    ‖(k : ℂ) / (n : ℂ)^2‖ = (k : ℝ) / (n : ℝ)^2 := by
  rw [norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]

end Compression.LowerFive.S7
