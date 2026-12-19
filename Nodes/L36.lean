import Approved
import Nodes.L35
import Nodes.U05
import Nodes.U06
import Nodes.U08

/-! L36, §§9.4–9.5. All row and loss budgets use twice the ambient real trace.
The matrix entries use the complex trace normalized on the common source. -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L36
noncomputable section
open L35
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {m n N J : ℕ} {c K₁ η r b δ : ℝ}

def J₀ (K₁ η : ℝ) : ℕ := ⌊8 * K₁ ^ 2 / η⌋₊ + 1

theorem J₀_pos (K₁ η : ℝ) : 0 < J₀ K₁ η := Nat.succ_pos _

theorem J₀_width (K₁ : ℝ) (hη : 0 < η) :
    2 * K₁ ^ 2 / (J₀ K₁ η : ℝ) < η / 4 := by
  have h : 8 * K₁ ^ 2 / η < (J₀ K₁ η : ℝ) := by
    rw [J₀, Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hη] at h
  rw [div_lt_iff₀ (Nat.cast_pos.mpr (J₀_pos _ _))]
  linarith

def loss (m n N : ℕ) : ℝ :=
  2 * (n : ℝ) * (1 + (m : ℝ)) + (1 + (m : ℝ) ^ 2) * (N : ℝ)

def rBound (m n : ℕ) (c K₁ : ℝ) (N : ℕ) (η : ℝ) : ℝ :=
  (ρ m c K₁ / 2) / (loss m n N + (J₀ K₁ η : ℝ) ^ (2 * m * m))

theorem rBound_pos (n N : ℕ) (η : ℝ) (hρ : 0 < ρ m c K₁) :
    0 < rBound m n c K₁ N η := by
  have := J₀_pos K₁ η
  unfold rBound loss
  positivity

theorem budgets_of_le (hr : 0 < r) (h : r ≤ rBound m n c K₁ N η) :
    loss m n N * r ≤ ρ m c K₁ / 2 ∧
    r * (J₀ K₁ η : ℝ) ^ (2 * m * m) ≤ ρ m c K₁ / 2 := by
  have := J₀_pos K₁ η
  have hl : 0 ≤ loss m n N := by unfold loss; positivity
  rw [rBound, le_div_iff₀ (by positivity), mul_add, mul_comm r (loss _ _ _)] at h
  exact ⟨(le_add_of_nonneg_right (by positivity)).trans h,
    (le_add_of_nonneg_left (by positivity)).trans h⟩

variable {M : Type*} [CStarAlgebra M] {E P G T x e d v : M}

private theorem proj_norm (hp : Projection P) : ‖P‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := P)
  rw [hp.sa, hp.sq] at h
  nlinarith

private theorem norm_sandwich {u w : M} (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (y : M) :
    ‖u * y * w‖ ≤ ‖y‖ := by
  calc
    _ ≤ ‖u * y‖ * ‖w‖ := norm_mul_le _ _
    _ ≤ ‖u * y‖ := mul_le_of_le_one_right (norm_nonneg _) hw
    _ ≤ ‖u‖ * ‖y‖ := norm_mul_le _ _
    _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hu

theorem recompress (hg : Piece G P) (T : M) (a : ℂ) :
    ‖G * T * G - a • G‖ ≤ ‖P * T * P - a • P‖ := by
  have h := norm_sandwich (proj_norm hg.proj) (proj_norm hg.proj) (P * T * P - a • P)
  rwa [mul_sub, ← mul_assoc, ← mul_assoc, hg.right, mul_smul_comm, hg.right,
    sub_mul, mul_assoc _ P G, hg.left, smul_mul_assoc, hg.proj.sq] at h

/-! The first cell includes the left endpoint. Every later cell is open on
the left, so the cumulative indicators add exactly, even at atoms. -/
private def cell (b h : ℝ) (k : ℕ) : Set ℝ :=
  if k = 0 then Set.Icc (-b) (-b + h)
  else Set.Ioc (-b + k * h) (-b + (k + 1 : ℝ) * h)

private theorem cell_meas (b h : ℝ) (k : ℕ) : MeasurableSet (cell b h k) := by
  unfold cell
  split
  · exact measurableSet_Icc
  · exact measurableSet_Ioc

private theorem validChi (x : M) {s : Set ℝ} (hs : MeasurableSet s) :
    ValidBorel x (chi s) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

variable [WStarAlgebra M] (F : II1 M)

private theorem spectral_cells (hx : star x = x) {h : ℝ} (hh : 0 < h) (b : ℝ) (k : ℕ) :
    ∑ i ∈ Finset.range (k+1), F.spectral x (cell b h i) =
      F.spectral x (Set.Icc (-b) (-b + ((k+1 : ℕ) : ℝ) * h)) := by
  induction k with
  | zero => simp [cell]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    unfold II1.spectral II1.fc
    rw [← F.borel.sum hx (validChi x measurableSet_Icc) (validChi x (cell_meas b h (k+1)))]
    congr 1
    funext t
    have h₁ : -b ≤ -b + ((k+1 : ℕ) : ℝ) * h := le_add_of_nonneg_right (by positivity)
    have h₂ : -b + ((k+1 : ℕ) : ℝ) * h ≤ -b + (((k+1 : ℕ) : ℝ) + 1) * h := by
      linarith
    simp only [cell, Nat.succ_ne_zero, if_false, chi, Set.mem_Icc, Set.mem_Ioc,
      Nat.cast_succ] at *
    by_cases ht : t ≤ -b + (k + 1 : ℝ) * h
    · simp [ht, ht.trans h₂, not_lt.mpr ht]
    · simp [ht, lt_of_not_ge ht, h₁.trans (lt_of_not_ge ht).le]

private theorem corner_partition (hp : Projection E) (hx : star x = x) (hb : ‖x‖ ≤ b)
    (hJ : 0 < J) {h : ℝ} (hh : 0 < h) (hw : J * h = 2 * b) :
    ∑ i ∈ Finset.range J, F.fcCorner E x (chi (cell b h i)) = E := by
  have hs : ∑ i ∈ Finset.range J, F.spectral x (cell b h i) = (1 : M) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hJ.ne'
    rw [spectral_cells F hx hh, hw, show -b + 2 * b = b by ring]
    have hu : ValidBorel x (fun _ => (1 : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
    rw [II1.spectral, II1.fc, F.borel.agree hx (validChi x measurableSet_Icc) hu
      (fun t ht => by simp [chi, (abs_le.mp (ht.trans hb)).1, (abs_le.mp (ht.trans hb)).2]),
      F.borel.scalar hx, one_smul]
  unfold II1.spectral at hs
  simp only [II1.fcCorner, comp, ← Finset.sum_mul, ← Finset.mul_sum, hs, mul_one, hp.sq]

private theorem cell_error (hp : Projection E) (hc : InCorner E x) (hx : star x = x)
    {h : ℝ} (hh : 0 < h) (b : ℝ) (k : ℕ) :
    let p := F.fcCorner E x (chi (cell b h k))
    ∃ a : ℝ, ‖p * x * p - (a : ℂ) • p‖ ≤ h / 2 := by
  let a : ℝ := -b + (k + 1/2 : ℝ) * h
  let f (t : ℝ) := (t : ℂ) + -(a : ℂ)
  let s := cell b h k
  have hs : MeasurableSet s := cell_meas _ _ _
  have hv := validChi x hs
  have ht : ValidBorel x (fun t => (t : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖x‖, fun t ht => by simpa using ht⟩
  have ha : ValidBorel x (fun _ => -(a : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  have hf : ValidBorel x f := by
    refine ⟨ht.1.add ha.1, ‖x‖ + ‖-(a : ℂ)‖, fun t h' => (norm_add_le _ _).trans ?_⟩
    exact add_le_add (by simpa using h') le_rfl
  have hbd (t : ℝ) (_ : |t| ≤ ‖x‖) : ‖f t * chi s t‖ ≤ h / 2 := by
    by_cases hm : t ∈ s
    · simp only [chi, if_pos hm, mul_one, f, ← sub_eq_add_neg, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, abs_le]
      unfold a
      by_cases hk : k = 0
      · subst k
        simp [s, cell] at hm
        norm_num
        constructor <;> linarith
      · simp [s, cell, hk] at hm
        constructor <;> linarith
    · simp [chi, hm, (half_pos hh).le]
  have hnorm := F.borel.bound hx ⟨hf.1.mul hv.1, h/2, hbd⟩ hbd
  have hfc : F.fcCorner E x f = x - (a : ℂ) • E := by
    change F.fcCorner E x (fun t => (t : ℂ) + -(a : ℂ)) = _
    rw [II1.fcCorner, comp, II1.fc, F.borel.sum hx ht ha, F.borel.coord hx,
      F.borel.scalar hx, mul_add, hc.1, mul_smul_comm, mul_one, add_mul, hc.2,
      smul_mul_assoc, hp.sq, neg_smul, sub_eq_add_neg]
  let p := F.fcCorner E x (chi s)
  have hpiece : Piece p E := U05.spectral_piece F hp hc hx hs
  have hsmall : ‖F.fcCorner E x (fun t => f t * chi s t)‖ ≤ h / 2 :=
    (norm_sandwich (proj_norm hp) (proj_norm hp) _).trans hnorm
  rw [U05.fcCorner_mul F hp hc hx hf hv, hfc] at hsmall
  refine ⟨a, ?_⟩
  change ‖p * x * p - (a : ℂ) • p‖ ≤ _
  calc
    _ = ‖p * ((x - (a : ℂ) • E) * p)‖ := by
      rw [sub_mul, smul_mul_assoc, hpiece.left, mul_sub, mul_smul_comm, hpiece.proj.sq, mul_assoc]
    _ ≤ _ := (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (proj_norm hpiece.proj)).trans hsmall)

/-- One spectral cut inside the current corner, including the zero atom there. -/
theorem compress_one_sa (hp : Projection E) (ht : star T = T) (hb : 0 < b) (hn : ‖T‖ ≤ b)
    (hJ : 0 < J) (hw : 2 * b / (J : ℝ) < δ) :
    ∃ P, Piece P E ∧ F.tr E / (J : ℝ) ≤ F.tr P ∧
      ∃ a : ℝ, ‖P * T * P - (a : ℂ) • P‖ < δ := by
  let x := E * T * E
  have hc : InCorner E x := (U05.corner_iff hp).mpr ⟨T, rfl⟩
  have hx : star x = x := by simp only [x, star_mul, hp.sa, ht, mul_assoc]
  have hnb : ‖x‖ ≤ b := (norm_sandwich (proj_norm hp) (proj_norm hp) T).trans hn
  let h := 2 * b / (J : ℝ)
  have hj : 0 < (J : ℝ) := by exact_mod_cast hJ
  have hh : 0 < h := by unfold h; positivity
  let p (k : ℕ) := F.fcCorner E x (chi (cell b h k))
  have hs : ∑ k ∈ Finset.range J, p k = E :=
    corner_partition F hp hx hnb hJ hh (mul_div_cancel₀ _ hj.ne')
  have hex : ∃ k ∈ Finset.range J, F.tr E / (J : ℝ) ≤ F.tr (p k) := by
    by_contra! hn'
    have hlt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hJ.ne') hn'
    rw [← map_sum, hs, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_div_cancel₀ _ hj.ne'] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨k, _, hmass⟩ := hex
  have hk : Piece (p k) E := U05.spectral_piece F hp hc hx (cell_meas _ _ _)
  obtain ⟨a, ha⟩ := cell_error F hp hc hx hh b k
  have he : p k * x * p k = p k * T * p k := by
    rw [show x = E * T * E from rfl, ← mul_assoc, ← mul_assoc, hk.right, mul_assoc _ E, hk.left]
  refine ⟨p k, hk, hmass, a, ?_⟩
  rw [← he]
  exact ha.trans_lt ((half_lt_self hh).trans hw)

theorem compress_fin_sa {L : ℕ} (T : Fin L → M) (hp : Projection E) (hb : 0 < b)
    (ht : ∀ i, star (T i) = T i) (hn : ∀ i, ‖T i‖ ≤ b)
    (hJ : 0 < J) (hw : 2 * b / (J : ℝ) < δ) :
    ∃ G, Piece G E ∧ F.tr E / (J : ℝ) ^ L ≤ F.tr G ∧
      ∀ i, ∃ a : ℝ, ‖G * T i * G - (a : ℂ) • G‖ < δ := by
  induction L with
  | zero => exact ⟨E, ⟨hp, hp.sq, hp.sq⟩, by simp, fun i => Fin.elim0 i⟩
  | succ L ih =>
    obtain ⟨P, hP, hm, hprev⟩ := ih (fun i => T i.succ) (fun i => ht _) (fun i => hn _)
    obtain ⟨G, hG, hm', a, ha⟩ := compress_one_sa F hP.proj (ht 0) hb (hn 0) hJ hw
    refine ⟨G, hG.trans hP, ?_, ?_⟩
    · rw [pow_succ, ← div_div]
      exact (div_le_div_of_nonneg_right hm (Nat.cast_nonneg _)).trans hm'
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨a, ha⟩
      | succ i =>
        obtain ⟨a', ha'⟩ := hprev i
        exact ⟨a', (recompress hG _ _).trans_lt ha'⟩


variable {U : Fin m → M} {R_l R_r P_l P_r : M} {net : ScalarNet m c K₁}

/-- Enumerate the real and imaginary parts of each ordered pair. -/
theorem compress_gram (hp : Projection E) (hK : 0 < K₁) (hu : ∀ l, ‖U l‖ ≤ K₁)
    (hη : 0 < η) :
    ∃ G, Piece G E ∧ F.tr E / (J₀ K₁ η : ℝ) ^ (2 * m * m) ≤ F.tr G ∧
      ∀ l l', ∃ z : ℂ, ‖G * (star (U l) * U l') * G - z • G‖ < η / 2 := by
  let I := Bool × Fin m × Fin m
  let X (i : I) := star (U i.2.1) * U i.2.2
  let T (i : I) : selfAdjoint M :=
    if i.1 then imaginaryPart (X i) else realPart (X i)
  have ht (i : I) : ‖(T i : M)‖ ≤ K₁ ^ 2 := by
    have hx : ‖X i‖ ≤ K₁ ^ 2 := by
      refine (norm_mul_le _ _).trans ?_
      rw [norm_star, sq]
      exact mul_le_mul (hu _) (hu _) (norm_nonneg _) hK.le
    unfold T
    split
    · exact (imaginaryPart.norm_le _).trans hx
    · exact (realPart.norm_le _).trans hx
  let f := (Fintype.equivFin I).symm
  obtain ⟨G, hG, hm, htest⟩ := compress_fin_sa F (fun i => (T (f i) : M)) hp
    (sq_pos_of_pos hK) (fun i => (T (f i)).property) (fun i => ht (f i))
    (J₀_pos _ _) (J₀_width K₁ hη)
  have hcard : Fintype.card I = 2 * m * m := by simp [I, mul_assoc]
  rw [hcard] at hm
  refine ⟨G, hG, hm, fun l l' => ?_⟩
  have h (i : I) : ∃ a : ℝ, ‖G * (T i : M) * G - (a : ℂ) • G‖ < η / 4 := by
    simpa only [f.apply_symm_apply] using htest (f.symm i)
  let y := star (U l) * U l'
  obtain ⟨a, ha⟩ := h (false, l, l')
  obtain ⟨b, hb⟩ := h (true, l, l')
  let u := G * (realPart y : M) * G - (a : ℂ) • G
  let w := G * (imaginaryPart y : M) * G - (b : ℂ) • G
  change ‖u‖ < η / 4 at ha
  change ‖w‖ < η / 4 at hb
  refine ⟨(a : ℂ) + Complex.I * (b : ℂ), ?_⟩
  calc
    _ = ‖u + Complex.I • w‖ := by
      change ‖G * y * G - _‖ = _
      conv_lhs => rw [← realPart_add_I_smul_imaginaryPart y]
      unfold u w
      rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, add_smul, mul_smul, smul_sub]
      congr 1
      abel
    _ ≤ ‖u‖ + ‖Complex.I • w‖ := norm_add_le _ _
    _ < _ := by rw [norm_smul, Complex.norm_I, one_mul]; linarith only [ha, hb]

/-! The complex functional on the source corner. -/
variable {F}

theorem normalized_tau_norm (he : Projection e) (hr : 0 < r) (heq : 2 * F.tr e = r)
    {y : M} (hy : InCorner e y) : ‖((2 / r : ℝ) : ℂ) * F.tau y‖ ≤ ‖y‖ := by
  have htr : F.tr e = r / 2 := by linarith
  have hn := U08.n2sq_mul_left F y e
  have ne : F.n2sq e = r / 2 := by rw [II1.n2sq, he.sa, he.sq, htr]
  rw [hy.2, ne] at hn
  have hcs := F.traceCS e y
  rw [he.sa, hy.1, ne] at hcs
  have hb : ‖F.tau y‖ ≤ r / 2 * ‖y‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    exact hcs.trans ((mul_le_mul_of_nonneg_left hn (half_pos hr).le).trans_eq (by ring))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ 2 / r)]
  exact (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2 / r)).trans_eq (by field_simp; ring)

theorem normalized_tau_smul (he : Projection e) (hr : 0 < r) (heq : 2 * F.tr e = r)
    (z : ℂ) : ((2 / r : ℝ) : ℂ) * F.tau (z • e) = z := by
  have ht : F.tau e = (F.tr e : ℂ) :=
    (Complex.conj_eq_iff_re.mp ((F.star_eq e).symm.trans (congrArg F.tau he.sa))).symm
  rw [map_smul, smul_eq_mul, ht, show F.tr e = r / 2 by linarith]
  push_cast
  have hn : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  field_simp
  ring

theorem near_trace (he : Projection e) (hr : 0 < r) (heq : 2 * F.tr e = r)
    {y : M} (hy : InCorner e y) {z : ℂ} (hz : ‖y - z • e‖ < η / 2) :
    ‖y - (((2 / r : ℝ) : ℂ) * F.tau y) • e‖ < η := by
  have hc : InCorner e (y - z • e) :=
    ⟨by rw [mul_sub, hy.1, mul_smul_comm, he.sq], by rw [sub_mul, hy.2, smul_mul_assoc, he.sq]⟩
  have hn := normalized_tau_norm he hr heq hc
  rw [map_sub, mul_sub, normalized_tau_smul he hr heq] at hn
  let a := ((2 / r : ℝ) : ℂ) * F.tau y
  have hsmall : ‖(a - z) • e‖ < η / 2 := by
    rw [norm_smul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (proj_norm he)).trans_lt (hn.trans_lt hz)
  calc
    _ = ‖(y - z • e) - (a - z) • e‖ := by rw [sub_smul, sub_sub_sub_cancel_right]
    _ ≤ _ := norm_sub_le _ _
    _ < η := by linarith only [hz, hsmall]


/-! §9.4. Charge a uniform bound per operator in each of the two lists. -/
private theorem avoid_uniform (F : II1 M) {ι : Type} [Fintype ι] (hp : Projection P)
    (Y : ι → M) {b : ℝ} (hb : ∀ i, 2 * F.rk (Y i) ≤ b) :
    ∃ E, Piece E P ∧ (∀ i, Y i * E = 0) ∧
      2 * F.tr P - Fintype.card ι * b ≤ 2 * F.tr E := by
  let f := (Fintype.equivFin ι).symm
  obtain ⟨E, hE, hz, hm⟩ := U06.avoid_operators F hp (Y ∘ f)
  refine ⟨E, hE, fun i => ?_, ?_⟩
  · simpa only [Function.comp_apply, f.apply_symm_apply] using hz (f.symm i)
  have hsum : 2 * ∑ i, F.rk ((Y ∘ f) i * P) ≤ (Fintype.card ι : ℝ) * b := by
    rw [Finset.mul_sum]
    have h (i) (_ : i ∈ Finset.univ) : 2 * F.rk ((Y ∘ f) i * P) ≤ b :=
      (mul_le_mul_of_nonneg_left (F.rk_mul_left _ _) (by norm_num : (0 : ℝ) ≤ 2)).trans (hb _)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      using Finset.sum_le_sum h
  linarith only [hsum, hm]

theorem avoid_step (S : SpectralNet F R_l R_r U c K₁ net) (j : Fin net.N)
    (hl : Piece P_l R_l) (hr' : Piece P_r R_r)
    (hloss : 2 * F.tr (R_l - P_l) ≤ 2 * n * r)
    (hrloss : 2 * F.tr (R_r - P_r) ≤ 2 * n * r)
    (hr : 0 < r) (he : Projection e) (heq : 2 * F.tr e = r)
    (hbudget : loss m n net.N * r ≤ ρ m c K₁ / 2)
    {ι : Type} [Fintype ι] (v : ι → M) (hv : ∀ i, v i * e = v i)
    (hcard : Fintype.card ι ≤ net.N) :
    ∃ E, Piece E (S.slice j) ∧ Piece E P_l ∧
      (∀ l, P_r * U l * E = U l * E) ∧
      (∀ i, star (v i) * E = 0) ∧
      (∀ i l l', star (v i) * (star (U l) * U l') * E = 0) ∧
      ρ m c K₁ / 2 ≤ 2 * F.tr E := by
  let Y : Unit ⊕ Fin m → M := Sum.elim (fun _ => R_l - P_l) (fun l => (R_r - P_r) * U l)
  have hY (i) : 2 * F.rk (Y i) ≤ 2 * n * r := by
    cases i with
    | inl u =>
      change 2 * F.rk (R_l - P_l) ≤ _
      rwa [F.rk_proj (hl.compl S.left).proj]
    | inr l =>
      have h := F.rk_mul_left (R_r - P_r) (U l)
      rw [F.rk_proj (hr'.compl S.right).proj] at h
      exact (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)).trans hrloss
  obtain ⟨P, hp, hy, hmp⟩ := avoid_uniform F (S.slice_piece j).proj Y hY
  let X : Unit ⊕ (Fin m × Fin m) → M :=
    Sum.elim (fun _ => 1) (fun a => star (U a.1) * U a.2)
  let Z (i : ι × (Unit ⊕ (Fin m × Fin m))) := star (v i.1) * X i.2
  have hZ (i) : 2 * F.rk (Z i) ≤ r := by
    have h := F.rk_mul_right (v i.1) e
    rw [hv, F.rk_proj he] at h
    have h' := F.rk_mul_left (star (v i.1)) (X i.2)
    rw [F.rk_star] at h'
    exact (mul_le_mul_of_nonneg_left (h'.trans h) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq heq
  obtain ⟨E, hE, hz, hm⟩ := avoid_uniform F hp.proj Z hZ
  have hd := hE.trans hp
  have hy' (i) : Y i * E = 0 := by rw [← hE.left, ← mul_assoc, hy, zero_mul]
  have hleft : P_l * E = E := by
    have h : (R_l - P_l) * E = 0 := hy' (.inl ())
    rw [sub_mul, (hd.trans (S.slice_piece j)).left, sub_eq_zero] at h
    exact h.symm
  refine ⟨E, hd, ⟨hE.proj, ?_, hleft⟩, ?_, ?_, ?_, ?_⟩
  · simpa only [star_mul, hE.proj.sa, hl.proj.sa] using congrArg star hleft
  · intro l
    have hu : R_r * U l = U l := by
      calc
        _ = R_r * (R_r * U l * R_l) := by rw [S.support]
        _ = _ := by rw [← mul_assoc, ← mul_assoc, S.right.sq, S.support]
    have h : (R_r - P_r) * U l * E = 0 := hy' (.inr l)
    rw [sub_mul, hu, sub_mul, sub_eq_zero] at h
    exact h.symm
  · intro i
    simpa only [Z, X, Sum.elim_inl, mul_one] using hz (i, .inl ())
  · exact fun i l l' => hz (i, .inr (l,l'))
  · simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
      Nat.cast_add, Nat.cast_mul, Nat.cast_one] at hmp hm
    have hc : (Fintype.card ι : ℝ) ≤ net.N := by exact_mod_cast hcard
    have hle := mul_le_mul_of_nonneg_right hc
      (by positivity : 0 ≤ (1 + (m : ℝ) ^ 2) * r)
    unfold loss at hbudget
    linarith only [S.slice_mass j, hmp, hm, hle, hbudget]


/-- The complex matrix associated with a single column. -/
def gram (F : II1 M) (U : Fin m → M) (r : ℝ) (v : M) (l l' : Fin m) : ℂ :=
  ((2 / r : ℝ) : ℂ) * F.tau (star v * (star (U l) * U l') * v)

omit [WStarAlgebra M] in
private theorem range_fix (hv : EquivBy e d v) (hd : Piece d E) : E * v = v := by
  calc
    _ = E * (d * v) := by rw [hv.onDst]
    _ = v := by rw [← mul_assoc, hd.left, hv.onDst]

private theorem select_row (hp : Projection E) (hK : 0 < K₁) (hu : ∀ l, ‖U l‖ ≤ K₁)
    (hη : 0 < η) (he : Projection e) (hr : 0 < r) (heq : 2 * F.tr e = r)
    (hm : r * (J₀ K₁ η : ℝ) ^ (2 * m * m) ≤ 2 * F.tr E) :
    ∃ v, EquivBy e (v * star v) v ∧ Piece (v * star v) E ∧
      ∀ l l', ‖star v * (star (U l) * U l') * v - gram F U r v l l' • e‖ < η := by
  obtain ⟨G, hG, ht, hx⟩ := compress_gram F hp hK hu hη
  have hle : F.tr e ≤ F.tr G := by
    have := J₀_pos K₁ η
    apply le_trans _ ht
    rw [le_div_iff₀ (by positivity)]
    rw [← heq] at hm
    linarith only [hm]
  obtain ⟨d, hd, hdtr⟩ := F.cuts hG.proj (F.tr e) (F.traceFacts.nonneg he) hle
  obtain ⟨v, hv⟩ := F.equivOfTrace he hd.proj hdtr.symm
  refine ⟨v, by rw [hv.final]; exact hv, by rw [hv.final]; exact hd.trans hG, ?_⟩
  have hvn : ‖v‖ ≤ 1 := by
    have h := proj_norm he
    rw [← hv.initial, CStarRing.norm_star_mul_self] at h
    nlinarith
  have hve : e * star v = star v := by
    simpa only [star_mul, he.sa] using congrArg star hv.onSrc
  have hvg := range_fix hv hd
  have hgv : star v * G = star v := by
    simpa only [star_mul, hG.proj.sa] using congrArg star hvg
  intro l l'
  let X := star (U l) * U l'
  have hc : InCorner e (star v * X * v) :=
    ⟨by rw [← mul_assoc, ← mul_assoc, hve], by rw [mul_assoc, hv.onSrc]⟩
  obtain ⟨z, hz⟩ := hx l l'
  apply near_trace he hr heq hc (z := z)
  have h := norm_sandwich (show ‖star v‖ ≤ 1 by rwa [norm_star]) hvn (G * X * G - z • G)
  rw [mul_sub, ← mul_assoc, ← mul_assoc, hgv, mul_smul_comm, hgv,
    sub_mul, mul_assoc _ G v, hvg, smul_mul_assoc, hv.initial] at h
  exact h.trans_lt hz

private structure Good (S : SpectralNet F R_l R_r U c K₁ net) (P_l P_r e : M)
    (r η : ℝ) (j : Fin net.N) (v : M) : Prop where
  equiv : EquivBy e (v * star v) v
  slice : Piece (v * star v) (S.slice j)
  left : Piece (v * star v) P_l
  right : ∀ l, P_r * U l * v = U l * v
  near : ∀ l l', ‖star v * (star (U l) * U l') * v - gram F U r v l l' • e‖ < η

private def Separated (U : Fin m → M) (v w : M) : Prop :=
  star v * w = 0 ∧ ∀ l l', star v * star (U l) * U l' * w = 0

omit [WStarAlgebra M] in
private theorem Separated.symm {w : M} (h : Separated U v w) : Separated U w v := by
  constructor
  · simpa only [star_mul, star_star, star_zero] using congrArg star h.1
  · intro l l'
    simpa only [star_mul, star_star, star_zero, mul_assoc] using congrArg star (h.2 l' l)

private theorem choose_columns (S : SpectralNet F R_l R_r U c K₁ net)
    (hl : Piece P_l R_l) (hr' : Piece P_r R_r)
    (hloss : 2 * F.tr (R_l - P_l) ≤ 2 * n * r)
    (hrloss : 2 * F.tr (R_r - P_r) ≤ 2 * n * r)
    (he : Projection e) (hr : 0 < r) (heq : 2 * F.tr e = r) (hη : 0 < η)
    (ha : loss m n net.N * r ≤ ρ m c K₁ / 2)
    (hb : r * (J₀ K₁ η : ℝ) ^ (2 * m * m) ≤ ρ m c K₁ / 2)
    (s : Finset (Fin net.N)) :
    ∃ v : Fin net.N → M, (∀ j ∈ s, Good S P_l P_r e r η j (v j)) ∧
      ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Separated U (v i) (v j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert j s hj ih =>
    obtain ⟨v, hv, hsep⟩ := ih
    have hcard : Fintype.card ↥s ≤ net.N := by
      simpa using s.card_le_univ
    obtain ⟨E, hd, hlE, hrE, hz, hx, hm⟩ :=
      avoid_step S j hl hr' hloss hrloss hr he heq ha (fun i : s => v i)
        (fun i => (hv i i.property).equiv.onSrc) hcard
    obtain ⟨w, hw, hE, hwnear⟩ := select_row hd.proj S.sampling.K_pos S.sampling.bound
      hη he hr heq (hb.trans hm)
    have ew := range_fix hw hE
    have hwgood : Good S P_l P_r e r η j w := by
      refine ⟨hw, hE.trans hd, hE.trans hlE, fun l => ?_, hwnear⟩
      simpa only [mul_assoc _ E w, ew] using congrArg (· * w) (hrE l)
    have hs (i) (hi : i ∈ s) : Separated U (v i) w := by
      constructor
      · calc
          _ = star (v i) * E * w := by rw [mul_assoc, ew]
          _ = 0 := by rw [show star (v i) * E = 0 from hz ⟨i, hi⟩, zero_mul]
      · intro l l'
        have h : star (v i) * (star (U l) * U l') * E = 0 := hx ⟨i, hi⟩ l l'
        simpa only [mul_assoc, ew, zero_mul] using congrArg (· * w) h
    let u (i) := if i = j then w else v i
    have uj : u j = w := if_pos rfl
    have ui (i) (hi : i ∈ s) : u i = v i := if_neg (by rintro rfl; contradiction)
    refine ⟨u, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · rwa [uj]
      · rw [ui i hi]
        exact hv i hi
    · intro i hi k hk hik
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hk' := (Finset.mem_insert.mp hk).resolve_left (Ne.symm hik)
        rw [uj, ui k hk']
        exact (hs k hk').symm
      rcases Finset.mem_insert.mp hk with rfl | hks
      · rw [uj, ui i his]
        exact hs i his
      rw [ui i his, ui k hks]
      exact hsep i his k hks hik


/-! Scalar quadratic forms before averaging in L37. -/
theorem gram_herm (F : II1 M) (U : Fin m → M) (r : ℝ) (v : M) (l l' : Fin m) :
    star (gram F U r v l' l) = gram F U r v l l' := by
  rw [gram, gram, star_mul, ← F.star_eq, star_mul, star_mul, star_mul, star_star,
    star_star, Complex.star_def, Complex.conj_ofReal, mul_comm (F.tau _)]
  simp only [mul_assoc]

theorem gram_form (F : II1 M) (U : Fin m → M) (r : ℝ) (v : M) (γ : Fin m → ℂ) :
    (∑ l, ∑ l', star (γ l) * gram F U r v l l' * γ l') =
      ((2 / r : ℝ) : ℂ) * F.tau (star v * H U γ * v) := by
  rw [H, Usum, star_sum, Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  simp only [gram, star_smul, smul_mul_assoc, mul_smul_comm, map_smul, smul_eq_mul]
  ring

theorem gram_psd (F : II1 M) (U : Fin m → M) (hr : 0 < r) (v : M) (γ : Fin m → ℂ) :
    (∑ l, ∑ l', star (γ l) * gram F U r v l l' * γ l').im = 0 ∧
    0 ≤ (∑ l, ∑ l', star (γ l) * gram F U r v l l' * γ l').re := by
  have h : star v * H U γ * v = star (Usum U γ * v) * (Usum U γ * v) := by
    simp only [H, star_mul, mul_assoc]
  rw [gram_form, h, (U08.tau_moments F _).2, ← Complex.ofReal_mul, Complex.ofReal_im,
    Complex.ofReal_re]
  exact ⟨rfl, mul_nonneg (by positivity) (F.n2sq_nonneg _)⟩

section Order
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

private theorem tr_mono (F : II1 M) {x y : M} (h : x ≤ y) : F.tr x ≤ F.tr y := by
  have hz := F.n2sq_nonneg (CFC.sqrt (y - x))
  have sa : IsSelfAdjoint (CFC.sqrt (y - x)) := .of_nonneg CFC.sqrt_nonneg
  rw [II1.n2sq, sa, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h), map_sub] at hz
  exact sub_nonneg.mp hz

theorem gram_lower (S : SpectralNet F R_l R_r U c K₁ net) (j : Fin net.N)
    (hv : EquivBy e d v) (hd : Piece d (S.slice j))
    (hr : 0 < r) (heq : 2 * F.tr e = r)
    (γ : Fin m → ℂ) (hγ : vecNormSq γ = 1)
    (hne : vecNorm (γ - net.pt j) < netRadius m c K₁) :
    c / 4 ≤ (∑ l, ∑ l', star (γ l) * gram F U r v l l' * γ l').re := by
  have h := conjugate_le_conjugate (S.near_lower j d hd γ hγ hne) v
  have hfix : star v * d = star v := by
    simpa only [star_mul, hd.proj.sa] using congrArg star hv.onDst
  rw [mul_smul_comm, hfix, smul_mul_assoc, hv.initial, ← mul_assoc (star v) _ d,
    ← mul_assoc (star v) d, hfix, mul_assoc _ d v, hv.onDst] at h
  have htr := tr_mono F h
  rw [map_smul, smul_eq_mul] at htr
  rw [gram_form, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    ← F.tr_eq_re]
  calc
    _ = 2 / r * (c / 4 * F.tr e) := by rw [show F.tr e = r / 2 by linarith]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left htr (by positivity)
end Order


/-- L37 may use both directions of separation without an ordering on the net. -/
structure NearScalarCols (S : SpectralNet F R_l R_r U c K₁ net) (P_l P_r e : M)
    (r η : ℝ) where
  v : Fin net.N → M
  A : Fin net.N → Fin m → Fin m → ℂ
  source : ∀ j, star (v j) * v j = e
  onSrc : ∀ j, v j * e = v j
  range_piece_slice : ∀ j, Piece (v j * star (v j)) (S.slice j)
  range_piece_left : ∀ j, Piece (v j * star (v j)) P_l
  left_fix : ∀ j, P_l * v j = v j
  right_fix : ∀ j l, P_r * U l * v j = U l * v j
  ortho : ∀ i j, i ≠ j → star (v i) * v j = 0
  cross_zero : ∀ i j l l', i ≠ j → star (v i) * star (U l) * U l' * v j = 0
  A_def : ∀ j l l', A j l l' =
    ((2 / r : ℝ) : ℂ) * F.tau (star (v j) * (star (U l) * U l') * v j)
  near_scalar : ∀ j l l', ‖star (v j) * (star (U l) * U l') * v j - A j l l' • e‖ < η
  A_herm : ∀ j l l', star (A j l' l) = A j l l'
  A_psd : ∀ j (γ : Fin m → ℂ),
    (∑ l, ∑ l', star (γ l) * A j l l' * γ l').im = 0 ∧
    0 ≤ (∑ l, ∑ l', star (γ l) * A j l l' * γ l').re
  A_lower : ∀ j (γ : Fin m → ℂ), vecNormSq γ = 1 →
    vecNorm (γ - net.pt j) < netRadius m c K₁ →
    c / 4 ≤ (∑ l, ∑ l', star (γ l) * A j l l' * γ l').re

/-- §§9.4–9.5 with the avoidance and spectral budgets stated separately. -/
theorem result (S : SpectralNet F R_l R_r U c K₁ net)
    (hl : Piece P_l R_l) (hr' : Piece P_r R_r)
    (hloss : 2 * F.tr (R_l - P_l) ≤ 2 * n * r)
    (hrloss : 2 * F.tr (R_r - P_r) ≤ 2 * n * r)
    (he : Projection e) (hr : 0 < r) (heq : 2 * F.tr e = r) (hη : 0 < η)
    (ha : loss m n net.N * r ≤ ρ m c K₁ / 2)
    (hb : r * (J₀ K₁ η : ℝ) ^ (2 * m * m) ≤ ρ m c K₁ / 2) :
    Nonempty (NearScalarCols S P_l P_r e r η) := by
  obtain ⟨v, hv, hsep⟩ := choose_columns S hl hr' hloss hrloss he hr heq hη ha hb Finset.univ
  have h j := hv j (Finset.mem_univ _)
  have hs i j := hsep i (Finset.mem_univ _) j (Finset.mem_univ _)
  exact ⟨{
    v := v
    A := fun j => gram F U r (v j)
    source := fun j => (h j).equiv.initial
    onSrc := fun j => (h j).equiv.onSrc
    range_piece_slice := fun j => (h j).slice
    range_piece_left := fun j => (h j).left
    left_fix := fun j => range_fix (h j).equiv (h j).left
    right_fix := fun j => (h j).right
    ortho := fun i j hij => (hs i j hij).1
    cross_zero := fun i j l l' hij => (hs i j hij).2 l l'
    A_def := fun _ _ _ => rfl
    near_scalar := fun j => (h j).near
    A_herm := fun j => gram_herm F U r (v j)
    A_psd := fun j => gram_psd F U hr (v j)
    A_lower := fun j => gram_lower S j (h j).equiv (h j).slice hr heq
  }⟩

/-- A single sufficient threshold, fixed before choosing a layer. -/
theorem result_of_le (S : SpectralNet F R_l R_r U c K₁ net)
    (hl : Piece P_l R_l) (hr' : Piece P_r R_r)
    (hloss : 2 * F.tr (R_l - P_l) ≤ 2 * n * r)
    (hrloss : 2 * F.tr (R_r - P_r) ≤ 2 * n * r)
    (he : Projection e) (hr : 0 < r) (heq : 2 * F.tr e = r) (hη : 0 < η)
    (h : r ≤ rBound m n c K₁ net.N η) :
    Nonempty (NearScalarCols S P_l P_r e r η) :=
  result S hl hr' hloss hrloss he hr heq hη (budgets_of_le hr h).1 (budgets_of_le hr h).2

end
end Compression.Work.L36
