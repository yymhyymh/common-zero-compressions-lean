import Approved
import Nodes.U05
import Nodes.L34

/-! L35, §§9.1–9.3. Fix the scalar net before choosing a layer.
All masses on the half corner are twice the ambient real trace.

`python node.py check L35` checks `result` (S01). There are no pending
research inputs. `of_samplingSetup` takes the L34 setup in the positive
s₀ branch, and `scalarNet_exists` is independent of all factor data. -/
open Compression Compression.Book Compression.Library Filter
namespace Compression.Work.L35
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {m : ℕ} {c K₁ : ℝ}

def B (m : ℕ) (K₁ : ℝ) : ℝ := (m : ℝ) * K₁ ^ 2
def ρ (m : ℕ) (c K₁ : ℝ) : ℝ := c / (2 * B m K₁)
def netRadius (m : ℕ) (c K₁ : ℝ) : ℝ := c / (8 * B m K₁)

theorem B_pos (hm : 0 < m) (hK : 1 ≤ K₁) : 0 < B m K₁ := by
  unfold B
  positivity

theorem ρ_pos (hm : 0 < m) (hc : 0 < c) (hK : 1 ≤ K₁) : 0 < ρ m c K₁ :=
  div_pos hc (mul_pos (by norm_num) (B_pos hm hK))

theorem netRadius_pos (hm : 0 < m) (hc : 0 < c) (hK : 1 ≤ K₁) :
    0 < netRadius m c K₁ :=
  div_pos hc (mul_pos (by norm_num) (B_pos hm hK))

def vecNormSq (γ : Fin m → ℂ) : ℝ := ∑ l, ‖γ l‖ ^ 2
def vecNorm (γ : Fin m → ℂ) : ℝ := √(vecNormSq γ)
def UnitSphere (m : ℕ) : Set (Fin m → ℂ) := {γ | vecNormSq γ = 1}

theorem compact_unitSphere (m : ℕ) : IsCompact (UnitSphere m) := by
  have hcont : Continuous (@vecNormSq m) := by unfold vecNormSq; fun_prop
  refine (isCompact_closedBall (0 : Fin m → ℂ) 1).of_isClosed_subset
    (isClosed_eq hcont continuous_const) ?_
  intro γ hγ
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have hi : ‖γ i‖ ^ 2 ≤ vecNormSq γ :=
    Finset.single_le_sum (f := fun l => ‖γ l‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  change vecNormSq γ = 1 at hγ
  nlinarith

structure ScalarNet (m : ℕ) (c K₁ : ℝ) where
  N : ℕ
  N_pos : 0 < N
  pt : Fin N → Fin m → ℂ
  unit : ∀ j, vecNormSq (pt j) = 1
  cover : ∀ γ, vecNormSq γ = 1 → ∃ j, vecNorm (γ - pt j) < netRadius m c K₁

theorem scalarNet_exists (hm : 0 < m) (hc : 0 < c) (hK : 1 ≤ K₁) :
    Nonempty (ScalarNet m c K₁) := by
  classical
  let V (x : UnitSphere m) := {γ | vecNorm (γ - x.val) < netRadius m c K₁}
  have ho (x : UnitSphere m) : IsOpen (V x) := by
    apply isOpen_lt _ continuous_const
    unfold vecNorm vecNormSq
    fun_prop
  have hcov : UnitSphere m ⊆ ⋃ x, V x := by
    intro γ hγ
    refine Set.mem_iUnion.mpr ⟨⟨γ, hγ⟩, ?_⟩
    simpa [V, vecNorm, vecNormSq] using netRadius_pos hm hc hK
  obtain ⟨s, hs⟩ := (compact_unitSphere m).elim_finite_subcover V ho hcov
  have hit (γ : Fin m → ℂ) (hγ : vecNormSq γ = 1) : ∃ x ∈ s, γ ∈ V x := by
    obtain ⟨x, hx, hv⟩ := Set.mem_iUnion₂.mp (hs hγ)
    exact ⟨x, hx, hv⟩
  let i : Fin m := ⟨0, hm⟩
  obtain ⟨x, hx, _⟩ := hit (fun l => if l = i then 1 else 0) (by simp [vecNormSq, apply_ite])
  refine ⟨⟨s.card, Finset.card_pos.mpr ⟨x, hx⟩, fun j => (s.equivFin.symm j).val.val,
    fun j => (s.equivFin.symm j).val.property, ?_⟩⟩
  intro γ hγ
  obtain ⟨y, hy, hmem⟩ := hit γ hγ
  refine ⟨s.equivFin ⟨y, hy⟩, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hmem

variable {M : Type*} [CStarAlgebra M] {U : Fin m → M} {R_l R_r : M}
  {γ ξ : Fin m → ℂ}

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

def Usum (U : Fin m → M) (γ : Fin m → ℂ) : M := ∑ l, γ l • U l
def H (U : Fin m → M) (γ : Fin m → ℂ) : M := star (Usum U γ) * Usum U γ

theorem H_sa (U : Fin m → M) (γ : Fin m → ℂ) : star (H U γ) = H U γ :=
  IsSelfAdjoint.star_mul_self _

theorem H_nonneg (U : Fin m → M) (γ : Fin m → ℂ) : 0 ≤ H U γ :=
  star_mul_self_nonneg _

theorem H_corner (hl : Projection R_l) (hs : ∀ l, R_r * U l * R_l = U l)
    (γ : Fin m → ℂ) : InCorner R_l (H U γ) := by
  have h (l) : U l * R_l = U l := by
    calc
      _ = R_r * U l * R_l * R_l := congrArg (· * R_l) (hs l).symm
      _ = U l := by rw [mul_assoc, hl.sq, hs]
  have ht : Usum U γ * R_l = Usum U γ := by simp only [Usum, Finset.sum_mul, smul_mul_assoc, h]
  have ht' : R_l * star (Usum U γ) = star (Usum U γ) := by
    simpa only [star_mul, hl.sa] using congrArg star ht
  exact ⟨by rw [H, ← mul_assoc, ht'], by rw [H, mul_assoc, ht]⟩

theorem norm_Usum (hu : ∀ l, ‖U l‖ ≤ K₁) (γ : Fin m → ℂ) :
    ‖Usum U γ‖ ≤ √(B m K₁) * vecNorm γ := by
  calc
    _ ≤ ∑ l, ‖γ l • U l‖ := norm_sum_le _ _
    _ ≤ ∑ l, K₁ * ‖γ l‖ := Finset.sum_le_sum fun l _ => by
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hu l) (norm_nonneg _)
    _ ≤ _ := by
      simpa [B, vecNorm, vecNormSq] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
        (fun _ : Fin m => K₁) (fun l => ‖γ l‖)

theorem norm_Usum_unit (hu : ∀ l, ‖U l‖ ≤ K₁) (hγ : vecNormSq γ = 1) :
    ‖Usum U γ‖ ≤ √(B m K₁) := by simpa [vecNorm, hγ] using norm_Usum hu γ

theorem norm_H (hu : ∀ l, ‖U l‖ ≤ K₁) (hγ : vecNormSq γ = 1) :
    ‖H U γ‖ ≤ B m K₁ := by
  rw [H, CStarRing.norm_star_mul_self, ← sq]
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_Usum_unit hu hγ) 2).trans_eq
    (Real.sq_sqrt (by unfold B; positivity))

theorem H_le (hl : Projection R_l) (hs : ∀ l, R_r * U l * R_l = U l)
    (hu : ∀ l, ‖U l‖ ≤ K₁) (hγ : vecNormSq γ = 1) : H U γ ≤ B m K₁ • R_l := by
  have h := CStarAlgebra.conjugate_le_norm_smul (a := R_l) (b := H U γ) (H_sa U γ)
  have ht := H_corner hl hs γ
  rw [hl.sa, ht.1, ht.2, hl.sq] at h
  have hp := star_mul_self_nonneg R_l
  rw [hl.sa, hl.sq] at hp
  exact h.trans (smul_le_smul_of_nonneg_right (norm_H hu hγ) hp)


theorem norm_Usum_sub (hu : ∀ l, ‖U l‖ ≤ K₁) (γ ξ : Fin m → ℂ) :
    ‖Usum U γ - Usum U ξ‖ ≤ √(B m K₁) * vecNorm (γ - ξ) := by
  simpa only [Usum, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib] using norm_Usum hu (γ - ξ)

theorem norm_H_sub (hu : ∀ l, ‖U l‖ ≤ K₁) (hγ : vecNormSq γ = 1) (hξ : vecNormSq ξ = 1) :
    ‖H U γ - H U ξ‖ ≤ 2 * B m K₁ * vecNorm (γ - ξ) := by
  let x := Usum U γ
  let y := Usum U ξ
  let b := √(B m K₁)
  have hb : b ^ 2 = B m K₁ := Real.sq_sqrt (by unfold B; positivity)
  have hx : ‖x‖ ≤ b := norm_Usum_unit hu hγ
  have hy : ‖y‖ ≤ b := norm_Usum_unit hu hξ
  have hd : ‖x - y‖ ≤ b * vecNorm (γ - ξ) := norm_Usum_sub hu γ ξ
  calc
    _ = ‖star x * (x - y) + star (x - y) * y‖ := by
      change ‖star x * x - star y * y‖ = _
      rw [star_sub, mul_sub, sub_mul, sub_add_sub_cancel]
    _ ≤ ‖star x‖ * ‖x - y‖ + ‖star (x - y)‖ * ‖y‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ b * (b * vecNorm (γ - ξ)) + b * vecNorm (γ - ξ) * b := by
      rw [norm_star, norm_star]
      exact add_le_add (mul_le_mul hx hd (norm_nonneg _) (Real.sqrt_nonneg _))
        (mul_le_mul hd hy (norm_nonneg _) ((norm_nonneg _).trans hd))
    _ = _ := by rw [← hb]; ring

theorem near_norm (hm : 0 < m) (hK : 1 ≤ K₁) (hu : ∀ l, ‖U l‖ ≤ K₁)
    (hγ : vecNormSq γ = 1) (hξ : vecNormSq ξ = 1)
    (hne : vecNorm (γ - ξ) < netRadius m c K₁) :
    ‖H U γ - H U ξ‖ < c / 4 := by
  have hb := B_pos hm hK
  apply (norm_H_sub hu hγ hξ).trans_lt
  apply (mul_lt_mul_of_pos_left hne (by positivity : 0 < 2 * B m K₁)).trans_eq
  unfold netRadius
  field_simp
  ring

variable [WStarAlgebra M] {F : II1 M}

/-- The finite-index version of L30.SamplingGood. -/
structure SamplingGood (F : II1 M) (U : Fin m → M) (c K₁ : ℝ) : Prop where
  c_pos : 0 < c
  K_pos : 0 < K₁
  bound : ∀ l, ‖U l‖ ≤ K₁
  lower : ∀ γ, c * vecNormSq γ ≤ 2 * F.n2sq (Usum U γ)

theorem trace_H (hg : SamplingGood F U c K₁) (hγ : vecNormSq γ = 1) :
    c ≤ 2 * F.tr (H U γ) := by
  simpa only [hγ, mul_one, II1.n2sq, H] using hg.lower γ

def D (F : II1 M) (U : Fin m → M) (c : ℝ) (γ : Fin m → ℂ) : M :=
  F.spectral (H U γ) (Set.Ici (c / 2))

section Spectral
variable {x y z : M} {f g : ℝ → ℝ}

/-- A real function together with its value in the ambient Borel calculus. -/
private def Eval (F : II1 M) (x : M) (f : ℝ → ℝ) (y : M) : Prop :=
  ValidBorel x (fun t => (f t : ℂ)) ∧ F.borel.val x (fun t => (f t : ℂ)) = y

private theorem Eval.coord (F : II1 M) (hx : star x = x) : Eval F x (fun t => t) x :=
  ⟨⟨Complex.measurable_ofReal, ‖x‖, fun _ ht => by simpa using ht⟩, F.borel.coord hx⟩

private theorem Eval.const (F : II1 M) (hx : star x = x) (a : ℝ) :
    Eval F x (fun _ => a) (a • (1 : M)) :=
  ⟨⟨measurable_const, _, fun _ _ => le_rfl⟩, (F.borel.scalar hx _).trans (Complex.coe_smul _ _)⟩

omit [WStarAlgebra M] in
private theorem validChi (x : M) {S : Set ℝ} (hS : MeasurableSet S) :
    ValidBorel x (chi S) := by
  classical
  refine ⟨Measurable.ite hS measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

private theorem Eval.cut (F : II1 M) (x : M) (a : ℝ) :
    Eval F x (fun t => if a ≤ t then 1 else 0) (F.spectral x (Set.Ici a)) := by
  have e : (fun t => ((if a ≤ t then 1 else 0 : ℝ) : ℂ)) = chi (Set.Ici a) := by
    funext t
    by_cases ha : a ≤ t <;> simp [chi, ha]
  unfold Eval
  rw [e]
  exact ⟨validChi x measurableSet_Ici, rfl⟩

private theorem Eval.add (hf : Eval F x f y) (hg : Eval F x g z) (hx : star x = x) :
    Eval F x (fun t => f t + g t) (y + z) := by
  simp only [Eval, Complex.ofReal_add]
  obtain ⟨a, ha⟩ := hf.1.2
  obtain ⟨b, hb⟩ := hg.1.2
  exact ⟨⟨hf.1.1.add hg.1.1, a + b, fun t ht =>
    (norm_add_le _ _).trans (add_le_add (ha t ht) (hb t ht))⟩,
    (F.borel.sum hx hf.1 hg.1).trans (congrArg₂ (· + ·) hf.2 hg.2)⟩

private theorem Eval.mul (hf : Eval F x f y) (hg : Eval F x g z) (hx : star x = x) :
    Eval F x (fun t => f t * g t) (y * z) := by
  simp only [Eval, Complex.ofReal_mul]
  obtain ⟨a, ha⟩ := hf.1.2
  obtain ⟨b, hb⟩ := hg.1.2
  refine ⟨⟨hf.1.1.mul hg.1.1, a * b, fun t ht => ?_⟩,
    (F.borel.prod hx hf.1 hg.1).trans (congrArg₂ (· * ·) hf.2 hg.2)⟩
  rw [norm_mul]
  exact mul_le_mul (ha t ht) (hb t ht) (norm_nonneg _) ((norm_nonneg _).trans (ha t ht))

private theorem Eval.scale (hf : Eval F x f y) (hx : star x = x) (a : ℝ) :
    Eval F x (fun t => a * f t) (a • y) := by
  simpa only [smul_mul_assoc, one_mul] using (Eval.const F hx a).mul hf hx

private theorem Eval.mono (hf : Eval F x f y) (hg : Eval F x g z) (hx : star x = x)
    (h : ∀ t, |t| ≤ ‖x‖ → f t ≤ g t) : y ≤ z := by
  have v := hg.add (hf.scale hx (-1)) hx
  have p := F.borel.pos hx v.1 (by
    intro t ht
    simpa only [Complex.ofReal_im, Complex.ofReal_re, true_and, neg_one_mul, ← sub_eq_add_neg,
      sub_nonneg] using h t ht)
  rw [v.2, neg_one_smul, ← sub_eq_add_neg] at p
  obtain ⟨w, hw⟩ := p
  exact sub_nonneg.mp (hw.symm ▸ star_mul_self_nonneg w)

private theorem spectral_upper (F : II1 M) (hx : star x = x) {b a : ℝ}
    (hb : ‖x‖ ≤ b) (ha : 0 ≤ a) :
    x ≤ a • (1 : M) + b • F.spectral x (Set.Ici a) := by
  apply (Eval.coord F hx).mono ((Eval.const F hx a).add ((Eval.cut F x a).scale hx b) hx) hx
  intro t ht
  split
  · linarith [le_abs_self t]
  · linarith

private theorem spectral_lower (F : II1 M) (hx : star x = x) (a : ℝ) :
    a • F.spectral x (Set.Ici a) ≤ F.spectral x (Set.Ici a) * x * F.spectral x (Set.Ici a) := by
  have v := Eval.cut F x a
  apply (v.scale hx a).mono ((v.mul (Eval.coord F hx) hx).mul v hx) hx
  intro t _
  split <;> simp_all only [mul_one, one_mul, mul_zero, zero_mul, le_refl]
end Spectral


theorem slice_piece (F : II1 M) (hl : Projection R_l) (hs : ∀ l, R_r * U l * R_l = U l)
    (hc : 0 < c) (γ : Fin m → ℂ) : Piece (D F U c γ) R_l := by
  have hz : chi (Set.Ici (c / 2)) 0 = 0 := by
    simp [chi, not_le.mpr (half_pos hc)]
  have ht := H_corner hl hs γ
  rw [D, II1.spectral, F.fc_corner_zero hl ht (H_sa U γ) (validChi _ measurableSet_Ici) hz]
  exact U05.spectral_piece F hl ht (H_sa U γ) measurableSet_Ici

theorem slice_upper (hl : Projection R_l) (hs : ∀ l, R_r * U l * R_l = U l)
    (hg : SamplingGood F U c K₁) (hγ : vecNormSq γ = 1) :
    H U γ ≤ (c / 2) • R_l + B m K₁ • D F U c γ := by
  have ht := H_corner hl hs γ
  have hd := slice_piece F hl hs hg.c_pos γ
  have h : H U γ ≤ (c / 2) • (1 : M) + B m K₁ • D F U c γ :=
    spectral_upper F (H_sa U γ) (norm_H hg.bound hγ) (half_pos hg.c_pos).le
  have h' := conjugate_le_conjugate h R_l
  rwa [hl.sa, ht.1, ht.2, mul_add, add_mul, mul_smul_comm, mul_one, smul_mul_assoc,
    hl.sq, mul_smul_comm, hd.left, smul_mul_assoc, hd.right] at h'

private theorem tr_mono (F : II1 M) {x y : M} (h : x ≤ y) : F.tr x ≤ F.tr y := by
  have hz := F.n2sq_nonneg (CFC.sqrt (y - x))
  have sa : IsSelfAdjoint (CFC.sqrt (y - x)) := .of_nonneg CFC.sqrt_nonneg
  rw [II1.n2sq, sa, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h), map_sub] at hz
  exact sub_nonneg.mp hz

theorem trace_upper (hl : Projection R_l) (hRl : 2 * F.tr R_l ≤ 1)
    (hs : ∀ l, R_r * U l * R_l = U l) (hg : SamplingGood F U c K₁) (hγ : vecNormSq γ = 1) :
    2 * F.tr (H U γ) ≤ c / 2 + B m K₁ * (2 * F.tr (D F U c γ)) := by
  have h := tr_mono F (slice_upper hl hs hg hγ)
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_left hRl hg.c_pos.le]

theorem slice_mass (hm : 0 < m) (hK : 1 ≤ K₁) (hl : Projection R_l) (hRl : 2 * F.tr R_l ≤ 1)
    (hs : ∀ l, R_r * U l * R_l = U l) (hg : SamplingGood F U c K₁) (hγ : vecNormSq γ = 1) :
    ρ m c K₁ ≤ 2 * F.tr (D F U c γ) := by
  unfold ρ
  apply (div_le_iff₀ (mul_pos (by norm_num) (B_pos hm hK))).mpr
  linarith only [trace_H hg hγ, trace_upper hl hRl hs hg hγ]

theorem slice_mass_half (hm : 0 < m) (hK : 1 ≤ K₁) (hl : Projection R_l)
    (hRl : 2 * F.tr R_l ≤ 1) (hs : ∀ l, R_r * U l * R_l = U l)
    (hg : SamplingGood F U c K₁) (hγ : vecNormSq γ = 1) :
    ρ m c K₁ / 2 ≤ F.tr (D F U c γ) := by
  linarith only [slice_mass hm hK hl hRl hs hg hγ]

theorem slice_lower (F : II1 M) (U : Fin m → M) (c : ℝ) (γ : Fin m → ℂ) :
    (c / 2) • D F U c γ ≤ D F U c γ * H U γ * D F U c γ :=
  spectral_lower F (H_sa U γ) _

theorem subslice_lower {d : M} (hd : Piece d (D F U c ξ)) :
    (c / 2) • d ≤ d * H U ξ * d := by
  have h := conjugate_le_conjugate (slice_lower F U c ξ) d
  rwa [hd.proj.sa, mul_smul_comm, hd.right, smul_mul_assoc, hd.proj.sq,
    ← mul_assoc d _ (D F U c ξ), ← mul_assoc d _ (H U ξ), hd.right,
    mul_assoc _ (D F U c ξ) d, hd.left] at h

omit [WStarAlgebra M] in
theorem near_order (hu : ∀ l, ‖U l‖ ≤ K₁) (hm : 0 < m) (hK : 1 ≤ K₁)
    (hγ : vecNormSq γ = 1) (hξ : vecNormSq ξ = 1)
    (hne : vecNorm (γ - ξ) < netRadius m c K₁) :
    (-(c / 4)) • (1 : M) ≤ H U γ - H U ξ := by
  have sa : IsSelfAdjoint (H U γ - H U ξ) := by
    show star _ = _
    rw [star_sub, H_sa, H_sa]
  have h := sa.neg.le_algebraMap_norm_self
  rw [norm_neg, Algebra.algebraMap_eq_smul_one] at h
  rw [neg_smul]
  exact neg_le.mp (h.trans (smul_le_smul_of_nonneg_right
    (near_norm hm hK hu hγ hξ hne).le zero_le_one))

omit [WStarAlgebra M] in
theorem near_compress (hu : ∀ l, ‖U l‖ ≤ K₁) (hm : 0 < m) (hK : 1 ≤ K₁)
    {d : M} (hd : Projection d) (hγ : vecNormSq γ = 1) (hξ : vecNormSq ξ = 1)
    (hne : vecNorm (γ - ξ) < netRadius m c K₁) :
    (-(c / 4)) • d ≤ d * (H U γ - H U ξ) * d := by
  have h := conjugate_le_conjugate (near_order hu hm hK hγ hξ hne) d
  rwa [hd.sa, mul_smul_comm, mul_one, smul_mul_assoc, hd.sq] at h

/-- (9.2) applies to every subprojection, with no commutation hypothesis on d. -/
theorem near_lower (hm : 0 < m) (hK : 1 ≤ K₁) (hu : ∀ l, ‖U l‖ ≤ K₁)
    {d : M} (hd : Piece d (D F U c ξ)) (hγ : vecNormSq γ = 1) (hξ : vecNormSq ξ = 1)
    (hne : vecNorm (γ - ξ) < netRadius m c K₁) :
    (c / 4) • d ≤ d * H U γ * d := by
  have h := add_le_add (near_compress hu hm hK hd.proj hγ hξ hne) (subslice_lower hd)
  rwa [← add_smul, show -(c / 4) + c / 2 = c / 4 by ring, mul_sub, sub_mul,
    sub_add_cancel] at h


/-- The directions and their number are fixed by the scalar argument.
The slices need not be disjoint. -/
structure SpectralNet (F : II1 M) (R_l R_r : M) (U : Fin m → M) (c K₁ : ℝ)
    (net : ScalarNet m c K₁) : Prop where
  left : Projection R_l
  right : Projection R_r
  support : ∀ l, R_r * U l * R_l = U l
  sampling : SamplingGood F U c K₁
  mass_pos : 0 < ρ m c K₁
  slice_piece : ∀ j, Piece (D F U c (net.pt j)) R_l
  slice_mass : ∀ j, ρ m c K₁ ≤ 2 * F.tr (D F U c (net.pt j))
  slice_mass_half : ∀ j, ρ m c K₁ / 2 ≤ F.tr (D F U c (net.pt j))
  near_lower : ∀ j d, Piece d (D F U c (net.pt j)) → ∀ γ, vecNormSq γ = 1 →
    vecNorm (γ - net.pt j) < netRadius m c K₁ → (c / 4) • d ≤ d * H U γ * d
  cover : ∀ γ, vecNormSq γ = 1 → ∃ j, vecNorm (γ - net.pt j) < netRadius m c K₁

abbrev SpectralNet.slice {net : ScalarNet m c K₁} (_ : SpectralNet F R_l R_r U c K₁ net)
    (j : Fin net.N) : M := D F U c (net.pt j)

/-- The same j works for every subpiece of its slice. -/
theorem SpectralNet.cover_lower {net : ScalarNet m c K₁} (S : SpectralNet F R_l R_r U c K₁ net)
    (hγ : vecNormSq γ = 1) :
    ∃ j, ∀ d, Piece d (S.slice j) → (c / 4) • d ≤ d * H U γ * d := by
  obtain ⟨j, hj⟩ := S.cover γ hγ
  exact ⟨j, fun d hd => S.near_lower j d hd γ hγ hj⟩

theorem result (net : ScalarNet m c K₁) (hm : 0 < m) (hK : 1 ≤ K₁)
    (hl : Projection R_l) (hr : Projection R_r) (hRl : 2 * F.tr R_l ≤ 1)
    (hs : ∀ l, R_r * U l * R_l = U l) (hg : SamplingGood F U c K₁) :
    SpectralNet F R_l R_r U c K₁ net where
  left := hl
  right := hr
  support := hs
  sampling := hg
  mass_pos := ρ_pos hm hg.c_pos hK
  slice_piece j := slice_piece F hl hs hg.c_pos (net.pt j)
  slice_mass j := slice_mass hm hK hl hRl hs hg (net.unit j)
  slice_mass_half j := slice_mass_half hm hK hl hRl hs hg (net.unit j)
  near_lower j _ hd _ hγ hne := near_lower hm hK hg.bound hd hγ (net.unit j) hne
  cover := net.cover

theorem result_exists (hm : 0 < m) (hK : 1 ≤ K₁) (hl : Projection R_l)
    (hr : Projection R_r) (hRl : 2 * F.tr R_l ≤ 1) (hs : ∀ l, R_r * U l * R_l = U l)
    (hg : SamplingGood F U c K₁) :
    ∃ net : ScalarNet m c K₁, SpectralNet F R_l R_r U c K₁ net := by
  obtain ⟨net⟩ := scalarNet_exists hm hg.c_pos hK
  exact ⟨net, result net hm hK hl hr hRl hs hg⟩

section Layers
open L30 L31

def flatten {s₀ : ℕ} (V : TripleIdx s₀ → M) : Fin (25 * s₀) → M :=
  V ∘ (flattenEquiv s₀).symm

theorem sampling_flatten {s₀ : ℕ} {V : TripleIdx s₀ → M} (hg : L30.SamplingGood F V c K₁) :
    SamplingGood F (flatten V) c K₁ := by
  refine ⟨hg.1, hg.2.1, fun i => hg.2.2.1 _, fun γ => ?_⟩
  unfold vecNormSq Usum
  rw [← (flattenEquiv s₀).sum_comp (fun i => ‖γ i‖ ^ 2),
    ← (flattenEquiv s₀).sum_comp (fun i => γ i • flatten V i)]
  simp only [flatten, Function.comp_apply, Equiv.symm_apply_apply]
  exact hg.2.2.2 (γ ∘ flattenEquiv s₀)

variable {X : Fin 3 → M} {J₀ p A u : M} {cols : Fin 2 → M}
  {s : Scale F p A} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : L06.JointLimit F X p u cols} {W : Finset ℝ} {d : Layers L W}
  {O : OrientationLimits d} {tol : ℝ}
  {hX : SymInput F.tr X} {h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols A s Alg u}
  {hex : L07.ExceptionalData L W} (Z : L34.SamplingSetup hX h hex d O tol)

theorem setup_K_one : 1 ≤ Z.K₁ := by
  rw [Z.K_eq, L34.K₁]
  exact le_add_of_nonneg_right (mul_nonneg
    (mul_nonneg (L34.pb_nonneg _) (Real.sqrt_nonneg _)) (L34.pb_nonneg _))

/-- L40 can fix these points before making any choice of row mass or layer. -/
theorem setup_net_exists (hs₀ : 0 < L07.s₀ L) :
    Nonempty (ScalarNet (25 * L07.s₀ L) Z.c Z.K₁) :=
  scalarNet_exists (by positivity) Z.c_pos (setup_K_one Z)

theorem of_samplingSetup (hs₀ : 0 < L07.s₀ L)
    (net : ScalarNet (25 * L07.s₀ L) Z.c Z.K₁) :
    ∀ᶠ n in atTop, SpectralNet F ((layerData d (O.φ n)).R Z.left)
      ((layerData d (O.φ n)).R Z.right)
      (flatten ((layerData d (O.φ n)).rectangles Z.left Z.right)) Z.c Z.K₁ net := by
  filter_upwards [Z.eventually_good] with n hn
  let k := O.φ n
  let Y := layerData d k
  have rl := (L34.assembly d hX h hex k (Z.left.ori k)).rows
  have rr := (L34.assembly d hX h hex k (Z.right.ori k)).rows
  have hl : Projection (Y.R Z.left) := rl.projR
  have hr : Projection (Y.R Z.right) := rr.projR
  have hq : Piece (U35.Q F X p u cols k W (d.sel.v k)) 1 :=
    ⟨rl.projQ, mul_one _, one_mul _⟩
  have ht := F.piece_trace hq ⟨one_mul _, star_one _⟩
  rw [F.traceFacts.one] at ht
  have hRl : 2 * F.tr (Y.R Z.left) ≤ 1 := by
    have he : F.tr (Y.R Z.left) = F.tr (U35.Q F X p u cols k W (d.sel.v k)) / 2 := rl.half
    linarith only [he, ht]
  exact result net (by positivity) (setup_K_one Z) hl hr hRl
    (fun i => Y.rectangles_support Z.left Z.right hl hr ((flattenEquiv _).symm i))
    (sampling_flatten hn.1.sampling)

end Layers

/-! §9.2. In the tensor basis w is √2 times the diagonal unit vector. -/
namespace Example
open Matrix
open scoped ComplexOrder
abbrev Idx := Fin 2 × Fin 2
def w (i : Idx) : ℂ := if i.1 = i.2 then 1 else 0
def Q : Matrix Idx Idx ℂ := 1 - (1 / 2 : ℂ) • vecMulVec w w
def tensor (a b : Fin 2 → ℂ) (i : Idx) := a i.1 * b i.2

private theorem action (x : Idx → ℂ) : Q *ᵥ x = x - ((w ⬝ᵥ x) / 2) • w := by
  rw [Q, sub_mulVec, one_mulVec, smul_mulVec_assoc]
  congr 1
  funext i
  simp only [Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, vecMulVec_apply,
    mul_assoc, ← Finset.mul_sum]
  ring

theorem kernel : w ≠ 0 ∧ Q *ᵥ w = 0 := by
  have he : w ⬝ᵥ w = 2 := by norm_num [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, w]
  refine ⟨fun h => ?_, by rw [action, he, div_self (by norm_num : (2 : ℂ) ≠ 0), one_smul, sub_self]⟩
  simp [h] at he

theorem proj : Projection Q := by
  constructor
  · apply ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, action (Pi.single i 1), mulVec_sub, mulVec_smul, kernel.2,
      smul_zero, sub_zero, ← action]
  · rw [Q, star_sub, star_one, star_smul]
    have e : star (vecMulVec w w) = vecMulVec w w := by
      ext i j
      by_cases hi : i.1 = i.2 <;> by_cases hj : j.1 = j.2 <;>
        simp [star_eq_conjTranspose, vecMulVec_apply, w, hi, hj]
    simp [e]

private theorem unit_tensor {a b : Fin 2 → ℂ} (ha : vecNormSq a = 1) (hb : vecNormSq b = 1) :
    star (tensor a b) ⬝ᵥ tensor a b = 1 := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul',
    Fintype.sum_prod_type, tensor, norm_mul, Complex.ofReal_mul, mul_pow,
    ← Finset.mul_sum, ← Finset.sum_mul, ← Complex.ofReal_pow, ← Complex.ofReal_sum]
  change (vecNormSq a : ℂ) * (vecNormSq b : ℂ) = 1
  rw [ha, hb, Complex.ofReal_one, mul_one]

/-- Q is a positive projection with nontrivial kernel but tests uniformly
positive on all unit simple tensors. -/
theorem counterexample : Q.PosSemidef ∧ ¬ Q.PosDef ∧
    ∀ a b, vecNormSq a = 1 → vecNormSq b = 1 →
      1 / 2 ≤ (star (tensor a b) ⬝ᵥ (Q *ᵥ tensor a b)).re := by
  refine ⟨?_, ?_, ?_⟩
  · have h := posSemidef_conjTranspose_mul_self Q
    rwa [← star_eq_conjTranspose, proj.sa, proj.sq] at h
  · intro h
    have hn := h.2 w kernel.1
    simp [kernel.2] at hn
  intro a b ha hb
  have h : ‖w ⬝ᵥ tensor a b‖ ≤ 1 := by
    have e : w ⬝ᵥ tensor a b = ∑ i, a i * b i := by
      simp [dotProduct, Fintype.sum_prod_type, w, tensor, ite_mul]
    rw [e]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul]
    unfold vecNormSq at ha hb
    simpa only [ha, hb, Real.sqrt_one, mul_one] using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
      (fun i => ‖a i‖) (fun i => ‖b i‖)
  have hw : star w = w := by funext i; simp [w]
  rw [action, dotProduct_sub, unit_tensor ha hb, dotProduct_smul, smul_eq_mul,
    star_dotProduct, hw, div_mul_eq_mul_div, mul_comm _ (star _), Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow]
  norm_num
  rw [← Complex.ofReal_pow, Complex.ofReal_re]
  nlinarith [norm_nonneg (w ⬝ᵥ tensor a b)]
end Example

end
end Compression.Work.L35

