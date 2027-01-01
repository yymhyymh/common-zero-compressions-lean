import Approved
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Matrix.Block

noncomputable section
namespace Compression.LowerFive.FourOrMore
open Compression Compression.Book Compression.Library Matrix Finset
open scoped Matrix
universe u
set_option autoImplicit false

/-! # Exact block counts and the four-input obstruction

The finite matrices, their Fourier projections and the embedding are constructed
together. Only the lower bounds use projections outside the matrix algebra.
-/

variable {M : Type u} [CStarAlgebra M] {m n k : ℕ}

def SymTuple (tr : M →ₗ[ℝ] ℝ) {m : ℕ} (A : Fin m → M) : Prop :=
  ∀ i, star (A i) = A i ∧ A i * A i = 1 ∧ tr (A i) = 0

def HalfTuple (tr : M →ₗ[ℝ] ℝ) {m : ℕ} (P : Fin m → M) : Prop :=
  ∀ i, Projection (P i) ∧ tr (P i) = 1 / 2

def CommonNull {m : ℕ} (A : Fin m → M) (e : M) : Prop :=
  Projection e ∧ ∀ i, comp e (A i) = 0

def ZeroRow {m n : ℕ} (A : Fin m → M) (E : Fin n → M) : Prop :=
  Partition (1 : M) E ∧ ∀ j i, comp (E j) (A i) = 0

def EqualZeroRow (tr : M →ₗ[ℝ] ℝ) {m n : ℕ} (A : Fin m → M) (E : Fin n → M) : Prop :=
  ZeroRow A E ∧ ∀ j, tr (E j) = 1 / (n : ℝ)

def HalfRow {m n : ℕ} (P : Fin m → M) (E : Fin n → M) : Prop :=
  Partition (1 : M) E ∧ ∀ j i, comp (E j) (P i) = (1 / 2 : ℝ) • E j

private abbrev Mat (ι : Type) := Matrix ι ι ℂ
private abbrev Sq (k : ℕ) := Mat (Fin k)

section Embedding

variable [WStarAlgebra M] (F : II1 M)

/-- Cut off one prescribed trace at a time, exhausting the last remainder by faithfulness. -/
private theorem splitTrace {p : M} (hp : Projection p) (t : ℝ) (ht : 0 ≤ t)
    (n : ℕ) (h : F.tr p = n * t) :
    ∃ E : Fin n → M, Partition p E ∧ ∀ j, F.tr (E j) = t := by
  induction n generalizing p with
  | zero =>
    have h0 := F.proj_zero hp (by simpa using h)
    exact ⟨Fin.elim0, ⟨fun i => i.elim0, fun i => i.elim0, by simp [h0]⟩, fun i => i.elim0⟩
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul] at h
    obtain ⟨q, hq, tq⟩ := F.cuts hp t ht (by rw [h]; exact le_add_of_nonneg_left (by positivity))
    obtain ⟨E, hE, tE⟩ := ih (hq.compl hp).proj (by rw [map_sub, tq, h, add_sub_cancel_right])
    have z (i) : q * E i = 0 := by
      rw [← hE.left i, ← mul_assoc, mul_sub, hq.right, hq.proj.sq, sub_self, zero_mul]
    refine ⟨Fin.cons q E, ⟨?_, ?_, by simp [Fin.sum_univ_succ, hE.tot]⟩, ?_⟩
    · intro i
      cases i using Fin.cases <;> simp [hq.proj, hE.proj]
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases <;>
        simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_inj] <;> intro hij
      · exact (hij rfl).elim
      · exact z _
      · exact rev_prod hq.proj (hE.proj _) (z _)
      · exact hE.sep _ _ (fun e => hij (congrArg Fin.succ e))
    · intro i
      cases i using Fin.cases <;> simp [tq, tE]

variable (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- A unital copy of the full matrix algebra, with its normalized complex trace. -/
theorem matrixEmbedding :
    ∃ φ : Matrix ι ι ℂ →⋆ₐ[ℂ] M, Function.Injective φ ∧
      ∀ X, F.tau (φ X) = X.trace / Fintype.card ι := by
  let d := Fintype.card ι
  have hd : 0 < d := Fintype.card_pos
  have hd' : (d : ℝ) ≠ 0 := by positivity
  have oneP : Projection (1 : M) := ⟨one_mul _, star_one _⟩
  obtain ⟨E, hE, tE⟩ := splitTrace F oneP (1 / d) (by positivity) d
    (by rw [F.traceFacts.one]; field_simp)
  let σ := Fintype.equivFin ι
  let p := E (σ (Classical.arbitrary ι))
  have hp : Projection p := hE.proj _
  have tp : F.tr p = 1 / d := tE _
  have np : p ≠ 0 := by
    intro he
    rw [he, map_zero] at tp
    exact (by positivity : 0 < (1 : ℝ) / d).ne tp
  choose v hv using fun i : ι => F.equivOfTrace hp (hE.proj (σ i)) (tp.trans (tE _).symm)
  have gram (i j : ι) : star (v i) * v j = if i = j then p else 0 := by
    split
    · subst j; exact (hv i).initial
    · rename_i hij
      have a : star (v i) * E (σ i) = star (v i) := by
        simpa only [StarMul.star_mul, (hE.proj _).sa] using congrArg star (hv i).onDst
      rw [← a, ← (hv j).onDst, mul_assoc, ← mul_assoc (E (σ i)),
        hE.sep _ _ (σ.injective.ne hij), zero_mul, mul_zero]
  let U (i j : ι) := v i * star (v j)
  have prod (i j a b : ι) : U i j * U a b = if j = a then U i b else 0 := by
    unfold U
    rw [← mul_assoc, mul_assoc (v i), gram]
    split <;> simp [(hv i).onSrc]
  let f (X : Mat ι) := ∑ i, ∑ j, X i j • U i j
  have f1 : f 1 = 1 := by
    simp only [f, one_apply, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, if_true,
      U, fun i => (hv i).final]
    exact (σ.sum_comp E).trans hE.tot
  have fmul (X Y : Mat ι) : f (X * Y) = f X * f Y := by
    simp only [f, Matrix.mul_apply, Finset.sum_smul, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_assoc, mul_smul_comm, prod, smul_ite, smul_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [← ite_sum_zero, sum_ite_eq, mem_univ, if_true, smul_smul, mul_comm (Y _ _)]
  let φ : Mat ι →⋆ₐ[ℂ] M :=
    { toFun := f
      map_zero' := by simp [f]
      map_add' := by intros; simp [f, add_smul, Finset.sum_add_distrib]
      map_one' := f1
      map_mul' := fmul
      commutes' := by
        intro c
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← f1]
        simp [f, smul_smul, Finset.smul_sum]
      map_star' := by
        intro X
        simp only [f, star_eq_conjTranspose, conjTranspose_apply, star_sum, star_smul,
          U, StarMul.star_mul, star_star]
        rw [Finset.sum_comm] }
  have entry (X : Mat ι) (i j : ι) : star (v i) * φ X * v j = X i j • p := by
    change star (v i) * f X * v j = _
    have aux (a b : ι) : star (v i) * U a b * v j =
        if i = a then (if b = j then p else 0) else 0 := by
      unfold U
      rw [← mul_assoc, gram, mul_assoc, gram]
      split <;> split <;> simp [hp.sq]
    simp only [f, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, aux,
      smul_ite, smul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, if_true, sum_ite_eq]
  refine ⟨φ, fun X Y h => Matrix.ext fun i j => smul_left_injective ℂ np
    (by dsimp only; rw [← entry, ← entry, h]), fun X => ?_⟩
  have taup : F.tau p = 1 / (d : ℂ) := by
    have self := F.star_eq p
    rw [hp.sa, Complex.star_def] at self
    have im := congrArg Complex.im self
    rw [Complex.conj_im] at im
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_div, ← tp,
      F.tr_eq_re]
    exact Complex.ext rfl (by rw [Complex.ofReal_im]; linarith)
  have tauU (i j : ι) : F.tau (U i j) = if j = i then 1 / (d : ℂ) else 0 := by
    unfold U
    rw [F.cyclic, gram]
    split <;> simp [taup]
  change F.tau (f X) = X.trace / (d : ℂ)
  simp only [f, map_sum, map_smul, tauU, smul_eq_mul, mul_ite, mul_zero,
    sum_ite_eq', mem_univ, if_true, Matrix.trace, diag_apply, ← Finset.sum_mul]
  ring

end Embedding

section Fourier

variable [NeZero k]

private def root (k : ℕ) := Complex.exp (2 * Real.pi * Complex.I / k)
private def χ (i : Fin k) := root k ^ i.val

private theorem primitive (k : ℕ) [NeZero k] : IsPrimitiveRoot (root k) k :=
  Complex.isPrimitiveRoot_exp k (NeZero.ne _)

private theorem chi_zero : χ (0 : Fin k) = 1 := by simp [χ]

private theorem chi_add (a b : Fin k) : χ (a + b) = χ a * χ b := by
  unfold χ
  rw [Fin.val_add, ← pow_add]
  exact (congrArg (fun n => root k ^ ((a.val + b.val) % n)) (primitive k).eq_orderOf).trans
    (pow_mod_orderOf _ _)

private theorem chi_star (a : Fin k) : star (χ a) = χ (-a) := by
  have h : χ a * star (χ a) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, χ, norm_pow,
      (primitive k).norm'_eq_one (NeZero.ne _), one_pow, one_pow, Complex.ofReal_one]
  have g : χ a * χ (-a) = 1 := by rw [← chi_add, add_neg_cancel, chi_zero]
  exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one g) (h.trans g.symm)

private theorem chi_sum (a : Fin k) :
    ∑ i : Fin k, χ (a * i) = if a = 0 then (k : ℂ) else 0 := by
  by_cases ha : a = 0
  · simp [ha, chi_zero]
  have hχ : χ a ≠ 1 := fun h => ha (Fin.ext ((primitive k).pow_inj a.isLt
    (0 : Fin k).isLt (h.trans chi_zero.symm)))
  have h := Equiv.sum_comp (Equiv.addRight (1 : Fin k)) (fun i => χ (a * i))
  change (∑ i, χ (a * (i + 1))) = _ at h
  simp only [mul_add, mul_one, chi_add, ← Finset.sum_mul] at h
  rw [if_neg ha]
  exact (mul_eq_zero.mp (by rw [mul_sub, h, mul_one, sub_self] :
    (∑ i, χ (a * i)) * (χ a - 1) = 0)).resolve_right (sub_ne_zero.mpr hχ)

/-- Projection onto the Fourier vector with frequency j. -/
private def fourier (j : Fin k) : Sq k :=
  Matrix.of fun a b => χ (j * (a - b)) / k

private theorem fourier_sa (j : Fin k) : (fourier j)ᴴ = fourier j := by
  apply Matrix.ext
  intro a b
  simp only [fourier, conjTranspose_apply, of_apply, star_div₀, star_natCast, chi_star,
    ← mul_neg, neg_sub]

private theorem fourier_trace (j : Fin k) : (fourier j).trace = 1 := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  simp [Matrix.trace, fourier, chi_zero, nsmul_eq_mul, hk]

private theorem fourier_mul (i j : Fin k) :
    fourier i * fourier j = if i = j then fourier i else 0 := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  apply Matrix.ext
  intro a b
  have eq (x : Fin k) :
      fourier i a x * fourier j x b =
        (χ (i * a - j * b) / (k * (k : ℂ))) * χ ((j - i) * x) := by
    simp only [fourier, of_apply]
    rw [div_mul_div_comm, div_mul_eq_mul_div, ← chi_add, ← chi_add,
      show i * (a - x) + j * (x - b) = i * a - j * b + (j - i) * x by ring]
  rw [Matrix.mul_apply]
  simp only [eq, ← Finset.mul_sum, chi_sum, sub_eq_zero]
  by_cases h : i = j
  · subst j
    simp only [if_true, fourier, of_apply, mul_sub]
    field_simp
    ring
  · simp [h, Ne.symm h]

private theorem fourier_partition (k : ℕ) [NeZero k] :
    Partition (1 : Sq k) fourier := by
  have hk : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
  refine ⟨fun j => ⟨by rw [fourier_mul, if_pos rfl], fourier_sa j⟩,
    fun i j h => by rw [fourier_mul, if_neg h], ?_⟩
  apply Matrix.ext
  intro a b
  simp only [Matrix.sum_apply, fourier, of_apply, ← Finset.sum_div, Matrix.one_apply]
  simp_rw [mul_comm _ (a - b)]
  simp only [chi_sum, sub_eq_zero]
  split <;> simp [hk]

private theorem fourier_kill (j : Fin k) (d : Fin k → ℂ) (hd : ∑ i, d i = 0) :
    fourier j * diagonal d * fourier j = 0 := by
  apply Matrix.ext
  intro a b
  have eq (x : Fin k) :
      (fourier j * diagonal d) a x * fourier j x b =
        χ (j * (a - b)) / (k * (k : ℂ)) * d x := by
    rw [Matrix.mul_diagonal, mul_right_comm]
    simp only [fourier, of_apply, div_mul_div_comm, ← chi_add, ← mul_add, sub_add_sub_cancel]
  rw [Matrix.mul_apply]
  simp only [eq, ← Finset.mul_sum, hd, mul_zero, Matrix.zero_apply]

end Fourier

section Coefficients

private def ramp (i : Fin k) : ℝ := ((k : ℝ) - 1 - 2 * i.val) / (2 * k)

private theorem ramp_rev (i : Fin k) : ramp i.rev = -ramp i := by
  unfold ramp
  rw [Fin.val_rev, Nat.cast_sub (by omega)]
  push_cast
  ring

private theorem odd_sum (f : Fin k → ℝ) (h : ∀ i, f i.rev = -f i) : ∑ i, f i = 0 := by
  have e := Equiv.sum_comp (Fin.revPerm (n := k)) f
  simp only [Fin.revPerm_apply, h, Finset.sum_neg_distrib] at e
  linarith

private theorem ramp_bound (i : Fin k) : (ramp i) ^ 2 ≤ (1/2 : ℝ) ^ 2 := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast (show 0 < k by have := i.isLt; omega)
  have hi : (i.val : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
  have h0 : 0 ≤ (i.val : ℝ) := by positivity
  have lo : -(1/2 : ℝ) ≤ ramp i := (le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
    (by linarith)
  have hi' : ramp i ≤ 1/2 := (div_le_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mpr
    (by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hi') (sub_nonneg.mpr lo)]

variable [NeZero k]

/-- The real part is constant off the middle index. For odd k the other k-1
entries share the cancellation of the middle entry equally. -/
private def phaseRe (i : Fin k) : ℝ :=
  if k % 2 = 1 then
    ((if i = (⟨k/2, by have := NeZero.ne k; omega⟩ : Fin k) then (k : ℝ) else 0) - 1) / (k - 1 : ℝ)
  else 0

private theorem phaseRe_sum (k : ℕ) [NeZero k] : ∑ i : Fin k, phaseRe i = 0 := by
  unfold phaseRe
  split_ifs with h
  · rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp
  · simp

private theorem phaseRe_rev (i : Fin k) : phaseRe i.rev = phaseRe i := by
  have h := Fin.val_rev i
  simp only [phaseRe, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

private theorem phaseRe_middle (hk : 2 ≤ k) (i : Fin k) (h : i.rev = i) :
    phaseRe i = 1 := by
  have hh := Fin.val_rev i
  rw [h] at hh
  have h1 : 1 < (k : ℝ) := by exact_mod_cast hk
  simp only [phaseRe, Fin.ext_iff, if_pos (show k % 2 = 1 by omega),
    if_pos (show i.val = k/2 by omega), div_self (sub_ne_zero.mpr h1.ne')]

private theorem radicand (hk : 2 ≤ k) (i : Fin k) :
    0 ≤ 1 - (ramp i)^2 - (phaseRe i)^2 := by
  by_cases h : i.rev = i
  · have e := ramp_rev i
    rw [h] at e
    rw [phaseRe_middle hk i h, show ramp i = 0 by linarith]
    norm_num
  have b : -(1/2 : ℝ) ≤ phaseRe i ∧ phaseRe i ≤ 0 := by
    have hh := Fin.val_rev i
    simp only [Fin.ext_iff] at h
    simp only [phaseRe, Fin.ext_iff]
    split
    · rename_i ho
      have h3 : (3 : ℝ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
      have hp : 0 < (k : ℝ) - 1 := by linarith
      rw [if_neg (show i.val ≠ k/2 by omega), le_div_iff₀ hp, div_le_iff₀ hp]
      constructor <;> linarith
    · norm_num
  nlinarith [ramp_bound i, b.1, b.2]

private def phaseIm (i : Fin k) : ℝ :=
  let t := Real.sqrt (1 - (ramp i)^2 - (phaseRe i)^2)
  if i < i.rev then t else -t

private theorem phaseIm_rev (hk : 2 ≤ k) (i : Fin k) : phaseIm i.rev = -phaseIm i := by
  by_cases h : i.rev = i
  · have e := ramp_rev i
    rw [h] at e
    rw [h]
    norm_num [phaseIm, phaseRe_middle hk i h, show ramp i = 0 by linarith]
  simp only [phaseIm, Fin.rev_rev, ramp_rev, neg_sq, phaseRe_rev]
  rcases lt_or_gt_of_ne h with h' | h' <;> simp [h', not_lt.mpr h'.le]

private def phase (i : Fin k) : ℂ := ⟨phaseRe i, phaseIm i⟩

private theorem phase_sum (hk : 2 ≤ k) : ∑ i : Fin k, phase i = 0 := by
  apply Complex.ext
  · change Complex.reLm (∑ i : Fin k, phase i) = 0
    rw [map_sum]
    exact phaseRe_sum k
  · change Complex.imLm (∑ i : Fin k, phase i) = 0
    rw [map_sum]
    exact odd_sum phaseIm (phaseIm_rev hk)

private theorem phase_sq (hk : 2 ≤ k) (i : Fin k) :
    (ramp i : ℂ) * ramp i + phase i * star (phase i) = 1 := by
  have him : (phaseIm i)^2 = 1 - (ramp i)^2 - (phaseRe i)^2 := by
    unfold phaseIm
    dsimp only
    split <;> simp only [neg_sq, Real.sq_sqrt (radicand hk i)]
  rw [Complex.star_def, Complex.mul_conj, ← Complex.ofReal_mul, ← Complex.ofReal_add,
    Complex.normSq_apply, ← Complex.ofReal_one]
  apply congrArg Complex.ofReal
  change ramp i * ramp i + (phaseRe i * phaseRe i + phaseIm i * phaseIm i) = 1
  linarith

private def point (i : Fin k) : ℂ := if i = 0 then 1 else 0

/-- The cyclic first difference (3.1). -/
private theorem ramp_diff (hk : 2 ≤ k) (i : Fin k) :
    (ramp i : ℂ) - ramp (i - 1) = point i - 1 / (k : ℂ) := by
  have hk' : (k : ℝ) ≠ 0 := by positivity
  have h : ramp i - ramp (i - 1) = (if i = 0 then 1 else 0) - 1 / (k : ℝ) := by
    unfold ramp
    by_cases hi : i = 0
    · subst i
      have hv : ((0 - 1 : Fin k)).val = k - 1 := by
        simp only [Fin.sub_def, Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (show 1 < k by omega),
          add_zero, Nat.mod_eq_of_lt (show k - 1 < k by omega)]
      rw [hv, Fin.val_zero, if_pos rfl, Nat.cast_sub (by omega)]
      push_cast
      field_simp
      ring
    · have h0 : 1 ≤ i.val := by simp only [Fin.ext_iff, Fin.val_zero] at hi; omega
      rw [Fin.val_sub_one_of_ne_zero hi, Nat.cast_sub h0, if_neg hi]
      push_cast
      field_simp
      ring
  simpa [point, apply_ite Complex.ofReal] using congrArg Complex.ofReal h

end Coefficients

section Blocks

private abbrev Twin (k : ℕ) := Mat (Fin k ⊕ Fin k)

private def dup (D : Sq k) : Twin k := fromBlocks D 0 0 D

private theorem dup_mul (D T : Sq k) : dup D * dup T = dup (D * T) := by
  simp [dup, fromBlocks_multiply]

private theorem dup_proj {D : Sq k} (h : Projection D) : Projection (dup D) := by
  refine ⟨by rw [dup_mul, h.sq], ?_⟩
  change (dup D)ᴴ = dup D
  simp [dup, fromBlocks_conjTranspose, show Dᴴ = D from h.sa]

private theorem dup_trace (D : Sq k) : (dup D).trace = D.trace + D.trace := by
  simp only [Matrix.trace, Fintype.sum_sum_type, diag_apply, dup, fromBlocks_apply₁₁,
    fromBlocks_apply₂₂]

private theorem dup_partition {E : Fin n → Sq k} (h : Partition 1 E) :
    Partition 1 (fun j => dup (E j)) := by
  refine ⟨fun j => dup_proj (h.proj j), fun i j hij => ?_, ?_⟩
  · rw [dup_mul, h.sep i j hij, dup, fromBlocks_zero]
  · have entry (i j) := congrArg (fun A : Sq k => A i j) h.tot
    simp only [Matrix.sum_apply, Matrix.one_apply] at entry
    apply Matrix.ext
    intro a b
    cases a <;> cases b <;> simp [Matrix.sum_apply, dup, entry, Matrix.one_apply]

variable [NeZero k]

/-- The upper right block KL S* as a weighted cyclic shift. -/
private def W (k : ℕ) [NeZero k] : Sq k :=
  Matrix.of fun i j => if i + 1 = j then phase i else 0

private theorem W_mul (X : Sq k) (a b : Fin k) :
    (W k * X) a b = phase a * X (a + 1) b := by
  simp [Matrix.mul_apply, W, ite_mul]

private theorem adjW_mul (X : Sq k) (a b : Fin k) :
    ((W k)ᴴ * X) a b = star (phase (a - 1)) * X (a - 1) b := by
  simp [Matrix.mul_apply, W, ← eq_sub_iff_add_eq, apply_ite (starRingEnd ℂ), ite_mul]

private theorem W_kill (hk : 2 ≤ k) (j : Fin k) :
    fourier j * W k * fourier j = 0 := by
  have e : W k * fourier j = χ j • (diagonal phase * fourier j) := by
    apply Matrix.ext
    intro a b
    rw [W_mul, Matrix.smul_apply, Matrix.diagonal_mul, smul_eq_mul]
    simp only [fourier, of_apply, show j * (a + 1 - b) = j + j * (a - b) by ring, chi_add]
    ring
  rw [mul_assoc, e, mul_smul_comm, ← mul_assoc, fourier_kill j phase (phase_sum hk), smul_zero]

private def R (k : ℕ) : Sq k := diagonal fun i => (ramp i : ℂ)
private def T (k : ℕ) [NeZero k] : Sq k := diagonal fun i => (ramp (i - 1) : ℂ)

private theorem W_rules (hk : 2 ≤ k) :
    R k * R k + W k * (W k)ᴴ = 1 ∧
    (W k)ᴴ * W k + T k * T k = 1 ∧ R k * W k = W k * T k := by
  refine ⟨?_, ?_, ?_⟩ <;> apply Matrix.ext <;> intro i j
  · rw [Matrix.add_apply, R, diagonal_mul_diagonal, W_mul]
    by_cases h : i = j
    · subst j
      simpa [W, Matrix.one_apply] using phase_sq hk i
    · simp [W, diagonal_apply, Matrix.one_apply, h, Ne.symm h]
  · rw [Matrix.add_apply, T, diagonal_mul_diagonal, adjW_mul]
    by_cases h : i = j
    · subst j
      simpa [W, Matrix.one_apply, add_comm, mul_comm] using phase_sq hk (i - 1)
    · simp [W, diagonal_apply, Matrix.one_apply, h]
  · rw [R, T, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h : i + 1 = j
    · subst j; simp [W, mul_comm]
    · simp [W, h]

private def Good (A : Twin k) : Prop :=
  Aᴴ = A ∧ A * A = 1 ∧ ∀ j : Fin k, dup (fourier j) * A * dup (fourier j) = 0

/-- Simultaneously verify a symmetry and its conjugate by the block flip. -/
private theorem good_pair {D Q Y : Sq k}
    (d : Dᴴ = D) (q : Qᴴ = Q)
    (u : D * D + Y * Yᴴ = 1) (v : Yᴴ * Y + Q * Q = 1) (w : D * Y = Y * Q)
    (zd : ∀ j, fourier j * D * fourier j = 0)
    (zq : ∀ j, fourier j * Q * fourier j = 0)
    (zy : ∀ j, fourier j * Y * fourier j = 0) :
    Good (fromBlocks D Y Yᴴ (-Q)) ∧ Good (fromBlocks (-Q) Yᴴ Y D) := by
  have w' : Yᴴ * D = Q * Yᴴ := by
    simpa [conjTranspose_mul, d, q] using congrArg Matrix.conjTranspose w
  have zy' (j : Fin k) : fourier j * Yᴴ * fourier j = 0 := by
    simpa [conjTranspose_mul, fourier_sa, mul_assoc] using congrArg Matrix.conjTranspose (zy j)
  constructor <;> refine ⟨?_, ?_, fun j => ?_⟩
  all_goals simp [fromBlocks_conjTranspose, d, q, fromBlocks_multiply, u, v, w, w',
    dup, zd, zq, zy, zy', fromBlocks_zero, fromBlocks_one, add_comm (Q * Q), add_comm (Y * Yᴴ)]

private theorem good_blocks (hk : 2 ≤ k) :
    Good (fromBlocks (R k) (W k) (W k)ᴴ (-T k)) ∧
    Good (fromBlocks (-T k) (W k)ᴴ (W k) (R k)) ∧
    Good (fromBlocks (-R k) (W k) (W k)ᴴ (T k)) ∧
    Good (fromBlocks (T k) (W k)ᴴ (W k) (-R k)) := by
  have d : (R k)ᴴ = R k := by simp [R, diagonal_conjTranspose, Pi.star_def, Complex.star_def]
  have q : (T k)ᴴ = T k := by simp [T, diagonal_conjTranspose, Pi.star_def, Complex.star_def]
  have s : ∑ i : Fin k, (ramp i : ℂ) = 0 := by
    rw [← Complex.ofReal_sum, odd_sum ramp ramp_rev, Complex.ofReal_zero]
  have t : ∑ i : Fin k, (ramp (i - 1) : ℂ) = 0 :=
    (Equiv.sum_comp (Equiv.subRight (1 : Fin k)) (fun i => (ramp i : ℂ))).trans s
  have zd (j : Fin k) := fourier_kill j _ s
  have zq (j : Fin k) := fourier_kill j _ t
  obtain ⟨u, v, w⟩ := W_rules hk
  obtain ⟨a, b⟩ := good_pair d q u v w zd zq (W_kill hk)
  refine ⟨a, b, ?_⟩
  simpa only [neg_neg] using good_pair (D := -R k) (Q := -T k) (Y := W k)
    (by simp [d]) (by simp [q]) (by simpa using u) (by simpa using v) (by simp [w])
    (fun j => by rw [Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero]; exact zd j)
    (fun j => by rw [Matrix.mul_neg, Matrix.neg_mul, neg_eq_zero]; exact zq j) (W_kill hk)

private def quad (k : ℕ) [NeZero k] : Fin 4 → Twin k :=
  ![fromBlocks (R k) (W k) (W k)ᴴ (-T k), fromBlocks (-R k) (W k) (W k)ᴴ (T k),
    fromBlocks (-T k) (W k)ᴴ (W k) (R k), fromBlocks (T k) (W k)ᴴ (W k) (-R k)]

private theorem quad_good (hk : 2 ≤ k) (i : Fin 4) : Good (quad k i) := by
  obtain ⟨a, b, c, d⟩ := good_blocks hk
  fin_cases i
  · exact a
  · exact c
  · exact b
  · exact d

private theorem point_proj (k : ℕ) [NeZero k] : Projection (diagonal point : Sq k) := by
  constructor
  · rw [diagonal_mul_diagonal]
    apply congrArg (diagonal (n := Fin k) (α := ℂ))
    funext i
    unfold point
    split <;> simp
  · apply Matrix.ext
    intro i j
    by_cases h : i = j
    · subst j; simp [point, Matrix.star_apply]
    · simp [Matrix.star_apply, diagonal_apply, h, Ne.symm h]

/-- The small projection occurs in the affine identity (3.2). -/
private theorem quad_identity (hk : 2 ≤ k) :
    (1/2 : ℝ) • (quad k 0 - quad k 1 + quad k 2 - quad k 3) =
      dup (diagonal point) - (1 / (k : ℝ)) • (1 : Twin k) := by
  have h : R k - T k = diagonal point - (1 / (k : ℝ)) • (1 : Sq k) := by
    apply Matrix.ext
    intro i j
    by_cases he : i = j
    · subst j
      simpa [R, T, Matrix.one_apply, Complex.real_smul] using ramp_diff hk i
    · simp [R, T, diagonal_apply, Matrix.one_apply, he]
  change (1/2 : ℝ) • (fromBlocks (R k) (W k) (W k)ᴴ (-T k) -
    fromBlocks (-R k) (W k) (W k)ᴴ (T k) + fromBlocks (-T k) (W k)ᴴ (W k) (R k) -
    fromBlocks (T k) (W k)ᴴ (W k) (-R k)) = _
  have e : (1 : Twin k) = dup (1 : Sq k) := fromBlocks_one.symm
  rw [e]
  simp only [dup, sub_eq_add_neg, fromBlocks_add, fromBlocks_neg, fromBlocks_smul,
    neg_zero, smul_zero, add_zero, zero_add, add_neg_cancel, neg_neg, fromBlocks_inj]
  simp only [sub_eq_add_neg] at h
  refine ⟨?_, trivial, trivial, ?_⟩ <;> rw [← h] <;> module

end Blocks

section Transfer

variable {ι : Type} [Fintype ι] [DecidableEq ι] (φ : Mat ι →⋆ₐ[ℂ] M)

private theorem map_proj {p : Mat ι} (hp : Projection p) : Projection (φ p) :=
  ⟨by rw [← map_mul, hp.sq], by rw [← map_star, hp.sa]⟩

private theorem map_real (a : ℝ) (X : Mat ι) : φ (a • X) = a • φ X :=
  φ.toAlgHom.map_smul_of_tower a X

private theorem map_partition {E : Fin n → Mat ι} (hE : Partition 1 E) :
    Partition 1 (fun j => φ (E j)) := by
  refine ⟨fun j => map_proj φ (hE.proj j), fun i j h => ?_, ?_⟩
  · rw [← map_mul, hE.sep i j h, map_zero]
  · rw [← map_sum, hE.tot, map_one]

variable [WStarAlgebra M] (F : II1 M)

private theorem trace_from_row {A : Fin m → M} {E : Fin n → M}
    (h : ZeroRow A E) (i : Fin m) : F.tr (A i) = 0 := by
  have z (j : Fin n) : F.tr (E j * A i) = 0 := by
    calc
      _ = F.tr (E j * (E j * A i)) := by rw [← mul_assoc, (h.1.proj j).sq]
      _ = F.tr (comp (E j) (A i)) := F.traceFacts.cyclic _ _
      _ = 0 := by rw [h.2 j i, map_zero]
  calc
    _ = F.tr ((∑ j, E j) * A i) := by rw [h.1.tot, one_mul]
    _ = 0 := by simp only [Finset.sum_mul, map_sum, z, Finset.sum_const_zero]

private theorem transfer {X : Fin m → Mat ι} {E : Fin n → Mat ι}
    (hφ : ∀ Y, F.tau (φ Y) = Y.trace / Fintype.card ι)
    (hs : ∀ i, (X i)ᴴ = X i ∧ X i * X i = 1)
    (hp : Partition 1 E) (hz : ∀ j i, E j * X i * E j = 0)
    (ht : ∀ j, (E j).trace.re / Fintype.card ι = 1 / (n : ℝ)) :
    SymTuple F.tr (fun i => φ (X i)) ∧
    EqualZeroRow F.tr (fun i => φ (X i)) (fun j => φ (E j)) := by
  have row : ZeroRow (fun i => φ (X i)) (fun j => φ (E j)) := by
    refine ⟨map_partition φ hp, fun j i => ?_⟩
    rw [comp, ← map_mul, ← map_mul, hz, map_zero]
  refine ⟨fun i => ⟨?_, ?_, trace_from_row F row i⟩, row, fun j => ?_⟩
  · rw [← map_star, star_eq_conjTranspose, (hs i).1]
  · rw [← map_mul, (hs i).2, map_one]
  · rw [F.tr_eq_re, hφ, Complex.div_natCast_re, ht]

end Transfer

section Bounds

variable [WStarAlgebra M] (F : II1 M)

/-- A strict norm gap excludes every nonzero subprojection of e in the
kernel of q. The polar decomposition then gives the trace comparison. -/
private theorem gap_bound {e q : M} (he : Projection e) (hq : Projection q)
    {t : ℝ} (gap : ‖comp e q - t • e‖ < t) : F.tr e ≤ F.tr q := by
  obtain ⟨p, hp, z, tp, _⟩ := F.kernelIn he q
  have hp0 : p = 0 := by
    by_contra hn
    have h := (norm_mul_le (comp e q - t • e) p).trans_lt
      (mul_lt_mul_of_pos_right gap (norm_pos_iff.mpr hn))
    have eq : (comp e q - t • e) * p = -(t • p) := by
      rw [sub_mul, comp, mul_assoc, hp.left, mul_assoc, z, mul_zero, smul_mul_assoc,
        hp.left, _root_.zero_sub]
    rw [eq, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ((norm_nonneg _).trans_lt gap)] at h
    exact (lt_irrefl _ h)
  rw [hp0, map_zero] at tp
  rw [← F.rk_proj hq, sub_eq_zero.mp tp.symm]
  exact F.rk_mul_left _ _

private theorem block_bound {E : Fin n → M} (hp : Partition 1 E) (hk : 0 < k)
    (h : ∀ j, F.tr (E j) ≤ 1 / (k : ℝ)) : k ≤ n := by
  have s := Finset.sum_le_sum (s := univ) fun j _ => h j
  rw [← map_sum, hp.tot, F.traceFacts.one, Finset.sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc, mul_one] at s
  have c := (le_div_iff₀ (by positivity : 0 < (k : ℝ))).mp s
  rw [one_mul] at c
  exact_mod_cast c

private theorem approx_bound {A : Fin 4 → M} {q e : M} {t ε : ℝ}
    (hq : Projection q) (eq : (1/2 : ℝ) • (A 0 - A 1 + A 2 - A 3) = q - t • (1 : M))
    (hε : 2 * ε < t) (he : Projection e) (h : ∀ i, ‖comp e (A i)‖ ≤ ε) :
    F.tr e ≤ F.tr q := by
  apply gap_bound F he hq
  have c := congrArg (comp e) eq
  simp only [comp_smul, comp_sub, comp_add, comp_id he] at c
  rw [← c, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : 0 < (1/2 : ℝ))]
  have a := norm_sub_le (comp e (A 0)) (comp e (A 1))
  have b := norm_add_le (comp e (A 0) - comp e (A 1)) (comp e (A 2))
  have d := norm_sub_le (comp e (A 0) - comp e (A 1) + comp e (A 2)) (comp e (A 3))
  linarith only [a, b, d, h 0, h 1, h 2, h 3, hε]

end Bounds

variable [WStarAlgebra M] (F : II1 M)

private theorem four_model (hk : 2 ≤ k) :
    ∃ (A : Fin 4 → M) (q : M), SymTuple F.tr A ∧ Projection q ∧ F.tr q = 1 / (k : ℝ) ∧
      (1/2 : ℝ) • (A 0 - A 1 + A 2 - A 3) = q - (1 / (k : ℝ)) • (1 : M) ∧
      ∃ E : Fin k → M, EqualZeroRow F.tr A E := by
  letI : NeZero k := ⟨by omega⟩
  obtain ⟨φ, _, hφ⟩ := matrixEmbedding F (Fin k ⊕ Fin k)
  have tr (D : Sq k) (h : D.trace = 1) :
      (dup D).trace.re / Fintype.card (Fin k ⊕ Fin k) = 1 / (k : ℝ) := by
    rw [dup_trace, h]
    simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Complex.add_re, Complex.one_re]
    rw [← two_mul, ← two_mul]
    field_simp
  have good := quad_good hk
  have r := transfer φ F (X := quad k) hφ (fun i => ⟨(good i).1, (good i).2.1⟩)
    (dup_partition (fourier_partition k)) (fun j i => (good i).2.2 j) (fun j => tr _ (fourier_trace j))
  refine ⟨fun i => φ (quad k i), φ (dup (diagonal point)), r.1,
    map_proj φ (dup_proj (point_proj k)), ?_, ?_, _, r.2⟩
  · rw [F.tr_eq_re, hφ, Complex.div_natCast_re]
    exact tr _ (by simp [trace_diagonal, point])
  · simpa only [map_real, map_add, map_sub, map_one] using congrArg φ (quad_identity hk)

private def repeatFour (i : Fin m) : Fin 4 := if h : i.val < 4 then ⟨i.val, h⟩ else 0

/-- The same tuple attains k equal blocks and retains the lower bound throughout
the stated norm interval, including at zero error. -/
theorem remark3_3_approx_stability (m k : ℕ) (hm : 4 ≤ m) (hk : 2 ≤ k) :
    ∃ A : Fin m → M, SymTuple F.tr A ∧ (∃ E : Fin k → M, EqualZeroRow F.tr A E) ∧
      ∀ ε : ℝ, 0 ≤ ε → 2 * ε < 1 / (k : ℝ) →
        (∀ e : M, Projection e → (∀ i, ‖comp e (A i)‖ ≤ ε) → F.tr e ≤ 1 / (k : ℝ)) ∧
        (∀ (n : ℕ) (E : Fin n → M), Partition 1 E →
          (∀ j i, ‖comp (E j) (A i)‖ ≤ ε) → k ≤ n) := by
  obtain ⟨X, q, hs, hq, tq, eq, E, ⟨hp, hz⟩, ht⟩ := four_model F hk
  refine ⟨fun i => X (repeatFour i), fun i => hs _, ⟨E, ⟨hp, fun j i => hz j _⟩, ht⟩,
    fun ε _ hε => ?_⟩
  have b (e : M) (he : Projection e) (h : ∀ i : Fin m, ‖comp e (X (repeatFour i))‖ ≤ ε) :
      F.tr e ≤ 1 / (k : ℝ) := by
    rw [← tq]
    apply approx_bound F hq eq hε he
    intro i
    have hi : repeatFour (Fin.castLE hm i) = i := by
      unfold repeatFour
      rw [dif_pos (show (Fin.castLE hm i).val < 4 from i.isLt)]
      exact Fin.ext rfl
    simpa only [hi] using h (Fin.castLE hm i)
  exact ⟨b, fun _ _ hp' hz' => block_bound F hp' (by omega : 0 < k)
    (fun j => b _ (hp'.proj j) (hz' j))⟩

/-- The unbounded approximate version, with the tuple chosen before the tolerance. -/
theorem remark3_3_partition_bound (m : ℕ) (hm : 4 ≤ m) (N : ℕ) :
    ∃ A : Fin m → M, SymTuple F.tr A ∧
      ∀ ε : ℝ, 0 < ε → 2 * ε < 1 / ((N : ℝ) + 1) →
        ∀ (n : ℕ) (E : Fin n → M), Partition 1 E →
          (∀ j i, ‖comp (E j) (A i)‖ ≤ ε) → N < n := by
  obtain ⟨A, hs, _, h⟩ := remark3_3_approx_stability F m (max 2 (N + 1)) hm (le_max_left _ _)
  refine ⟨A, hs, fun ε he hε n E hp hz => ?_⟩
  by_cases hN : N = 0
  · subst N
    exact block_bound F hp (k := 1) (by decide)
      (fun j => by simpa using F.trace_le_one (hp.proj j))
  · rw [max_eq_right (by omega : 2 ≤ N + 1)] at h
    exact (h ε he.le (by simpa only [Nat.cast_add, Nat.cast_one] using hε)).2 n E hp hz

/-- Repeating the first component leaves all simultaneous compressions unchanged. -/
theorem corollary3_2_m_ge_four (m k : ℕ) (hm : 4 ≤ m) (hk : 2 ≤ k) :
    ∃ A : Fin m → M, SymTuple F.tr A ∧
      (∀ e, CommonNull A e → F.tr e ≤ 1 / (k : ℝ)) ∧
      (∀ (n : ℕ) (E : Fin n → M), ZeroRow A E → k ≤ n) ∧
      ∃ E : Fin k → M, EqualZeroRow F.tr A E := by
  obtain ⟨A, hs, hE, h⟩ := remark3_3_approx_stability F m k hm hk
  obtain ⟨b, r⟩ := h 0 le_rfl (by rw [mul_zero]; positivity)
  exact ⟨A, hs, fun e he => b e he.1 (fun i => by rw [he.2 i, norm_zero]),
    fun n E hp => r n E hp.1 (fun j i => by rw [hp.2 j i, norm_zero]), hE⟩

/-- Exact attainment in the four-input case. -/
theorem theorem3_1_four_symmetries (k : ℕ) (hk : 2 ≤ k) :
    ∃ A : Fin 4 → M, SymTuple F.tr A ∧
      (∀ e, CommonNull A e → F.tr e ≤ 1 / (k : ℝ)) ∧
      (∀ (n : ℕ) (E : Fin n → M), ZeroRow A E → k ≤ n) ∧
      ∃ E : Fin k → M, EqualZeroRow F.tr A E :=
  corollary3_2_m_ge_four F 4 k le_rfl hk

theorem no_universal_bound_m_ge_four (m : ℕ) (hm : 4 ≤ m) :
    ∀ N : ℕ, ∃ A : Fin m → M, SymTuple F.tr A ∧
      ∀ (n : ℕ) (E : Fin n → M), ZeroRow A E → N < n := by
  intro N
  obtain ⟨A, hs, _, h, _⟩ := corollary3_2_m_ge_four F m (N + 2) hm (by omega)
  exact ⟨A, hs, fun n E hp => lt_of_lt_of_le (by omega) (h n E hp)⟩

theorem no_universal_half_bound_m_ge_four (m : ℕ) (hm : 4 ≤ m) :
    ∀ N : ℕ, ∃ P : Fin m → M, HalfTuple F.tr P ∧
      ∀ (n : ℕ) (E : Fin n → M), HalfRow P E → N < n := by
  intro N
  obtain ⟨A, hs, h⟩ := no_universal_bound_m_ge_four F m hm N
  let P (i) := (1/2 : ℝ) • (A i + 1)
  refine ⟨P, fun i => ?_, fun n E hp => h n E ⟨hp.1, fun j i => ?_⟩⟩
  · obtain ⟨sa, sq, tr⟩ := hs i
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · unfold P
      rw [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sq, mul_one, one_mul]
      module
    · simp [P, star_smul, sa]
    · unfold P
      rw [map_smul, map_add, tr, F.traceFacts.one, smul_eq_mul]
      norm_num
  · have eq : A i = (2 : ℝ) • P i - 1 := by unfold P; module
    rw [eq, comp_sub, comp_smul, comp_id (hp.1.proj j), hp.2 j i]
    norm_num [smul_smul]

theorem gamma_m_zero (m : ℕ) (hm : 4 ≤ m) :
    ∀ ε : ℝ, 0 < ε → ∃ A : Fin m → M, SymTuple F.tr A ∧
      ∀ e, CommonNull A e → F.tr e < ε := by
  intro ε he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt he
  obtain ⟨A, hs, h, _⟩ := corollary3_2_m_ge_four F m (n + 2) hm (by omega)
  refine ⟨A, hs, fun e hp => (h e hp).trans_lt (lt_of_le_of_lt ?_ hn)⟩
  exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)

/-! ## Proposition 3.4 -/

section Triples

private def ExactTriple (tr : M →ₗ[ℝ] ℝ) (k : ℕ) : Prop :=
  ∃ X : Fin 3 → M, SymInput tr X ∧
    (∀ (n : ℕ) (E : Fin n → M), Row X 1 E → k ≤ n) ∧ EqualZero tr X k

private theorem at_least_two {X : Fin 3 → M} (hs : SymInput F.tr X)
    {E : Fin n → M} (h : Row X 1 E) : 2 ≤ n := by
  by_contra! hn
  have one : (1 : M) ≠ 0 := fun a => by
    have b := F.traceFacts.one
    rw [a, map_zero] at b
    exact zero_ne_one b
  obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
  · exact one (by simpa using h.tot.symm)
  · have e : E 0 = 1 := by simpa using h.tot
    have x : X 0 = 0 := by simpa [comp, e] using h.kill 0 0
    exact one (by simpa [x] using (hs 0).2.1.symm)

private theorem signs [NeZero k] (d : Fin 3 → Fin k → ℂ)
    (sa : ∀ i j, star (d i j) = d i j) (sq : ∀ i j, d i j * d i j = 1)
    (s : ∀ i, ∑ j, d i j = 0)
    (φ : Sq k →⋆ₐ[ℂ] M) (hφ : ∀ Y, F.tau (φ Y) = Y.trace / Fintype.card (Fin k)) :
    SymInput F.tr (fun i => φ (diagonal (d i))) ∧
      EqualZero F.tr (fun i => φ (diagonal (d i))) k := by
  have a (i) : (diagonal (d i))ᴴ = diagonal (d i) ∧
      diagonal (d i) * diagonal (d i) = 1 := by
    have h : star (d i) = d i := funext (sa i)
    exact ⟨by rw [diagonal_conjTranspose, h],
      by simp only [diagonal_mul_diagonal, sq, diagonal_one]⟩
  obtain ⟨h, ⟨hp, hz⟩, ht⟩ := transfer φ F hφ a (fourier_partition k)
    (fun j i => fourier_kill j _ (s i)) (fun j => by simp [fourier_trace])
  exact ⟨h, _, ⟨hp, hz⟩, ht⟩

private theorem exact_two : ExactTriple F.tr 2 := by
  obtain ⟨φ, _, hφ⟩ := matrixEmbedding F (Fin 2)
  obtain ⟨hs, he⟩ := signs F (fun _ => ![1, -1])
    (by intro i j; fin_cases j <;> simp)
    (by intro i j; fin_cases j <;> simp)
    (by intro i; simp [Fin.sum_univ_succ]) φ hφ
  exact ⟨_, hs, fun _ _ h => at_least_two F hs h, he⟩

/-- The three commuting signs separate the four joint atoms. -/
private def tetra : Fin 3 → Fin 4 → ℂ :=
  ![![1, 1, -1, -1], ![1, -1, 1, -1], ![1, -1, -1, 1]]

private theorem tetra_identity :
    (1/4 : ℝ) • (diagonal (tetra 0) + diagonal (tetra 1) + diagonal (tetra 2) + 1) =
      (diagonal point : Sq 4) := by
  rw [← diagonal_one, diagonal_add, diagonal_add, diagonal_add, ← diagonal_smul]
  apply congrArg (diagonal (n := Fin 4) (α := ℂ))
  funext i
  rw [show tetra 2 = ![1, -1, -1, 1] from rfl]
  fin_cases i <;> norm_num [tetra, point, Complex.real_smul]

private theorem exact_four : ExactTriple F.tr 4 := by
  obtain ⟨φ, _, hφ⟩ := matrixEmbedding F (Fin 4)
  obtain ⟨hs, he⟩ := signs F tetra
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [tetra])
    (by intro i j; fin_cases i <;> fin_cases j <;> simp [tetra])
    (by intro i; fin_cases i <;> norm_num [tetra, Fin.sum_univ_succ]) φ hφ
  refine ⟨_, hs, fun n E h => block_bound F h.toPartition (by decide : 0 < 4) (fun j => ?_), he⟩
  have ht : F.tr (φ (diagonal point)) = 1 / (4 : ℝ) := by
    rw [F.tr_eq_re, hφ, Complex.div_natCast_re]
    norm_num [trace_diagonal, point]
  have c : comp (E j) (φ (diagonal point)) = (1/4 : ℝ) • E j := by
    rw [← tetra_identity, map_real, map_add, map_add, map_add, map_one, comp_smul,
      comp_add, comp_add, comp_add, comp_id (h.proj j), h.kill j 0, h.kill j 1, h.kill j 2]
    simp
  simpa only [ht, Nat.cast_ofNat] using compression_trace_le F.traceFacts (h.proj j)
    (map_proj φ (point_proj 4)) (by norm_num : (1/4 : ℝ) ≠ 0) c

/-- With two blocks every input exchanges the blocks. Conjugating an odd
word by the difference of the blocks reverses its sign. -/
private theorem two_word {X : Fin 3 → M} {E : Fin 2 → M} (h : Row X 1 E) :
    F.tr (X 0 * X 1 * X 2) = 0 := by
  let J := E 0 - E 1
  have tot : E 0 + E 1 = 1 := by simpa only [Fin.sum_univ_two] using h.tot
  have sq : J * J = 1 := by
    unfold J
    rw [sub_mul, mul_sub, mul_sub, (h.proj 0).sq, (h.proj 1).sq, h.sep 0 1 (by decide),
      h.sep 1 0 (by decide), sub_zero, _root_.zero_sub, sub_neg_eq_add, tot]
  have anti (i) : J * X i = -(X i * J) := by
    have a : E 0 * X i * E 0 = 0 := h.kill 0 i
    have b : E 1 * X i * E 1 = 0 := h.kill 1 i
    calc
      _ = (J * X i) * (E 0 + E 1) := by rw [tot, mul_one]
      _ = -((E 0 + E 1) * X i * J) := by
        unfold J
        simp only [sub_mul, add_mul, mul_add, mul_sub, a, b]
        abel
      _ = _ := by rw [tot, one_mul]
  let Y := X 0 * X 1 * X 2
  have s : J * Y * J = -Y := by
    unfold Y
    rw [← mul_assoc J, ← mul_assoc J, anti, neg_mul, mul_assoc (X 0), anti,
      mul_neg, neg_neg, ← mul_assoc (X 0) (X 1) J, mul_assoc _ J (X 2), anti, mul_neg,
      neg_mul, ← mul_assoc _ (X 2) J, mul_assoc _ J J, sq, mul_one]
  have e : F.tr Y = -F.tr Y := by
    calc
      _ = F.tr (J * (J * Y)) := by rw [← mul_assoc, sq, one_mul]
      _ = F.tr (J * Y * J) := F.traceFacts.cyclic _ _
      _ = _ := by rw [s, map_neg]
  change F.tr Y = 0
  linarith

/-- Permutations act on column vectors, with indices starting at zero. -/
private def permMat (f : Fin 6 → Fin 6) : Sq 6 := Matrix.of fun i j => if i = f j then 1 else 0

private theorem perm_mul (f g : Fin 6 → Fin 6) :
    permMat f * permMat g = permMat (f ∘ g) := by
  apply Matrix.ext
  intro i j
  simp [permMat, Matrix.mul_apply, mul_ite]

private def swaps : Fin 3 → Fin 6 → Fin 6 :=
  ![![2, 4, 0, 5, 1, 3], ![3, 5, 4, 0, 2, 1], ![4, 2, 1, 5, 0, 3]]

private def groupOf : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
private def groupProj (j : Fin 3) : Sq 6 :=
  diagonal fun a => if groupOf a = j then 1 else 0

private theorem group_partition : Partition 1 groupProj := by
  constructor
  · intro j
    constructor
    · rw [groupProj, diagonal_mul_diagonal]
      apply congrArg (diagonal (n := Fin 6) (α := ℂ))
      funext a
      split <;> simp
    · apply Matrix.ext
      intro a b
      by_cases h : a = b
      · subst b; simp [Matrix.star_apply, groupProj, apply_ite (starRingEnd ℂ)]
      · simp [Matrix.star_apply, groupProj, diagonal_apply, h, Ne.symm h]
  · intro i j h
    rw [groupProj, groupProj, diagonal_mul_diagonal, ← diagonal_zero]
    apply congrArg (diagonal (n := Fin 6) (α := ℂ))
    funext a
    by_cases e : groupOf a = i
    · simp [e, h]
    · simp [e]
  · apply Matrix.ext
    intro a b
    by_cases h : a = b
    · subst b; simp [Matrix.sum_apply, groupProj]
    · simp [Matrix.sum_apply, groupProj, diagonal_apply, Matrix.one_apply, h]

private theorem swaps_sym (i : Fin 3) :
    (permMat (swaps i))ᴴ = permMat (swaps i) ∧ permMat (swaps i) * permMat (swaps i) = 1 := by
  have inv : ∀ j a, swaps j (swaps j a) = a := by decide
  constructor
  · apply Matrix.ext
    intro a b
    have iff : b = swaps i a ↔ a = swaps i b :=
      ⟨fun h => by rw [h, inv], fun h => by rw [h, inv]⟩
    simp [permMat, iff, apply_ite (starRingEnd ℂ)]
  · rw [perm_mul]
    apply Matrix.ext
    intro a b
    simp [permMat, inv, Matrix.one_apply]

private theorem swaps_kill (j i : Fin 3) :
    groupProj j * permMat (swaps i) * groupProj j = 0 := by
  have outside : ∀ l a, groupOf (swaps l a) ≠ groupOf a := by decide
  apply Matrix.ext
  intro a b
  rw [groupProj, Matrix.mul_diagonal, Matrix.diagonal_mul, permMat, of_apply, Matrix.zero_apply]
  by_cases e : a = swaps i b
  · subst a
    by_cases h : groupOf b = j
    · subst j; simp [outside]
    · simp [h]
  · simp [e]

private theorem group_trace (j : Fin 3) : (groupProj j).trace = 2 := by
  rw [groupProj, trace_diagonal]
  simp only [Finset.sum_boole]
  exact_mod_cast (show #{x | groupOf x = j} = 2 from by fin_cases j <;> decide)

private theorem swaps_trace :
    (permMat (swaps 0) * permMat (swaps 1) * permMat (swaps 2)).trace = 2 := by
  have fixed : ∀ a, a = swaps 0 (swaps 1 (swaps 2 a)) ↔ (a = 0 ∨ a = 1) := by decide
  rw [perm_mul, perm_mul]
  simp only [Matrix.trace, diag_apply, permMat, of_apply, Function.comp_apply, fixed]
  simp only [Finset.sum_boole]
  exact_mod_cast (show #{x : Fin 6 | x = 0 ∨ x = 1} = 2 by decide)

private theorem exact_three : ExactTriple F.tr 3 := by
  obtain ⟨φ, _, hφ⟩ := matrixEmbedding F (Fin 6)
  let X (i) := φ (permMat (swaps i))
  obtain ⟨hs, ⟨hp, hz⟩, ht⟩ := transfer φ F hφ swaps_sym group_partition swaps_kill
    (by intro j; rw [group_trace]; norm_num)
  have tr : F.tr (X 0 * X 1 * X 2) = 1/3 := by
    unfold X
    rw [← map_mul, ← map_mul, F.tr_eq_re, hφ, swaps_trace, Complex.div_natCast_re]
    norm_num
  refine ⟨X, hs, fun n E h => ?_, _, ⟨hp, hz⟩, ht⟩
  have hn := at_least_two F hs h
  by_contra! hn'
  obtain rfl : n = 2 := by omega
  have e := two_word F h
  linarith

end Triples

/-- Every listed minimum is attained by a partition with equal traces. -/
theorem proposition3_4_triple_exact_2_3_4 :
    ∀ k ∈ ({2, 3, 4} : Set ℕ), ∃ X : Fin 3 → M, SymInput F.tr X ∧
      (∀ (n : ℕ) (E : Fin n → M), Row X 1 E → k ≤ n) ∧ EqualZero F.tr X k := by
  intro k hk
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl
  · exact exact_two F
  · exact exact_three F
  · exact exact_four F

end Compression.LowerFive.FourOrMore
