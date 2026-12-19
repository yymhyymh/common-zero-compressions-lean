import Approved
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! U02　单位根平均（上册第 9 页） -/
open Compression Compression.Book
namespace Compression.Work.U02

set_option autoImplicit false

variable {M : Type*} [Ring M] [StarRing M] [Algebra ℂ M]
variable {m : ℕ} {E : Fin m → M} {ζ : ℂ}

/-- 第 j 个分块上的系数为 ζ 的 j 次幂，指标从零开始。 -/
noncomputable def U (E : Fin m → M) (ζ : ℂ) : M :=
  ∑ j, ζ ^ j.val • E j

private theorem U_mul_proj (hE : Partition (1 : M) E) (z : ℂ) (k : Fin m) :
    U E z * E k = z ^ k.val • E k := by
  rw [U, Finset.sum_mul, Finset.sum_eq_single_of_mem k (Finset.mem_univ k),
    smul_mul_assoc, (hE.proj k).sq]
  intro j _ hj
  rw [smul_mul_assoc, hE.sep j k hj, smul_zero]

private theorem U_mul (hE : Partition (1 : M) E) (z w : ℂ) :
    U E z * U E w = U E (z * w) := by
  change U E z * (∑ j, w ^ j.val • E j) = ∑ j, (z * w) ^ j.val • E j
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm, U_mul_proj hE z, smul_smul, mul_comm, mul_pow]

private theorem U_one (hE : Partition (1 : M) E) : U E 1 = 1 := by
  simp [U, hE.tot]

/-- 任意非负次幂在各分块上逐项计算。 -/
theorem U_pow (hE : Partition (1 : M) E) (z : ℂ) (l : ℕ) :
    U E z ^ l = ∑ j, (z ^ l) ^ j.val • E j := by
  change U E z ^ l = U E (z ^ l)
  induction l with
  | zero => rw [pow_zero, pow_zero, U_one hE]
  | succ l ih => rw [pow_succ, pow_succ, ih, U_mul hE]

theorem U_pow_m (hE : Partition (1 : M) E) (hζ : IsPrimitiveRoot ζ m) :
    U E ζ ^ m = 1 := by
  rw [U_pow hE, hζ.pow_eq_one]
  exact U_one hE

/-- 若有更小的正周期，则第 1 块迫使 ζ 也有这个周期。
    当 m = 1 时，不存在满足两个不等式的 n。 -/
theorem U_pow_ne_one (hE : Partition (1 : M) E) (hζ : IsPrimitiveRoot ζ m)
    (hne : ∀ j, E j ≠ 0) {n : ℕ} (hn : 0 < n) (hnm : n < m) :
    U E ζ ^ n ≠ 1 := by
  let k : Fin m := ⟨1, lt_of_le_of_lt hn hnm⟩
  intro h
  apply hζ.pow_ne_one_of_pos_of_lt hn hnm
  apply smul_left_injective ℂ (hne k)
  have hk := U_mul_proj hE (ζ ^ n) k
  rw [U_pow hE] at h
  change U E (ζ ^ n) = 1 at h
  rw [h, one_mul] at hk
  simpa [k] using hk.symm

private theorem mul_star_root (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ζ * star ζ = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ.norm'_eq_one hm.ne',
    one_pow, Complex.ofReal_one]

variable [StarModule ℂ M]

private theorem star_U (hE : Partition (1 : M) E) (z : ℂ) :
    star (U E z) = U E (star z) := by
  rw [U, star_sum, U]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [star_smul, star_pow, (hE.proj j).sa]

theorem star_U_pow (hE : Partition (1 : M) E) (z : ℂ) (l : ℕ) :
    star (U E z) ^ l = ∑ j, (star z ^ l) ^ j.val • E j := by
  rw [star_U hE, U_pow hE]

theorem U_unitary (hm : 0 < m) (hE : Partition (1 : M) E) (hζ : IsPrimitiveRoot ζ m) :
    star (U E ζ) * U E ζ = 1 ∧ U E ζ * star (U E ζ) = 1 := by
  rw [star_U hE, U_mul hE, U_mul hE, mul_comm (star ζ), mul_star_root hm hζ, U_one hE]
  exact ⟨rfl, rfl⟩

-- 非对角块的公比是非平凡的 m 次单位根，无须使用整数负幂。
private theorem sum_coeff (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (j k : Fin m) :
    (∑ l : Fin m, (ζ ^ j.val * star ζ ^ k.val) ^ l.val) =
      if j = k then (m : ℂ) else 0 := by
  have diag : ζ ^ k.val * star ζ ^ k.val = 1 := by
    rw [← mul_pow, mul_star_root hm hζ, one_pow]
  by_cases hjk : j = k
  · subst j
    simp only [diag, one_pow, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hne : ζ ^ j.val * star ζ ^ k.val ≠ 1 := by
    intro heq
    apply hjk
    apply Fin.ext
    apply hζ.pow_inj j.isLt k.isLt
    calc
      ζ ^ j.val = ζ ^ j.val * (star ζ ^ k.val * ζ ^ k.val) := by
        rw [mul_comm (star ζ ^ k.val), diag, mul_one]
      _ = ζ ^ k.val := by rw [← mul_assoc, heq, one_mul]
  have hpow : (ζ ^ j.val * star ζ ^ k.val) ^ m = 1 := by
    rw [mul_pow, pow_right_comm ζ, pow_right_comm (star ζ), ← star_pow, hζ.pow_eq_one,
      star_one, one_pow, one_pow, one_mul]
  rw [if_neg hjk, Fin.sum_univ_eq_sum_range (fun l => (ζ ^ j.val * star ζ ^ k.val) ^ l),
    geom_sum_eq hne, hpow, sub_self, zero_div]

private theorem conjugate_eq (hE : Partition (1 : M) E) (z : ℂ) (l : ℕ) (X : M) :
    U E z ^ l * X * star (U E z) ^ l =
      ∑ j, ∑ k, (z ^ j.val * star z ^ k.val) ^ l • (E j * X * E k) := by
  rw [U_pow hE, star_U_pow hE, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul,
    pow_right_comm z, pow_right_comm (star z), mul_pow]

/-- 同一个酉元作用于任意 X。正性条件保证归一化分母非零。 -/
theorem average_eq_sum (hm : 0 < m) (hE : Partition (1 : M) E) (hζ : IsPrimitiveRoot ζ m)
    (X : M) :
    (m : ℂ)⁻¹ • (∑ l : Fin m, U E ζ ^ l.val * X * star (U E ζ) ^ l.val) =
      ∑ j, E j * X * E j := by
  have hm' : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [conjugate_eq hE]
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_coeff hm hζ]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j), if_pos rfl, inv_smul_smul₀ hm']
  intro k _ hkj
  rw [if_neg hkj.symm, zero_smul]

omit [Algebra ℂ M] [StarModule ℂ M] in
/-- 左乘一个分块就能从对角和中取回相应的压缩。 -/
private theorem proj_mul_diagonal (hE : Partition (1 : M) E) (X : M) (j : Fin m) :
    E j * (∑ k, E k * X * E k) = E j * X * E j := by
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j),
    ← mul_assoc, ← mul_assoc, (hE.proj j).sq]
  intro k _ hkj
  rw [← mul_assoc, ← mul_assoc, hE.sep j k hkj.symm, zero_mul, zero_mul]

/-- 标量可取复数，也可直接取原工程中的实数。 -/
theorem average_scalar_iff {R : Type*} [CommSemiring R] [Algebra R M]
    (hm : 0 < m) (hE : Partition (1 : M) E) (hζ : IsPrimitiveRoot ζ m) (X : M) (c : R) :
    (∀ j, E j * X * E j = c • E j) ↔
      (m : ℂ)⁻¹ • (∑ l : Fin m, U E ζ ^ l.val * X * star (U E ζ) ^ l.val) = c • (1 : M) := by
  rw [average_eq_sum hm hE hζ]
  constructor
  · intro h
    simp only [h, ← Finset.smul_sum, hE.tot]
  · intro h j
    rw [← proj_mul_diagonal hE X j, h, mul_smul_comm, mul_one]

theorem average_half_iff [Algebra ℝ M] (hm : 0 < m) (hE : Partition (1 : M) E)
    (hζ : IsPrimitiveRoot ζ m) (P : M) :
    (∀ j, E j * P * E j = (1 / 2 : ℝ) • E j) ↔
      (m : ℂ)⁻¹ • (∑ l : Fin m, U E ζ ^ l.val * P * star (U E ζ) ^ l.val) =
        (1 / 2 : ℝ) • (1 : M) :=
  average_scalar_iff hm hE hζ P (1 / 2 : ℝ)

theorem average_zero_iff (hm : 0 < m) (hE : Partition (1 : M) E)
    (hζ : IsPrimitiveRoot ζ m) (X : M) :
    (∀ j, E j * X * E j = 0) ↔
      (m : ℂ)⁻¹ • (∑ l : Fin m, U E ζ ^ l.val * X * star (U E ζ) ^ l.val) = 0 := by
  simpa only [zero_smul] using average_scalar_iff hm hE hζ X (0 : ℂ)

/-- 取具体本原根构造同一个酉元，结论不要求调用者提供单位根。 -/
theorem result (hm : 0 < m) (hE : Partition (1 : M) E) :
    ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧ V ^ m = 1 ∧
      (∀ X : M, (m : ℂ)⁻¹ • (∑ l : Fin m, V ^ l.val * X * star V ^ l.val) =
        ∑ j, E j * X * E j) ∧
      ((∀ j, E j ≠ 0) → orderOf V = m) := by
  let z := Complex.exp (2 * Real.pi * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m hm.ne'
  obtain ⟨hleft, hright⟩ := U_unitary hm hE hz
  refine ⟨U E z, hleft, hright, U_pow_m hE hz, average_eq_sum hm hE hz, ?_⟩
  intro hne
  exact (orderOf_eq_iff hm).2 ⟨U_pow_m hE hz, fun _ hlt hpos => U_pow_ne_one hE hz hne hpos hlt⟩

end Compression.Work.U02
