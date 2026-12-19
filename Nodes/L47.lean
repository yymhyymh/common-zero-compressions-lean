import Approved
import Nodes.U02
import Nodes.L45

/-! L47 · 下册 §§11.4–11.5。固定五块上的交换子与严格上三角映射。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L47

set_option autoImplicit false
noncomputable section

variable {M : Type*} [CStarAlgebra M]

/-- 只取三个中心化元的复线性张成空间。 -/
def spanV (P : Fin 3 → M) : Submodule ℂ M :=
  Submodule.span ℂ (Set.range (center P))

theorem finite_spanV (P : Fin 3 → M) : FiniteDimensional ℂ (spanV P) :=
  Module.Finite.span_of_finite ℂ (Set.finite_range _)

/-- 五个对角压缩同时消失的复线性子空间。 -/
def V_zero (E : Fin 5 → M) : Submodule ℂ M where
  carrier := {X | ∀ j, comp (E j) X = 0}
  zero_mem' := by intro j; simp [comp]
  add_mem' := by
    intro X Y hX hY j
    rw [comp_add, hX j, hY j, add_zero]
  smul_mem' := by
    intro c X hX j
    change E j * (c • X) * E j = 0
    rw [mul_smul_comm, smul_mul_assoc, show E j * X * E j = 0 from hX j, smul_zero]

variable {E : Fin 5 → M} {P : Fin 3 → M}

theorem spanV_le_V_zero (hc : ∀ j i, comp (E j) (center P i) = 0) :
    spanV P ≤ V_zero E := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, rfl⟩
  exact fun j => hc j i

/-- 由分块一次选定 U02 的单位根酉元，与待作用的 X 无关。 -/
def U_5 (E : Fin 5 → M) (hE : Partition (1 : M) E) : M :=
  (U02.result (by decide) hE).choose

theorem U_5_spec (hE : Partition (1 : M) E) :
    let U := U_5 E hE
    star U * U = 1 ∧ U * star U = 1 ∧ U ^ 5 = 1 ∧
    ((∀ j, E j ≠ 0) → orderOf U = 5) ∧
    ∀ X : M, (∀ j, comp (E j) X = 0) →
      ∑ l : Fin 5, U ^ l.val * X * star U ^ l.val = 0 := by
  obtain ⟨hl, hr, hp, ha, ho⟩ := (U02.result (by decide) hE).choose_spec
  refine ⟨hl, hr, hp, ho, fun X hX => ?_⟩
  have h := ha X
  change (↑(5 : ℕ) : ℂ)⁻¹ • (∑ l : Fin 5,
    U_5 E hE ^ l.val * X * star (U_5 E hE) ^ l.val) = ∑ j, comp (E j) X at h
  rw [Finset.sum_eq_zero (fun j _ => hX j)] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

section Commutator

def conjPow (U : M) (j : ℕ) (X : M) : M :=
  U ^ j * X * star U ^ j

def R_map (U : M) : M →ₗ[ℂ] M where
  toFun X := (5 : ℂ)⁻¹ • ∑ j : Fin 5, ((j.val : ℂ) - 2) • conjPow U j.val X
  map_add' X Y := by
    simp only [conjPow, mul_add, add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [RingHom.id_apply, conjPow, mul_smul_comm, smul_mul_assoc]
    simp only [Finset.smul_sum, smul_comm c]

def B_map (U : M) : M →ₗ[ℂ] M where
  toFun X := R_map U X * star U
  map_add' X Y := by rw [map_add, add_mul]
  map_smul' c X := by rw [map_smul, smul_mul_assoc]; rfl

theorem R_map_apply (U X : M) :
    R_map U X = (5 : ℂ)⁻¹ • ∑ j : Fin 5, ((j.val : ℂ) - 2) • conjPow U j.val X := rfl

theorem B_map_apply (U X : M) : B_map U X = R_map U X * star U := rfl

private theorem conjPow_succ (U X : M) (j : ℕ) :
    U * conjPow U j X * star U = conjPow U (j + 1) X := by
  simp only [conjPow, pow_succ' U, pow_succ (star U), mul_assoc]

/-- 循环差分的五个系数是 4, -1, -1, -1, -1。 -/
private theorem cyclic_difference (f : ℕ → M) (hf : f 5 = f 0) :
    (∑ j : Fin 5, ((j.val : ℂ) - 2) • f (j.val + 1)) -
    (∑ j : Fin 5, ((j.val : ℂ) - 2) • f j.val) =
      (5 : ℂ) • f 0 - ∑ j : Fin 5, f j.val := by
  norm_num [Fin.sum_univ_five, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl, hf]
  module

theorem commutator_B_map {U X : M} (hl : star U * U = 1) (hp : U ^ 5 = 1)
    (hX : ∑ l : Fin 5, conjPow U l.val X = 0) :
    U * B_map U X - B_map U X * U = X := by
  have h0 : conjPow U 0 X = X := by simp [conjPow]
  have h5 : conjPow U 5 X = conjPow U 0 X := by
    rw [h0, conjPow, ← star_pow, hp, star_one, one_mul, mul_one]
  rw [B_map_apply, ← mul_assoc U, mul_assoc (R_map U X), hl, mul_one, R_map_apply]
  simp only [mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul, conjPow_succ]
  rw [← smul_sub, cyclic_difference (fun j => conjPow U j X) h5, hX, sub_zero,
    inv_smul_smul₀ (by norm_num : (5 : ℂ) ≠ 0), h0]

/-- 三角不等式中五个系数的绝对值之和。 -/
private theorem coeff_norm_sum :
    ∑ j : Fin 5, ‖(j.val : ℂ) - 2‖ = (6 : ℝ) := by
  have hf (j : Fin 5) : ‖(j.val : ℂ) - 2‖ = |(j.val : ℝ) - 2| := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    simp
  norm_num [hf, Fin.sum_univ_five, show (3 : Fin 5).val = 3 from rfl,
    show (4 : Fin 5).val = 4 from rfl]

theorem norm_B_map_le {U : M} (hl : star U * U = 1) (hr : U * star U = 1) (X : M) :
    ‖B_map U X‖ ≤ (6 / 5 : ℝ) * ‖X‖ := by
  have hu : U ∈ unitary M := ⟨hl, hr⟩
  have hs := unitary.star_mem hu
  have hn (j : ℕ) : ‖conjPow U j X‖ = ‖X‖ := by
    rw [conjPow, CStarRing.norm_mul_mem_unitary _ (pow_mem hs j),
      CStarRing.norm_mem_unitary_mul _ (pow_mem hu j)]
  rw [B_map_apply, CStarRing.norm_mul_mem_unitary _ hs, R_map_apply, norm_smul,
    norm_inv, Complex.norm_ofNat]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans_eq ?_
  simp only [norm_smul, hn, ← Finset.sum_mul, coeff_norm_sum]
  ring

end Commutator

section Triangular

/-- 取严格上三角部分的两倍。 -/
def N_map (E : Fin 5 → M) : M →ₗ[ℂ] M where
  toFun X := (2 : ℂ) • ∑ j : Fin 5, ∑ k : Fin 5, if j < k then E j * X * E k else 0
  map_add' X Y := by
    rw [← smul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hjk : j < k <;> simp [hjk, mul_add, add_mul]
  map_smul' c X := by
    rw [RingHom.id_apply, smul_comm c]
    simp only [Finset.smul_sum, smul_ite, smul_zero, mul_smul_comm, smul_mul_assoc]

theorem N_map_apply (E : Fin 5 → M) (X : M) :
    N_map E X = (2 : ℂ) • ∑ j : Fin 5, ∑ k : Fin 5, if j < k then E j * X * E k else 0 :=
  rfl

/-- 若 Y 的前 n 列为零，则 Y 右乘任一严格上三角像后，前 n+1 列为零。 -/
private theorem next_column (hE : Partition (1 : M) E) {n : ℕ} {Y : M}
    (hY : ∀ j : Fin 5, j.val < n → Y * E j = 0) (X : M) :
    ∀ k : Fin 5, k.val < n + 1 → Y * N_map E X * E k = 0 := by
  intro k hk
  rw [N_map_apply, mul_smul_comm, smul_mul_assoc]
  simp only [Finset.mul_sum, Finset.sum_mul]
  apply smul_eq_zero_of_right
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
  split_ifs with hjl
  · by_cases hl : l = k
    · subst l
      have hj : j.val < n := by omega
      rw [← mul_assoc Y, ← mul_assoc Y, hY j hj, zero_mul, zero_mul, zero_mul]
    · rw [mul_assoc Y, mul_assoc (E j * X), hE.sep l k hl, mul_zero, mul_zero]
  · rw [mul_zero, zero_mul]

theorem N_map_product_zero (hE : Partition (1 : M) E) (X : Fin 5 → M) :
    N_map E (X 0) * N_map E (X 1) * N_map E (X 2) * N_map E (X 3) * N_map E (X 4) = 0 := by
  have h0 : ∀ j : Fin 5, j.val < 0 → (1 : M) * E j = 0 := fun _ h => (Nat.not_lt_zero _ h).elim
  have h1 := next_column hE h0 (X 0)
  simp only [one_mul] at h1
  have h2 := next_column hE h1 (X 1)
  have h3 := next_column hE h2 (X 2)
  have h4 := next_column hE h3 (X 3)
  have h5 := next_column hE h4 (X 4)
  rw [← mul_one (N_map E (X 0) * _ * _ * _ * _), ← hE.tot, Finset.mul_sum]
  exact Finset.sum_eq_zero fun j _ => h5 j j.isLt

theorem N_map_pow_five (hE : Partition (1 : M) E) (X : M) : N_map E X ^ 5 = 0 := by
  simpa only [pow_succ, pow_zero, one_mul] using N_map_product_zero hE (fun _ => X)

/-- 伴随把上三角项移到转置位置。零对角保证所补的正好是全部缺项。 -/
theorem N_map_real_part (hE : Partition (1 : M) E) {X : M}
    (hd : ∀ j, comp (E j) X = 0) (hs : star X = X) :
    (2 : ℂ)⁻¹ • (N_map E X + star (N_map E X)) = X := by
  rw [N_map_apply, star_smul, star_ofNat, ← smul_add,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]
  simp only [star_sum]
  conv_lhs => rhs; rw [Finset.sum_comm]
  calc
    _ = ∑ j, ∑ k, E j * X * E k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rcases lt_trichotomy j k with hjk | rfl | hkj
      · rw [if_pos hjk, if_neg (not_lt_of_ge hjk.le), star_zero, add_zero]
      · simp only [lt_self_iff_false, if_false, star_zero, add_zero]
        exact (hd j).symm
      · rw [if_neg (not_lt_of_ge hkj.le), if_pos hkj, zero_add, star_mul, star_mul,
          (hE.proj j).sa, (hE.proj k).sa, hs, mul_assoc]
    _ = X := by simp only [← Finset.mul_sum, hE.tot, mul_one, ← Finset.sum_mul, one_mul]

end Triangular

/-- 给定五块的代数结论。允许零块，只有精确的阶数需要各块非零。 -/
theorem of_five_blocks (E : Fin 5 → M) (hE : Partition (1 : M) E) (P : Fin 3 → M)
    (hc : ∀ j i, comp (E j) (center P i) = 0) :
    let U := U_5 E hE
    let B := B_map U
    let N := N_map E
    star U * U = 1 ∧ U * star U = 1 ∧ U ^ 5 = 1 ∧
    ((∀ j, E j ≠ 0) → orderOf U = 5) ∧
    (∀ X ∈ spanV P, ∑ l : Fin 5, conjPow U l.val X = 0) ∧
    (∀ X ∈ spanV P, U * B X - B X * U = X) ∧
    (∀ X : M, ‖B X‖ ≤ (6 / 5 : ℝ) * ‖X‖) ∧
    (∀ X : Fin 5 → M, N (X 0) * N (X 1) * N (X 2) * N (X 3) * N (X 4) = 0) ∧
    (∀ X : M, N X ^ 5 = 0) ∧
    (∀ X ∈ spanV P, star X = X → (2 : ℂ)⁻¹ • (N X + star (N X)) = X) := by
  obtain ⟨hl, hr, hp, ho, ha⟩ := U_5_spec hE
  have hv := spanV_le_V_zero hc
  have avg (X : M) (hX : X ∈ spanV P) : ∑ l : Fin 5, conjPow (U_5 E hE) l.val X = 0 :=
    ha X (hv hX)
  exact ⟨hl, hr, hp, ho, avg, fun X hX => commutator_B_map hl hp (avg X hX),
    norm_B_map_le hl hr, N_map_product_zero hE, N_map_pow_five hE,
    fun _ hX => N_map_real_part hE (hv hX)⟩

/-- L45 的等迹分块给出同一个五阶酉元和两个固定的复线性映射。 -/
theorem result [WStarAlgebra M] (F : II1 M) (P : Fin 3 → M) (hP : HalfInput F.tr P) :
    ∃ (U : M) (B N : M →ₗ[ℂ] M),
      star U * U = 1 ∧ U * star U = 1 ∧ U ^ 5 = 1 ∧ orderOf U = 5 ∧
      (∀ X ∈ spanV P, U * B X - B X * U = X) ∧
      (∀ X : M, ‖B X‖ ≤ (6 / 5 : ℝ) * ‖X‖) ∧
      (∀ X : Fin 5 → M, N (X 0) * N (X 1) * N (X 2) * N (X 3) * N (X 4) = 0) ∧
      (∀ X : M, N X ^ 5 = 0) ∧
      (∀ X ∈ spanV P, star X = X → (2 : ℂ)⁻¹ • (N X + star (N X)) = X) := by
  obtain ⟨E, hE, ht, hc⟩ := L45.result F P hP
  have hne (j : Fin 5) : E j ≠ 0 := by
    intro hz
    have h := ht j
    norm_num [hz] at h
  have hd (j : Fin 5) (i : Fin 3) : comp (E j) (center P i) = 0 :=
    (centered_zero_iff (hE.proj j) i).mpr (hc j i)
  obtain ⟨hl, hr, hp, ho, _, hB, hb, hprod, hpow, hreal⟩ := of_five_blocks E hE P hd
  exact ⟨U_5 E hE, B_map (U_5 E hE), N_map E, hl, hr, hp, ho hne, hB, hb, hprod, hpow, hreal⟩

end
end Compression.Work.L47
