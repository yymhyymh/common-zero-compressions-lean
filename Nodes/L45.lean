import Approved
import Nodes.U02
import Nodes.U03
import Nodes.L44

/-! L45 · 下册第 96 页 §10.11。五等块、五阶酉平均与四块下界。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L45

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

/-- 搬回右侧后，两个全迹各为 1/10 的第三块由交叉项消失合成一个共同零块。 -/
theorem equalZero_five (X : Fin 3 → M) (hX : SymInput F.tr X) : EqualZero F.tr X 5 := by
  obtain ⟨_, _, _, _, a, b, hab, ta, tb, cross⟩ :=
    five_of_chart F.traceFacts (L44.chartFive F X hX)
  exact five_of_rows a b hab ta tb (fun i => (hX i).1) cross

/-- 五等块主定理。 -/
theorem result : Target F.tr 5 :=
  target_five_of_chart F.traceFacts (L44.chartFive F)

/-- 将 L44 的 Paired 构造直接接入共享库，核对另一条推导。 -/
theorem target_five_via_bridge : Target F.tr 5 :=
  F.five_of_construction (L44.paired F)

/-- 同一个酉元同时平均三个投影及其中心化对称元。各块的全迹保证阶恰为五。 -/
theorem unitary_average_five_with_center (P : Fin 3 → M) (hP : HalfInput F.tr P) :
    ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧ V ^ 5 = 1 ∧ orderOf V = 5 ∧
      (∀ i : Fin 3, (5 : ℂ)⁻¹ • (∑ l : Fin 5, V ^ l.val * P i * star V ^ l.val) =
        (1 / 2 : ℝ) • (1 : M)) ∧
      (∀ i : Fin 3, (5 : ℂ)⁻¹ • (∑ l : Fin 5, V ^ l.val * center P i * star V ^ l.val) = 0) := by
  obtain ⟨E, hE, ht, hc⟩ := result F P hP
  have hne (j : Fin 5) : E j ≠ 0 := by
    intro hz
    have h := ht j
    norm_num [hz] at h
  obtain ⟨V, hleft, hright, hpow, avg, ord⟩ := U02.result (by decide) hE
  simp only [Nat.cast_ofNat] at avg
  refine ⟨V, hleft, hright, hpow, ord hne, ?_, ?_⟩
  · intro i
    rw [avg]
    change (∑ j, comp (E j) (P i)) = _
    simp only [hc, ← Finset.smul_sum, hE.tot]
  · intro i
    have hz (j : Fin 5) : comp (E j) (center P i) = 0 :=
      (centered_zero_iff (hE.proj j) i).mpr (hc j i)
    rw [avg]
    change (∑ j, comp (E j) (center P i)) = _
    simp only [hz, Finset.sum_const_zero]

/-- 三个半迹投影共用一个阶恰为五的酉元。 -/
theorem unitary_average_five (P : Fin 3 → M) (hP : HalfInput F.tr P) :
    ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧ V ^ 5 = 1 ∧ orderOf V = 5 ∧
      ∀ i : Fin 3, (5 : ℂ)⁻¹ • (∑ l : Fin 5, V ^ l.val * P i * star V ^ l.val) =
        (1 / 2 : ℝ) • (1 : M) := by
  obtain ⟨V, hl, hr, hp, ho, avg, _⟩ := unitary_average_five_with_center F P hP
  exact ⟨V, hl, hr, hp, ho, avg⟩

/-- 少于四块时等迹分块的全称命题不成立，五块时成立。 -/
theorem bounds_four_to_five : (∀ n < 4, ¬ Target F.tr n) ∧ Target F.tr 5 :=
  ⟨fun _ hn => U03.not_target F hn, result F⟩

/-- 下界见证适用于任意共同半压缩分块。上界对每个输入给出五等块和五阶酉平均。 -/
theorem bounds_four_to_five_witnesses :
    (∃ P : Fin 3 → M, HalfInput F.tr P ∧
      ∀ (n : ℕ) (E : Fin n → M), Partition (1 : M) E →
        (∀ j i, comp (E j) (P i) = (1 / 2 : ℝ) • E j) → 4 ≤ n) ∧
    (∀ P : Fin 3 → M, HalfInput F.tr P → EqualBlocks F.tr P 5 ∧
      ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧ V ^ 5 = 1 ∧ orderOf V = 5 ∧
        ∀ i : Fin 3, (5 : ℂ)⁻¹ • (∑ l : Fin 5, V ^ l.val * P i * star V ^ l.val) =
          (1 / 2 : ℝ) • (1 : M)) := by
  obtain ⟨P, hP, _, lower⟩ := U03.result F
  exact ⟨⟨P, hP, lower⟩, fun Q hQ => ⟨result F Q hQ, unitary_average_five F Q hQ⟩⟩

end Compression.Work.L45
