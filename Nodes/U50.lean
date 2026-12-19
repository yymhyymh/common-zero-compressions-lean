import Approved
import Nodes.U02
import Nodes.U03
import Nodes.U48
import Nodes.U49

/-! U50 · 上册第 106 页。六等块、六阶酉平均与四块下界。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U50

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

/-- 将调迹后的三块与其镜像合并，得到全迹各为 1/6 的六个共同零块。 -/
theorem equalZero_six (X : Fin 3 → M) (hX : SymInput F.tr X) : EqualZero F.tr X 6 := by
  obtain ⟨_, _, _, _, a, b, hab, ta, tb⟩ := six_of_chart F.traceFacts (U49.result F X hX)
  exact six_of_rows a b hab ta tb

/-- 六等块主定理。 -/
theorem result : Target F.tr 6 :=
  target_six_of_chart F.traceFacts (U49.chartSix_all F)

/-- 直接把 U48 的原始三分解接入共享库，核对另一条推导。 -/
theorem target_six_via_bridge : Target F.tr 6 :=
  F.six_of_construction (U48.result F)

/-- 同一酉元同时平均三个投影及其中心化对称元。各块的全迹保证阶恰为六。 -/
theorem unitary_average_six_with_center (P : Fin 3 → M) (hP : HalfInput F.tr P) :
    ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧ V ^ 6 = 1 ∧ orderOf V = 6 ∧
      (∀ i : Fin 3, (6 : ℂ)⁻¹ • (∑ l : Fin 6, V ^ l.val * P i * star V ^ l.val) =
        (1 / 2 : ℝ) • (1 : M)) ∧
      (∀ i : Fin 3, (6 : ℂ)⁻¹ • (∑ l : Fin 6, V ^ l.val * center P i * star V ^ l.val) = 0) := by
  obtain ⟨E, hE, ht, hc⟩ := result F P hP
  have hne (j : Fin 6) : E j ≠ 0 := by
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
    have hz (j : Fin 6) : comp (E j) (center P i) = 0 :=
      (centered_zero_iff (hE.proj j) i).mpr (hc j i)
    rw [avg]
    change (∑ j, comp (E j) (center P i)) = _
    simp only [hz, Finset.sum_const_zero]

/-- 三个半迹投影共用一个阶恰为六的酉元。 -/
theorem unitary_average_six (P : Fin 3 → M) (hP : HalfInput F.tr P) :
    ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧ V ^ 6 = 1 ∧ orderOf V = 6 ∧
      ∀ i : Fin 3, (6 : ℂ)⁻¹ • (∑ l : Fin 6, V ^ l.val * P i * star V ^ l.val) =
        (1 / 2 : ℝ) • (1 : M) := by
  obtain ⟨V, hl, hr, hp, ho, avg, _⟩ := unitary_average_six_with_center F P hP
  exact ⟨V, hl, hr, hp, ho, avg⟩

/-- 等迹分块的全称命题在四块以下不成立，在六块时成立。 -/
theorem bounds_four_to_six : (∀ n < 4, ¬ Target F.tr n) ∧ Target F.tr 6 :=
  ⟨fun _ hn => U03.not_target F hn, result F⟩

/-- 下界见证适用于不要求等迹的分块。上界对每个输入同时给出六等块和酉平均。 -/
theorem bounds_four_to_six_witnesses :
    (∃ P : Fin 3 → M, HalfInput F.tr P ∧
      ∀ (n : ℕ) (E : Fin n → M), Partition (1 : M) E →
        (∀ j i, comp (E j) (P i) = (1 / 2 : ℝ) • E j) → 4 ≤ n) ∧
    (∀ P : Fin 3 → M, HalfInput F.tr P → EqualBlocks F.tr P 6 ∧
      ∃ V : M, star V * V = 1 ∧ V * star V = 1 ∧ V ^ 6 = 1 ∧ orderOf V = 6 ∧
        ∀ i : Fin 3, (6 : ℂ)⁻¹ • (∑ l : Fin 6, V ^ l.val * P i * star V ^ l.val) =
          (1 / 2 : ℝ) • (1 : M)) := by
  obtain ⟨P, hP, _, lower⟩ := U03.result F
  exact ⟨⟨P, hP, lower⟩, fun Q hQ => ⟨result F Q hQ, unitary_average_six F Q hQ⟩⟩

end Compression.Work.U50
