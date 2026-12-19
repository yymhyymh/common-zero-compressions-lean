import Approved

/-! U01　中心化与零压缩的有限合并（上册第 7、8 页） -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U01

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {P : Fin 3 → M}

/-- 三个半迹投影中心化后成为迹零对称元。 -/
theorem center_sym_II1 (hP : HalfInput F.tr P) : SymInput F.tr (center P) :=
  Book.center_sym F.traceFacts hP

-- 纯代数引理也取因子数据为首个显式参数，记作 _F 表示证明无需用迹。
/-- 零压缩与半压缩的逐项等价只要求压缩元 e 是投影。 -/
theorem centered_zero_iff_II1 (_F : II1 M) {P : Fin 3 → M} {e : M}
    (he : Projection e) (i : Fin 3) :
    comp e (center P i) = 0 ↔ comp e (P i) = (1 / 2 : ℝ) • e :=
  Book.centered_zero_iff he i

/-- 双边吸收足以把共同零压缩传给子片。 -/
theorem zero_sub_II1 (_F : II1 M) {X : Fin 3 → M} {e a : M}
    (h : ZeroOn X e) (ha : a * e = a) (hb : e * a = a) : ZeroOn X a :=
  Book.zero_sub h ha hb

theorem merge_proj_II1 (_F : II1 M) {e f : M}
    (he : Projection e) (hf : Projection f) (ho : e * f = 0) : Projection (e + f) :=
  Book.merge_proj he hf ho

/-- 对自伴族，合并两个正交零块只需检验一个方向的交叉项。 -/
theorem merge_iff_II1 (_F : II1 M) {X : Fin 3 → M} {e f : M}
    (he : Projection e) (hf : Projection f) (ho : e * f = 0)
    (hX : ∀ i, star (X i) = X i) (ze : ZeroOn X e) (zf : ZeroOn X f) :
    ZeroOn X (e + f) ↔ ∀ i, f * X i * e = 0 :=
  Book.merge_iff he hf ho hX ze zf

/-- 有限正交和是投影。检验所有有序对（含对角项）时，X 无需自伴。 -/
theorem finite_merge_II1 (_F : II1 M) {X : Fin 3 → M} {ι : Type*} {E : ι → M}
    (hE : OrthogonalFamily E) (s : Finset ι) :
    Projection (∑ j ∈ s, E j) ∧
      (ZeroOn X (∑ j ∈ s, E j) ↔ ∀ j ∈ s, ∀ k ∈ s, ∀ i, E j * X i * E k = 0) := by
  have right (j) (hj : j ∈ s) : E j * (∑ k ∈ s, E k) = E j := by
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem j hj, (hE.proj j).sq]
    exact fun k _ hkj => hE.sep j k hkj.symm
  have left (k) (hk : k ∈ s) : (∑ j ∈ s, E j) * E k = E k := by
    rw [Finset.sum_mul, Finset.sum_eq_single_of_mem k hk, (hE.proj k).sq]
    exact fun j _ hjk => hE.sep j k hjk
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl right
  · rw [star_sum]
    exact Finset.sum_congr rfl fun j _ => (hE.proj j).sa
  · intro hz j hj k hk i
    calc
      E j * X i * E k = E j * comp (∑ l ∈ s, E l) (X i) * E k := by
        rw [comp, ← mul_assoc (E j), ← mul_assoc (E j), right j hj,
          mul_assoc _ (∑ l ∈ s, E l) (E k), left k hk]
      _ = 0 := by rw [hz i, mul_zero, zero_mul]
  · intro h i
    rw [comp, Finset.mul_sum]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_eq_zero fun j hj => h j hj k hk i

/-- 对任意块数，原分块及其等迹条件在还原半压缩时保持不变。 -/
theorem from_zero_II1 {n : ℕ} (h : EqualZero F.tr (center P) n) :
    EqualBlocks F.tr P n :=
  Book.from_zero h

/-- 汇总半迹输入的中心化、压缩换算、子片、正交合并和等迹分块还原。 -/
theorem result (hP : HalfInput F.tr P) :
    SymInput F.tr (center P) ∧
    (∀ e : M, Projection e → ∀ i, comp e (center P i) = 0 ↔ comp e (P i) = (1 / 2 : ℝ) • e) ∧
    (∀ e a : M, ZeroOn (center P) e → a * e = a → e * a = a → ZeroOn (center P) a) ∧
    (∀ e f : M, Projection e → Projection f → e * f = 0 →
      Projection (e + f) ∧ (ZeroOn (center P) e → ZeroOn (center P) f →
        (ZeroOn (center P) (e + f) ↔ ∀ i, f * center P i * e = 0))) ∧
    (∀ n : ℕ, EqualZero F.tr (center P) n → EqualBlocks F.tr P n) := by
  have hX := center_sym_II1 F hP
  exact ⟨hX, fun _ he => centered_zero_iff_II1 F he,
    fun _ _ => zero_sub_II1 F,
    fun _ _ he hf ho => ⟨merge_proj_II1 F he hf ho,
      merge_iff_II1 F he hf ho (fun i => (hX i).1)⟩,
    fun _ => from_zero_II1 F⟩

end Compression.Work.U01
