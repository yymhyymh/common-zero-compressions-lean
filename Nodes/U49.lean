import Approved
import Nodes.U13
import Nodes.U48

/-! U49 · 上册第 25、26、106 页。在原半角内只对 Y = p (X 2) p 调迹。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U49

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

/-- 解包原始三分解，接入全迹和核内切片。 -/
theorem chartSix_of_rawSix (X : Fin 3 → M) (hX : SymInput F.tr X) (raw : RawSix X) :
    ChartSix F.tr X := by
  obtain ⟨p, q, w, A, H, hA⟩ := raw
  exact chartSix_of_unbalanced F.traceFacts F.kernelSlice hX H hA

section Balance
variable {X A : Fin 3 → M} {p q w : M}

/-- 第 26 页。允许初始零块，给出同一分解的全迹和半角归一迹。 -/
theorem equal_side_of_raw (hX : SymInput F.tr X) (H : Chart X p q w) (hA : Side X p A) :
    ∃ B, Side X p B ∧ (∀ j, F.tr (B j) = 1/6) ∧ ∀ j, 2 * F.tr (B j) = 1/3 := by
  have total : ∑ _ : Fin 3, (1 : ℝ)/6 = F.tr p := by
    rw [Fin.sum_univ_three, H.trace_half F.traceFacts]
    norm_num
  obtain ⟨B, hB, tB, _⟩ := U13.side_balance F (H.y_sa (hX 2).1) total hA
    (fun _ _ _ _ => rfl)
  exact ⟨B, hB, tB, fun j => by rw [tB j]; norm_num⟩

/-- 第 106 页。此处 r 是半角归一行迹，对应 U48.three_blocks 的全迹参数 r/2。
    依次从 J₁、J₂ 向第三块移片，第二次取核时第三块已经扩大。 -/
theorem equal_side_two_steps (hX : SymInput F.tr X) (H : Chart X p q w) (hA : Side X p A)
    {r : ℝ} (hr : 0 < r ∧ r < 1/100)
    (t₁ : F.tr (A 0) = 1/4 - r) (t₂ : F.tr (A 1) = 1/4 - 5*r/2)
    (td : F.tr (A 2) = 7*r/2) :
    ∃ u v : M,
      Piece u (A 0) ∧ F.tr u = 1/12 - r ∧ A 2 * comp p (X 2) * u = 0 ∧
      Side X p (shift A 0 2 u) ∧
      Piece v (A 1) ∧ F.tr v = 1/12 - 5*r/2 ∧ (A 2 + u) * comp p (X 2) * v = 0 ∧
      let B := shift (shift A 0 2 u) 1 2 v
      Side X p B ∧ (∀ j, F.tr (B j) = 1/6) ∧ ∀ j, 2 * F.tr (B j) = 1/3 := by
  have hY := H.y_sa (hX 2).1
  have pos₁ : 0 < 1/12 - r := by linarith only [hr.2]
  have pos₂ : 0 < 1/12 - 5*r/2 := by linarith only [hr.2]
  obtain ⟨u, hu, tu, zu⟩ := F.kernelSlice (hA.proj 0) (hA.proj 2) (comp p (X 2))
    (1/12 - r) pos₁.le (by linarith only [t₁, td, hr.2])
  let D := shift A 0 2 u
  have hD : Side X p D := hA.shift_ok (by decide : (0 : Fin 3) ≠ 2) hu hY zu
  have tD : F.tr (D 2) = 1/12 + 5*r/2 := by
    change F.tr (A 2 + u) = _
    rw [map_add, td, tu]
    ring
  have tJ : F.tr (D 1) = 1/4 - 5*r/2 := t₂
  obtain ⟨v, hv, tv, zv⟩ := F.kernelSlice (hD.proj 1) (hD.proj 2) (comp p (X 2))
    (1/12 - 5*r/2) pos₂.le (by linarith only [tJ, tD, pos₂])
  let B := shift D 1 2 v
  have hB : Side X p B := hD.shift_ok (by decide : (1 : Fin 3) ≠ 2) hv hY zv
  have tB (j : Fin 3) : F.tr (B j) = 1/6 := by
    fin_cases j
    · change F.tr (A 0 - u) = _
      rw [map_sub, t₁, tu]
      ring
    · change F.tr (D 1 - v) = _
      rw [map_sub, tJ, tv]
      ring
    · change F.tr (D 2 + v) = _
      rw [map_add, tD, tv]
      ring
  exact ⟨u, v, hu, tu, zu, hD, hv, tv, zv, hB, tB, fun j => by rw [tB j]; norm_num⟩

end Balance

/-- U48 在给定因子内提供原始三分解，调迹后得到上册接口。 -/
theorem result (X : Fin 3 → M) (hX : SymInput F.tr X) : ChartSix F.tr X :=
  chartSix_of_rawSix F X hX (U48.result F X hX)

/-- 供 U50 传给 target_six_of_chart 的全称形式。 -/
theorem chartSix_all : ∀ X : Fin 3 → M, SymInput F.tr X → ChartSix F.tr X :=
  result F

end Compression.Work.U49
