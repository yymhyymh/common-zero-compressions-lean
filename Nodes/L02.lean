import Approved

/-! L02　两个矩形共用一次维数损失（下册第 12–13 页）。
源、目标分别切片，允许两个投影相交。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L02

set_option autoImplicit false

/-- 第 13 页末段。缩到 d₀ M c₀ 再取子矩形，与直接取子矩形相同。 -/
theorem restrict_rectangle {M : Type*} [Ring M] [StarRing M] {p q c₀ d₀ : M}
    (hp : Piece p c₀) (hq : Piece q d₀) (T : M) :
    q * (d₀ * T * c₀) * p = q * T * p := by
  rw [← mul_assoc, hq.cutleft, mul_assoc, hp.left]

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {c d : M}

/-- 在每个允许的步数 j，保留原递推状态，并用同一组见证读出式 (2.2)。
R 是未使用的目标，第二条矩形在 R 内的像只来自增量 u。 -/
theorem two_state_factor (hc : Projection c) (hd : Projection d) (heq : F.tr c = F.tr d)
    (S₁ S₂ : M) {δ : ℝ} (hδ : 0 ≤ δ) (j : ℕ) (hj : (j : ℝ) * δ ≤ F.tr d) :
    TwoState F.tr c d S₁ S₂ δ j ∧
    ∃ P W, Piece P c ∧ Piece W d ∧ F.tr P = j * δ ∧ F.tr W = j * δ ∧
      (d - W) * S₁ * P = 0 ∧ F.rk ((d - W) * S₂ * P) ≤ δ := by
  have state := Book.two_state F.kernelSlice hc hd heq S₁ S₂ hδ j hj
  refine ⟨state, ?_⟩
  obtain ⟨P, R, u, hP, hR, hu, tP, tR, tu, h₁, h₂⟩ := state
  refine ⟨P, d - R, hP, hR.compl hd, tP, ?_, ?_, ?_⟩
  · rw [map_sub, tR, sub_sub_cancel]
  · rwa [sub_sub_cancel]
  · rw [sub_sub_cancel, h₂]
    exact (F.rk_mul_right (R * S₂) u).trans ((F.rk_proj hu).le.trans tu)

/-- 等质量情形。共享证明通过 two_maps 使用与上面相同的核切片递推。 -/
theorem two_rectangles_eq (hc : Projection c) (hd : Projection d) (heq : F.tr c = F.tr d)
    (S₁ S₂ : M) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y < F.tr d) :
    ∃ p q, Piece p c ∧ Piece q d ∧ F.tr p = x ∧ F.tr q = y ∧
      q * S₁ * p = 0 ∧ q * S₂ * p = 0 :=
  F.two_rectangles hc hd heq S₁ S₂ hx hy h

/-- x = 0 时直接取 p = 0，目标片可取到整个 d。 -/
theorem two_rectangles_x_zero (c : M) (hd : Projection d) (S₁ S₂ : M)
    {y : ℝ} (hy : 0 ≤ y) (hle : y ≤ F.tr d) :
    ∃ q, Piece 0 c ∧ Piece q d ∧ F.tr 0 = 0 ∧ F.tr q = y ∧
      q * S₁ * 0 = 0 ∧ q * S₂ * 0 = 0 := by
  obtain ⟨q, hq, tq⟩ := F.cuts hd y hy hle
  exact ⟨q, ⟨⟨zero_mul _, star_zero _⟩, zero_mul _, mul_zero _⟩, hq,
    map_zero _, tq, mul_zero _, mul_zero _⟩

/-- y = 0 时直接取 q = 0，源片可取到整个 c。 -/
theorem two_rectangles_y_zero (hc : Projection c) (d S₁ S₂ : M)
    {x : ℝ} (hx : 0 ≤ x) (hle : x ≤ F.tr c) :
    ∃ p, Piece p c ∧ Piece 0 d ∧ F.tr p = x ∧ F.tr 0 = 0 ∧
      0 * S₁ * p = 0 ∧ 0 * S₂ * p = 0 := by
  obtain ⟨p, hp, tp⟩ := F.cuts hc x hx hle
  exact ⟨p, hp, ⟨⟨zero_mul _, star_zero _⟩, zero_mul _, mul_zero _⟩,
    tp, map_zero _, by simp, by simp⟩

/-- 两侧都切到较小的质量，然后对两个缩回的矩形用等质量引理。 -/
theorem two_rectangles_unequal (hc : Projection c) (hd : Projection d)
    (S₁ S₂ : M) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y < min (F.tr c) (F.tr d)) :
    ∃ p q, Piece p c ∧ Piece q d ∧ F.tr p = x ∧ F.tr q = y ∧
      q * S₁ * p = 0 ∧ q * S₂ * p = 0 := by
  let a := min (F.tr c) (F.tr d)
  have ha : 0 ≤ a := (add_nonneg hx hy).trans h.le
  obtain ⟨c₀, hc₀, tc⟩ := F.cuts hc a ha (min_le_left _ _)
  obtain ⟨d₀, hd₀, td⟩ := F.cuts hd a ha (min_le_right _ _)
  obtain ⟨p, q, hp, hq, tp, tq, z₁, z₂⟩ :=
    two_rectangles_eq F hc₀.proj hd₀.proj (tc.trans td.symm)
      (d₀ * S₁ * c₀) (d₀ * S₂ * c₀) hx hy (by rw [td]; exact h)
  rw [restrict_rectangle hp hq] at z₁ z₂
  exact ⟨p, q, hp.trans hc₀, hq.trans hd₀, tp, tq, z₁, z₂⟩

/-- 与 L01.sigma 定义相同的半角归一迹。两侧使用同一个比例。 -/
theorem two_rectangles_sigma (hc : Projection c) (hd : Projection d)
    (S₁ S₂ : M) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x + y < min (2 * F.tr c) (2 * F.tr d)) :
    ∃ p q, Piece p c ∧ Piece q d ∧ 2 * F.tr p = x ∧ 2 * F.tr q = y ∧
      q * S₁ * p = 0 ∧ q * S₂ * p = 0 := by
  obtain ⟨hc', hd'⟩ := lt_min_iff.mp h
  have hhalf : x / 2 + y / 2 < min (F.tr c) (F.tr d) :=
    lt_min (by linarith) (by linarith)
  obtain ⟨p, q, hp, hq, tp, tq, z₁, z₂⟩ :=
    two_rectangles_unequal F hc hd S₁ S₂ (div_nonneg hx zero_le_two)
      (div_nonneg hy zero_le_two) hhalf
  exact ⟨p, q, hp, hq, by rw [tp, mul_div_cancel₀ _ two_ne_zero],
    by rw [tq, mul_div_cancel₀ _ two_ne_zero], z₁, z₂⟩

/-- L02 汇总。等迹条件仅用于前两项。 -/
theorem result (hc : Projection c) (hd : Projection d) (S₁ S₂ : M) :
    (F.tr c = F.tr d → ∀ (δ : ℝ), 0 ≤ δ → ∀ j : ℕ, (j : ℝ) * δ ≤ F.tr d →
      TwoState F.tr c d S₁ S₂ δ j ∧
      ∃ P W, Piece P c ∧ Piece W d ∧ F.tr P = j * δ ∧ F.tr W = j * δ ∧
        (d - W) * S₁ * P = 0 ∧ F.rk ((d - W) * S₂ * P) ≤ δ) ∧
    (F.tr c = F.tr d → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y < F.tr d →
      ∃ p q, Piece p c ∧ Piece q d ∧ F.tr p = x ∧ F.tr q = y ∧
        q * S₁ * p = 0 ∧ q * S₂ * p = 0) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y < min (F.tr c) (F.tr d) →
      ∃ p q, Piece p c ∧ Piece q d ∧ F.tr p = x ∧ F.tr q = y ∧
        q * S₁ * p = 0 ∧ q * S₂ * p = 0) ∧
    (∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x + y < min (2 * F.tr c) (2 * F.tr d) →
      ∃ p q, Piece p c ∧ Piece q d ∧ 2 * F.tr p = x ∧ 2 * F.tr q = y ∧
        q * S₁ * p = 0 ∧ q * S₂ * p = 0) :=
  ⟨fun heq _ => two_state_factor F hc hd heq S₁ S₂,
    fun heq _ _ => two_rectangles_eq F hc hd heq S₁ S₂,
    fun _ _ => two_rectangles_unequal F hc hd S₁ S₂,
    fun _ _ => two_rectangles_sigma F hc hd S₁ S₂⟩

end Compression.Work.L02
