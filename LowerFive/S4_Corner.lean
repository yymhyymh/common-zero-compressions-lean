import LowerFive.S4_Integrated

/-! Statements in the normalized corner, with independent signed heights. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work MeasureTheory Filter
open scoped Topology ComplexConjugate

theorem window_disks {t y y' : ℝ} (ht : t ∈ closedWindow)
    (hy : |y| ≤ 1/2048) (hy' : |y'| ≤ 1/2048) :
    ‖atHeight t y - ((1/2:ℝ):ℂ)‖ ≤ 1/1024 ∧
    ‖atHeight (-t) y' - ((-1/2:ℝ):ℂ)‖ ≤ 1/1024 := by
  have h : |t-1/2| ≤ 1/2048 := by
    rw [abs_le]; constructor <;> linarith [ht.1,ht.2]
  refine ⟨in_disk h hy,?_⟩
  rw [show atHeight (-t) y' = -atHeight t (-y') by
    apply Complex.ext <;> simp,neg_div,Complex.ofReal_neg,
    show -atHeight t (-y') - -((1/2:ℝ):ℂ) = -(atHeight t (-y') - ((1/2:ℝ):ℂ)) by abel,norm_neg]
  exact in_disk h (by rwa [abs_neg])

namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)
variable {t : ℝ} (U : Point (s W) t)

theorem expansion_corner (hz : U.z.im ≠ 0) :
    Tendsto (fun n => U08.cornerN2 F W.w (T.G' U - (T.B U + ∑ j ∈ Finset.range (n+1),
      T.B U*T.V U*(T.D U*T.V U)^j*T.B U))) atTop (𝓝 0) := by
  simpa only [U08.cornerN2_eq,zero_div] using
    (T.expansion U hz).div_const (Real.sqrt (F.tr W.w))

theorem resolvent_trace (hz : U.z.im ≠ 0) :
    ν W (T.G U.z) = ν W (T.invA*T.B U*T.invA) :=
  (T.G_trace U hz).trans (T.R_trace U).symm

theorem norm_gap (hz : U.z.im ≠ 0) :
    let d₂ := U08.cornerN2sq F W.w (T.D U)
    let v₂ := U08.cornerN2sq F W.w (T.V U)
    1-d₂*v₂ = U.z.im*U.L*v₂/(-U.b.im) ∧ 0 < 1-d₂*v₂ := by
  have d : U08.cornerN2sq F W.w (T.D U) = U.d2 := by
    have k := congrArg Complex.re (T.D_moment U)
    rw [ν,U08.cornerTau_re,Complex.ofReal_re,F.cornerTr_apply] at k
    exact k
  have v : U08.cornerN2sq F W.w (T.V U) = U.v2 := by
    have k := T.V_inner U U
    rw [Point.crossV,mul_assoc,Complex.conj_mul',← Complex.ofReal_pow,
      ← Complex.ofReal_pow,← Complex.ofReal_one,← Complex.ofReal_sub,
      ← Complex.ofReal_mul,mul_comm (1-s W^2),U.V_eq] at k
    have m := congrArg Complex.re k
    rw [ν,U08.cornerTau_re,Complex.ofReal_re,F.cornerTr_apply] at m
    exact m
  dsimp only
  rw [d,v]
  exact ⟨U.gap,sub_pos.mpr (U.strict hz)⟩

/-- Both the angle and its margin in normalized trace coordinates. -/
theorem window_angle :
    ∃ δ > (0:ℝ), ∃ ε₀ > (0:ℝ), ∀ t ∈ closedWindow, ∀ y y' : ℝ,
      0 < |y| → |y| < ε₀ → 0 < |y'| → |y'| < ε₀ →
      ∃ A : Point (s W) (1/2), ∃ B : Point (s W) (-1/2),
        A.z = atHeight t y ∧ B.z = atHeight (-t) y' ∧
        1/32 < ‖A.ratio-B.ratio‖ ∧
        ‖ν W (star (T.D A)*T.D B) * ν W (star (T.V A)*T.V B)‖ ≤ 1-δ := by
  have hs := (small_s W).1
  have hu := (small_s W).2
  have hp : 0 < p (s W) := by unfold p s; norm_num at hu; linarith
  refine ⟨Point.delta (s W),by unfold Point.delta; positivity,1/2048,by norm_num,?_⟩
  intro t ht y y' lo hi lo' hi'
  obtain ⟨a,b⟩ := window_disks ht hi.le hi'.le
  obtain ⟨A,ha⟩ := Point.exists_at (.inl rfl) hs hu a
  obtain ⟨B,hb⟩ := Point.exists_at (.inr rfl) hs hu b
  refine ⟨A,B,ha,hb,A.ratio_separated B,?_⟩
  rw [T.D_inner,T.V_inner]
  exact A.strict_angle B (by rw [ha,height_im];exact abs_pos.mp lo)
    (by rw [hb,height_im];exact abs_pos.mp lo')

theorem finite_word_bound {b : M} (hb : T.Poly (fixed (ι:=Samples W) b)) :
    ∃ C > (0:ℝ), ∀ t ∈ closedWindow, ∀ y y' : ℝ, 0 < |y| → |y| ≤ 1/2048 →
      0 < |y'| → |y'| ≤ 1/2048 →
      ‖ν W (star (T.G (atHeight t y)*b) * (b*T.G (atHeight (-t) y')))‖ ≤ C := by
  obtain ⟨C,hc,k⟩ := T.finite_opposite hb
  have pos := tw_pos W
  refine ⟨C/F.tr W.w,div_pos hc pos,?_⟩
  intro t ht y y' lo hi lo' hi'
  obtain ⟨a,c⟩ := window_disks ht hi hi'
  have h : (atHeight t y).im ≠ 0 := by rw [height_im]; exact abs_pos.mp lo
  have hcj : ‖conj (atHeight t y)-((1/2:ℝ):ℂ)‖ ≤ 1/1024 := by
    simpa only [map_sub,Complex.conj_ofReal] using
      (show ‖conj (atHeight t y-((1/2:ℝ):ℂ))‖ ≤ 1/1024 by rwa [Complex.norm_conj])
  rw [star_mul,T.G_star h,mul_assoc (star b),ν_cyc,← mul_assoc (T.G (conj (atHeight t y))),
    ν,U08.norm_cornerTau F (w_proj W) (w_ne W)]
  exact div_le_div_of_nonneg_right
    (k _ _ hcj c (by simpa using h) (by rw [height_im];exact abs_pos.mp lo')) pos.le

theorem kernel_integral_corner {b : M} (hb : T.Poly (fixed (ι:=Samples W) b)) :
    ∃ C > (0:ℝ), ∀ y : ℝ, 0 < y → y ≤ 1/2048 →
      (∫ t in closedWindow, U08.cornerN2sq F W.w (T.K y t b)) ≤ C := by
  obtain ⟨C,hc,h⟩ := (T.finite_opposite hb).kernel_integral
  refine ⟨C/F.tr W.w,div_pos hc (tw_pos W),fun y hy hu => ?_⟩
  unfold U08.cornerN2sq
  rw [integral_div]
  exact div_le_div_of_nonneg_right (h y hy hu) (tw_pos W).le

end Pullback
end Compression.LowerFive.Ch12_14
