import LowerFive.S2_Read

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


theorem sin_bound (x : ℝ) : |Real.sin x| ≤ |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Real.sin) (f' := Real.cos) (C := (1:ℝ))
    (fun t _ => (sin_deriv t).hasDerivWithinAt)
    (fun t _ => by simpa using Real.abs_cos_le_one t)
    convex_univ (mem_univ (0:ℝ)) (mem_univ x)
  simpa using h

theorem trig_theta {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    Real.cos (theta x) = 2*x-1 ∧ Real.sin (theta x) = 2*off x := by
  refine ⟨Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2]),?_⟩
  rw [theta,Real.sin_arccos,show 1-(2*x-1)^2=2^2*(x*(1-x)) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rfl

theorem chord_bound {x y δ : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1)
    (ha : |theta x - theta y| ≤ 2*δ) :
    |(x-y)*(x-y)+(off x-off y)*(off x-off y)| ≤ δ^2 := by
  have h : (x-y)*(x-y)+(off x-off y)*(off x-off y) =
      Real.sin ((theta x - theta y)/2)^2 := by
    rw [Real.sin_sq_eq_half_sub,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
      Real.cos_sub,(trig_theta hx).1,(trig_theta hy).1,(trig_theta hx).2,(trig_theta hy).2]
    nlinarith [off_sq hx,off_sq hy]
  rw [h,abs_of_nonneg (sq_nonneg _)]
  apply sq_le_sq'
  · have h' := sin_bound ((theta x - theta y)/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
    linarith [(abs_le.mp h').1]
  · have h' := sin_bound ((theta x - theta y)/2)
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h'
    linarith [(abs_le.mp h').2]

variable (F : II1 M) {b c H u : M} {f g : ℝ → ℝ}

def rotate (b u H : M) (f : ℝ → ℝ) :=
  matrixP b u (readReal F b H f) (readReal F b H (fun t => off (f t)))

theorem rotate_spec (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hH : InCorner b H) (hs : star H=H) (hf : BoundedReal f)
    (hr : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    Projection (rotate F b u H f) ∧ F.tr (rotate F b u H f) = F.tr b := by
  have hk := off_bounded hf
  exact ⟨matrixP_proj hb hu (read_corner F hb _ _) (read_corner F hb _ _)
    (read_sa F hb hs hf) (read_sa F hb hs hk) (read_off_sq F hb hH hs hf hr)
    (read_commute F hb hH hs hf hk),
    matrixP_trace F hb hu (read_corner F hb _ _) (read_corner F hb _ _)⟩

theorem rotate_norm (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hH : InCorner b H) (hs : star H=H) (hf : BoundedReal f)
    (hr : ∀ t, f t ∈ Icc (0:ℝ) 1) {δ : ℝ} (hd : 0 < δ)
    (ha : ∀ t, |theta (f t) - theta t| ≤ 2*δ) :
    ‖rotate F b u H f - rotate F b u H clamp‖ < 2*δ := by
  have hk := off_bounded hf
  have hg := clamp_bounded
  have hj := off_bounded hg
  apply matrixP_norm hb hu (read_corner F hb _ _) (read_corner F hb _ _)
    (read_corner F hb _ _) (read_corner F hb _ _) (read_sa F hb hs hf)
    (read_sa F hb hs hk) (read_sa F hb hs hg) (read_sa F hb hs hj) _ hd
  · have hv := hf.sub hg
    have hw := hk.sub hj
    rw [← read_sub F b hs hf hg,← read_sub F b hs hk hj,← read_mul F hb hH hs hv hv,
      ← read_mul F hb hH hs hw hw,← read_add F b hs (hv.mul hv) (hw.mul hw)]
    exact read_bound F hb hs ((hv.mul hv).add (hw.mul hw)) fun t =>
      chord_bound (hr t) (clamp_range _) (by rw [theta_clamp]; exact ha t)
  · rw [← read_sub F b hs hf hg,← read_sub F b hs hk hj]
    exact read_commute F hb hH hs (hf.sub hg) (hk.sub hj)

theorem rotate_origin (hb : Projection b) (hc : Projection c)
    (ht : F.tr b = 1/2) (ha : ∀ t : ℝ, comp b (F.spectral (comp b c) {t})=0) :
    let u := (F.pol (cross b c)).v
    EquivBy b (1-b) u ∧ rotate F b u (comp b c) clamp = c := by
  obtain ⟨hp,hn⟩ := compression_disjoint F hb hc ha
  obtain ⟨hu,hm,hk,he⟩ := polar_form F hb hc ht hp hn
  have hsq := read_off_sq F hb (corner_comp hb c) (sa_comp hb hc.sa) clamp_bounded clamp_range
  dsimp only at hsq
  have hid := read_clamp F hb hc (ha 0)
  rw [hid] at hsq
  have hpos := read_pos F hb (sa_comp hb hc.sa) (off_bounded clamp_bounded)
    (fun _ => Real.sqrt_nonneg _)
  refine ⟨hu,?_⟩
  rw [rotate,hid,positive_root_eq hpos hm (hsq.trans hk.symm)]
  exact he.symm

end Compression.LowerFive.Ch02_03_04
