import LowerFive.S2_Cauchy

/-! Boundary residues of the compressed law. The two endpoints require one
less power of iε than the other points of the real line. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b x : M}

theorem residue_eq_zero {r σ t m : ℝ} (hm : 0 ≤ m)
    (hσ : 0 ≤ σ) (hr : 2*r ≤ 1-σ) (C : ℂ → ℂ)
    (hp : ∀ z : ℂ, 0 < z.im → polynomial r σ z (C z) = 0)
    (hl : Tendsto (fun ε => stepI ε * C (vert t ε)) (𝓝[>] 0) (𝓝 (m : ℂ))) :
    m = 0 := by
  by_contra hn
  have hm' : 0 < m := hm.lt_of_ne (Ne.symm hn)
  have hs : (t : ℂ)^2 = 1 := by
    have ht := ((((tendsto_vert t).pow 2).sub_const (1 : ℂ)).mul (hl.pow 2)).add
      (((((tendsto_vert t).const_mul (1-2*(r:ℂ))).add_const (σ:ℂ)).mul hl).mul tendsto_step)
    have hu := ht.sub ((tendsto_step.pow 2).mul_const ((r:ℂ)*(1-r)))
    have hz : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0)
        (𝓝 (((t:ℂ)^2-1)*(m:ℂ)^2)) := by
      simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, add_zero, sub_zero] at hu
      apply hu.congr'
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have he := hp (vert t ε) (by rw [im_vert]; exact hε)
      unfold polynomial at he
      linear_combination (stepI ε)^2 * he
    have eq := tendsto_nhds_unique hz tendsto_const_nhds
    exact sub_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right
      (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hn)))
  have ht := (((tendsto_vert t).add_const (t:ℂ)).mul (hl.pow 2)).add
    ((((tendsto_vert t).const_mul (1-2*(r:ℂ))).add_const (σ:ℂ)).mul hl)
  have hu := ht.sub (tendsto_step.mul_const ((r:ℂ)*(1-r)))
  have hz : Tendsto (fun _ : ℝ => (0 : ℂ)) (𝓝[>] 0)
      (𝓝 (((t:ℂ)+t)*(m:ℂ)^2 + ((1-2*(r:ℂ))*t+σ)*m)) := by
    simp only [zero_mul, sub_zero] at hu
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have he := hp (vert t ε) (by rw [im_vert]; exact hε)
    unfold polynomial at he
    rw [show (vert t ε)^2 - 1 = (vert t ε + t) * stepI ε by
      unfold vert
      linear_combination hs] at he
    linear_combination stepI ε * he
  have eq := tendsto_nhds_unique hz tendsto_const_nhds
  have eq' : (t+t)*m^2 + ((1-2*r)*t+σ)*m = 0 := by exact_mod_cast eq
  have e : t^2 = 1 := by exact_mod_cast hs
  rcases sq_eq_one_iff.mp e with h | h
  · rw [h] at eq'
    nlinarith [mul_nonneg (show 0 ≤ 1-2*r+σ by linarith) hm]
  · rw [h] at eq'
    nlinarith [mul_nonneg (show 0 ≤ 1-2*r-σ by linarith) hm]

theorem compression_atomless {r σ : ℝ} (hb : Projection b)
    (hs : star x = x) (hx : x * x = 1) (ht : F.tr b = r)
    (hσ : 0 ≤ σ) (hr : 0 < r) (hval : 2*r ≤ 1-σ)
    (h : Alternating F b x r σ) (t : ℝ) :
    comp b (F.spectral (comp b x) {t}) = 0 := by
  have hp := (spectral_corner_piece F hb (corner_comp hb x) (sa_comp hb hs)
    (measurableSet_singleton t)).proj
  apply F.proj_zero hp
  apply residue_eq_zero (F.traceFacts.nonneg hp) hσ hval (cornerC F b (comp b x))
  · intro z hz
    exact cauchy_quadratic F hb hs hx ((tau_sa F hb.sa).trans (by rw [ht]))
      (Complex.ofReal_ne_zero.mpr hr.ne') h hz
  · rw [← tau_sa F hp.sa]
    exact corner_residue F hb (corner_comp hb x) (sa_comp hb hs) t

omit [WStarAlgebra M] in
theorem proj_one : Projection (1 : M) := ⟨one_mul _,star_one _⟩

omit [WStarAlgebra M] in
theorem piece_one (hb : Projection b) : Piece b (1 : M) := ⟨hb,mul_one _,one_mul _⟩

theorem spectral_scalar (t : ℝ) : F.spectral ((t : ℂ) • (1 : M)) {t} = 1 := by
  let a := (t : ℂ) • (1 : M)
  have hs : star a = a := by simp [a]
  have ht := corner_residue F proj_one ⟨one_mul a, mul_one a⟩ hs t
  have he : Tendsto (fun ε => stepI ε * cornerC F 1 a (vert t ε)) (𝓝[>] 0) (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hz : 0 < (vert t ε).im := by rw [im_vert]; exact hε
    have hu := cornerR_left F proj_one ⟨one_mul a, mul_one a⟩ hs hz
    rw [show vert t ε • (1 : M) - a = stepI ε • (1:M) by
      simp only [vert, a, add_smul, add_sub_cancel_left], mul_smul_comm, mul_one] at hu
    simpa only [cornerC, map_smul, smul_eq_mul, F.one] using (congrArg F.tau hu).symm
  have ht' := tendsto_nhds_unique ht he
  rw [comp, one_mul, mul_one] at ht'
  exact F.piece_eq (piece_one (F.spectral_proj hs (measurableSet_singleton t))) proj_one
    (by rw [II1.tr_eq_re,ht',F.traceFacts.one]; rfl)

theorem spectral_fixes {H y : M} (hs : star H = H) (t : ℝ) (hy : H * y = (t:ℂ) • y) :
    F.spectral H {t} * y = y := by
  have hv : H * y = y * ((t:ℂ) • (1:M)) := by rw [mul_smul_comm, mul_one, hy]
  have he : F.spectral H {t} * y = y * F.spectral ((t:ℂ) • (1:M)) {t} :=
    F.borel.intertwine hs (by simp) hv (validChi _ (measurableSet_singleton t))
      (validChi _ (measurableSet_singleton t))
  rw [he, spectral_scalar, mul_one]

theorem spectral_eigen {H : M} (hs : star H = H) (t : ℝ) :
    H * F.spectral H {t} = (t:ℂ) • F.spectral H {t} := by
  have hm := validChi H (measurableSet_singleton t)
  have hc : ValidBorel H (fun _ => (t : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  have hv : ValidBorel H (fun u => (u : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖H‖, fun u hu => by simpa using hu⟩
  have he : (fun u : ℝ => (u:ℂ) * chi {t} u) = fun u => (t:ℂ) * chi {t} u := by
    funext u
    by_cases h : u = t <;> simp [chi,h]
  have h := congrArg (F.borel.val H) he
  rw [F.borel.prod hs hv hm, F.borel.prod hs hc hm, F.borel.coord hs, F.borel.scalar hs,
    smul_mul_assoc, one_mul] at h
  exact h

theorem no_eigen {H y : M} (hs : star H = H) (t : ℝ)
    (ha : comp b (F.spectral H {t}) = 0) (hy : b*y = y) (he : H*y = (t:ℂ) • y) : y = 0 := by
  have eq := congrArg (· * y) ha
  dsimp only at eq
  rw [comp, mul_assoc, hy, mul_assoc, spectral_fixes F hs t he, hy, zero_mul] at eq
  exact eq

/-- Affine pushforward to the law of b(1+x)b/2. -/
theorem projection_compression_atomless {c : M} (hb : Projection b) (hc : Projection c)
    (ha : ∀ t : ℝ, comp b (F.spectral (comp b ((2:ℝ) • c - 1)) {t}) = 0) (t : ℝ) :
    comp b (F.spectral (comp b c) {t}) = 0 := by
  have hh := corner_comp hb c
  have hs := sa_comp hb hc.sa
  let y := comp b (F.spectral (comp b c) {t})
  have hy : b*y = y := (corner_comp hb _).1
  have he : comp b c * y = (t:ℂ) • y := by
    dsimp [y]
    rw [show comp b (F.spectral (comp b c) {t}) = b * F.spectral (comp b c) {t} * b from rfl,
      ← mul_assoc, ← mul_assoc, hh.2, spectral_eigen F hs, smul_mul_assoc]
    have h := congrArg (· * b) (F.fc_commute hs (hh.2.trans hh.1.symm)
      (validChi _ (measurableSet_singleton t)))
    change F.spectral (comp b c) {t} * b * b = b * F.spectral (comp b c) {t} * b at h
    rw [mul_assoc, hb.sq] at h
    rw [← h, Complex.coe_smul]
  have sx : star ((2:ℝ) • c - 1) = (2:ℝ) • c - 1 := by simp [hc.sa]
  apply no_eigen F (sa_comp hb sx) (2*t-1) (ha _) hy
  rw [comp_sub,comp_smul,comp_id hb,sub_mul,smul_mul_assoc,he,hy, ← Complex.coe_smul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  module

end Compression.LowerFive.Ch02_03_04
