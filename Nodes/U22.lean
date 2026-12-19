import Approved

/-! U22 连续奇映射的零点。两种球面的对跖映射都由环境空间的取负诱导。
一般维数的零点定理使用 A01，零维和多项式接口独立证明。 -/
open Compression.Library
namespace Compression.Work.U22

set_option autoImplicit false

theorem coordSphere_nonempty (q : ℕ) : (coordSphere q).Nonempty := by
  refine ⟨fun i => if i = 0 then 1 else 0, ?_⟩
  simp [coordSphere, ite_pow]

theorem coordSphere_antipodal {q : ℕ} {z : Fin (q + 1) → ℝ}
    (hz : z ∈ coordSphere q) : -z ∈ coordSphere q := by
  simpa only [coordSphere, Set.mem_setOf_eq, Pi.neg_apply, neg_sq] using hz

theorem coordSphere_ne_zero {q : ℕ} {z : Fin (q + 1) → ℝ}
    (hz : z ∈ coordSphere q) : z ≠ 0 := by
  rintro rfl
  simp [coordSphere] at hz

/-- 欧氏单位球面的坐标满足平方和为一。 -/
theorem mem_sphere_iff_coordSphere {q : ℕ} (z : EuclideanSpace ℝ (Fin (q + 1))) :
    z ∈ Metric.sphere 0 1 ↔ (fun i => z i) ∈ coordSphere q := by
  simp only [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq, Real.norm_eq_abs,
    sq_abs, Real.sqrt_eq_one, coordSphere, Set.mem_setOf_eq]

/-- 将取坐标的连续线性等价限制到球面。 -/
noncomputable def sphereHomeomorph (q : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 ≃ₜ coordSphere q :=
  (EuclideanSpace.equiv (Fin (q + 1)) ℝ).toHomeomorph.subtype
    (fun z => mem_sphere_iff_coordSphere z)

theorem coordSphere_compact (q : ℕ) : IsCompact (coordSphere q) := by
  apply (EuclideanSpace.equiv (Fin (q + 1)) ℝ).toHomeomorph.isCompact_preimage.mp
  convert isCompact_sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 using 1
  exact Set.ext fun z => (mem_sphere_iff_coordSphere z).symm

/-- 零维时任意函数都在正端点取零值。 -/
theorem odd_zero_zero (f : (Fin 1 → ℝ) → Fin 0 → ℝ) :
    ∃ z ∈ coordSphere 0, f z = 0 := by
  refine ⟨![1], ?_, funext fun i => Fin.elim0 i⟩
  simp [coordSphere, Fin.sum_univ_one]

theorem odd_zero_coord (q : ℕ) (f : (Fin (q + 1) → ℝ) → Fin q → ℝ)
    (hc : ContinuousOn f (coordSphere q))
    (ho : ∀ z ∈ coordSphere q, f (-z) = -f z) :
    ∃ z ∈ coordSphere q, f z = 0 :=
  Compression.Library.borsukUlam q f hc ho

theorem odd_zero_components (q : ℕ) (g : Fin q → (Fin (q + 1) → ℝ) → ℝ)
    (hc : ∀ i, ContinuousOn (g i) (coordSphere q))
    (ho : ∀ i, ∀ z ∈ coordSphere q, g i (-z) = -g i z) :
    ∃ z ∈ coordSphere q, ∀ i, g i z = 0 := by
  obtain ⟨z, hz, h⟩ := odd_zero_coord q (fun z i => g i z)
    (continuousOn_pi.mpr hc) (fun z hz => funext fun i => ho i z hz)
  exact ⟨z, hz, fun i => congrFun h i⟩

/-- 只保留前 m 个测试，其余坐标恒为零。 -/
theorem odd_zero_le {m q : ℕ} (hm : m ≤ q) (f : (Fin (q + 1) → ℝ) → Fin m → ℝ)
    (hc : ContinuousOn f (coordSphere q))
    (ho : ∀ z ∈ coordSphere q, f (-z) = -f z) :
    ∃ z ∈ coordSphere q, f z = 0 := by
  let g (i : Fin q) (z : Fin (q + 1) → ℝ) := if h : i.val < m then f z ⟨i.val, h⟩ else 0
  have hgc (i : Fin q) : ContinuousOn (g i) (coordSphere q) := by
    by_cases h : i.val < m
    · simpa only [g, dif_pos h] using continuousOn_pi.mp hc ⟨i.val, h⟩
    · simp only [g, dif_neg h]
      exact continuousOn_const
  have hgo (i : Fin q) (z) (hz : z ∈ coordSphere q) : g i (-z) = -g i z := by
    by_cases h : i.val < m <;> simp [g, h, ho z hz]
  obtain ⟨z, hz, h⟩ := odd_zero_components q g hgc hgo
  refine ⟨z, hz, funext fun i => ?_⟩
  simpa [g, i.isLt] using h (Fin.castLE hm i)

theorem odd_zero_euclidean_coord (q : ℕ)
    (f : EuclideanSpace ℝ (Fin (q + 1)) → Fin q → ℝ)
    (hc : ContinuousOn f (Metric.sphere 0 1))
    (ho : ∀ z ∈ Metric.sphere 0 1, f (-z) = -f z) :
    ∃ z ∈ Metric.sphere 0 1, f z = 0 := by
  let e := (EuclideanSpace.equiv (Fin (q + 1)) ℝ).symm
  have he : Set.MapsTo e (coordSphere q) (Metric.sphere 0 1) :=
    fun z hz => (mem_sphere_iff_coordSphere (e z)).mpr hz
  have hodd (z) (hz : z ∈ coordSphere q) : f (e (-z)) = -f (e z) := by
    rw [map_neg, ho _ (he hz)]
  obtain ⟨z, hz, h⟩ := odd_zero_coord q (f ∘ e) (hc.comp e.continuous.continuousOn he) hodd
  exact ⟨e z, he hz, h⟩

theorem odd_zero_euclidean (q : ℕ)
    (f : EuclideanSpace ℝ (Fin (q + 1)) → EuclideanSpace ℝ (Fin q))
    (hc : ContinuousOn f (Metric.sphere 0 1))
    (ho : ∀ z ∈ Metric.sphere 0 1, f (-z) = -f z) :
    ∃ z ∈ Metric.sphere 0 1, f z = 0 := by
  let e := EuclideanSpace.equiv (Fin q) ℝ
  have hodd (z) (hz : z ∈ Metric.sphere 0 1) : e (f (-z)) = -e (f z) := by
    rw [ho z hz, map_neg]
  obtain ⟨z, hz, h⟩ := odd_zero_euclidean_coord q (e ∘ f)
    (e.continuous.comp_continuousOn hc) hodd
  exact ⟨z, hz, e.injective (h.trans (map_zero e).symm)⟩

/-- U23 使用的升幂系数表示。 -/
noncomputable def polyOfCoeff {q : ℕ} (z : Fin (q + 1) → ℝ) : Polynomial ℝ :=
  ∑ j : Fin (q + 1), Polynomial.C (z j) * Polynomial.X ^ (j : ℕ)

theorem coeff_polyOfCoeff {q : ℕ} (z : Fin (q + 1) → ℝ) (i : Fin (q + 1)) :
    (polyOfCoeff z).coeff i.val = z i := by
  simp [polyOfCoeff, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Fin.val_inj]

theorem polyOfCoeff_ne_zero {q : ℕ} {z : Fin (q + 1) → ℝ}
    (hz : z ∈ coordSphere q) : polyOfCoeff z ≠ 0 := by
  intro h
  apply coordSphere_ne_zero hz
  funext i
  rw [← coeff_polyOfCoeff z i, h, Polynomial.coeff_zero, Pi.zero_apply]

theorem polyOfCoeff_neg {q : ℕ} (z : Fin (q + 1) → ℝ) :
    polyOfCoeff (-z) = -polyOfCoeff z := by
  simp only [polyOfCoeff, Pi.neg_apply, map_neg, neg_mul, Finset.sum_neg_distrib]

theorem continuous_polyOfCoeff_eval (q : ℕ) :
    Continuous (fun p : (Fin (q + 1) → ℝ) × ℝ => (polyOfCoeff p.1).eval p.2) := by
  simp only [polyOfCoeff, Polynomial.eval_finset_sum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  exact continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp continuous_fst).mul (continuous_snd.pow i.val)

/-- U22 的零维、坐标、分量、补零、两种欧氏值域及非零系数多项式接口。 -/
theorem result :
    (∀ f : (Fin 1 → ℝ) → Fin 0 → ℝ, ∃ z ∈ coordSphere 0, f z = 0) ∧
    ∀ q : ℕ,
      (∀ f : (Fin (q + 1) → ℝ) → Fin q → ℝ, ContinuousOn f (coordSphere q) →
        (∀ z ∈ coordSphere q, f (-z) = -f z) → ∃ z ∈ coordSphere q, f z = 0) ∧
      (∀ g : Fin q → (Fin (q + 1) → ℝ) → ℝ, (∀ i, ContinuousOn (g i) (coordSphere q)) →
        (∀ i, ∀ z ∈ coordSphere q, g i (-z) = -g i z) →
        ∃ z ∈ coordSphere q, ∀ i, g i z = 0) ∧
      (∀ m : ℕ, m ≤ q → ∀ f : (Fin (q + 1) → ℝ) → Fin m → ℝ,
        ContinuousOn f (coordSphere q) → (∀ z ∈ coordSphere q, f (-z) = -f z) →
        ∃ z ∈ coordSphere q, f z = 0) ∧
      (∀ f : EuclideanSpace ℝ (Fin (q + 1)) → Fin q → ℝ,
        ContinuousOn f (Metric.sphere 0 1) → (∀ z ∈ Metric.sphere 0 1, f (-z) = -f z) →
        ∃ z ∈ Metric.sphere 0 1, f z = 0) ∧
      (∀ f : EuclideanSpace ℝ (Fin (q + 1)) → EuclideanSpace ℝ (Fin q),
        ContinuousOn f (Metric.sphere 0 1) → (∀ z ∈ Metric.sphere 0 1, f (-z) = -f z) →
        ∃ z ∈ Metric.sphere 0 1, f z = 0) ∧
      (∀ z ∈ coordSphere q, polyOfCoeff z ≠ 0) :=
  ⟨odd_zero_zero, fun q => ⟨odd_zero_coord q, odd_zero_components q, fun _ hm => odd_zero_le hm,
    odd_zero_euclidean_coord q, odd_zero_euclidean q, fun _ hz => polyOfCoeff_ne_zero hz⟩⟩

end Compression.Work.U22
