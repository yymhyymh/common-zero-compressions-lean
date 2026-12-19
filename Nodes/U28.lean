import Nodes.U27

/-! U28 · 上册第 50、56 页。平均范数只在一层内计算，跨层极限全取实值。 -/
open Compression Compression.Book Compression.Library
open Finset Filter Topology
noncomputable section
namespace Compression.Work.U28
open U26 U27

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {N D : ℕ}

section Averages
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {ι : Type*}

def avgN1 (g : Cube N → M) : ℝ := expectR fun x => F.n1 (g x)
def avgN2 (g : Cube N → M) : ℝ := √(expectR fun x => F.n2sq (g x))

private theorem mean_mono {g h : Cube N → ℝ} (hle : ∀ x, g x ≤ h x) :
    expectR g ≤ expectR h := by
  simp only [expectR, U26.expect, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => hle x) (by positivity)

private theorem mean_mul (c : ℝ) (g : Cube N → ℝ) :
    expectR (fun x => c * g x) = c * expectR g := expect_smul c g

private theorem mean_cs {g h : Cube N → ℝ} (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x) :
    expectR (fun x => √(g x) * √(h x)) ≤ √(expectR g) * √(expectR h) := by
  let w := ((2 : ℝ) ^ N)⁻¹
  have hw : 0 ≤ w := by unfold w; positivity
  simp only [expectR, U26.expect, smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (Real.sum_sqrt_mul_sqrt_le univ hg hh) hw).trans_eq ?_
  rw [Real.sqrt_mul hw, Real.sqrt_mul hw, mul_mul_mul_comm (√w), Real.mul_self_sqrt hw]

theorem avgN1_nonneg (g : Cube N → M) : 0 ≤ avgN1 F g := by
  simpa only [expectR, U26.expect_const, avgN1] using mean_mono (fun x => F.n1_nonneg (g x))

theorem avgN2_nonneg (g : Cube N → M) : 0 ≤ avgN2 F g := Real.sqrt_nonneg _

theorem avgN2_sq (g : Cube N → M) :
    avgN2 F g ^ 2 = expectR (fun x => F.n2sq (g x)) := by
  apply Real.sq_sqrt
  simpa only [expectR, U26.expect_const] using mean_mono (fun x => F.n2sq_nonneg (g x))

@[simp] theorem avgN2_const (c : M) : avgN2 F (fun _ : Cube N => c) = F.n2 c := by
  rw [avgN2, expectR, U26.expect_const, II1.n2]

theorem avgN1_le_avgN2 (g : Cube N → M) : avgN1 F g ≤ avgN2 F g := by
  have h := mean_cs (fun _ : Cube N => zero_le_one (α := ℝ)) (fun x => F.n2sq_nonneg (g x))
  simp only [expectR, U26.expect_const, Real.sqrt_one, one_mul] at h
  refine le_trans (mean_mono fun x => ?_) h
  refine (F.n1_bound (g x)).trans ?_
  exact mul_le_of_le_one_left (Real.sqrt_nonneg _)
    ((Real.sqrt_le_sqrt (F.rk_le_one _)).trans_eq Real.sqrt_one)

theorem avgN1_add_le (g h : Cube N → M) :
    avgN1 F (fun x => g x + h x) ≤ avgN1 F g + avgN1 F h :=
  (mean_mono fun x => F.n1_add (g x) (h x)).trans_eq
    (U26.expect_add (fun x => F.n1 (g x)) (fun x => F.n1 (h x)))

/-- 用两个方向的对偶估计得到等号，以便从导数中提取指定项。 -/
theorem avgN1_smul (r : ℝ) (g : Cube N → M) :
    avgN1 F (fun x => r • g x) = |r| * avgN1 F g := by
  have e (z : M) : F.n1 (r • z) = |r| * F.n1 z := by
    apply le_antisymm
    · obtain ⟨u, hu, he⟩ := (F.traceDual (r • z)).2
      rw [← he, mul_smul_comm, LinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (F.unit_bound hu z) (abs_nonneg _)
    · obtain ⟨u, hu, he⟩ := (F.traceDual z).2
      simpa only [mul_smul_comm, LinearMap.map_smul_of_tower, norm_smul, Real.norm_eq_abs, he]
        using F.unit_bound hu (r • z)
  simp only [avgN1, e, mean_mul]

theorem avgN1_smul_le (r : ℝ) (g : Cube N → M) :
    avgN1 F (fun x => r • g x) ≤ |r| * avgN1 F g := (avgN1_smul F r g).le

theorem avgN1_sub_le (g h : Cube N → M) :
    avgN1 F (fun x => g x - h x) ≤ avgN1 F g + avgN1 F h := by
  have e := avgN1_smul F (-1) h
  simp only [neg_one_smul, abs_neg, abs_one, one_mul] at e
  simpa only [sub_eq_add_neg, e] using avgN1_add_le F g (fun x => -h x)

theorem avgN1_sum_le (s : Finset ι) (g : ι → Cube N → M) :
    avgN1 F (fun x => ∑ i ∈ s, g i x) ≤ ∑ i ∈ s, avgN1 F (g i) := by
  refine le_trans (mean_mono fun x => ?_) (U26.expect_sum s (fun i x => F.n1 (g i x))).le
  simpa only [one_smul, one_mul] using
    F.n1_weighted s (fun _ => 1) (fun i => g i x) (fun _ _ => zero_le_one)

private theorem tr_cross (z w : M) : F.tr (star z * w) ≤ F.n2 z * F.n2 w := by
  refine (Complex.re_le_norm _).trans ?_
  simpa only [II1.n2, Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (F.n2sq_nonneg z)]
    using Real.sqrt_le_sqrt (F.traceCS z w)

theorem avgN2_add_le (g h : Cube N → M) :
    avgN2 F (fun x => g x + h x) ≤ avgN2 F g + avgN2 F h := by
  have cross (u v : Cube N → M) :
      expectR (fun x => F.tr (star (u x) * v x)) ≤ avgN2 F u * avgN2 F v :=
    (mean_mono fun x => tr_cross F (u x) (v x)).trans
      (mean_cs (fun x => F.n2sq_nonneg (u x)) (fun x => F.n2sq_nonneg (v x)))
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (avgN2_nonneg F g) (avgN2_nonneg F h), ?_⟩
  rw [add_sq, avgN2_sq, avgN2_sq]
  simp only [II1.n2sq, star_add, add_mul, mul_add, map_add, expectR, U26.expect_add]
  linarith only [cross g h, cross h g]

theorem avgN2_smul (r : ℝ) (g : Cube N → M) :
    avgN2 F (fun x => r • g x) = |r| * avgN2 F g := by
  have e (z : M) : F.n2sq (r • z) = r ^ 2 * F.n2sq z := by
    simp only [II1.n2sq, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
      map_smul, smul_eq_mul, sq, mul_assoc]
  simp only [avgN2, e, mean_mul, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq_eq_abs]

theorem avgN2_sum_le (s : Finset ι) (g : ι → Cube N → M) :
    avgN2 F (fun x => ∑ i ∈ s, g i x) ≤ ∑ i ∈ s, avgN2 F (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [II1.n2, II1.n2sq]
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (avgN2_add_le F (g i) _).trans (add_le_add le_rfl ih)

theorem avgN2_le_of_norm_le (g : Cube N → M) {K : ℝ} (hK : 0 ≤ K)
    (hb : ∀ x, ‖g x‖ ≤ K) : avgN2 F g ≤ K := by
  refine Real.sqrt_le_iff.mpr ⟨hK, ?_⟩
  refine le_trans (mean_mono fun x => ?_) (U26.expect_const (N := N) (K ^ 2)).le
  exact (U08.n2sq_le_rk_mul_norm_sq F _).trans
    ((mul_le_of_le_one_left (sq_nonneg _) (F.rk_le_one _)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (hb x) 2))

theorem avgN2_sq_le_mul_avgN1 (g : Cube N → M) {K : ℝ} (hb : ∀ x, ‖g x‖ ≤ K) :
    avgN2 F g ^ 2 ≤ K * avgN1 F g := by
  rw [avgN2_sq, avgN1, ← mean_mul]
  exact mean_mono fun x => (F.n2sq_bound _).trans
    (mul_le_mul_of_nonneg_right (hb x) (F.n1_nonneg _))

end Averages

/-! ### 两个展开式的尾和

用不同的指数映射处理原多项式和导数。只需尾部指数互异且都不小于 k。
-/

private theorem tail_le {t R : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (hR : 0 ≤ R)
    (k : ℕ) (s : Finset (Fin (D + 1))) (e : Fin (D + 1) → ℕ)
    (he : ∀ j ∈ s, k ≤ e j ∧ e j ≤ D) (hi : Set.InjOn e ↑s)
    (v : Fin (D + 1) → ℝ) (hv : ∀ j ∈ s, v j ≤ R * t ^ e j) :
    ∑ j ∈ s, v j ≤ R * (2 * t ^ k) := by
  let shift := fun j => e j - k
  have hs : s.image shift ⊆ range (D + 1) := by
    intro i h
    obtain ⟨j, hj, rfl⟩ := mem_image.mp h
    exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.sub_le _ _).trans (he j hj).2))
  have inj : Set.InjOn shift ↑s := by
    intro i hi' j hj eq
    apply hi hi' hj
    have := (he i hi').1
    have := (he j hj).1
    unfold shift at eq
    omega
  have geom : ∑ i ∈ range (D + 1), t ^ i ≤ 2 := by
    have h := sum_nonneg (s := range (D + 1)) (fun i _ => pow_nonneg ht i)
    nlinarith only [mul_geom_sum t (D + 1), pow_nonneg ht (D + 1),
      mul_le_mul_of_nonneg_right hu h]
  refine (sum_le_sum hv).trans ?_
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ hR
  calc
    _ = (∑ i ∈ s.image shift, t ^ i) * t ^ k := by
      rw [sum_image inj, sum_mul]
      refine sum_congr rfl fun j hj => ?_
      unfold shift
      rw [← pow_add, Nat.sub_add_cancel (he j hj).1]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => pow_nonneg ht i)).trans geom)
      (pow_nonneg ht _)

private def dWeight (t : ℝ) (j : Fin (D + 1)) : ℝ :=
  (j.val : ℝ) * t ^ (j.val - 1)

private theorem dWeight_nonneg {t : ℝ} (ht : 0 ≤ t) (j : Fin (D + 1)) :
    0 ≤ dWeight t j := by unfold dWeight; positivity

section Estimates
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {f : Cube N → M} {t K : ℝ}

private theorem repl_le (a : Cube N) (hf : HasDegreeLe f D) (ht : 0 ≤ t) :
    avgN2 F (F_repl a f t) ≤
      ∑ j : Fin (D + 1), t ^ j.val * avgN2 F (coeffB D a f j) := by
  rw [funext (F_repl_expansion a hf t)]
  refine (avgN2_sum_le F univ (fun j x => t ^ j.val • coeffB D a f j x)).trans_eq ?_
  exact sum_congr rfl fun j _ => by rw [avgN2_smul, abs_of_nonneg (pow_nonneg ht _)]

private theorem isolate (a : Cube N) (f : Cube N → M) (k : Fin (D + 1)) (ht : 0 ≤ t) :
    dWeight t k * avgN1 F (coeffB D a f k) ≤ avgN1 F (derivT D a f t) +
      ∑ j ∈ univ.erase k, dWeight t j * avgN2 F (coeffB D a f j) := by
  let term := fun (j : Fin (D + 1)) x => dWeight t j • coeffB D a f j x
  have e (x) : ∑ j, term j x = derivT D a f t x := by
    rw [Fin.sum_univ_succ]
    simp only [term, dWeight, Fin.val_zero, Nat.cast_zero, zero_mul, zero_smul, zero_add,
      Fin.val_succ, Nat.add_sub_cancel, derivT]
  have diff : term k = fun x => derivT D a f t x - ∑ j ∈ univ.erase k, term j x := by
    funext x
    rw [eq_sub_iff_add_eq, ← e, add_sum_erase _ (fun j => term j x) (mem_univ k)]
  have eq (j) : avgN1 F (term j) = dWeight t j * avgN1 F (coeffB D a f j) := by
    unfold term
    rw [avgN1_smul, abs_of_nonneg (dWeight_nonneg ht _)]
  rw [← eq, diff]
  refine (avgN1_sub_le F _ _).trans (add_le_add le_rfl ((avgN1_sum_le F _ term).trans ?_))
  refine sum_le_sum fun j _ => ?_
  rw [eq]
  exact mul_le_mul_of_nonneg_left (avgN1_le_avgN2 F _) (dWeight_nonneg ht _)

private theorem repl_cut (a : Cube N) (hf : HasDegreeLe f D) (k : Fin (D + 1))
    (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (hK : 0 ≤ K)
    (hb : ∀ j, avgN2 F (coeffB D a f j) ≤ K) :
    avgN2 F (F_repl a f t) ≤
      (∑ j with j < k, t ^ j.val * avgN2 F (coeffB D a f j)) + K * (2 * t ^ k.val) := by
  refine (repl_le F a hf ht).trans ?_
  rw [← sum_filter_add_sum_filter_not univ (fun j => j < k)]
  refine add_le_add le_rfl (tail_le ht hu hK _ _ Fin.val ?_ (Fin.val_injective.injOn) _ ?_)
  · intro j hj
    exact ⟨le_of_not_gt (mem_filter.mp hj).2, Nat.le_of_lt_succ j.isLt⟩
  · intro j _
    rw [mul_comm K]
    exact mul_le_mul_of_nonneg_left (hb j) (pow_nonneg ht _)

private theorem deriv_cut (a : Cube N) (k : Fin (D + 1))
    (ht : 0 ≤ t) (hu : t ≤ 1 / 2) (hK : 0 ≤ K)
    (hb : ∀ j, avgN2 F (coeffB D a f j) ≤ K) :
    (∑ j ∈ univ.erase k, dWeight t j * avgN2 F (coeffB D a f j)) ≤
      (∑ j ∈ univ.erase k with j < k, dWeight t j * avgN2 F (coeffB D a f j)) +
      (D : ℝ) * K * (2 * t ^ k.val) := by
  rw [← sum_filter_add_sum_filter_not (univ.erase k) (fun j => j < k)]
  have lt (j) (hj : j ∈ (univ.erase k).filter (fun j => ¬ j < k)) : k.val < j.val :=
    show k < j from lt_of_le_of_ne (le_of_not_gt (mem_filter.mp hj).2)
      (Ne.symm (mem_erase.mp (mem_filter.mp hj).1).1)
  refine add_le_add le_rfl
    (tail_le ht hu (mul_nonneg (Nat.cast_nonneg D) hK) _ _ (fun j => j.val - 1) ?_ ?_ _ ?_)
  · intro j hj
    have := lt j hj
    dsimp only
    omega
  · intro i hi j hj eq
    have := lt i hi
    have := lt j hj
    apply Fin.ext
    dsimp only at eq
    omega
  · intro j _
    rw [dWeight, mul_right_comm]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)) (hb j)
        (avgN2_nonneg F _) (Nat.cast_nonneg D)) (pow_nonneg ht _)

end Estimates

/-! ### §8.7 固定偏置，逐次消去系数 -/

private theorem sum_zero_limit {ι : Type*} (s : Finset ι) (u : ι → ℕ → ℝ)
    (hu : ∀ j ∈ s, Tendsto (u j) atTop (𝓝 0)) :
    Tendsto (fun m => ∑ j ∈ s, u j m) atTop (𝓝 0) := by
  simpa only [sum_const_zero] using tendsto_finset_sum (a := fun _ => (0 : ℝ)) s hu

/-- 固定 t 时，低次项合并为趋零的误差。先取得关于 m 的最终上界，
再取 t → 0⁺。误差的收敛阈值可以依赖 t。 -/
private theorem vanish_of_fixed_t (k : Fin (D + 1)) (hk : 0 < k.val)
    (z : ℕ → ℝ) (hz : ∀ m, 0 ≤ z m) (H : ℝ)
    (estimate : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 →
      ∃ err : ℕ → ℝ, Tendsto err atTop (𝓝 0) ∧
        ∀ m, dWeight t k * z m ≤ err m + H * t ^ k.val) :
    Tendsto z atTop (𝓝 0) := by
  have kp : 0 < (k.val : ℝ) := Nat.cast_pos.mpr hk
  have fixed (t : ℝ) (ht : 0 < t) (hu : t ≤ 1 / 2) (b : ℝ)
      (hb : H * t < k.val * b) : ∀ᶠ m in atTop, z m < b := by
    obtain ⟨err, he, h⟩ := estimate t ht hu
    have gap : 0 < dWeight t k * b - H * t ^ k.val := by
      apply sub_pos.mpr
      calc
        _ = H * t * t ^ (k.val - 1) := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
        _ < k.val * b * t ^ (k.val - 1) :=
          mul_lt_mul_of_pos_right hb (pow_pos ht _)
        _ = _ := by rw [dWeight, mul_right_comm]
    filter_upwards [he.eventually_lt_const gap] with m hm
    apply lt_of_mul_lt_mul_left _ (dWeight_nonneg ht.le k)
    exact (h m).trans_lt (lt_sub_iff_add_lt.mp hm)
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun m => hb.trans_le (hz m), ?_⟩
  intro ε hε
  have ht0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, H * t < k.val * ε :=
    (ht0.const_mul H).eventually_lt_const (by rw [mul_zero]; exact mul_pos kp hε)
  have pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hu, hb⟩ := (pos.and ((ht0.eventually_lt_const
    (show (0 : ℝ) < 1 / 2 by norm_num)).and small)).exists
  exact fixed t ht hu.le ε hb

/-! ### 顶点最大值。即使 N = 0，空坐标函数也给出一个顶点。 -/

section Maximum
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

def maxN2 (f : Cube N → M) : ℝ :=
  univ.sup' univ_nonempty (fun a => F.n2 (f a))

theorem n2_le_maxN2 (f : Cube N → M) (a : Cube N) : F.n2 (f a) ≤ maxN2 F f :=
  le_sup' (fun x => F.n2 (f x)) (mem_univ a)

theorem exists_maxN2 (f : Cube N → M) : ∃ a, F.n2 (f a) = maxN2 F f := by
  obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' univ_nonempty (fun x => F.n2 (f x))
  exact ⟨a, ha.symm⟩

end Maximum

universe u
section Varying
variable {A : ℕ → Type u} [∀ m, CStarAlgebra (A m)] [∀ m, WStarAlgebra (A m)]
variable (F : ∀ m, II1 (A m)) {N : ℕ → ℕ} {f : ∀ m, Cube (N m) → A m}
variable {ρ : ∀ m, Fin (N m) → ℝ} {M₀ L : ℝ}
variable (hf : ∀ m, HasDegreeLe (f m) D) (hM : 0 ≤ M₀) (hb : ∀ m x, ‖f m x‖ ≤ M₀)
  (hL : 0 ≤ L) (hr : ∀ m i x, (F m).rk (f m x - f m (U26.flip x i)) ≤ ρ m i)
  (hs : ∀ m, ∑ i, ρ m i ≤ L)
  (hmean : Tendsto (fun m => expectR (fun x => (F m).n2sq (f m x))) atTop (𝓝 0))
include hf hM hb hL hr hs hmean

/-- 顶点可逐层任意选取。系数指标与常数都独立于层号。 -/
theorem coeffB_tendsto_zero (a : ∀ m, Cube (N m)) (j : Fin (D + 1)) :
    Tendsto (fun m => avgN2 (F m) (coeffB D (a m) (f m) j)) atTop (𝓝 0) := by
  let B := fun m => coeffB D (a m) (f m)
  let K := interpConst D * M₀
  let C := derivConst D L
  have hK : 0 ≤ K := mul_nonneg (zero_le_one.trans (one_le_interpConst D)) hM
  have hC : 0 ≤ C := by unfold C derivConst; positivity
  have bound (m j x) : ‖B m j x‖ ≤ K :=
    coeffB_norm_le (a m) hM (hf m) (hb m) j x
  have bound2 (m j) : avgN2 (F m) (B m j) ≤ K :=
    avgN2_le_of_norm_le _ _ hK (bound m j)
  induction j using WellFoundedLT.induction with
  | ind k ih =>
    by_cases hk : k.val = 0
    · have e (m) : coeffB D (a m) (f m) k = f m := by
        rw [show k = ⟨0, Nat.succ_pos D⟩ from Fin.ext hk]
        exact funext (coeffB_zero (a m) (hf m))
      simpa only [e, avgN2, Real.sqrt_zero] using hmean.sqrt
    -- 两个低次和用相同的归纳假设。权重可依赖 t，不能依赖 m。
    let low := fun (s : Finset (Fin (D + 1))) (w : Fin (D + 1) → ℝ) (m : ℕ) =>
      ∑ i ∈ s with i < k, w i * avgN2 (F m) (B m i)
    have hlow (s w) : Tendsto (low s w) atTop (𝓝 0) := by
      apply sum_zero_limit _ (fun i m => w i * avgN2 (F m) (B m i))
      intro i hi
      simpa only [mul_zero] using (ih i (mem_filter.mp hi).2).const_mul (w i)
    have h1 : Tendsto (fun m => avgN1 (F m) (B m k)) atTop (𝓝 0) := by
      refine vanish_of_fixed_t k (Nat.pos_of_ne_zero hk) _ (fun m => avgN1_nonneg _ _)
        ((2 * C + 2 * D) * K) ?_
      intro t ht hu
      let p := low univ (fun i => t ^ i.val)
      let q := low (univ.erase k) (dWeight t)
      refine ⟨fun m => C * p m + q m, ?_, fun m => ?_⟩
      · have hp : Tendsto p atTop (𝓝 0) := hlow _ _
        have hq : Tendsto q atTop (𝓝 0) := hlow _ _
        simpa only [mul_zero, add_zero] using (hp.const_mul C).add hq
      · have hd : avgN1 (F m) (derivT D (a m) (f m) t) ≤
            C * (p m + K * (2 * t ^ k.val)) :=
          (derivT_n1_bound (F m) (a m) (hf m) hL (hr m) (hs m) ht.le hu).trans
            (mul_le_mul_of_nonneg_left
              (repl_cut (F m) (a m) (hf m) k ht.le hu hK (bound2 m)) hC)
        refine (isolate (F m) (a m) (f m) k ht.le).trans
          ((add_le_add hd (deriv_cut (F m) (a m) k ht.le hu hK (bound2 m))).trans_eq ?_)
        change C * (p m + K * (2 * t ^ k.val)) +
          (q m + (D : ℝ) * K * (2 * t ^ k.val)) = _
        ring
    have h2 : Tendsto (fun m => avgN2 (F m) (B m k) ^ 2) atTop (𝓝 0) := by
      have h := h1.const_mul K
      rw [mul_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun m => sq_nonneg _) (fun m => avgN2_sq_le_mul_avgN1 _ _ (bound m k))
    simpa only [Real.sqrt_sq (avgN2_nonneg _ _), Real.sqrt_zero] using h2.sqrt

/-- 全部系数消失后才在 (8.2) 中代入 t = 1。 -/
theorem vertex_tendsto_zero (a : ∀ m, Cube (N m)) :
    Tendsto (fun m => (F m).n2 (f m (a m))) atTop (𝓝 0) := by
  have hsum := sum_zero_limit univ
    (fun (j : Fin (D + 1)) m => avgN2 (F m) (coeffB D (a m) (f m) j))
    (fun j _ => coeffB_tendsto_zero F hf hM hb hL hr hs hmean a j)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => Real.sqrt_nonneg _) (fun m => ?_)
  have e : F_repl (a m) (f m) 1 = fun _ => f m (a m) :=
    funext (F_repl_one (a m) (f m))
  simpa only [e, avgN2_const, one_pow, one_mul] using
    repl_le (F m) (a m) (hf m) (t := 1) zero_le_one

/-- 上册第 50 页。维数、顶点与因子都可以逐层变化。 -/
theorem uniform_vanishing_varying :
    Tendsto (fun m => maxN2 (F m) (f m)) atTop (𝓝 0) := by
  choose a ha using fun m => exists_maxN2 (F m) (f m)
  simpa only [ha] using vertex_tendsto_zero F hf hM hb hL hr hs hmean a

theorem uniform_vanishing_varying_sq :
    Tendsto (fun m => maxN2 (F m) (f m) ^ 2) atTop (𝓝 0) := by
  simpa only [zero_pow (by decide : 2 ≠ 0)] using
    (uniform_vanishing_varying F hf hM hb hL hr hs hmean).pow 2

theorem uniform_vanishing_varying_eps :
    ∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ a, (F m).n2 (f m a) < ε := by
  intro ε hε
  have h := uniform_vanishing_varying F hf hM hb hL hr hs hmean
  obtain ⟨m₀, hm⟩ := eventually_atTop.mp (h.eventually_lt_const hε)
  exact ⟨m₀, fun m h a => (n2_le_maxN2 _ _ a).trans_lt (hm m h)⟩

end Varying

/-- 固定因子，保留变化的符号数。 -/
theorem uniform_vanishing {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
    {N : ℕ → ℕ} {f : ∀ m, Cube (N m) → M} {ρ : ∀ m, Fin (N m) → ℝ} {M₀ L : ℝ}
    (hf : ∀ m, HasDegreeLe (f m) D) (hM : 0 ≤ M₀) (hb : ∀ m x, ‖f m x‖ ≤ M₀)
    (hL : 0 ≤ L) (hr : ∀ m i x, F.rk (f m x - f m (U26.flip x i)) ≤ ρ m i)
    (hs : ∀ m, ∑ i, ρ m i ≤ L)
    (hmean : Tendsto (fun m => expectR (fun x => F.n2sq (f m x))) atTop (𝓝 0)) :
    Tendsto (fun m => maxN2 F (f m)) atTop (𝓝 0) :=
  uniform_vanishing_varying (A := fun _ => M) (fun _ => F) hf hM hb hL hr hs hmean

/-- U29、U32 的汇总入口。先固定 D、M₀、L，再任取维数序列。 -/
theorem result (D : ℕ) (M₀ L : ℝ) (hM : 0 ≤ M₀) (hL : 0 ≤ L) :
    (∀ {A : ℕ → Type u} [∀ m, CStarAlgebra (A m)] [∀ m, WStarAlgebra (A m)]
      (F : ∀ m, II1 (A m)) {N : ℕ → ℕ} {f : ∀ m, Cube (N m) → A m}
      {ρ : ∀ m, Fin (N m) → ℝ},
      (∀ m, HasDegreeLe (f m) D) → (∀ m x, ‖f m x‖ ≤ M₀) →
      (∀ m i x, (F m).rk (f m x - f m (U26.flip x i)) ≤ ρ m i) →
      (∀ m, ∑ i, ρ m i ≤ L) →
      Tendsto (fun m => expectR (fun x => (F m).n2sq (f m x))) atTop (𝓝 0) →
      Tendsto (fun m => maxN2 (F m) (f m)) atTop (𝓝 0)) ∧
    (∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
      {N : ℕ → ℕ} {f : ∀ m, Cube (N m) → M} {ρ : ∀ m, Fin (N m) → ℝ},
      (∀ m, HasDegreeLe (f m) D) → (∀ m x, ‖f m x‖ ≤ M₀) →
      (∀ m i x, F.rk (f m x - f m (U26.flip x i)) ≤ ρ m i) →
      (∀ m, ∑ i, ρ m i ≤ L) →
      Tendsto (fun m => expectR (fun x => F.n2sq (f m x))) atTop (𝓝 0) →
      Tendsto (fun m => maxN2 F (f m)) atTop (𝓝 0)) := by
  constructor
  · intro A _ _ F N f ρ hf hb hr hs hmean
    exact uniform_vanishing_varying F hf hM hb hL hr hs hmean
  · intro M _ _ F N f ρ hf hb hr hs hmean
    exact uniform_vanishing F hf hM hb hL hr hs hmean

end Compression.Work.U28
end
