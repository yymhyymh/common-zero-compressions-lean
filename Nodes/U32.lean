import Approved
import Nodes.U22
import Nodes.U23
import Nodes.U25
import Nodes.U26
import Nodes.U28
import Nodes.U29
import Nodes.U30

open Compression Compression.Book Compression.Library MeasureTheory Filter
open scoped Topology

namespace Compression.Work.U32
noncomputable section
set_option autoImplicit false

open U11 U26 U23

/-! ## §9.5  读数与单格翻转 -/

def IsLip (a : (ℝ → ℝ) → ℝ) (C : ℝ) : Prop :=
  0 ≤ C ∧ ∀ {v w}, SignFun v → SignFun w →
    |a v - a w| ≤ C * (volume (diffSet v w)).toReal

variable {a : (ℝ → ℝ) → ℝ} {C : ℝ} {N q m : ℕ}

theorem IsLip.mono (ha : IsLip a C) {B : ℝ} (hle : C ≤ B) : IsLip a B :=
  ⟨ha.1.trans hle, fun hv hw => (ha.2 hv hw).trans
    (mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg)⟩

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {flag : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  (hX : SymInput F.tr X) (h : VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)

section Readings
open U29

def polyLip (P : OpPoly M) : ℝ := 2 * normBound P * totalDeg P

omit [WStarAlgebra M] in
theorem polyLip_nonneg (P : OpPoly M) : 0 ≤ polyLip P :=
  mul_nonneg (mul_nonneg (by norm_num) (normBound_nonneg P)) (by positivity)

include h

theorem isLip_tr (P : OpPoly M) :
    IsLip (fun v => F.tr (evalPoly P (J F p u cols v))) (polyLip P) :=
  ⟨polyLip_nonneg P, fun hv hw => tr_lipschitz h.base h.coord P hv hw⟩

theorem isLip_im (P : OpPoly M) :
    IsLip (fun v => (F.tau (evalPoly P (J F p u cols v))).im) (polyLip P) :=
  ⟨polyLip_nonneg P, fun hv hw => im_lipschitz h.base h.coord P hv hw⟩

include hX in
theorem isLip_even (m : ℕ) :
    IsLip (fun v => U30.nuSign F X p u cols v (fun t => t ^ (2*m)))
      (polyLip (powPoly (ZPoly (X 2)) m)) := by
  refine ⟨polyLip_nonneg _, ?_⟩
  intro v w hv hw
  dsimp only
  rw [U30.nuSign_even hX h hv, U30.nuSign_even hX h hw]
  simpa only [eval_powPoly, eval_ZPoly] using
    (isLip_tr h (powPoly (ZPoly (X 2)) m)).2 hv hw

end Readings

private theorem mean_mono {g f : Cube N → ℝ} (hle : ∀ x, g x ≤ f x) :
    expectR g ≤ expectR f :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle x) (by positivity)

private theorem mean_diff {g f : Cube N → ℝ} {b : ℝ} (hb : ∀ x, |g x - f x| ≤ b) :
    |expectR g - expectR f| ≤ b := by
  rw [expectR, expectR, ← expect_sub, abs_le]
  constructor
  · exact (expect_const (N := N) (-b)).symm.le.trans
      (mean_mono fun x => (abs_le.mp (hb x)).1)
  · exact (mean_mono fun x => (abs_le.mp (hb x)).2).trans_eq (expect_const b)

theorem diffSet_mul_right {b : ℝ → ℝ} (hb : SignFun b) (v w : ℝ → ℝ) :
    diffSet (mulSign v b) (mulSign w b) = diffSet v w := by
  ext t
  rcases hb.2 t with ht | ht <;> simp [diffSet, mulSign, ht]

theorem diffSet_flip {b : ℝ → ℝ} (hb : SignFun b) (x : Cube N) (i : Fin N) :
    diffSet (mulSign (dyadicSign x) b) (mulSign (dyadicSign (U26.flip x i)) b) =
      gridCell i := by
  rw [diffSet_mul_right hb]
  exact dyadic_diff i (by cases hx : x i <;> simp [U26.flip, hx])
    (fun j hj => by simp [U26.flip, hj])

theorem gridCell_length (i : Fin N) : (volume (gridCell i)).toReal = 1 / (N : ℝ) := by
  rw [gridCell, Real.volume_Ioc, ← sub_div, add_sub_cancel_left,
    ENNReal.toReal_ofReal (by positivity)]

theorem IsLip.flip_bound (ha : IsLip a C) {b : ℝ → ℝ} (hb : SignFun b)
    (x : Cube N) (i : Fin N) :
    |a (mulSign (dyadicSign x) b) - a (mulSign (dyadicSign (U26.flip x i)) b)| ≤ C / N := by
  have hd := ha.2 (mulSign_sign (dyadicSign_sign x) hb)
    (mulSign_sign (dyadicSign_sign (U26.flip x i)) hb)
  rwa [diffSet_flip hb, gridCell_length, ← mul_div_assoc, mul_one] at hd

theorem IsLip.variance_bound (ha : IsLip a C) {b : ℝ → ℝ} (hb : SignFun b) (hN : 0 < N) :
    variance (fun x : Cube N => a (mulSign (dyadicSign x) b)) ≤ C ^ 2 / N := by
  let g : Cube N → ℝ := fun x => a (mulSign (dyadicSign x) b)
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  refine (poincareR g).trans ?_
  calc
    _ ≤ ∑ _i : Fin N, (C / N / 2) ^ 2 := by
      refine Finset.sum_le_sum fun i _ => le_trans ?_ (expect_const (N := N) _).le
      apply mean_mono
      intro x
      apply sq_le_sq.mpr
      rw [derivR, U26.deriv, smul_eq_mul, inv_mul_eq_div, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
      exact (div_le_div_of_nonneg_right (ha.flip_bound hb x i) (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_abs_self _)
    _ = C ^ 2 / N / 4 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    _ ≤ C ^ 2 / N := div_le_self (by positivity) (by norm_num)

theorem IsLip.variance_sq (ha : IsLip a C) {b : ℝ → ℝ} (hb : SignFun b) (hN : 0 < N) :
    let g : Cube N → ℝ := fun x => a (mulSign (dyadicSign x) b)
    expectR (fun x => (g x - expectR g) ^ 2) ≤ C ^ 2 / N := by
  simpa only [variance, Real.norm_eq_abs, sq_abs, expectR] using ha.variance_bound hb hN

theorem IsLip.chebyshev_bound (ha : IsLip a C) {b : ℝ → ℝ} (hb : SignFun b)
    (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    let g : Cube N → ℝ := fun x => a (mulSign (dyadicSign x) b)
    prob {x | δ ≤ |g x - expectR g|} ≤ C ^ 2 / ((N : ℝ) * δ ^ 2) := by
  let g : Cube N → ℝ := fun x => a (mulSign (dyadicSign x) b)
  have hc := (chebyshev g hδ).trans (ha.variance_bound hb hN)
  dsimp only
  rw [← div_div, le_div_iff₀ (sq_pos_of_pos hδ), mul_comm]
  simpa only [Real.norm_eq_abs, expectR] using hc

/-! ## §9.5  中点翻号与含根的闭格 -/

theorem spherePoly_degree (z : Fin (q + 1) → ℝ) : (U22.polyOfCoeff z).natDegree ≤ q :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ i.isLt)

def cellMid (i : Fin N) : ℝ := ((i.val : ℝ) + 1/2) / N

theorem cellMid_mem (i : Fin N) : cellMid i ∈ gridCell i := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  exact ⟨(div_lt_div_iff_of_pos_right hn).mpr (by linarith),
    (div_le_div_iff_of_pos_right hn).mpr (by linarith)⟩

/-- 每格用中点处的符号决定是否翻转。 -/
def midFlip (P : Polynomial ℝ) (x : Cube N) : Cube N :=
  fun i => if 0 ≤ P.eval (cellMid i) then x i else !(x i)

theorem midFlip_involutive (P : Polynomial ℝ) :
    Function.Involutive (midFlip (N := N) P) := by
  intro x
  funext i
  by_cases hi : 0 ≤ P.eval (cellMid i) <;> simp [midFlip, hi]

def midEquiv (P : Polynomial ℝ) (N : ℕ) : Equiv.Perm (Cube N) :=
  ⟨midFlip P, midFlip P, midFlip_involutive P, midFlip_involutive P⟩

theorem midEquiv_on (P : Polynomial ℝ) (x : Cube N) {i : Fin N} {t : ℝ}
    (ht : t ∈ gridCell i) :
    dyadicSign (midEquiv P N x) t = dyadicSign x t * polySign P (cellMid i) := by
  rw [dyadicSign_on _ ht, dyadicSign_on _ ht]
  by_cases hi : 0 ≤ P.eval (cellMid i) <;> cases hx : x i <;>
    simp [midEquiv, midFlip, hx, polySign, hi]

def closedCell (i : Fin N) : Set ℝ :=
  Set.Icc ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N)

theorem root_of_mid_diff (P : Polynomial ℝ) (x : Cube N) {i : Fin N} {t : ℝ}
    (ht : t ∈ gridCell i)
    (hd : mulSign (dyadicSign x) (polySign P) t ≠ dyadicSign (midEquiv P N x) t) :
    ∃ r ∈ closedCell i, P.IsRoot r := by
  have ht' : t ∈ closedCell i := ⟨ht.1.le, ht.2⟩
  have hm : cellMid i ∈ closedCell i := ⟨(cellMid_mem i).1.le, (cellMid_mem i).2⟩
  have hne : polySign P t ≠ polySign P (cellMid i) := by
    intro he
    exact hd (by rw [midEquiv_on P x ht, mulSign, he])
  have hit : (0 : ℝ) ∈ (fun s => P.eval s) '' closedCell i := by
    by_cases h₁ : 0 ≤ P.eval t <;> by_cases h₂ : 0 ≤ P.eval (cellMid i)
    · simp [polySign, h₁, h₂] at hne
    · exact isPreconnected_Icc.intermediate_value hm ht' P.continuous.continuousOn
        ⟨(lt_of_not_ge h₂).le, h₁⟩
    · exact isPreconnected_Icc.intermediate_value ht' hm P.continuous.continuousOn
        ⟨(lt_of_not_ge h₁).le, h₂⟩
    · simp [polySign, h₁, h₂] at hne
  exact hit

open scoped Classical in
def cellsAt (N : ℕ) (r : ℝ) : Finset (Fin N) :=
  Finset.univ.filter fun i => r ∈ closedCell i

theorem mem_cellsAt {r : ℝ} {i : Fin N} : i ∈ cellsAt N r ↔ r ∈ closedCell i := by
  classical
  simp [cellsAt]

theorem cellsAt_card (N : ℕ) (r : ℝ) : (cellsAt N r).card ≤ 2 := by
  let s := cellsAt N r
  by_cases hs : s.Nonempty
  · let i := s.min' hs
    have hi : r ∈ closedCell i := mem_cellsAt.mp (s.min'_mem hs)
    have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    refine le_trans (Finset.card_le_card_of_injOn Fin.val ?_ Fin.val_injective.injOn)
      (Finset.card_le_two (a := i.val) (b := i.val + 1))
    intro j hj
    have hj' : r ∈ closedCell j := mem_cellsAt.mp hj
    have hle : j.val ≤ i.val + 1 := by
      have hle' := (div_le_div_iff_of_pos_right hn).mp (hj'.1.trans hi.2)
      exact_mod_cast hle'
    have hlo : i.val ≤ j.val := s.min'_le j hj
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
    omega
  · rw [show cellsAt N r = ∅ from Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

/-- 对所有实根取闭格的并，端点根的左右两格都计入。 -/
def rootCells (P : Polynomial ℝ) (N : ℕ) : Finset (Fin N) :=
  P.roots.toFinset.biUnion (cellsAt N)

theorem rootCells_card (P : Polynomial ℝ) (N : ℕ) :
    (rootCells P N).card ≤ 2 * P.natDegree := by
  calc
    _ ≤ ∑ r ∈ P.roots.toFinset, (cellsAt N r).card := Finset.card_biUnion_le
    _ ≤ ∑ _r ∈ P.roots.toFinset, 2 := Finset.sum_le_sum fun r _ => cellsAt_card N r
    _ = 2 * P.roots.toFinset.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (P.roots.toFinset_card_le.trans P.card_roots')

theorem sphere_diff_bound {z : Fin (q + 1) → ℝ} (hz : z ∈ coordSphere q)
    (hN : 0 < N) (x : Cube N) :
    (volume (diffSet (sphereSign (dyadicSign x) z)
      (dyadicSign (midEquiv (U22.polyOfCoeff z) N x)))).toReal ≤ 2 * (q : ℝ) / N := by
  let P := U22.polyOfCoeff z
  let s := rootCells P N
  have hcard : s.card ≤ 2 * q :=
    (rootCells_card P N).trans (Nat.mul_le_mul_left _ (spherePoly_degree z))
  have hsub : diffSet (sphereSign (dyadicSign x) z) (dyadicSign (midEquiv P N x)) ⊆
      ⋃ i ∈ s, gridCell i := by
    intro t ht
    obtain ⟨i, hi⟩ := U29.exists_gridCell hN ht.1
    obtain ⟨r, hr, hr'⟩ := root_of_mid_diff P x hi ht.2
    have hmem : i ∈ s := Finset.mem_biUnion.mpr ⟨r,
      Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (U22.polyOfCoeff_ne_zero hz)).mpr hr'),
      mem_cellsAt.mpr hr⟩
    exact Set.mem_biUnion hmem hi
  have hfin : volume (⋃ i ∈ s, gridCell i) ≠ ⊤ := by
    apply ne_of_lt
    exact (measure_biUnion_finset_le s gridCell).trans_lt
      (ENNReal.sum_lt_top.mpr fun _ _ => measure_Ioc_lt_top)
  calc
    _ ≤ volume.real (⋃ i ∈ s, gridCell i) := measureReal_mono hsub hfin
    _ ≤ ∑ i ∈ s, volume.real (gridCell i) := measureReal_biUnion_finset_le s gridCell
    _ = (s.card : ℝ) / N := by
      simp only [Measure.real, gridCell_length, Finset.sum_const, nsmul_eq_mul,
        ← mul_div_assoc, mul_one]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by positivity)

theorem IsLip.expect_bias (ha : IsLip a C) {z : Fin (q + 1) → ℝ}
    (hz : z ∈ coordSphere q) (hN : 0 < N) :
    |expectR (fun x : Cube N => a (sphereSign (dyadicSign x) z)) -
      expectR (fun x : Cube N => a (dyadicSign x))| ≤ 2 * C * q / N := by
  let T := midEquiv (U22.polyOfCoeff z) N
  have he : expectR (fun x => a (dyadicSign (T x))) =
      expectR (fun x : Cube N => a (dyadicSign x)) := by
    unfold expectR U26.expect
    rw [Equiv.sum_comp T (fun x => a (dyadicSign x))]
  rw [← he]
  refine mean_diff fun x => ?_
  refine (ha.2 (sphereSign_sign (dyadicSign_sign x) z) (dyadicSign_sign (T x))).trans ?_
  exact (mul_le_mul_of_nonneg_left (sphere_diff_bound hz hN x) ha.1).trans_eq (by ring)

/-! ## §9.6  有限网和同一层上的同时选择 -/

theorem exists_sphere_net (q : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ S : Finset (Fin (q + 1) → ℝ), (∀ y ∈ S, y ∈ coordSphere q) ∧
      ∀ z ∈ coordSphere q, ∃ y ∈ S,
        (volume (diffSet (sphereSign (fun _ => 1) z) (sphereSign (fun _ => 1) y))).toReal < r := by
  let V := fun y : Fin (q + 1) → ℝ => {z : Fin (q + 1) → ℝ |
    (volume (diffSet (sphereSign (fun _ => 1) z) (sphereSign (fun _ => 1) y))).toReal < r}
  have hone : SignFun (fun _ => 1) := ⟨measurable_const, fun _ => Or.inl rfl⟩
  obtain ⟨S, hS, hcover⟩ := (U22.coordSphere_compact q).elim_nhds_subcover V
    (fun _ hy => (tendsto_diffSet_sphereSign hone hy).eventually (gt_mem_nhds hr))
  refine ⟨S, hS, fun z hz => ?_⟩
  obtain ⟨y, hy, hzy⟩ := Set.mem_iUnion₂.mp (hcover hz)
  exact ⟨y, hy, hzy⟩

theorem sphere_diff_independent {b : ℝ → ℝ} (hb : SignFun b)
    (z y : Fin (q + 1) → ℝ) :
    diffSet (sphereSign b z) (sphereSign b y) =
      diffSet (sphereSign (fun _ => 1) z) (sphereSign (fun _ => 1) y) := by
  ext t
  rcases hb.2 t with ht | ht <;> simp [diffSet, sphereSign, mulSign, ht]

private theorem four_errors {x y z w l ε : ℝ}
    (h₁ : |x - y| < ε/4) (h₂ : |y - z| < ε/4)
    (h₃ : |z - w| < ε/4) (h₄ : |w - l| < ε/4) : |x - l| < ε := by
  rw [abs_lt] at *
  constructor <;> linarith

/-- 先固定网，再把网点和读数的笛卡尔积作为 U26 的有限测试表。 -/
theorem exists_uniform_cube {ι : Type*} [Fintype ι] (q : ℕ)
    (a : ι → (ℝ → ℝ) → ℝ) (L : ι → ℝ) (hC : 1 ≤ C) (ha : ∀ j, IsLip (a j) C)
    {sizes : ℕ → ℕ} (hs : Tendsto sizes atTop atTop)
    (hl : ∀ j, Tendsto (fun n => expectR (fun x : Cube (sizes n) => a j (dyadicSign x)))
      atTop (𝓝 (L j))) {ε : ℝ} (he : 0 < ε) :
    ∃ n, ∃ x : Cube (sizes n), ∀ z ∈ coordSphere q, ∀ j,
      |a j (sphereSign (dyadicSign x) z) - L j| < ε := by
  classical
  have hc : 0 < C := zero_lt_one.trans_le hC
  have hd : 0 < ε/4 := by positivity
  obtain ⟨S, hS, hnet⟩ := exists_sphere_net q (div_pos hd hc)
  let K := Fintype.card (↥S × ι)
  let e : Fin K ≃ (↥S × ι) := (Fintype.equivFin _).symm
  have hlarge : Tendsto (fun n => (sizes n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have hb : ∀ᶠ n in atTop, 2 * C * (q : ℝ) / sizes n < ε/4 :=
    (tendsto_const_nhds.div_atTop hlarge).eventually (gt_mem_nhds hd)
  have hv : ∀ᶠ n in atTop, (K : ℝ) * (C ^ 2 / sizes n) < (ε/4) ^ 2 := by
    simp only [← mul_div_assoc]
    exact (tendsto_const_nhds.div_atTop hlarge).eventually (gt_mem_nhds (sq_pos_of_pos hd))
  have hu : ∀ᶠ n in atTop, ∀ j,
      |expectR (fun x : Cube (sizes n) => a j (dyadicSign x)) - L j| < ε/4 := by
    apply eventually_all.mpr
    intro j
    simpa only [Real.dist_eq] using (Metric.tendsto_nhds.mp (hl j) _ hd)
  obtain ⟨n, hn, hb', hv', hu'⟩ := ((hs.eventually (eventually_gt_atTop 0)).and
    (hb.and (hv.and hu))).exists
  let g (i : Fin K) (x : Cube (sizes n)) :=
    a (e i).2 (sphereSign (dyadicSign x) (e i).1.val)
  have hvar (i : Fin K) : variance (g i) ≤ C ^ 2 / sizes n :=
    (ha (e i).2).variance_bound (polySign_sign _) hn
  obtain ⟨x, hx⟩ := exists_good g hd hvar hv'
  refine ⟨n, x, fun z hz j => ?_⟩
  obtain ⟨y, hy, hdist⟩ := hnet z hz
  have hrand := hx (e.symm (⟨y, hy⟩, j))
  simp only [g, Equiv.apply_symm_apply, Real.norm_eq_abs] at hrand
  have hstep := (ha j).2 (sphereSign_sign (dyadicSign_sign x) z)
    (sphereSign_sign (dyadicSign_sign x) y)
  rw [sphere_diff_independent (dyadicSign_sign x), mul_comm C] at hstep
  exact four_errors (hstep.trans_lt ((lt_div_iff₀ hc).mp hdist)) hrand
    (((ha j).expect_bias (hS y hy) hn).trans_lt hb') (hu' j)

include hX h in
theorem exists_layer {ι : Type*} [Fintype ι] (k : ℕ) (W : Finset ℝ)
    (a : ι → (ℝ → ℝ) → ℝ) (L : ι → ℝ) (hC : 1 ≤ C) (ha : ∀ j, IsLip (a j) C)
    {sizes : ℕ → ℕ} (hs : Tendsto sizes atTop atTop)
    (hl : ∀ j, Tendsto (fun n => expectR (fun x : Cube (sizes n) => a j (dyadicSign x)))
      atTop (𝓝 (L j))) {ε : ℝ} (he : 0 < ε) :
    ∃ v, SignFun v ∧ U25.LayerExact F X p u cols k W v ∧ ∀ j, |a j v - L j| < ε := by
  obtain ⟨n, x, hx⟩ := exists_uniform_cube (U25.layerTestCount k W) a L hC ha hs hl he
  obtain ⟨z, hz, hex⟩ := U25.exists_layerExact hX h (dyadicSign_sign x)
    (le_refl (U25.layerTestCount k W))
  exact ⟨_, sphereSign_sign (dyadicSign_sign x) z, hex, hx z hz⟩

/-! ## §9.6  逐层对角选择与连续函数的极限 -/

variable {φ : ℕ → ℕ} {ν : (ℝ → ℝ) → ℝ}

private theorem common_lip {ι : Type*} [Finite ι] {a : ι → (ℝ → ℝ) → ℝ}
    (ha : ∀ i, ∃ C, IsLip (a i) C) : ∃ C, 1 ≤ C ∧ ∀ i, IsLip (a i) C := by
  choose c hc using ha
  obtain ⟨B, hB⟩ := Finite.bddAbove_range c
  exact ⟨max 1 B, le_max_left _ _, fun i =>
    (hc i).mono ((hB (Set.mem_range_self i)).trans (le_max_right _ _))⟩

include hX h in
/-- 第 k 层测试每列的第 0 到 k 项。各层的 Lipschitz 常数可以不同。 -/
theorem exists_diagonal {ι : Type*} [Fintype ι] (hφ : StrictMono φ)
    (a : ℕ → ι → (ℝ → ℝ) → ℝ) (L : ℕ → ι → ℝ)
    (ha : ∀ j i, ∃ C, IsLip (a j i) C)
    (hl : ∀ j i, Tendsto (fun n => U30.gridAvg (φ n) (a j i)) atTop (𝓝 (L j i)))
    (W : Finset ℝ) :
    ∃ v : ℕ → ℝ → ℝ, (∀ k, SignFun (v k) ∧ U25.LayerExact F X p u cols k W (v k)) ∧
      ∀ j i, Tendsto (fun k => a j i (v k)) atTop (𝓝 (L j i)) := by
  have step (k : ℕ) : ∃ v, SignFun v ∧ U25.LayerExact F X p u cols k W v ∧
      ∀ j ≤ k, ∀ i, |a j i v - L j i| < 1 / ((k : ℝ) + 1) := by
    let b := fun r : Fin (k+1) × ι => a r.1.val r.2
    let l := fun r : Fin (k+1) × ι => L r.1.val r.2
    obtain ⟨B, hB, hb⟩ := common_lip (a := b) (fun r => ha r.1.val r.2)
    obtain ⟨v, hv, hex, hv'⟩ := exists_layer hX h k W b l hB hb (U29.dyadic_sizes hφ)
      (fun r => hl r.1.val r.2) (show 0 < 1 / ((k : ℝ) + 1) by positivity)
    exact ⟨v, hv, hex, fun j hj i => hv' (⟨j, Nat.lt_succ_of_le hj⟩, i)⟩
  choose v hv using step
  refine ⟨v, fun k => ⟨(hv k).1, (hv k).2.1⟩, fun j i => Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  filter_upwards [eventually_ge_atTop j,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with k hk hε
  rw [Real.dist_eq]
  exact ((hv k).2.2 j hk i).trans hε

local notation "I" => Set.Icc (0 : ℝ) 1

/-- 对任意一列状态，从偶次矩收敛推出所有固定连续函数的读数收敛。 -/
theorem tendsto_of_even {A : ℕ → (ℝ → ℝ) → ℝ} (hA : ∀ k, U30.IsState (A k))
    (hν : U30.IsState ν)
    (hm : ∀ j : ℕ, Tendsto (fun k => A k (fun t => t ^ (2*j))) atTop
      (𝓝 (ν (fun t => t ^ (2*j))))) {f : ℝ → ℝ} (hf : ContinuousOn f I) :
    Tendsto (fun k => A k f) atTop (𝓝 (ν f)) := by
  have hpoly (P : Polynomial ℝ) :
      Tendsto (fun k => A k (fun t => P.eval (t ^ 2))) atTop
        (𝓝 (ν (fun t => P.eval (t ^ 2)))) := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ =>
      have cp : ContinuousOn (fun t : ℝ => P.eval (t ^ 2)) I :=
        (P.continuous.comp (continuous_id.pow 2)).continuousOn
      have cq : ContinuousOn (fun t : ℝ => Q.eval (t ^ 2)) I :=
        (Q.continuous.comp (continuous_id.pow 2)).continuousOn
      simp only [Polynomial.eval_add, fun k => (hA k).add cp cq, hν.add cp cq]
      exact hP.add hQ
    | monomial j c =>
      have hc : ContinuousOn (fun t : ℝ => t ^ (2*j)) I := continuousOn_id.pow _
      simp only [Polynomial.eval_monomial, ← pow_mul, fun k => (hA k).mul hc c, hν.mul hc c]
      exact (hm j).const_mul c
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hd : 0 < ε/3 := by positivity
  obtain ⟨P, hP⟩ := U30.exists_even_poly hf hd
  let g := fun t : ℝ => P.eval (t ^ 2)
  have hg : ContinuousOn g I := (P.continuous.comp (continuous_id.pow 2)).continuousOn
  have hb : ∀ t ∈ I, |f t - g t| ≤ ε/3 := fun t ht => (hP t ht).le
  filter_upwards [Metric.tendsto_nhds.mp (hpoly P) _ hd] with k hk
  have ha : dist (A k f) (A k g) ≤ ε/3 := by
    rw [Real.dist_eq]
    exact (hA k).bound hf hg hb
  have hn : dist (ν g) (ν f) ≤ ε/3 := by
    rw [dist_comm, Real.dist_eq]
    exact hν.bound hf hg hb
  change dist (A k g) (ν g) < ε/3 at hk
  exact (dist_triangle (A k f) (A k g) (ν f)).trans_lt (by
    linarith [dist_triangle (A k g) (ν g) (ν f)])


include hX h

/-- 在有限多列可数读数之外另加一列偶次矩。网格子列、极限状态、读数及 W
都在选取任何一层的实际符号之前给定。 -/
theorem exists_with_columns {ι : Type*} [Fintype ι] (hφ : StrictMono φ)
    (hν : U30.GridLimit F X p u cols φ ν)
    (extra : ℕ → ι → (ℝ → ℝ) → ℝ) (E : ℕ → ι → ℝ)
    (he : ∀ j i, ∃ C, IsLip (extra j i) C)
    (hl : ∀ j i, Tendsto (fun n => U30.gridAvg (φ n) (extra j i)) atTop (𝓝 (E j i)))
    (W : Finset ℝ) :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ k, SignFun (v k) ∧ U25.LayerExact F X p u cols k W (v k)) ∧
      (∀ j i, Tendsto (fun k => extra j i (v k)) atTop (𝓝 (E j i))) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f I →
        Tendsto (fun k => U30.nuSign F X p u cols (v k) f) atTop (𝓝 (ν f)) := by
  let b (j : ℕ) (i : Option ι) : (ℝ → ℝ) → ℝ :=
    i.elim (fun v => U30.nuSign F X p u cols v (fun t => t ^ (2*j))) (extra j)
  let l (j : ℕ) (i : Option ι) : ℝ := i.elim (ν (fun t => t ^ (2*j))) (E j)
  have hb (j i) : ∃ C, IsLip (b j i) C := by
    cases i with
    | none => exact ⟨_, isLip_even hX h j⟩
    | some i => exact he j i
  have H (j i) : Tendsto (fun n => U30.gridAvg (φ n) (b j i)) atTop (𝓝 (l j i)) := by
    cases i with
    | none =>
      exact hν (show ContinuousOn (fun t : ℝ => t ^ (2*j)) I from continuousOn_id.pow _)
    | some i => exact hl j i
  obtain ⟨v, hv, ht⟩ := exists_diagonal hX h hφ b l hb H W
  refine ⟨v, hv, fun j i => ht j (some i), fun f hf => ?_⟩
  exact tendsto_of_even (fun k => U30.nuSign_state F X p u cols (v k))
    hν.state (fun j => ht j none) hf

/-- U32 主定理。逐层精确测试、预列读数收敛和式 (9.1) 共用同一列符号。 -/
theorem result (hφ : StrictMono φ) (hν : U30.GridLimit F X p u cols φ ν)
    (extra : ℕ → (ℝ → ℝ) → ℝ) (E : ℕ → ℝ)
    (he : ∀ j, ∃ C, IsLip (extra j) C)
    (hl : ∀ j, Tendsto (fun n => U30.gridAvg (φ n) (extra j)) atTop (𝓝 (E j)))
    (W : Finset ℝ) :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ k, SignFun (v k) ∧ U25.LayerExact F X p u cols k W (v k)) ∧
      (∀ j, Tendsto (fun k => extra j (v k)) atTop (𝓝 (E j))) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f I →
        Tendsto (fun k => U30.nuSign F X p u cols (v k) f) atTop (𝓝 (ν f)) := by
  obtain ⟨v, hv, ht, hf⟩ := exists_with_columns hX h hφ hν
    (fun j (_ : Unit) => extra j) (fun j _ => E j) (fun j _ => he j) (fun j _ => hl j) W
  exact ⟨v, hv, fun j => ht j (), hf⟩

/-- U35、U48 只需要式 (9.1) 与每层的精确条件。 -/
theorem exists_without_extra (hφ : StrictMono φ) (hν : U30.GridLimit F X p u cols φ ν)
    (W : Finset ℝ) :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ k, SignFun (v k) ∧ U25.LayerExact F X p u cols k W (v k)) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f I →
        Tendsto (fun k => U30.nuSign F X p u cols (v k) f) atTop (𝓝 (ν f)) := by
  obtain ⟨v, hv, _, hf⟩ := exists_with_columns hX h hφ hν
    (fun _ (i : Empty) => i.elim) (fun _ i => i.elim) (fun _ i => i.elim) (fun _ i => i.elim) W
  exact ⟨v, hv, hf⟩

/-- L09 可同时指定每个算子多项式的实迹与复迹虚部的期望极限。 -/
theorem exists_opPoly (hφ : StrictMono φ) (hν : U30.GridLimit F X p u cols φ ν)
    (P : ℕ → U29.OpPoly M) (R S : ℕ → ℝ)
    (hr : ∀ j, Tendsto (fun n => U30.gridAvg (φ n)
      (fun v => F.tr (U29.evalPoly (P j) (J F p u cols v)))) atTop (𝓝 (R j)))
    (hi : ∀ j, Tendsto (fun n => U30.gridAvg (φ n)
      (fun v => (F.tau (U29.evalPoly (P j) (J F p u cols v))).im)) atTop (𝓝 (S j)))
    (W : Finset ℝ) :
    ∃ v : ℕ → ℝ → ℝ,
      (∀ k, SignFun (v k) ∧ U25.LayerExact F X p u cols k W (v k)) ∧
      (∀ j, Tendsto (fun k => F.tr (U29.evalPoly (P j) (J F p u cols (v k))))
        atTop (𝓝 (R j))) ∧
      (∀ j, Tendsto (fun k => (F.tau (U29.evalPoly (P j) (J F p u cols (v k)))).im)
        atTop (𝓝 (S j))) ∧
      ∀ f : ℝ → ℝ, ContinuousOn f I →
        Tendsto (fun k => U30.nuSign F X p u cols (v k) f) atTop (𝓝 (ν f)) := by
  let b (j : ℕ) (i : Bool) (v : ℝ → ℝ) :=
    if i then F.tr (U29.evalPoly (P j) (J F p u cols v))
    else (F.tau (U29.evalPoly (P j) (J F p u cols v))).im
  let l (j : ℕ) (i : Bool) := if i then R j else S j
  have hb (j i) : ∃ C, IsLip (b j i) C := by
    cases i
    · exact ⟨_, isLip_im h (P j)⟩
    · exact ⟨_, isLip_tr h (P j)⟩
  have hl (j i) : Tendsto (fun n => U30.gridAvg (φ n) (b j i)) atTop (𝓝 (l j i)) := by
    cases i
    · exact hi j
    · exact hr j
  obtain ⟨v, hv, ht, hf⟩ := exists_with_columns hX h hφ hν b l hb hl W
  exact ⟨v, hv, fun j => ht j true, fun j => ht j false, hf⟩

end
end Compression.Work.U32

