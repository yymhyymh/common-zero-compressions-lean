import Approved
import Nodes.L06
import Mathlib.Analysis.InnerProductSpace.PiL2

open Compression Compression.Book Compression.Library Filter
open scoped Topology ComplexOrder Matrix InnerProductSpace
namespace Compression.Work.L07
noncomputable section
set_option autoImplicit false

/-! 下册 §3.4。始终使用 L06 的原坐标向量与同一条子列。 -/

local notation "I" => Set.Icc (0 : ℝ) 1

def pPoly (D : Finset ℝ) : Polynomial ℝ :=
  ∏ a ∈ D, (Polynomial.X - Polynomial.C (a ^ 2))

def hPoly (D : Finset ℝ) : Polynomial ℝ := (pPoly D) ^ 2

def hFun (D : Finset ℝ) (t : ℝ) : ℝ := ((pPoly D).eval (t ^ 2)) ^ 2

def InUnit (D : Finset ℝ) : Prop := ∀ a ∈ D, a ∈ I

variable {D D' W : Finset ℝ}

theorem hFun_eq_eval (D : Finset ℝ) (t : ℝ) :
    hFun D t = (hPoly D).eval (t ^ 2) := by
  rw [hPoly, Polynomial.eval_pow, hFun]

theorem pPoly_eval (D : Finset ℝ) (x : ℝ) :
    (pPoly D).eval x = ∏ a ∈ D, (x - a ^ 2) := by
  simp only [pPoly, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]

theorem hFun_continuous (D : Finset ℝ) : Continuous (hFun D) :=
  ((pPoly D).continuous.comp (continuous_id.pow 2)).pow 2

theorem hFun_cont (D : Finset ℝ) : ContinuousOn (hFun D) I :=
  (hFun_continuous D).continuousOn

theorem hFun_nonneg (D : Finset ℝ) : L06.NonnegOn (hFun D) := fun _ _ => sq_nonneg _

theorem hFun_unit (hD : InUnit D) : L06.UnitOn (hFun D) := by
  intro t ht
  refine ⟨sq_nonneg _, ?_⟩
  rw [hFun, pPoly_eval, ← Finset.prod_pow]
  refine Finset.prod_le_one (fun _ _ => sq_nonneg _) fun a ha => ?_
  have ha' := hD a ha
  rw [sq_le_one_iff_abs_le_one, abs_le]
  constructor <;> linarith [sq_nonneg t, sq_nonneg a,
    pow_le_one₀ ht.1 ht.2 (n := 2), pow_le_one₀ ha'.1 ha'.2 (n := 2)]

theorem hFun_eq_zero_iff (hD : InUnit D) {t : ℝ} (ht : t ∈ I) :
    hFun D t = 0 ↔ t ∈ D := by
  rw [hFun, sq_eq_zero_iff, pPoly_eval, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨a, ha, he⟩
    rwa [(sq_eq_sq₀ ht.1 (hD a ha).1).mp (sub_eq_zero.mp he)]
  · exact fun h => ⟨t, h, sub_self _⟩

theorem InUnit.mono (h : InUnit D') (hs : D ⊆ D') : InUnit D :=
  fun a ha => h a (hs ha)

theorem InUnit.union (h : InUnit D) (h' : InUnit D') : InUnit (D ∪ D') :=
  fun a ha => (Finset.mem_union.mp ha).elim (h a) (h' a)

theorem hFun_antitone (hs : D ⊆ D') (hD' : InUnit D') :
    ∀ t ∈ I, 0 ≤ hFun D' t ∧ hFun D' t ≤ hFun D t := by
  intro t ht
  have he : hFun D' t = hFun (D' \ D) t * hFun D t := by
    simp only [hFun, pPoly_eval, ← mul_pow, Finset.prod_sdiff hs]
  exact ⟨sq_nonneg _, he.le.trans (mul_le_of_le_one_left (sq_nonneg _)
    (hFun_unit (hD'.mono Finset.sdiff_subset) t ht).2)⟩

/-- 正半定性保证复二次型的虚部为零。 -/
theorem quad_re_eq_zero_iff {A : L06.Mat} (hA : A.PosSemidef) (z : L06.Vec) :
    (L06.quad A z).re = 0 ↔ A *ᵥ z = 0 := by
  have he : L06.quad A z = dotProduct (star z) (A *ᵥ z) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum, mul_assoc, L06.quad]
  rw [he, ← hA.dotProduct_mulVec_zero_iff z]
  exact ⟨fun h => Complex.ext h (Complex.nonneg_iff.mp (hA.2 z)).2.symm,
    fun h => congrArg Complex.re h⟩

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {p u : M} {cols : Fin 2 → M}
  (L : L06.JointLimit F X p u cols)

theorem μ_z_eq_zero_iff (D : Finset ℝ) (z : L06.Vec) :
    L.μ_z (hFun D) (hFun D) z = 0 ↔ L.μ (hFun D) (hFun D) *ᵥ z = 0 :=
  quad_re_eq_zero_iff (L.posSemidef (hFun_cont D) (hFun_cont D)
    (hFun_nonneg D) (hFun_nonneg D)) z

theorem μ_z_nonneg (D : Finset ℝ) (z : L06.Vec) :
    0 ≤ L.μ_z (hFun D) (hFun D) z :=
  (L.positive (hFun_cont D) (hFun_cont D) (hFun_nonneg D) (hFun_nonneg D) z).2

theorem μ_z_antitone (hs : D ⊆ D') (hD' : InUnit D') (z : L06.Vec) :
    L.μ_z (hFun D') (hFun D') z ≤ L.μ_z (hFun D) (hFun D) z := by
  have le := fun t ht => (hFun_antitone hs hD' t ht).2
  exact L.mono (hFun_cont D') (hFun_cont D) (hFun_cont D') (hFun_cont D)
    (hFun_nonneg D') le (hFun_nonneg D') le z

theorem μ_z_zero_of_subset (hs : D ⊆ D') (hD' : InUnit D') {z : L06.Vec}
    (hz : L.μ_z (hFun D) (hFun D) z = 0) :
    L.μ_z (hFun D') (hFun D') z = 0 :=
  le_antisymm ((μ_z_antitone L hs hD' z).trans_eq hz) (μ_z_nonneg L D' z)

/-- 任意两个见证表可扩大到同一张表，故各核之并对复线性组合封闭。 -/
def V₀ : Submodule ℂ L06.Vec where
  carrier := {z | ∃ D, InUnit D ∧ L.μ_z (hFun D) (hFun D) z = 0}
  zero_mem' := ⟨∅, by simp [InUnit], (μ_z_eq_zero_iff L ∅ 0).mpr (Matrix.mulVec_zero _)⟩
  add_mem' := by
    rintro x y ⟨D, hD, hx⟩ ⟨E, hE, hy⟩
    have hu := hD.union hE
    refine ⟨D ∪ E, hu, (μ_z_eq_zero_iff L _ _).mpr ?_⟩
    rw [Matrix.mulVec_add, (μ_z_eq_zero_iff L _ _).mp
      (μ_z_zero_of_subset L Finset.subset_union_left hu hx),
      (μ_z_eq_zero_iff L _ _).mp (μ_z_zero_of_subset L Finset.subset_union_right hu hy), add_zero]
  smul_mem' := by
    rintro c z ⟨D, hD, hz⟩
    refine ⟨D, hD, (μ_z_eq_zero_iff L _ _).mpr ?_⟩
    rw [Matrix.mulVec_smul, (μ_z_eq_zero_iff L _ _).mp hz, smul_zero]

theorem mem_V₀ {z : L06.Vec} :
    z ∈ V₀ L ↔ ∃ D, InUnit D ∧ L.μ_z (hFun D) (hFun D) z = 0 := Iff.rfl

def basis₀ : Basis (Fin (Module.finrank ℂ (V₀ L))) ℂ (V₀ L) := Module.finBasis ℂ _

/-- 合并全体基向量的表，再加入两个端点。空基时并集为空。 -/
theorem exists_table :
    ∃ W : Finset ℝ, InUnit W ∧ 0 ∈ W ∧ 1 ∈ W ∧
      ∀ z ∈ V₀ L, L.μ (hFun W) (hFun W) *ᵥ z = 0 := by
  choose d hd hz using fun i => (mem_V₀ L).mp (basis₀ L i).property
  let S := Finset.univ.biUnion d
  let W := ({0, 1} : Finset ℝ) ∪ S
  have hS : InUnit S := by
    intro a ha
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
    exact hd i a hi
  have hW : InUnit W := InUnit.union (by simp [InUnit]) hS
  refine ⟨W, hW, by simp [W], by simp [W], ?_⟩
  let T := (L.μ (hFun W) (hFun W)).toLin'.comp (V₀ L).subtype
  have hT : T = 0 := by
    apply (basis₀ L).ext
    intro i
    have hi : d i ⊆ W := fun a ha => Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, ha⟩)
    exact (μ_z_eq_zero_iff L W _).mp (μ_z_zero_of_subset L hi hW (hz i))
  intro z hz'
  exact DFunLike.congr_fun hT ⟨z, hz'⟩

/-! 普通函数空间保留 L06 的类型。只在取正交补和标准正交基时
通过复线性等价转到带标准内积的 EuclideanSpace。 -/

def coords : EuclideanSpace ℂ (Fin 3) ≃ₗ[ℂ] L06.Vec :=
  WithLp.linearEquiv 2 ℂ L06.Vec

theorem coords_inner (x y : EuclideanSpace ℂ (Fin 3)) :
    ⟪x, y⟫_ℂ = dotProduct (star (coords x)) (coords y) := by
  rw [dotProduct_comm]
  rfl

def E₀ := (V₀ L).comap coords.toLinearMap

def E₁ := (E₀ L)ᗮ

def V₁ : Submodule ℂ L06.Vec := (E₁ L).map coords.toLinearMap

theorem mem_V₁ {z : L06.Vec} :
    z ∈ V₁ L ↔ ∀ x ∈ V₀ L, dotProduct (star x) z = 0 := by
  rw [V₁, Submodule.mem_map_equiv, E₁, Submodule.mem_orthogonal]
  constructor
  · intro h x hx
    have he := h (coords.symm x) (by simpa [E₀] using hx)
    simpa only [coords_inner, LinearEquiv.apply_symm_apply] using he
  · intro h x hx
    rw [coords_inner, LinearEquiv.apply_symm_apply]
    exact h (coords x) hx

theorem isCompl : IsCompl (V₀ L) (V₁ L) := by
  let e := Submodule.orderIsoMapComap coords
  have h : IsCompl (e.symm (V₀ L)) (E₁ L) := Submodule.isCompl_orthogonal_of_completeSpace
  have he := e.isCompl_iff.mp h
  rw [e.apply_symm_apply] at he
  exact he

theorem inf_eq_bot : V₀ L ⊓ V₁ L = ⊥ := (isCompl L).inf_eq_bot

theorem sup_eq_top : V₀ L ⊔ V₁ L = ⊤ := (isCompl L).sup_eq_top

theorem finrank_add : Module.finrank ℂ (V₀ L) + Module.finrank ℂ (V₁ L) = 3 := by
  rw [← Submodule.finrank_sup_add_finrank_inf_eq, sup_eq_top, inf_eq_bot]
  simp [L06.Vec]

theorem finrank_V₀_le : Module.finrank ℂ (V₀ L) ≤ 3 :=
  (Nat.le_add_right _ _).trans_eq (finrank_add L)

theorem finrank_V₁_le : Module.finrank ℂ (V₁ L) ≤ 3 :=
  (Nat.le_add_left _ _).trans_eq (finrank_add L)

/-- 式 (3.3) 对任意单位区间内的有限表成立。 -/
theorem μ_z_pos (hD : InUnit D) {z : L06.Vec} (hz : z ∈ V₁ L) (hne : z ≠ 0) :
    0 < L.μ_z (hFun D) (hFun D) z := by
  refine lt_of_le_of_ne (μ_z_nonneg L D z) fun he => hne ?_
  have hm : z ∈ V₀ L ⊓ V₁ L := ⟨(mem_V₀ L).mpr ⟨D, hD, he.symm⟩, hz⟩
  rwa [inf_eq_bot, Submodule.mem_bot] at hm

abbrev s₀ := Module.finrank ℂ (V₁ L)

def orthonormalBasis₁ : OrthonormalBasis (Fin (s₀ L)) ℂ (E₁ L) :=
  (stdOrthonormalBasis ℂ (E₁ L)).reindex
    (finCongr (coords.submoduleMap (E₁ L)).finrank_eq)

def basis₁ : Basis (Fin (s₀ L)) ℂ (V₁ L) :=
  (orthonormalBasis₁ L).toBasis.map (coords.submoduleMap (E₁ L))

theorem basis₁_orthonormal (i j : Fin (s₀ L)) :
    dotProduct (star (basis₁ L i : L06.Vec)) (basis₁ L j : L06.Vec) =
      if i = j then 1 else 0 := by
  simp only [basis₁, Basis.map_apply, OrthonormalBasis.coe_toBasis]
  rw [← orthonormal_iff_ite.mp (orthonormalBasis₁ L).orthonormal i j]
  exact (coords_inner (orthonormalBasis₁ L i) (orthonormalBasis₁ L j)).symm

/-- 与所选表一起交付的结论。构造只在 result 中进行，不要求调用者提供见证。 -/
structure ExceptionalData (W : Finset ℝ) : Prop where
  inUnit : InUnit W
  zero_mem : 0 ∈ W
  one_mem : 1 ∈ W
  mulVec_zero : ∀ z ∈ V₀ L, L.μ (hFun W) (hFun W) *ᵥ z = 0
  compl : IsCompl (V₀ L) (V₁ L)
  positive : ∀ {D : Finset ℝ}, InUnit D → ∀ {z : L06.Vec}, z ∈ V₁ L → z ≠ 0 →
    0 < L.μ_z (hFun D) (hFun D) z

namespace ExceptionalData
variable {L} (H : ExceptionalData L W) {z : L06.Vec}
include H

theorem zero (hz : z ∈ V₀ L) : L.μ_z (hFun W) (hFun W) z = 0 :=
  (μ_z_eq_zero_iff L W z).mpr (H.mulVec_zero z hz)

theorem zero_of_subset (hs : W ⊆ D) (hD : InUnit D) (hz : z ∈ V₀ L) :
    L.μ_z (hFun D) (hFun D) z = 0 :=
  μ_z_zero_of_subset L hs hD (H.zero hz)

theorem mem_iff_of_subset (hs : W ⊆ D) (hD : InUnit D) :
    z ∈ V₀ L ↔ L.μ_z (hFun D) (hFun D) z = 0 :=
  ⟨H.zero_of_subset hs hD, fun hz => (mem_V₀ L).mpr ⟨D, hD, hz⟩⟩

theorem mem_iff : z ∈ V₀ L ↔ L.μ_z (hFun W) (hFun W) z = 0 :=
  H.mem_iff_of_subset (Finset.Subset.refl W) H.inUnit

theorem mem_iff_mulVec : z ∈ V₀ L ↔ L.μ (hFun W) (hFun W) *ᵥ z = 0 :=
  H.mem_iff.trans (μ_z_eq_zero_iff L W z)

theorem eq_ker_of_subset (hs : W ⊆ D) (hD : InUnit D) :
    V₀ L = LinearMap.ker (L.μ (hFun D) (hFun D)).toLin' :=
  Submodule.ext fun x => (H.mem_iff_of_subset hs hD).trans (μ_z_eq_zero_iff L D x)

theorem eq_ker : V₀ L = LinearMap.ker (L.μ (hFun W) (hFun W)).toLin' :=
  H.eq_ker_of_subset (Finset.Subset.refl W) H.inUnit

end ExceptionalData

/-! L08 用的两个平均极限。先保留 L06 的非负平方根版本，再由迹的
循环性直接给出带符号的多项式版本。两个极限都沿 L.sub。 -/

variable {J₀ U : M} {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}

theorem ExceptionalData.n2sq_tendsto {L : L06.JointLimit F X p u cols}
    (H : ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) {z : L06.Vec} (hz : z ∈ V₀ L) :
    Tendsto (fun n => U30.gridAvg (L.sub n) (fun v =>
      2 * F.n2sq (cfc (fun t => √(hFun W t)) (U30.D F X p u cols v) *
        L06.T_z (U11.half F p u cols v) X z *
        cfc (fun t => √(hFun W t)) (U30.D F X p u cols v)))) atTop (𝓝 0) := by
  simpa only [H.zero hz] using L.n2sq_tendsto hX h (hFun_cont W) (hFun_cont W)
    (hFun_nonneg W) (hFun_nonneg W) z

section PolynomialWeight
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

variable {J : M} (hp : Projection p) (ht : F.tr p = 1/2) (hj : J = p - (1-p))
include hp ht hj

theorem window_hFun (hX : SymInput F.tr X) (D : Finset ℝ) :
    L06.window F (L06.D X J) (hFun D) =
      Polynomial.aeval (U12.Z_of (X 2) J) (pPoly D) ^ 2 := by
  have sa : IsSelfAdjoint (L06.D X J) := IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg
  rw [L06.window_cfc F (x := L06.D X J) CFC.sqrt_nonneg
    (L06.D_norm hp ht hj hX) (hFun_cont D)]
  change cfc (fun t : ℝ => (pPoly D).eval (t ^ 2) ^ 2) _ = _
  rw [cfc_pow (fun t : ℝ => (pPoly D).eval (t ^ 2)) 2 _
      ((pPoly D).continuous.comp (continuous_id.pow 2)).continuousOn sa,
    cfc_map_polynomial (pPoly D) (fun t : ℝ => t ^ 2) _ sa,
    cfc_pow_id (R := ℝ) _ 2 sa, sq (L06.D X J), L06.D_sq hp ht hj hX]

theorem quad_pPoly (hX : SymInput F.tr X) (D : Finset ℝ) (z : L06.Vec) :
    (L06.μ_quad_at F X p J (hFun D) (hFun D) z).re =
      2 * F.n2sq (Polynomial.aeval (U12.Z_of (X 2) J) (pPoly D) *
        L06.T_z p X z * Polynomial.aeval (U12.Z_of (X 2) J) (pPoly D)) := by
  let a := Polynomial.aeval (U12.Z_of (X 2) J) (pPoly D)
  have sa : IsSelfAdjoint (L06.D X J) := IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg
  have ha : star a = a := by
    have hs : IsSelfAdjoint (U12.Z_of (X 2) J) := by
      rw [← L06.D_sq hp ht hj hX, ← sq]
      exact sa.pow 2
    unfold a
    rw [← cfc_polynomial _ _ hs]
    exact (show IsSelfAdjoint (cfc (pPoly D).eval (U12.Z_of (X 2) J)) from
      cfc_predicate _ _).star_eq
  rw [L06.μ_quad_trace, window_hFun hp ht hj hX, two_mul, Complex.add_re, ← two_mul]
  change 2 * (F.tau (a ^ 2 * star (L06.T_z p X z) * a ^ 2 * L06.T_z p X z)).re =
    2 * (F.tau (star (a * L06.T_z p X z * a) * (a * L06.T_z p X z * a))).re
  rw [star_mul, star_mul, ha, ← mul_assoc _ (a * L06.T_z p X z) a, F.cyclic _ a]
  simp only [sq, mul_assoc]

end PolynomialWeight

/-- 保留多项式的符号，避免把 √(p²) 误作 p。 -/
theorem ExceptionalData.pPoly_tendsto {L : L06.JointLimit F X p u cols}
    (H : ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) {z : L06.Vec} (hz : z ∈ V₀ L) :
    Tendsto (fun n => U30.gridAvg (L.sub n) (fun v =>
      2 * F.n2sq (Polynomial.aeval (U30.Z F X p u cols v) (pPoly W) *
        L06.T_z (U11.half F p u cols v) X z *
        Polynomial.aeval (U30.Z F X p u cols v) (pPoly W)))) atTop (𝓝 0) := by
  have ht := L.quad_tendsto (hFun_cont W) (hFun_cont W) z
  rw [H.zero hz] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  unfold U30.gridAvg
  apply congrArg (fun t : ℝ => ((2 : ℝ) ^ (2 ^ L.sub n : ℕ))⁻¹ * t)
  refine Finset.sum_congr rfl fun x _ => ?_
  have G := h.atSign (U30.gridSign_sign (L.sub n) x)
  exact quad_pPoly G.proj G.tr (L06.half_difference G.chart.plus) hX W z

/-- 去掉因子 2 后，平均值的归一化与 U29.exact_zero_gridAvg 一致。 -/
theorem ExceptionalData.pPoly_n2sq_tendsto {L : L06.JointLimit F X p u cols}
    (H : ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) {z : L06.Vec} (hz : z ∈ V₀ L) :
    Tendsto (fun n => U30.gridAvg (L.sub n) (fun v =>
      F.n2sq (Polynomial.aeval (U30.Z F X p u cols v) (pPoly W) *
        L06.T_z (U11.half F p u cols v) X z *
        Polynomial.aeval (U30.Z F X p u cols v) (pPoly W)))) atTop (𝓝 0) := by
  have ht := (H.pPoly_tendsto hX h hz).div_const 2
  rw [zero_div] at ht
  refine ht.congr' (Eventually.of_forall fun n => ?_)
  simp only [U30.gridAvg, ← Finset.mul_sum]
  ring

/-- 下册 §3.4。L 是已经构造的共同极限，W 与随后所取的方向无关。 -/
theorem result : ∃ W : Finset ℝ, ExceptionalData L W := by
  obtain ⟨W, hW, h0, h1, hker⟩ := exists_table L
  refine ⟨W, hW, h0, h1, hker, isCompl L, ?_⟩
  intro D hD z hz hne
  exact μ_z_pos L hD hz hne

end
end Compression.Work.L07
