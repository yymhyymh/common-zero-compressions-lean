import Approved
import Nodes.U37
import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! L14 · 普通坐标、合格条件 (5.2)–(5.3) 与小角上的局部目标 (5.1)。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
open Matrix (diagonal vecMulVec mulVec_mulVec)
namespace Compression.Work.L14
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
variable {n : ℕ}

abbrev Sq (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Vec (n : ℕ) := Fin n → ℂ

structure DiagModel (n : ℕ) where
  δ : Fin n → ℝ
  pos : ∀ r, 0 < δ r
  inj : Function.Injective δ
  b : Fin n → ℝ
  unit : ∑ r, b r ^ 2 = 1

namespace DiagModel
variable (m : DiagModel n)

def D := diagonal m.δ
def S_f := diagonal fun r => m.δ r ^ 2
def c := fun r => (m.δ r)⁻¹ * m.b r
def Dℂ : Sq n := diagonal fun r => (m.δ r : ℂ)
def S_fℂ : Sq n := diagonal fun r => (m.δ r : ℂ) ^ 2
def bℂ : Vec n := fun r => m.b r
def w := m.D *ᵥ m.b
def wℂ := m.Dℂ *ᵥ m.bℂ

@[simp] theorem star_b : star m.bℂ = m.bℂ := by ext i; simp [bℂ]
theorem complex_coords :
    m.Dℂ = m.D.map Complex.ofRealHom ∧ m.S_fℂ = m.S_f.map Complex.ofRealHom ∧
    m.wℂ = fun i => (m.w i : ℂ) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    by_cases h : i = j <;> simp [Dℂ, D, Matrix.diagonal_apply, h]
  · ext i j
    by_cases h : i = j <;> simp [S_fℂ, S_f, Matrix.diagonal_apply, h]
  · funext i; simp [wℂ, w, Dℂ, D, bℂ, Matrix.mulVec_diagonal]

theorem D_sq : m.D * m.D = m.S_f := by
  simp only [D, S_f, Matrix.diagonal_mul_diagonal, sq]
theorem Dℂ_sq : m.Dℂ * m.Dℂ = m.S_fℂ := by
  simp only [Dℂ, S_fℂ, Matrix.diagonal_mul_diagonal, sq]
theorem D_inv : m.D⁻¹ = diagonal (fun r => (m.δ r)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  ext i j
  rw [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
    inv_mul_cancel₀ (m.pos i).ne']
theorem c_eq : m.c = m.D⁻¹ *ᵥ m.b := by
  rw [m.D_inv]
  funext i
  rw [Matrix.mulVec_diagonal]; rfl

theorem Dℂ_cancel : m.Dℂ⁻¹ * m.Dℂ = 1 := by
  have h : diagonal (fun r => (m.δ r : ℂ)⁻¹) * m.Dℂ = 1 := by
    ext i j
    rw [Dℂ, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (m.pos i).ne')]
  rw [Matrix.inv_eq_left_inv h, h]

variable {a : U37.MomentData n} (s : U37.ScalarModel a)
def ofScalarModel : DiagModel n :=
  ⟨s.δ, s.pos, s.δ_injective, s.b_coord, s.b_unit⟩

/-- (11.2) 保留原来的幂次次序和上排首列。 -/
theorem ofScalarModel_spec :
    let d := ofScalarModel s
    d.D = s.D ∧ d.S_f = s.S_f ∧ d.b = s.b_coord ∧ (∀ i, s.z_f i ≠ 0) ∧
    ∀ j : ℕ, j + 1 < n → ∑ i, d.b i * d.δ i * (d.δ i ^ 2) ^ j * s.z_f i = 0 :=
  ⟨rfl, rfl, rfl, (U37.scalarFacts s).first_ne, (U37.scalarFacts s).boundary⟩
end DiagModel

structure RealFrame (m : DiagModel n) where
  V : Matrix (Fin n) (Fin 4) ℝ
  gram : Vᵀ * V = 1
  g' : Fin n → ℝ
  unit : ∑ r, g' r ^ 2 = 1
  orth : ∀ j, ∑ r, g' r * (m.δ r * V r j) = 0

variable {m : DiagModel n}
namespace RealFrame
variable (fr : RealFrame m)

def f' := fun r => fr.V r 0
def Hstar : Matrix (Fin n) (Fin 3) ℝ := fr.V.submatrix id Fin.succ
def Vℂ := fr.V.map Complex.ofRealHom
def Hstarℂ := fr.Hstar.map Complex.ofRealHom
def g'ℂ : Vec n := fun r => fr.g' r
def P_V := fr.V * fr.Vᵀ
def P_Vℂ := fr.Vℂ * fr.Vℂᴴ
def spanHstar := LinearMap.range fr.Hstarℂ.mulVecLin
def spanV := LinearMap.range fr.Vℂ.mulVecLin
def spanHstarℝ := LinearMap.range fr.Hstar.mulVecLin

theorem Hstar_gram : fr.Hstarᵀ * fr.Hstar = 1 := by
  ext i j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    Fin.succ_inj, Hstar, Matrix.submatrix_apply, id_eq] using
      congrArg (fun A => A i.succ j.succ) fr.gram

theorem Hstar_orth : fr.Hstarᵀ *ᵥ fr.f' = 0 := by
  funext i
  simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Hstar, f', Matrix.one_apply] using
    congrArg (fun A => A i.succ 0) fr.gram

theorem orth_DV : fr.g' ᵥ* (m.D * fr.V) = 0 := by
  funext j
  simpa only [Matrix.vecMul, dotProduct, DiagModel.D, Matrix.diagonal_mul] using fr.orth j

theorem gramℂ : fr.Vℂᴴ * fr.Vℂ = 1 := by
  ext i j
  have h := congrArg (fun A => A i j) fr.gram
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
  simpa [Vℂ, Matrix.mul_apply, Matrix.one_apply, apply_ite] using
    congrArg Complex.ofReal h

theorem proj_complex : fr.P_Vℂ = fr.P_V.map Complex.ofRealHom := by
  rw [P_V, Matrix.map_mul, P_Vℂ]
  congr 1
  ext i j
  simp [Vℂ]

theorem projection : Projection fr.P_Vℂ := by
  constructor
  · rw [P_Vℂ, ← Matrix.mul_assoc, Matrix.mul_assoc fr.Vℂ fr.Vℂᴴ fr.Vℂ,
      fr.gramℂ, Matrix.mul_one]
  · rw [Matrix.star_eq_conjTranspose, P_Vℂ, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose]

theorem mem_spanV (x : Vec n) :
    x ∈ fr.spanV ↔ (1 - fr.P_Vℂ) *ᵥ x = 0 := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, P_Vℂ, ← mulVec_mulVec]
  constructor
  · rintro ⟨y, rfl⟩
    simp only [Matrix.mulVecLin_apply, mulVec_mulVec _ fr.Vℂᴴ, fr.gramℂ, Matrix.one_mulVec]
  · exact fun h => ⟨_, h.symm⟩

theorem maps_iff (A : Sq n) :
    (∀ x ∈ fr.spanHstar, A *ᵥ x ∈ fr.spanV) ↔
    (1 - fr.P_Vℂ) * A * fr.Hstarℂ = 0 := by
  constructor
  · intro h
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec, ← mulVec_mulVec, Matrix.zero_mulVec]
    exact (fr.mem_spanV _).mp (h _ ⟨_, rfl⟩)
  · rintro h _ ⟨y, rfl⟩
    rw [fr.mem_spanV, Matrix.mulVecLin_apply, mulVec_mulVec, mulVec_mulVec,
      h, Matrix.zero_mulVec]

theorem maps_pair_iff (A : Sq n) :
    ((∀ x ∈ fr.spanHstar, A *ᵥ x ∈ fr.spanV) ∧
      (∀ x ∈ fr.spanHstar, Aᴴ *ᵥ x ∈ fr.spanV)) ↔
    (1 - fr.P_Vℂ) * A * fr.Hstarℂ = 0 ∧ (1 - fr.P_Vℂ) * Aᴴ * fr.Hstarℂ = 0 :=
  and_congr (fr.maps_iff _) (fr.maps_iff _)
end RealFrame

/-- (5.2) 的后两行。 -/
def Side (fr : RealFrame m) (A : Sq n) (u u' : Vec n) : Prop :=
  (fr.Hstarℂᴴ *ᵥ u = 0 ∧ fr.Hstarℂᴴ *ᵥ u' = 0) ∧
  (∀ x ∈ fr.spanHstar, A *ᵥ x ∈ fr.spanV) ∧
  (∀ x ∈ fr.spanHstar, Aᴴ *ᵥ x ∈ fr.spanV)

def CondA (fr : RealFrame m) : Prop :=
  ∀ (A B : Sq n) (u u' : Vec n),
    A * m.Dℂ - m.Dℂ * B = vecMulVec u (star m.bℂ) →
    m.Dℂ * A - B * m.Dℂ = vecMulVec m.bℂ (star u') →
    Side fr A u u' →
    ∃ t : ℂ, A = t • (1 : Sq n) ∧ B = t • (1 : Sq n) ∧ u = 0 ∧ u' = 0

def ReducedA (fr : RealFrame m) : Prop :=
  ∀ (A : Sq n) (u u' : Vec n),
    A * m.S_fℂ - m.S_fℂ * A = vecMulVec u (star m.wℂ) - vecMulVec m.wℂ (star u') →
    Side fr A u u' → ∃ t : ℂ, A = t • (1 : Sq n) ∧ u = 0 ∧ u' = 0

section Elimination
variable {A B : Sq n} {u u' : Vec n}

private theorem outer_right (m : DiagModel n) (u : Vec n) :
    vecMulVec u (star m.bℂ) * m.Dℂ = vecMulVec u (star m.wℂ) := by
  ext i j
  simp [DiagModel.wℂ, DiagModel.Dℂ, Matrix.mul_diagonal, Matrix.mulVec_diagonal,
    Matrix.vecMulVec_apply, DiagModel.bℂ, mul_assoc, mul_comm, mul_left_comm]

private theorem outer_left (m : DiagModel n) (v : Vec n) :
    m.Dℂ * vecMulVec m.bℂ v = vecMulVec m.wℂ v := by
  ext i j
  simp [DiagModel.wℂ, DiagModel.Dℂ, Matrix.diagonal_mul, Matrix.mulVec_diagonal,
    Matrix.vecMulVec_apply, mul_assoc]

private theorem elim_identity
    (h : A * m.Dℂ - m.Dℂ * B = vecMulVec u (star m.bℂ)) :
    A * m.S_fℂ - m.S_fℂ * A =
      vecMulVec u (star m.wℂ) - m.Dℂ * (m.Dℂ * A - B * m.Dℂ) := by
  rw [← outer_right, ← h, ← m.Dℂ_sq, sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

/-- 直接消去 B，得到 (5.5)。 -/
theorem eliminate_B
    (h₁ : A * m.Dℂ - m.Dℂ * B = vecMulVec u (star m.bℂ))
    (h₂ : m.Dℂ * A - B * m.Dℂ = vecMulVec m.bℂ (star u')) :
    A * m.S_fℂ - m.S_fℂ * A = vecMulVec u (star m.wℂ) - vecMulVec m.wℂ (star u') := by
  rw [elim_identity h₁, h₂, outer_left]

theorem condA_iff_reduced (fr : RealFrame m) : CondA fr ↔ ReducedA fr := by
  constructor
  · intro h A u u' he hs
    let B := m.Dℂ⁻¹ * (A * m.Dℂ - vecMulVec u (star m.bℂ))
    have h₁ : A * m.Dℂ - m.Dℂ * B = vecMulVec u (star m.bℂ) := by
      rw [show B = m.Dℂ⁻¹ * (A * m.Dℂ - vecMulVec u (star m.bℂ)) from rfl, ← mul_assoc, Matrix.mul_eq_one_comm.mp m.Dℂ_cancel,
        one_mul, sub_sub_cancel]
    rw [elim_identity h₁, ← outer_left, sub_right_inj] at he
    have h₂ := congrArg (fun x => m.Dℂ⁻¹ * x) he
    simp only [← mul_assoc, m.Dℂ_cancel, one_mul] at h₂
    obtain ⟨t, ht, _, hu⟩ := h A B u u' h₁ h₂ hs
    exact ⟨t, ht, hu⟩
  · intro h A B u u' h₁ h₂ hs
    obtain ⟨t, ht, hu, hu'⟩ := h A u u' (eliminate_B h₁ h₂) hs
    refine ⟨t, ht, ?_, hu, hu'⟩
    have hz : vecMulVec u (star m.bℂ) = 0 := by ext; simp [hu, Matrix.vecMulVec_apply]
    rw [hz, sub_eq_zero, ht, Matrix.smul_mul, one_mul] at h₁
    have hb := congrArg (fun x => m.Dℂ⁻¹ * x) h₁.symm
    simpa only [← mul_assoc, m.Dℂ_cancel, one_mul, Matrix.mul_smul] using hb
end Elimination


section Kernel
variable (fr : RealFrame m)

abbrev Unknown (n : ℕ) := Sq n × Sq n × Vec n × Vec n
abbrev Equations (n : ℕ) := Sq n × Sq n × (Vec 3 × Vec 3) ×
  Matrix (Fin n) (Fin 3) ℂ × Matrix (Fin 3) (Fin n) ℂ

private theorem outer_add (x y z : Vec n) :
    vecMulVec (x+y) z = vecMulVec x z + vecMulVec y z ∧
    vecMulVec z (x+y) = vecMulVec z x + vecMulVec z y := by
  constructor <;> ext <;> simp [Matrix.vecMulVec_apply, add_mul, mul_add]

private theorem outer_smul (t : ℂ) (x z : Vec n) :
    vecMulVec (t • x) z = t • vecMulVec x z ∧
    vecMulVec z (t • x) = t • vecMulVec z x := by
  constructor <;> ext <;> simp [Matrix.vecMulVec_apply, mul_assoc, mul_left_comm]

/-- 第四个未知量 v 是独立的行坐标 star u'。最后一格将伴随方程再取伴随。 -/
def system : Unknown n →ₗ[ℂ] Equations n where
  toFun x :=
    let A := x.1
    let B := x.2.1
    let u := x.2.2.1
    let v := x.2.2.2
    (A * m.Dℂ - m.Dℂ * B - vecMulVec u (star m.bℂ),
     m.Dℂ * A - B * m.Dℂ - vecMulVec m.bℂ v,
     (fr.Hstarℂᴴ *ᵥ u, fr.Hstarℂᵀ *ᵥ v),
     (1 - fr.P_Vℂ) * A * fr.Hstarℂ, fr.Hstarℂᴴ * A * (1 - fr.P_Vℂ))
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.add_mul, Matrix.mul_add,
      (outer_add _ _ _).1, (outer_add _ _ _).2, Matrix.mulVec_add, Prod.mk_add_mk]
    congr 1
    · abel
    · congr 1
      abel
  map_smul' t x := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul,
      Matrix.mul_smul, (outer_smul _ _ _).1, (outer_smul _ _ _).2, Matrix.mulVec_smul,
      Prod.smul_mk, smul_sub]

theorem mem_kernel (A B : Sq n) (u u' : Vec n) :
    (A, B, u, star u') ∈ LinearMap.ker (system fr) ↔
    A * m.Dℂ - m.Dℂ * B = vecMulVec u (star m.bℂ) ∧
    m.Dℂ * A - B * m.Dℂ = vecMulVec m.bℂ (star u') ∧ Side fr A u u' := by
  have hp : fr.P_Vℂᴴ = fr.P_Vℂ := by
    exact fr.projection.sa
  have hv : fr.Hstarℂᵀ *ᵥ star u' = star (fr.Hstarℂᴴ *ᵥ u') := by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.mulVec_transpose]
  rw [Side, fr.maps_pair_iff, ← Matrix.conjTranspose_eq_zero
    (M := (1 - fr.P_Vℂ) * Aᴴ * fr.Hstarℂ)]
  simp only [LinearMap.mem_ker, system, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero,
    sub_eq_zero, hv, star_eq_zero, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hp, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

def scalarPoint (n : ℕ) : Unknown n := (1, 1, 0, 0)

theorem scalar_mem_kernel : scalarPoint n ∈ LinearMap.ker (system fr) := by
  have hsub (x : Vec n) (hx : x ∈ fr.spanHstar) : x ∈ fr.spanV := by
    obtain ⟨y, rfl⟩ := hx
    refine ⟨Fin.cons 0 y, ?_⟩
    funext i
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, RealFrame.Vℂ,
      RealFrame.Hstarℂ, RealFrame.Hstar]
  have h0 : vecMulVec (0 : Vec n) (star m.bℂ) = 0 := by
    ext; simp [Matrix.vecMulVec_apply]
  have h1 : vecMulVec m.bℂ (star (0 : Vec n)) = 0 := by
    ext; simp [Matrix.vecMulVec_apply]
  rw [show scalarPoint n = (1, 1, (0 : Vec n), star (0 : Vec n)) by simp [scalarPoint]]
  rw [mem_kernel, Side]
  simp only [h0, h1, one_mul, mul_one, sub_self, Matrix.mulVec_zero,
    Matrix.one_mulVec, Matrix.conjTranspose_one, true_and, and_self]
  exact hsub

theorem condA_iff_finrank :
    CondA fr ↔ Module.finrank ℂ (LinearMap.ker (system fr)) = 1 := by
  let p : LinearMap.ker (system fr) := ⟨scalarPoint n, scalar_mem_kernel fr⟩
  have hp : p ≠ 0 := by
    intro h
    have he : (1 : Sq n) = 0 := congrArg (fun q : LinearMap.ker (system fr) => q.val.1) h
    have hn : Nonempty (Fin n) := by
      by_contra hem
      letI : IsEmpty (Fin n) := ⟨fun i => hem ⟨i⟩⟩
      have := m.unit
      simp at this
    exact one_ne_zero he
  rw [finrank_eq_one_iff_of_nonzero' p hp]
  constructor
  · rintro h ⟨⟨A, B, u, v⟩, hx⟩
    have hy := (mem_kernel fr A B u (star v)).mp (by rwa [star_star])
    obtain ⟨t, rfl, rfl, rfl, hv⟩ := h A B u _ hy.1 hy.2.1 hy.2.2
    obtain rfl := star_eq_zero.mp hv
    exact ⟨t, Subtype.ext (by simp [p, scalarPoint, Prod.smul_mk])⟩
  · intro h A B u u' h₁ h₂ hs
    obtain ⟨t, ht⟩ := h ⟨_, (mem_kernel fr A B u u').mpr ⟨h₁, h₂, hs⟩⟩
    have he := congrArg Subtype.val ht
    simp only [p, scalarPoint, SetLike.mk_smul_mk, Submodule.coe_smul_of_tower,
      Prod.smul_mk, smul_zero, Prod.mk.injEq] at he
    exact ⟨t, he.1.symm, he.2.1.symm, he.2.2.1.symm, star_eq_zero.mp he.2.2.2.symm⟩
end Kernel

def CondB (fr : RealFrame m) : Prop :=
  fr.Hstarᵀ *ᵥ m.c ≠ 0 ∧ ∃ k ∈ fr.spanHstarℝ,
    m.c ⬝ᵥ k = 0 ∧ fr.g' ⬝ᵥ (m.D⁻¹ *ᵥ k) ≠ 0

/-- 有限维合格性只含两项标量判据。 -/
structure FrameGood (fr : RealFrame m) : Prop where
  condA : CondA fr
  condB : CondB fr

section Rows
variable (fr : RealFrame m)

def rows : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of ![fr.Hstarᵀ *ᵥ m.c, fr.Hstarᵀ *ᵥ (m.D⁻¹ *ᵥ fr.g')]

private theorem move_inv (x y : Fin n → ℝ) :
    x ⬝ᵥ (m.D⁻¹ *ᵥ y) = (m.D⁻¹ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, m.D_inv,
    Matrix.diagonal_transpose]

theorem condB_iff_coeff :
    CondB fr ↔ (rows fr).row 0 ≠ 0 ∧ ∃ t : Fin 3 → ℝ,
      (rows fr).row 0 ⬝ᵥ t = 0 ∧ (rows fr).row 1 ⬝ᵥ t ≠ 0 := by
  apply and_congr_right
  intro _
  change _ ↔ ∃ t, (fr.Hstarᵀ *ᵥ m.c) ⬝ᵥ t = 0 ∧
    (fr.Hstarᵀ *ᵥ (m.D⁻¹ *ᵥ fr.g')) ⬝ᵥ t ≠ 0
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, ht⟩
    refine ⟨t, ?_⟩
    simpa only [Matrix.mulVecLin_apply, move_inv (m := m), Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose] using ht
  · rintro ⟨t, ht⟩
    refine ⟨_, ⟨t, rfl⟩, ?_⟩
    simpa only [Matrix.mulVecLin_apply, move_inv (m := m), Matrix.dotProduct_mulVec,
      Matrix.mulVec_transpose] using ht

private theorem independent_pair (x y : Fin 3 → ℝ) :
    (x ≠ 0 ∧ ∃ t, x ⬝ᵥ t = 0 ∧ y ⬝ᵥ t ≠ 0) ↔
    (y ≠ 0 ∧ ∀ a : ℝ, a • y ≠ x) := by
  constructor
  · rintro ⟨hx, t, ht, hy⟩
    constructor
    · rintro rfl
      simp at hy
    · rintro a rfl
      rw [smul_dotProduct, smul_eq_mul] at ht
      exact hx (by rw [(mul_eq_zero.mp ht).resolve_right hy, zero_smul])
  · rintro ⟨hy, h⟩
    have hx : x ≠ 0 := fun he => h 0 (by rw [zero_smul, he])
    refine ⟨hx, ?_⟩
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    change x i ≠ 0 at hi
    by_contra! hn
    have eq (j : Fin 3) : y j * x i = y i * x j := by
      have hj := hn (Pi.single j (x i) - Pi.single i (x j))
      simp only [dotProduct_sub, dotProduct_single, sub_eq_zero] at hj
      exact hj (mul_comm _ _)
    have hiy : y i ≠ 0 := by
      intro he
      apply hy
      funext j
      exact (mul_eq_zero.mp (by rw [eq j, he, zero_mul] : y j * x i = 0)).resolve_right hi
    apply h (x i / y i)
    funext j
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, div_eq_iff hiy,
      mul_comm, eq j, mul_comm]

theorem condB_iff_independent : CondB fr ↔ LinearIndependent ℝ (rows fr).row := by
  rw [condB_iff_coeff, linearIndependent_fin2, independent_pair]

theorem condB_iff_rank : CondB fr ↔ (rows fr).rank = 2 := by
  rw [condB_iff_independent, linearIndependent_iff_card_eq_finrank_span,
    Matrix.rank_eq_finrank_span_row, Fintype.card_fin]
  exact eq_comm

/-- 两个限制在 H_* 上的实泛函，按 (5.3) 的顺序排列。 -/
def restrictions : Fin 2 → (fr.spanHstarℝ →ₗ[ℝ] ℝ) :=
  let f (v : Fin n → ℝ) : fr.spanHstarℝ →ₗ[ℝ] ℝ :=
    { toFun := fun k => v ⬝ᵥ (m.D⁻¹ *ᵥ k.val)
      map_add' := by intros; simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' := by intros; simp [Matrix.mulVec_smul, dotProduct_smul] }
  ![f m.b, f fr.g']

theorem restrictions_apply (i : Fin 2) (t : Fin 3 → ℝ) :
    restrictions fr i ⟨_, ⟨t, rfl⟩⟩ = (rows fr).row i ⬝ᵥ t := by
  fin_cases i
  · change m.b ⬝ᵥ (m.D⁻¹ *ᵥ (fr.Hstar *ᵥ t)) = (fr.Hstarᵀ *ᵥ m.c) ⬝ᵥ t
    rw [move_inv, ← m.c_eq, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
  · change fr.g' ⬝ᵥ (m.D⁻¹ *ᵥ (fr.Hstar *ᵥ t)) =
      (fr.Hstarᵀ *ᵥ (m.D⁻¹ *ᵥ fr.g')) ⬝ᵥ t
    rw [move_inv, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

theorem condB_iff_restrictions : CondB fr ↔ LinearIndependent ℝ (restrictions fr) := by
  have hz : restrictions fr 1 = 0 ↔ (rows fr).row 1 = 0 := by
    constructor
    · intro h
      funext j
      simpa [h] using (restrictions_apply fr 1 (Pi.single j 1)).symm
    · intro h
      ext ⟨_, t, rfl⟩
      rw [restrictions_apply, h, zero_dotProduct, LinearMap.zero_apply]
  have he (a : ℝ) : a • restrictions fr 1 = restrictions fr 0 ↔
      a • (rows fr).row 1 = (rows fr).row 0 := by
    constructor
    · intro h
      funext j
      have hh := LinearMap.congr_fun h ⟨_, ⟨Pi.single j 1, rfl⟩⟩
      simpa only [LinearMap.smul_apply, restrictions_apply, dotProduct_single, mul_one,
        Pi.smul_apply] using hh
    · intro h
      ext ⟨_, t, rfl⟩
      rw [LinearMap.smul_apply, restrictions_apply, restrictions_apply, ← h, smul_dotProduct]
  simp only [condB_iff_independent, linearIndependent_fin2, Ne, hz, he]
end Rows


/-! ## 两排小角矩阵
上排 p 和下排 q 分别是 inl 0、inr 0。普通坐标 r 均使用 r.succ。
算子放在原代数 M 中，单位取对角 e。-/

abbrev Row (n : ℕ) := Fin (n + 1)
abbrev Idx (n : ℕ) := Row n ⊕ Row n
abbrev Block (n : ℕ) (M : Type*) := Matrix (Idx n) (Idx n) M
abbrev Cols (n k : ℕ) (M : Type*) := Matrix (Idx n) (Fin k) M

structure LocalModel (m : DiagModel n) (M : Type*) [CStarAlgebra M] where
  e : M
  he : Projection e

variable {M : Type*} [CStarAlgebra M]
namespace LocalModel
variable (L : LocalModel m M)

/-- 首坐标的输入。迹条件在有迹的目标中另列。 -/
structure Input (s h : M) : Prop where
  s_corner : InCorner L.e s
  h_corner : InCorner L.e h
  s_sa : star s = s
  h_sa : star h = h
  nonneg : Pos s
  contract : Pos (L.e - s)

def I_e : Block n M := diagonal fun _ => L.e
def D_s (s : M) : Matrix (Row n) (Row n) M :=
  diagonal (Fin.cons s (fun i => m.δ i • L.e))
def Xmat (s h : M) : Block n M :=
  Matrix.fromBlocks (diagonal (Fin.cons h (fun _ => 0))) (L.D_s s) (L.D_s s) 0

def Qb : Cols n 2 M := Matrix.of <| Sum.elim (fun _ => 0)
  (Fin.cons ![L.e, 0] fun r => ![0, m.b r • L.e])

theorem Xmat_sa {s h : M} (hs : star s = s) (hh : star h = h) :
    (L.Xmat s h)ᴴ = L.Xmat s h := by
  have hd : (L.D_s s)ᴴ = L.D_s s := by
    rw [D_s, Matrix.diagonal_conjTranspose]
    apply congrArg diagonal
    funext i
    cases i using Fin.cases <;> simp [hs, star_smul, L.he.sa]
  have hh' : star (Fin.cons h (fun _ : Fin n => 0) : Row n → M) =
      Fin.cons h (fun _ => 0) := by
    funext i
    cases i using Fin.cases <;> simp [hh]
  rw [Xmat, Matrix.fromBlocks_conjTranspose, hd, Matrix.conjTranspose_zero,
    Matrix.diagonal_conjTranspose, hh']

variable (fr : RealFrame m)

def upper (r : Fin n) : Fin 5 → M :=
  Fin.lastCases 0 (fun j : Fin 4 => fr.V r j • L.e)
def lower (r : Fin n) : Fin 5 → M :=
  Fin.lastCases (fr.g' r • L.e) (fun _ : Fin 4 => 0)

def embedThird : Cols n 5 M :=
  Matrix.of <| Sum.elim (Fin.cons 0 (L.upper fr)) (Fin.cons 0 (L.lower fr))

private theorem smul_prod (x y : ℝ) : (x • L.e) * (y • L.e) = (x * y) • L.e := by
  rw [smul_mul_assoc, mul_smul_comm, L.he.sq, smul_smul]

theorem Qb_gram : L.Qbᴴ * L.Qb = diagonal (fun _ => L.e) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  fin_cases i <;> fin_cases j <;>
    simp [Qb, Matrix.diagonal_apply, star_smul, L.he.sa, L.he.sq, L.smul_prod,
      ← Finset.sum_smul]
  simpa only [sq, one_smul] using congrArg (fun a : ℝ => a • L.e) m.unit

theorem embedThird_corner (i : Idx n) (j : Fin 5) : InCorner L.e (L.embedThird fr i j) := by
  cases i with
  | inl i | inr i =>
    cases i using Fin.cases <;> cases j using Fin.lastCases <;>
      simp only [embedThird, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
        Fin.cons_zero, Fin.cons_succ, upper, lower, Fin.lastCases_last, Fin.lastCases_castSucc] <;>
      simp [InCorner, L.he.sq, mul_smul_comm, smul_mul_assoc]

theorem embedThird_gram :
    (L.embedThird fr)ᴴ * L.embedThird fr = diagonal (fun _ => L.e) := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [embedThird, Matrix.conjTranspose_apply, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, upper, lower, Fin.lastCases_castSucc,
      Fin.lastCases_last, Matrix.diagonal_apply, if_neg (Fin.castSucc_ne_last _),
      if_neg (Ne.symm (Fin.castSucc_ne_last _))] <;>
    simp [Matrix.diagonal_apply, star_smul, L.he.sa,
      L.smul_prod, ← Finset.sum_smul]
  · simpa only [sq, one_smul] using congrArg (fun a : ℝ => a • L.e) fr.unit
  · rename_i i j
    have h := congrArg (fun A => A i j) fr.gram
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    rw [h]
    split <;> simp

private theorem X_action (s : M) (i : Row n) (j : Fin 5) :
    (L.Xmat s 0 * L.embedThird fr) (Sum.inl i) j =
      (Fin.cons s (fun r => m.δ r • L.e) : Row n → M) i * L.embedThird fr (Sum.inr i) j ∧
    (L.Xmat s 0 * L.embedThird fr) (Sum.inr i) j =
      (Fin.cons s (fun r => m.δ r • L.e) : Row n → M) i * L.embedThird fr (Sum.inl i) j := by
  have hz : (Fin.cons (0 : M) (fun _ : Fin n => 0) : Row n → M) = 0 := by
    funext k
    cases k using Fin.cases <;> simp
  simp [Matrix.mul_apply, Fintype.sum_sum_type, Xmat, D_s, hz, Matrix.diagonal_apply]

/-- 首位补零令 s 完全消失，两个交叉块分别由同一个实正交等式消掉。 -/
theorem embedThird_zero (s : M) :
    (L.embedThird fr)ᴴ * L.Xmat s 0 * L.embedThird fr = 0 := by
  rw [Matrix.mul_assoc]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [(L.X_action fr s _ _).1, (L.X_action fr s _ _).2]
  cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
    simp only [embedThird, Matrix.conjTranspose_apply, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr, Fin.cons_zero, Fin.cons_succ, upper, lower, Fin.lastCases_castSucc,
      Fin.lastCases_last, Matrix.diagonal_apply, if_neg (Fin.castSucc_ne_last _),
      if_neg (Ne.symm (Fin.castSucc_ne_last _))] <;>
    simp [star_smul, L.he.sa, L.smul_prod, ← Finset.sum_smul,
      fr.orth]
  rename_i i
  have h : ∑ r, fr.V r i * (m.δ r * fr.g' r) = 0 := by
    rw [← fr.orth i]
    apply Finset.sum_congr rfl
    intros
    ring
  exact Or.inl h

end LocalModel

variable {L : LocalModel m M} {fr : RealFrame m} {s h : M} {ε η : ℝ}

/-- k 条同源等距列和它们的像投影。每一个矩阵元都在 eMe 内。 -/
structure ColorRows (L : LocalModel m M) {k : ℕ} (Y : Cols n k M) (P : Block n M) : Prop where
  corner : ∀ i j, InCorner L.e (Y i j)
  gram : Yᴴ * Y = diagonal (fun _ => L.e)
  range_eq : Y * Yᴴ = P

theorem ColorRows.projection {k : ℕ} {Y : Cols n k M} {P : Block n M}
    (c : ColorRows L Y P) : Projection P := by
  have hy : Y * diagonal (fun _ => L.e) = Y := by
    ext i j
    rw [Matrix.mul_diagonal, (c.corner i j).2]
  rw [← c.range_eq]
  constructor
  · rw [← Matrix.mul_assoc, Matrix.mul_assoc Y Yᴴ Y, c.gram, hy]
  · rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- 临时使用 C* 代数的谱序以取得矩形算子范数，不要求用户提供序实例。 -/
def opNorm {ι κ : Type*} [Fintype ι] [Fintype κ] (A : Matrix ι κ M) : ℝ :=
  letI := CStarAlgebra.spectralOrder M
  letI := CStarAlgebra.spectralOrderedRing M
  ‖CStarMatrix.ofMatrix A‖

/-- (5.1) 的输出数据。第二色内保留 ZXZ，第三色与 Z 之间不施加压零约束。
两项范数都取 C* 矩阵算子范数。 -/
structure LocalColors (L : LocalModel m M) (fr : RealFrame m) (s h : M) (ε η : ℝ) where
  L₁ : Cols n (n - 3) M
  L₂ : Cols n n M
  L₃ : Cols n 5 M
  z : Cols n 1 M
  «Π₁» : Block n M
  «Π₂» : Block n M
  «Π₃» : Block n M
  Z : Block n M
  first : ColorRows L L₁ «Π₁»
  second : ColorRows L L₂ «Π₂»
  third : ColorRows L L₃ «Π₃»
  residual : ColorRows L z Z
  sub : Piece Z «Π₂»
  total : «Π₁» + «Π₂» + «Π₃» = L.I_e
  orth12 : «Π₁» * «Π₂» = 0
  orth13 : «Π₁» * «Π₃» = 0
  orth23 : «Π₂» * «Π₃» = 0
  exit_first : «Π₁» * L.Qb = 0
  exit_Z : Z * L.Qb = 0
  cross : «Π₁» * L.Xmat s h * Z = 0
  zero_first : «Π₁» * L.Xmat s h * «Π₁» = 0
  zero_third : «Π₃» * L.Xmat s h * «Π₃» = 0
  keep : «Π₂» * L.Xmat s h * «Π₂» = Z * L.Xmat s h * Z
  close : opNorm (L₃ - L.embedThird fr) < ε
  small : opNorm (Z * L.Xmat s h * Z) ≤ η

/-- p.33 的一致小量目标。只定义命题，存在性留给后续节点。 -/
def LocalTarget (L : LocalModel m M) (fr : RealFrame m) (tr : M →ₗ[ℝ] ℝ) : Prop :=
  ∀ ε η : ℝ, 0 < ε → 0 < η → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ s h : M, L.Input s h → tr h = 0 → ‖h‖ < ρ →
      Nonempty (LocalColors L fr s h ε η)

/-- (5.1) 在第二色内部的后果。不对第三色与 Z 的交叉作任何结论。 -/
theorem residual_decouple (C : LocalColors L fr s h ε η) :
    let T := C.«Π₂» - C.Z
    let X := L.Xmat s h
    T * X * T = 0 ∧ T * X * C.Z = 0 ∧ C.Z * X * T = 0 ∧
      C.«Π₁» * X * C.Z = 0 ∧ C.Z * L.Qb = 0 := by
  dsimp only
  have a := congrArg (fun Y => Y * C.Z) C.keep
  simp only [mul_assoc, C.sub.left, C.sub.proj.sq] at a
  have b := congrArg (fun Y => C.Z * Y) C.keep
  simp only [← mul_assoc, C.sub.right, C.sub.proj.sq] at b
  have r : (C.«Π₂» - C.Z) * L.Xmat s h * C.Z = 0 := by
    rw [sub_mul, sub_mul, mul_assoc, mul_assoc, a, sub_self]
  have l : C.Z * L.Xmat s h * (C.«Π₂» - C.Z) = 0 := by rw [mul_sub, b, sub_self]
  refine ⟨?_, r, l, C.cross, C.exit_Z⟩
  rw [mul_sub, r, sub_mul, sub_mul, C.keep, b, sub_self, sub_zero]

section Trace
/-- 矩阵上的未归一化实迹。 -/
def blockTrace (tr : M →ₗ[ℝ] ℝ) (A : Block n M) : ℝ := ∑ i, tr (A i i)

variable {tr : M →ₗ[ℝ] ℝ}
theorem blockTrace_cyclic (cyc : ∀ x y, tr (x * y) = tr (y * x)) (A B : Block n M) :
    blockTrace tr (A * B) = blockTrace tr (B * A) := by
  simp only [blockTrace, Matrix.mul_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => cyc _ _

theorem blockTrace_Xmat (tr : M →ₗ[ℝ] ℝ) (L : LocalModel m M) (s h : M) :
    blockTrace tr (L.Xmat s h) = tr h := by
  simp [blockTrace, Fintype.sum_sum_type, LocalModel.Xmat, Fin.sum_univ_succ]

theorem trace_residual (C : LocalColors L fr s h ε η)
    (cyc : ∀ x y, tr (x * y) = tr (y * x)) (hh : InCorner L.e h) :
    blockTrace tr (C.Z * L.Xmat s h * C.Z) = tr h := by
  let X := L.Xmat s h
  have hc (P : Block n M) (hp : Projection P) :
      blockTrace tr (P * X * P) = blockTrace tr (P * X) := by
    rw [blockTrace_cyclic cyc, ← mul_assoc, hp.sq]
  have add (A B : Block n M) :
      blockTrace tr (A + B) = blockTrace tr A + blockTrace tr B := by
    simp only [blockTrace, Matrix.add_apply, map_add, Finset.sum_add_distrib]
  have hz : blockTrace tr (0 : Block n M) = 0 := by simp [blockTrace]
  have total : blockTrace tr ((C.«Π₁» + C.«Π₂» + C.«Π₃») * X) = tr h := by
    rw [C.total]
    simp [blockTrace, LocalModel.I_e, Matrix.diagonal_mul, X, LocalModel.Xmat,
      Fintype.sum_sum_type, Fin.sum_univ_succ, hh.1]
  rw [add_mul, add_mul, add, add, ← hc _ C.first.projection, ← hc _ C.second.projection,
    ← hc _ C.third.projection] at total
  unfold X at total
  rwa [C.zero_first, C.zero_third, C.keep, hz, zero_add, add_zero] at total

theorem trace_residual_zero [WStarAlgebra M] (F : II1 M) (C : LocalColors L fr s h ε η)
    (hh : InCorner L.e h) (ht : F.tr h = 0) :
    blockTrace F.tr (C.Z * L.Xmat s h * C.Z) = 0 :=
  (trace_residual C F.traceFacts.cyclic hh).trans ht
end Trace

/-- L14 一致性检验。前半不需要合格性或局部解，后半对任何满足 (5.1)
的输出给出退耦和迹结论。局部存在性没有作为前提或结论。 -/
theorem result {a : U37.MomentData n} (d : U37.ScalarModel a)
    (L : LocalModel (DiagModel.ofScalarModel d) M)
    (fr : RealFrame (DiagModel.ofScalarModel d)) (s : M) :
    let m := DiagModel.ofScalarModel d
    m.D = d.D ∧ m.S_f = d.S_f ∧ m.b = d.b_coord ∧
    (∀ j : ℕ, j + 1 < n → ∑ i, m.b i * m.δ i * (m.δ i ^ 2) ^ j * d.z_f i = 0) ∧
    (CondA fr ↔ ReducedA fr) ∧
    (CondA fr ↔ Module.finrank ℂ (LinearMap.ker (system fr)) = 1) ∧
    (CondB fr ↔ (rows fr).rank = 2) ∧
    (L.embedThird fr)ᴴ * L.embedThird fr = diagonal (fun _ => L.e) ∧
    (L.embedThird fr)ᴴ * L.Xmat s 0 * L.embedThird fr = 0 ∧
    ∀ (h : M) (ε η : ℝ) (C : LocalColors L fr s h ε η),
      let T := C.«Π₂» - C.Z
      let X := L.Xmat s h
      (T * X * T = 0 ∧ T * X * C.Z = 0 ∧ C.Z * X * T = 0 ∧
        C.«Π₁» * X * C.Z = 0 ∧ C.Z * L.Qb = 0) ∧
      (∀ [WStarAlgebra M] (F : II1 M), InCorner L.e h → F.tr h = 0 →
        blockTrace F.tr (C.Z * X * C.Z) = 0) := by
  obtain ⟨hD, hS, hb, _, hbd⟩ := DiagModel.ofScalarModel_spec d
  exact ⟨hD, hS, hb, hbd, condA_iff_reduced fr, condA_iff_finrank fr, condB_iff_rank fr,
    L.embedThird_gram fr, L.embedThird_zero fr s, fun _ _ _ C =>
      ⟨residual_decouple C, fun F => trace_residual_zero F C⟩⟩

end
end Compression.Work.L14
