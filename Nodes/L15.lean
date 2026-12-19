import Approved
import Nodes.L14
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.LinearAlgebra.Vandermonde

open scoped Matrix Topology
open Matrix (vecMulVec)
open Submodule (span)
open Compression.Work.L14
namespace Compression.Work.L15
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {n : ℕ}

abbrev RVec (n : ℕ) := Fin n → ℝ
def cx (x : RVec n) : Vec n := fun i => x i
@[simp] theorem star_cx (x : RVec n) : star (cx x) = cx x := by
  funext i
  simp [cx]

theorem cx_dot (x y : RVec n) : cx x ⬝ᵥ cx y = ↑(x ⬝ᵥ y) := by
  simp [cx, dotProduct]

theorem complex_independent {p : ℕ} {v : Fin p → RVec n} (h : LinearIndependent ℝ v) :
    LinearIndependent ℂ (fun j => cx (v j)) := by
  rw [Fintype.linearIndependent_iff] at *
  intro f hf j
  have he (i : Fin n) : ∑ k, f k * ↑(v k i) = 0 := by
    simpa [Finset.sum_apply, cx] using congrFun hf i
  apply Complex.ext
  · apply h (fun k => (f k).re) _ j
    funext i
    simpa [Finset.sum_apply] using congrArg Complex.re (he i)
  · apply h (fun k => (f k).im) _ j
    funext i
    simpa [Finset.sum_apply] using congrArg Complex.im (he i)

variable (m : DiagModel n) (z : RVec n)

def r (j : ℤ) : RVec n := fun i => (m.δ i ^ 2) ^ j * z i
def R (j : ℤ) := cx (r m z j)
def Boundary : Prop := ∀ j : ℕ, j + 1 < n →
  ∑ i, m.b i * m.δ i * (m.δ i ^ 2) ^ j * z i = 0

theorem shift (j : ℤ) : m.S_f *ᵥ r m z j = r m z (j+1) := by
  funext i
  rw [DiagModel.S_f, Matrix.mulVec_diagonal, r, r,
    zpow_add₀ (pow_ne_zero 2 (m.pos i).ne'), zpow_one]
  ring

theorem shiftC (j : ℤ) : m.S_fℂ *ᵥ R m z j = R m z (j+1) := by
  funext i
  simpa [R, cx, DiagModel.S_fℂ, DiagModel.S_f, Matrix.mulVec_diagonal] using
    congrArg Complex.ofReal (congrFun (shift m z j) i)

theorem consecutive (hz : ∀ i, z i ≠ 0) (k : ℤ) :
    LinearIndependent ℝ (fun j : Fin n => r m z (k+j.val)) := by
  let t := fun i => m.δ i ^ 2
  have ht : Function.Injective t := by
    intro i j hij
    exact m.inj (sq_eq_sq₀ (m.pos i).le (m.pos j).le |>.mp hij)
  let M := Matrix.diagonal (r m z k) * Matrix.vandermonde t
  have hd : M.det ≠ 0 := by
    unfold M
    rw [Matrix.det_mul, Matrix.det_diagonal]
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (zpow_ne_zero _ (pow_ne_zero 2 (m.pos i).ne')) (hz i))
      (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  have hcol : M.col = fun j : Fin n => r m z (k+j.val) := by
    funext j i
    change M i j = _
    simp only [M, Matrix.diagonal_mul, Matrix.vandermonde_apply, t, r,
      zpow_add₀ (pow_ne_zero 2 (m.pos i).ne'), zpow_natCast]
    ring
  rw [← hcol]
  exact Matrix.linearIndependent_cols_of_det_ne_zero hd

theorem consecutiveC (hz : ∀ i, z i ≠ 0) (k : ℤ) :
    LinearIndependent ℂ (fun j : Fin n => R m z (k+j.val)) :=
  complex_independent (consecutive m z hz k)

theorem consecutive_span (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (k : ℤ) :
    span ℝ (Set.range fun j : Fin n => r m z (k+j.val)) = ⊤ ∧
    span ℂ (Set.range fun j : Fin n => R m z (k+j.val)) = ⊤ := by
  letI : NeZero n := ⟨by omega⟩
  exact ⟨(consecutive m z hz k).span_eq_top_of_card_eq_finrank (by simp),
    (consecutiveC m z hz k).span_eq_top_of_card_eq_finrank (by simp)⟩

theorem w_orth (hb : Boundary m z) (j : ℕ) (hj : j + 1 < n) :
    m.w ⬝ᵥ r m z j = 0 := by
  rw [← hb j hj]
  apply Finset.sum_congr rfl
  intro i _
  simp only [DiagModel.w, DiagModel.D, Matrix.mulVec_diagonal, r, zpow_natCast]
  ring

theorem w_ne : m.w ≠ 0 := by
  intro h
  have h0 : m.b = 0 := by
    funext i
    simpa [DiagModel.w, DiagModel.D, Matrix.mulVec_diagonal, (m.pos i).ne'] using congrFun h i
  have := m.unit
  simp [h0] at this

theorem positive_shift {x : RVec n} (hx : x ≠ 0) : 0 < x ⬝ᵥ (m.S_f *ᵥ x) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  have eq (j : Fin n) : x j * (m.S_f *ᵥ x) j = m.δ j ^ 2 * x j ^ 2 := by
    rw [DiagModel.S_f, Matrix.mulVec_diagonal]
    ring
  simp only [dotProduct, eq]
  exact Finset.sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    ⟨i, Finset.mem_univ _, mul_pos (pow_pos (m.pos i) _) (sq_pos_of_ne_zero hi)⟩

private theorem orth_span {p : ℕ} (x : RVec n) (v : Fin p → RVec n)
    (h : ∀ i, x ⬝ᵥ v i = 0) {y} (hy : y ∈ span ℝ (Set.range v)) : x ⬝ᵥ y = 0 := by
  induction hy using Submodule.span_induction with
  | mem _ ht => obtain ⟨i, rfl⟩ := ht; exact h i
  | zero => simp
  | add _ _ _ _ ha hb => rw [dotProduct_add, ha, hb, add_zero]
  | smul _ _ _ ha => rw [dotProduct_smul, ha, smul_zero]

theorem negative_pairing (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z) :
    m.w ⬝ᵥ r m z (-1) ≠ 0 := by
  intro h
  apply (positive_shift m (w_ne m)).ne'
  apply orth_span m.w (fun j : Fin n => r m z (-1+j.val))
  · rintro ⟨_|j, hj⟩
    · simpa using h
    · simpa using w_orth m z hb j hj
  · rw [(consecutive_span m z hn hz (-1)).1]
    exact Submodule.mem_top

def eight := ![r m z (-1), r m z 0, r m z 1, r m z 2, r m z 3, r m z 4, r m z 5, m.w]

theorem eight_independent (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z) :
    LinearIndependent ℝ (eight m z) := by
  rw [linearIndependent_fin_succ']
  have he : Fin.init (eight m z) = fun j : Fin 7 => r m z (-1+j.val) := by
    funext j
    fin_cases j <;> rfl
  rw [he]
  constructor
  · exact (consecutive m z hz (-1)).comp (Fin.castLE (by omega : 7 ≤ n))
      (Fin.castLE_injective _)
  · change m.w ∉ _
    intro h
    apply (positive_shift m (w_ne m)).ne'
    rw [Matrix.dotProduct_mulVec]
    refine orth_span _ _ ?_ h
    intro j
    rw [← Matrix.dotProduct_mulVec, shift, show (-1 : ℤ) + j.val + 1 = j.val by omega]
    exact w_orth m z hb _ (by omega)

theorem eight_independentC (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z) :
    LinearIndependent ℂ ![R m z (-1), R m z 0, R m z 1, R m z 2, R m z 3,
      R m z 4, R m z 5, m.wℂ] := by
  rw [m.complex_coords.2.2]
  convert complex_independent (eight_independent m z hn hz hb) using 1
  funext j
  fin_cases j <;> rfl

/- §5.5. Put the tilted column first, so that the tail agrees with L14.Hstar.
   Order L₀ by applying S_f to the columns at κ = 0. -/
def Hcols := ![r m z (-1), r m z 0, r m z 2]
def tilt (κ : ℝ) := r m z 1 + κ • r m z 3
def Vcols (κ : ℝ) : Fin 4 → RVec n := ![tilt m z κ, r m z (-1), r m z 0, r m z 2]
def Lcols := ![r m z 2, r m z 0, r m z 1, r m z 3]
def HstarSpan := span ℝ (Set.range (Hcols m z))
def VκSpan (κ : ℝ) := span ℝ (Set.range (Vcols m z κ))
def L0Span := span ℝ (Set.range (Lcols m z))
def HstarSpanC := span ℂ (Set.range fun j => cx (Hcols m z j))
def VκSpanC (κ : ℝ) := span ℂ (Set.range fun j => cx (Vcols m z κ j))
def L0SpanC := span ℂ (Set.range fun j => cx (Lcols m z j))

def mat {p : ℕ} (v : Fin p → RVec n) : Matrix (Fin n) (Fin p) ℝ :=
  (Matrix.of v)ᵀ

def crossGram (κ : ℝ) := (mat (Lcols m z))ᵀ * mat (Vcols m z κ)

theorem cross_zero (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) :
    (crossGram m z 0).det ≠ 0 := by
  let V := mat (Vcols m z 0)
  let L := mat (Lcols m z)
  have hs : L = m.S_f * V := by
    have h (j : Fin 4) : Lcols m z j = m.S_f *ᵥ Vcols m z 0 j := by
      fin_cases j <;> simp [Lcols, Vcols, tilt, Hcols, shift]
    ext i j
    exact congrFun (h j) i
  have hi : Function.Injective V.mulVec := by
    rw [Matrix.mulVec_injective_iff]
    let f : Fin 4 → Fin 4 := ![2,0,1,3]
    have hf : Function.Injective f := by decide
    have h := ((consecutive m z hz (-1)).comp (Fin.castLE (by omega : 4 ≤ n))
      (Fin.castLE_injective _)).comp f hf
    convert h using 1
    funext j
    fin_cases j <;> simp [V, mat, Matrix.col, Vcols, Hcols, tilt, f, Function.comp] <;> rfl
  have hker (v : Fin 4 → ℝ) (hv : (Lᵀ * V) *ᵥ v = 0) : v = 0 := by
    rw [← Matrix.mulVec_mulVec] at hv
    have he : (V *ᵥ v) ⬝ᵥ (m.S_f *ᵥ V *ᵥ v) = 0 := by
      rw [Matrix.mulVec_mulVec, ← hs, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        hv, zero_dotProduct]
    apply hi
    rw [Matrix.mulVec_zero]
    exact Classical.byContradiction fun hh => (positive_shift m hh).ne he.symm
  apply isUnit_iff_ne_zero.mp
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro v w hv
  exact sub_eq_zero.mp (hker (v-w) (by rw [Matrix.mulVec_sub, sub_eq_zero]; exact hv))

theorem cross_near (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) :
    ∀ᶠ κ in 𝓝[≠] (0 : ℝ), κ ≠ 0 ∧ (crossGram m z κ).det ≠ 0 := by
  have hc : Continuous fun κ => (crossGram m z κ).det := by
    apply Continuous.matrix_det
    apply Continuous.matrix_mul continuous_const
    apply continuous_matrix
    intro i j
    fin_cases j <;> simp [mat, Vcols, tilt] <;> fun_prop
  exact (eventually_mem_nhdsWithin).and
    ((hc.continuousAt.eventually_ne (cross_zero m z hn hz)).filter_mono nhdsWithin_le_nhds)

variable {m z} {κ : ℝ}

theorem V_independent (hd : (crossGram m z κ).det ≠ 0) :
    LinearIndependent ℝ (Vcols m z κ) := by
  let V := mat (Vcols m z κ)
  change LinearIndependent ℝ V.col
  rw [← Matrix.mulVec_injective_iff]
  intro x y h
  apply Matrix.mulVec_injective_of_isUnit
    ((Matrix.isUnit_iff_isUnit_det (crossGram m z κ)).mpr (isUnit_iff_ne_zero.mpr hd))
  rw [crossGram, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h]

theorem V_inter (hd : (crossGram m z κ).det ≠ 0)
    {x} (hx : x ∈ VκSpan m z κ) (ho : ∀ y ∈ L0Span m z, y ⬝ᵥ x = 0) : x = 0 := by
  let V := mat (Vcols m z κ)
  have h : x ∈ LinearMap.range V.mulVecLin := by rw [Matrix.range_mulVecLin]; exact hx
  obtain ⟨a, rfl⟩ := h
  have ha : a = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hd
    rw [crossGram, ← Matrix.mulVec_mulVec]
    funext j
    exact ho (Lcols m z j) (Submodule.subset_span ⟨j, rfl⟩)
  rw [ha, map_zero]

theorem V_interC (hd : (crossGram m z κ).det ≠ 0)
    {x} (hx : x ∈ VκSpanC m z κ) (ho : ∀ j, cx (Lcols m z j) ⬝ᵥ x = 0) : x = 0 := by
  let V := (mat (Vcols m z κ)).map Complex.ofRealHom
  have h : x ∈ LinearMap.range V.mulVecLin := by rw [Matrix.range_mulVecLin]; exact hx
  obtain ⟨a, rfl⟩ := h
  have hd' : ((crossGram m z κ).map Complex.ofRealHom).det ≠ 0 := by
    change (Complex.ofRealHom.mapMatrix _).det ≠ 0
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hd
  have ha : a = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero hd'
    rw [crossGram, Matrix.map_mul, ← Matrix.mulVec_mulVec]
    funext j
    exact ho j
  rw [ha, map_zero]

theorem cx_mem {p : ℕ} {v : Fin p → RVec n} {x} (hx : x ∈ span ℝ (Set.range v)) :
    cx x ∈ span ℂ (Set.range fun j => cx (v j)) := by
  rw [Submodule.mem_span_range_iff_exists_fun] at *
  obtain ⟨a, rfl⟩ := hx
  refine ⟨cx a, ?_⟩
  funext i
  simp [cx, Finset.sum_apply]

theorem expandV {x} (hx : x ∈ VκSpanC m z κ) :
    ∃ a t b d : ℂ, x = a • R m z (-1) + t • R m z 0 + b • R m z 2 +
      d • (R m z 1 + (κ : ℂ) • R m z 3) := by
  obtain ⟨f, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  refine ⟨f 1, f 2, f 3, f 0, ?_⟩
  have ht : cx (tilt m z κ) = R m z 1 + (κ : ℂ) • R m z 3 := by
    funext i; simp [cx, tilt, R]
  rw [Fin.sum_univ_four, ← ht]
  change f 0 • cx (tilt m z κ) + f 1 • R m z (-1) + f 2 • R m z 0 + f 3 • R m z 2 = _
  abel

def eightC (m : DiagModel n) (z : RVec n) :=
  ![R m z (-1), R m z 0, R m z 1, R m z 2, R m z 3, R m z 4, R m z 5, m.wℂ]

private theorem compare8 (hi : LinearIndependent ℂ (eightC m z))
    {a b c d e f g h a' b' c' d' e' f' g' h' : ℂ}
    (he : a • R m z (-1) + b • R m z 0 + c • R m z 1 + d • R m z 2 +
        e • R m z 3 + f • R m z 4 + g • R m z 5 + h • m.wℂ =
      a' • R m z (-1) + b' • R m z 0 + c' • R m z 1 + d' • R m z 2 +
        e' • R m z 3 + f' • R m z 4 + g' • R m z 5 + h' • m.wℂ) :
    c = c' ∧ e = e' ∧ f = f' ∧ g = g' ∧ h = h' := by
  have sum8 (v : Fin 8 → Vec n) :
      ∑ i, v i = v 0 + v 1 + v 2 + v 3 + v 4 + v 5 + v 6 + v 7 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_four]
    simp only [add_assoc]
    rfl
  have H := (Fintype.linearIndependent_iffₛ.mp hi) ![a,b,c,d,e,f,g,h]
    ![a',b',c',d',e',f',g',h'] (by
      rw [sum8, sum8]; exact he)
  exact ⟨H 2, H 4, H 5, H 6, H 7⟩

theorem r1_outC (hi : LinearIndependent ℂ (eightC m z)) (hk : κ ≠ 0) :
    R m z 1 ∉ VκSpanC m z κ := by
  intro h
  obtain ⟨a,t,b,d,he⟩ := expandV h
  obtain ⟨h1,h3,_⟩ := compare8 hi (a := 0) (b := 0) (c := 1) (d := 0)
    (e := 0) (f := 0) (g := 0) (h := 0) (a' := a) (b' := t) (c' := d) (d' := b)
    (e' := d * κ) (f' := 0) (g' := 0) (h' := 0) (by
      simp only [zero_smul, one_smul, zero_add, add_zero]
      refine he.trans ?_
      rw [smul_add, smul_smul]
      abel)
  rw [← h1, one_mul] at h3
  exact Complex.ofReal_ne_zero.mpr hk h3.symm

theorem r1_out (hi : LinearIndependent ℂ (eightC m z)) (hk : κ ≠ 0) :
    r m z 1 ∉ VκSpan m z κ :=
  fun h => r1_outC hi hk (cx_mem h)

/- §§5.6–5.7. Keep the row parameter independent of the column parameter. -/
def Eq55 (m : DiagModel n) (A : Sq n) (u v : Vec n) :=
  A * m.S_fℂ - m.S_fℂ * A = vecMulVec u (star m.wℂ) - vecMulVec m.wℂ (star v)

variable {A : Sq n} {u v : Vec n} {fr : RealFrame m}

theorem adjoint55 (he : Eq55 m A u v) : Eq55 m Aᴴ v u := by
  have hs : m.S_fℂᴴ = m.S_fℂ := by
    ext i j
    by_cases h : i = j <;> simp [DiagModel.S_fℂ, Matrix.diagonal_apply, h, Ne.symm]
  have hstar (x y : Vec n) : (vecMulVec x (star y))ᴴ = vecMulVec y (star x) := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  have h := congrArg Matrix.conjTranspose he
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hs, hstar, hstar] at h
  exact neg_injective (by unfold Eq55 at *; rw [neg_sub, neg_sub, h])

private theorem outer_apply (x y a : Vec n) :
    vecMulVec x y *ᵥ a = (y ⬝ᵥ a) • x := by
  funext i
  simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

theorem recurrence (he : Eq55 m A u v) (z : RVec n) (j : ℤ) :
    A *ᵥ R m z (j+1) - m.S_fℂ *ᵥ A *ᵥ R m z j =
      (star m.wℂ ⬝ᵥ R m z j) • u - (star v ⬝ᵥ R m z j) • m.wℂ := by
  rw [← shiftC, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec,
    show _ = _ from he, Matrix.sub_mulVec, outer_apply, outer_apply]

private theorem side_orth (hv : fr.Hstarℂᴴ *ᵥ v = 0)
    {x} (hx : x ∈ fr.spanHstar) : star v ⬝ᵥ x = 0 := by
  obtain ⟨a, rfl⟩ := hx
  rw [Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.conjTranspose_conjTranspose
    fr.Hstarℂ, ← Matrix.star_mulVec, hv, star_zero, zero_dotProduct]

private theorem w_pair (m : DiagModel n) (z : RVec n) (j : ℤ) :
    star m.wℂ ⬝ᵥ R m z j = ↑(m.w ⬝ᵥ r m z j) := by
  rw [show m.wℂ = cx m.w from m.complex_coords.2.2, star_cx, R, cx_dot]

def OnFour (m : DiagModel n) (z : RVec n) (A : Sq n) (t : ℂ) : Prop :=
  ∀ j, A *ᵥ cx (Lcols m z j) = t • cx (Lcols m z j)

private theorem two_steps (hi : LinearIndependent ℂ (eightC m z)) (hk : κ ≠ 0)
    (h0 : A *ᵥ R m z 0 ∈ VκSpanC m z κ) (h2 : A *ᵥ R m z 2 ∈ VκSpanC m z κ)
    (h01 : A *ᵥ R m z 1 = m.S_fℂ *ᵥ A *ᵥ R m z 0)
    (h12 : A *ᵥ R m z 2 - m.S_fℂ *ᵥ A *ᵥ R m z 1 = 0 - (star v ⬝ᵥ R m z 1) • m.wℂ) :
    ∃ t : ℂ, A *ᵥ R m z 0 = t • R m z 0 ∧ star v ⬝ᵥ R m z 1 = 0 := by
  obtain ⟨a,t,b,d,hx⟩ := expandV h0
  obtain ⟨p,q,s,l,hy⟩ := expandV h2
  let c := star v ⬝ᵥ R m z 1
  have he : A *ᵥ R m z 2 = a • R m z 1 + t • R m z 2 + b • R m z 4 +
      d • (R m z 3 + (κ : ℂ) • R m z 5) - c • m.wℂ := by
    rw [sub_eq_iff_eq_add.mp h12, h01, hx]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, shiftC]
    norm_num
    unfold c
    abel
  obtain ⟨_,_,hb,hd,hc⟩ := compare8 hi (a := 0) (b := 0) (c := a) (d := t)
    (e := d) (f := b) (g := d * κ) (h := -c) (a' := p) (b' := q) (c' := l)
    (d' := s) (e' := l * κ) (f' := 0) (g' := 0) (h' := 0) (by
      have h := he.symm.trans hy
      simp only [smul_add, smul_smul] at h
      simp only [zero_smul, zero_add, add_zero, neg_smul]
      exact (by abel : _ = a • R m z 1 + t • R m z 2 + b • R m z 4 +
        (d • R m z 3 + (d * κ) • R m z 5) - c • m.wℂ).trans (h.trans (by abel)))
  have hd0 := (mul_eq_zero.mp hd).resolve_right (Complex.ofReal_ne_zero.mpr hk)
  have hc0 := neg_eq_zero.mp hc
  simp only [hb, hd0, hc0, zero_smul, add_zero, sub_zero] at he hx
  have ha : a = 0 := by
    by_contra ha
    apply r1_outC hi hk
    apply ((VκSpanC m z κ).smul_mem_iff ha).mp
    rw [he] at h2
    exact ((VκSpanC m z κ).add_mem_iff_left
      ((VκSpanC m z κ).smul_mem t (show R m z 2 ∈ VκSpanC m z κ from
        Submodule.subset_span ⟨3, rfl⟩))).mp h2
  exact ⟨t, by simpa only [ha, zero_smul, zero_add] using hx, hc0⟩

theorem four_eigen (hn : 8 ≤ n) (hb : Boundary m z)
    (hi : LinearIndependent ℂ (eightC m z)) (hk : κ ≠ 0)
    (he : Eq55 m A u v) (hv : ∀ x ∈ HstarSpanC m z, star v ⬝ᵥ x = 0)
    (ha : ∀ x ∈ HstarSpanC m z, A *ᵥ x ∈ VκSpanC m z κ) :
    ∃ t, OnFour m z A t := by
  have h0 : R m z 0 ∈ HstarSpanC m z := Submodule.subset_span ⟨1,rfl⟩
  have h2 : R m z 2 ∈ HstarSpanC m z := Submodule.subset_span ⟨2,rfl⟩
  have step (j : ℕ) (hj : j + 1 < n) :
      A *ᵥ R m z (j+1) - m.S_fℂ *ᵥ A *ᵥ R m z j =
        0 - (star v ⬝ᵥ R m z j) • m.wℂ := by
    rw [recurrence he, w_pair, w_orth m z hb _ hj, Complex.ofReal_zero, zero_smul]
  have h01 : A *ᵥ R m z 1 = m.S_fℂ *ᵥ A *ᵥ R m z 0 := by
    have h := step 0 (by omega)
    norm_num [hv _ h0, sub_eq_zero, -Matrix.mulVec_mulVec] at h
    exact h
  have h12 : A *ᵥ R m z 2 - m.S_fℂ *ᵥ A *ᵥ R m z 1 =
      0 - (star v ⬝ᵥ R m z 1) • m.wℂ := step 1 (by omega)
  obtain ⟨t,ht,h1⟩ := two_steps hi hk (ha _ h0) (ha _ h2) h01 h12
  have e1 : A *ᵥ R m z 1 = t • R m z 1 := by rw [h01, ht, Matrix.mulVec_smul, shiftC]; rfl
  have e2 : A *ᵥ R m z 2 = t • R m z 2 := by
    rw [sub_eq_iff_eq_add.mp h12, h1, zero_smul, sub_zero, zero_add, e1,
      Matrix.mulVec_smul, shiftC]; rfl
  have e3 : A *ᵥ R m z 3 = t • R m z 3 := by
    have h := step 2 (by omega)
    norm_num [hv _ h2, e2, Matrix.mulVec_smul, shiftC, sub_eq_zero] at h
    exact h
  refine ⟨t, fun j => ?_⟩
  fin_cases j
  · exact e2
  · exact ht
  · exact e1
  · exact e3

private theorem adj_pair (A : Sq n) (x y : Vec n) :
    star x ⬝ᵥ (A *ᵥ y) = star (Aᴴ *ᵥ x) ⬝ᵥ y := by
  rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, Matrix.dotProduct_mulVec]

private theorem match_scalar {t s : ℂ} (hi : LinearIndependent ℂ (eightC m z))
    (h : OnFour m z A t) (h' : OnFour m z Aᴴ s) : s = star t := by
  let x := R m z 0
  have hx : x ≠ 0 := hi.ne_zero 1
  have hn : star x ⬝ᵥ x ≠ 0 := by
    rw [show x = cx (r m z 0) from rfl, star_cx, cx_dot]
    apply Complex.ofReal_ne_zero.mpr
    intro he
    have hz : r m z 0 = 0 := dotProduct_self_eq_zero.mp he
    apply hx
    simp [x, R, hz, cx, funext_iff]
  have he := adj_pair A x x
  rw [show A *ᵥ x = t • x from h 1, show Aᴴ *ᵥ x = s • x from h' 1, star_smul,
    dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at he
  rw [mul_right_cancel₀ hn he, star_star]

theorem negative_eigen {t : ℂ} (hd : (crossGram m z κ).det ≠ 0)
    (ha : ∀ x ∈ HstarSpanC m z, A *ᵥ x ∈ VκSpanC m z κ)
    (h' : OnFour m z Aᴴ (star t)) :
    A *ᵥ R m z (-1) = t • R m z (-1) := by
  apply sub_eq_zero.mp
  apply V_interC hd
  · exact (VκSpanC m z κ).sub_mem (ha _ (Submodule.subset_span ⟨0,rfl⟩))
      ((VκSpanC m z κ).smul_mem _ (Submodule.subset_span ⟨1,rfl⟩))
  intro j
  have he := adj_pair A (cx (Lcols m z j)) (R m z (-1))
  rw [h' j, star_smul, star_star, star_cx, smul_dotProduct] at he
  rw [dotProduct_sub, he, dotProduct_smul, sub_self]

theorem kill_column {t : ℂ} (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z)
    (he : Eq55 m A u v) (hv : ∀ x ∈ HstarSpanC m z, star v ⬝ᵥ x = 0)
    (h : OnFour m z A t) (hneg : A *ᵥ R m z (-1) = t • R m z (-1)) : u = 0 := by
  have eq := recurrence he z (-1)
  rw [hneg, Matrix.mulVec_smul, shiftC, neg_add_cancel,
    show A *ᵥ R m z 0 = t • R m z 0 from h 1, sub_self,
    hv (R m z (-1)) (Submodule.subset_span ⟨0,rfl⟩), zero_smul, sub_zero, w_pair] at eq
  exact (smul_eq_zero.mp eq.symm).resolve_left
    (Complex.ofReal_ne_zero.mpr (negative_pairing m z hn hz hb))

theorem scalar_of_commute {t : ℂ} (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0)
    (he : A * m.S_fℂ = m.S_fℂ * A) (h : OnFour m z A t) :
    A = t • (1 : Sq n) := by
  have hall (j : ℕ) : A *ᵥ R m z j = t • R m z j := by
    induction j with
    | zero => exact h 1
    | succ j ih =>
      rw [Nat.cast_succ, ← shiftC, Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec,
        ih, Matrix.mulVec_smul]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [Matrix.smul_mulVec_assoc, Matrix.one_mulVec]
  have hx : Pi.single i (1 : ℂ) ∈ span ℂ (Set.range fun j : Fin n => R m z (0+j.val)) := by
    rw [(consecutive_span m z hn hz 0).2]
    exact Submodule.mem_top
  generalize (Pi.single i (1 : ℂ) : Vec n) = x at *
  induction hx using Submodule.span_induction with
  | mem _ ht => obtain ⟨j, rfl⟩ := ht; simp only [zero_add, hall]
  | zero => rw [Matrix.mulVec_zero, smul_zero]
  | add _ _ _ _ ha hb => rw [Matrix.mulVec_add, ha, hb, smul_add]
  | smul a x _ ha => rw [Matrix.mulVec_smul, ha, smul_comm]

theorem reducedA (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z)
    (hk : κ ≠ 0) (hd : (crossGram m z κ).det ≠ 0)
    (hH : fr.spanHstar = HstarSpanC m z) (hV : fr.spanV = VκSpanC m z κ) :
    ReducedA fr := by
  intro A u v he hs
  have hi : LinearIndependent ℂ (eightC m z) := eight_independentC m z hn hz hb
  obtain ⟨⟨hu,hv⟩, ha, ha'⟩ := hs
  rw [hH, hV] at ha ha'
  have ou : ∀ x ∈ HstarSpanC m z, star u ⬝ᵥ x = 0 := by
    rw [← hH]; exact fun _ hx => side_orth hu hx
  have ov : ∀ x ∈ HstarSpanC m z, star v ⬝ᵥ x = 0 := by
    rw [← hH]; exact fun _ hx => side_orth hv hx
  change Eq55 m A u v at he
  have he' := adjoint55 he
  obtain ⟨t,ht⟩ := four_eigen hn hb hi hk he ov ha
  obtain ⟨s,hs⟩ := four_eigen hn hb hi hk he' ou ha'
  have hst := match_scalar hi ht hs
  subst s
  have zu := kill_column hn hz hb he ov ht (negative_eigen hd ha hs)
  have zv := kill_column hn hz hb he' ou hs (negative_eigen hd ha' (by
    rw [Matrix.conjTranspose_conjTranspose, star_star]; exact ht))
  refine ⟨t, scalar_of_commute hn hz ?_ ht, zu, zv⟩
  apply sub_eq_zero.mp
  rw [show _ = _ from he, zu, zv]
  ext i j
  simp [Matrix.vecMulVec_apply]

theorem condA (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z)
    (hk : κ ≠ 0) (hd : (crossGram m z κ).det ≠ 0)
    (hH : fr.spanHstar = HstarSpanC m z) (hV : fr.spanV = VκSpanC m z κ) :
    CondA fr :=
  (condA_iff_reduced fr).mpr (reducedA hn hz hb hk hd hH hV)


/- Use the Euclidean norm here. The default norm on a function type would be the sup norm. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)
def coord (n : ℕ) : E n ≃ₗ[ℝ] RVec n := (EuclideanSpace.equiv (Fin n) ℝ).toLinearEquiv

theorem inner_coord (x y : E n) : inner x y = coord n y ⬝ᵥ coord n x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rfl

def gs {p : ℕ} (v : Fin p → RVec n) : Fin p → RVec n :=
  coord n ∘ gramSchmidtNormed ℝ ((coord n).symm ∘ v)

theorem gs_gram {p : ℕ} {v : Fin p → RVec n} (h : LinearIndependent ℝ v)
    (i j : Fin p) : gs v i ⬝ᵥ gs v j = if i = j then 1 else 0 := by
  have hi := h.map' (coord n).symm.toLinearMap (LinearMap.ker_eq_bot.mpr (coord n).symm.injective)
  have hh := (orthonormal_iff_ite.mp (gramSchmidt_orthonormal hi)) i j
  rw [inner_coord, dotProduct_comm] at hh
  exact hh

theorem gs_span {p : ℕ} (v : Fin p → RVec n) :
    span ℝ (Set.range (gs v)) = span ℝ (Set.range v) := by
  unfold gs
  rw [Set.range_comp, Submodule.span_image (coord n), span_gramSchmidtNormed_range,
    span_gramSchmidt, Submodule.map_span, ← Set.range_comp]
  congr 2

def proj (K : Submodule ℝ (RVec n)) (x : RVec n) : RVec n :=
  let U := K.comap (coord n).toLinearMap
  coord n (U.orthogonalProjection ((coord n).symm x))

def distTo (K : Submodule ℝ (RVec n)) (x : RVec n) :=
  ‖(coord n).symm (x - proj K x)‖

def normal (K : Submodule ℝ (RVec n)) (x : RVec n) :=
  (distTo K x)⁻¹ • (x - proj K x)

theorem proj_mem (K : Submodule ℝ (RVec n)) (x : RVec n) : proj K x ∈ K :=
  ((K.comap (coord n).toLinearMap).orthogonalProjection ((coord n).symm x)).property

theorem residual_orth (K : Submodule ℝ (RVec n)) (x : RVec n)
    {y} (hy : y ∈ K) : (x - proj K x) ⬝ᵥ y = 0 := by
  let U := K.comap (coord n).toLinearMap
  have hy' : (coord n).symm y ∈ U := by
    change coord n ((coord n).symm y) ∈ K
    rwa [LinearEquiv.apply_symm_apply]
  have h := (U.mem_orthogonal _).mp
    (Submodule.sub_orthogonalProjection_mem_orthogonal ((coord n).symm x)) _ hy'
  rw [inner_coord, map_sub, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at h
  exact h

theorem normal_orth (K : Submodule ℝ (RVec n)) (x : RVec n)
    {y} (hy : y ∈ K) : normal K x ⬝ᵥ y = 0 := by
  rw [normal, smul_dotProduct, residual_orth K x hy, smul_zero]

theorem normal_spec {K : Submodule ℝ (RVec n)} {x} (hx : x ∉ K) :
    0 < distTo K x ∧ normal K x ⬝ᵥ normal K x = 1 ∧
    normal K x ⬝ᵥ x = distTo K x ∧
    span ℝ {normal K x} ⊔ K = span ℝ {x} ⊔ K := by
  have hn : 0 < distTo K x := by
    rw [distTo, norm_pos_iff, ne_eq, EmbeddingLike.map_eq_zero_iff, sub_eq_zero]
    exact fun h => hx (h.symm ▸ proj_mem K x)
  have hs : (x - proj K x) ⬝ᵥ (x - proj K x) = distTo K x ^ 2 := by
    rw [distTo, ← real_inner_self_eq_norm_sq, inner_coord, LinearEquiv.apply_symm_apply]
  have hp := proj_mem K x
  refine ⟨hn, ?_, ?_, ?_⟩
  · rw [normal, dotProduct_smul, smul_dotProduct, hs, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  · rw [dotProduct_sub, residual_orth K x hp, sub_zero] at hs
    rw [normal, smul_dotProduct, hs, smul_eq_mul]
    field_simp
    ring
  · apply le_antisymm <;> apply sup_le _ le_sup_right <;>
      rw [Submodule.span_singleton_le_iff_mem]
    · exact (span ℝ {x} ⊔ K).smul_mem _ ((span ℝ {x} ⊔ K).sub_mem
        (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
        (Submodule.mem_sup_right hp))
    · let W := span ℝ {normal K x} ⊔ K
      have hm : normal K x ∈ W := Submodule.mem_sup_left
        (Submodule.mem_span_singleton_self _)
      have hr := (W.smul_mem_iff (inv_ne_zero hn.ne')).mp
        (show (distTo K x)⁻¹ • (x - proj K x) ∈ W from hm)
      exact (W.sub_mem_iff_left (Submodule.mem_sup_right hp)).mp hr

theorem cx_span_eq {p q : ℕ} {v : Fin p → RVec n} {w : Fin q → RVec n}
    (h : span ℝ (Set.range v) = span ℝ (Set.range w)) :
    span ℂ (Set.range fun j => cx (v j)) = span ℂ (Set.range fun j => cx (w j)) := by
  apply le_antisymm <;> apply Submodule.span_le.mpr
  · rintro _ ⟨i,rfl⟩
    exact cx_mem (h ▸ (show v i ∈ span ℝ (Set.range v) from Submodule.subset_span ⟨i,rfl⟩))
  · rintro _ ⟨i,rfl⟩
    exact cx_mem (h.symm ▸ (show w i ∈ span ℝ (Set.range w) from Submodule.subset_span ⟨i,rfl⟩))

variable (m z κ)

def ordered : Fin 4 → RVec n :=
  Fin.cons (normal (HstarSpan m z) (tilt m z κ)) (gs (Hcols m z))

theorem splitV : Vcols m z κ = Fin.cons (tilt m z κ) (Hcols m z) := by
  funext j
  fin_cases j <;> rfl

variable {m z κ}

theorem ordered_span (hd : (crossGram m z κ).det ≠ 0) :
    span ℝ (Set.range (ordered m z κ)) = VκSpan m z κ := by
  have hv := V_independent hd
  rw [splitV, linearIndependent_fin_cons] at hv
  rw [ordered, VκSpan, splitV, Fin.range_cons, Fin.range_cons,
    Submodule.span_insert, Submodule.span_insert, gs_span]
  exact (normal_spec hv.2).2.2.2

theorem ordered_gram (hd : (crossGram m z κ).det ≠ 0) :
    (mat (ordered m z κ))ᵀ * mat (ordered m z κ) = 1 := by
  have hv := V_independent hd
  rw [splitV, linearIndependent_fin_cons] at hv
  have hm (i : Fin 3) : gs (Hcols m z) i ∈ HstarSpan m z := by
    rw [HstarSpan, ← gs_span]
    exact Submodule.subset_span ⟨i,rfl⟩
  ext i j
  rw [Matrix.one_apply]
  change ordered m z κ i ⬝ᵥ ordered m z κ j = _
  induction i using Fin.cases <;> induction j using Fin.cases
  · simpa only [ordered, Fin.cons_zero, if_true] using (normal_spec hv.2).2.1
  · rename_i j
    simpa only [ordered, Fin.cons_zero, Fin.cons_succ, Ne.symm (Fin.succ_ne_zero _), if_false]
      using normal_orth _ (tilt m z κ) (hm j)
  · rename_i i
    rw [dotProduct_comm]
    simpa only [ordered, Fin.cons_zero, Fin.cons_succ, Fin.succ_ne_zero, if_false]
      using normal_orth _ (tilt m z κ) (hm i)
  · rename_i i j
    simpa only [ordered, Fin.cons_succ, Fin.succ_inj] using gs_gram hv.1 i j

def DV (m : DiagModel n) (z : RVec n) (κ : ℝ) :=
  (VκSpan m z κ).map m.D.mulVecLin

theorem inverse_out (ho : r m z 1 ∉ VκSpan m z κ) :
    m.D⁻¹ *ᵥ r m z 2 ∉ DV m z κ := by
  rintro ⟨x,hx,he⟩
  have h2 : r m z 2 = m.D *ᵥ m.D *ᵥ r m z 1 := by
    rw [Matrix.mulVec_mulVec, m.D_sq, shift]; rfl
  have hD : m.D⁻¹ * m.D = 1 := by
    ext i j
    rw [m.D_inv, DiagModel.D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply,
      Matrix.one_apply, inv_mul_cancel₀ (m.pos i).ne']
  rw [Matrix.mulVecLin_apply, h2, Matrix.mulVec_mulVec _ m.D⁻¹, hD, Matrix.one_mulVec] at he
  have hx1 := congrArg (fun y => m.D⁻¹ *ᵥ y) he
  simp only [Matrix.mulVec_mulVec, hD, Matrix.one_mulVec] at hx1
  exact ho (hx1 ▸ hx)

def fifth (m : DiagModel n) (z : RVec n) (κ : ℝ) :=
  normal (DV m z κ) (m.D⁻¹ *ᵥ r m z 2)

theorem fifth_spec (ho : r m z 1 ∉ VκSpan m z κ) :
    (∑ i, fifth m z κ i ^ 2) = 1 ∧
    (∀ x ∈ VκSpan m z κ, fifth m z κ ⬝ᵥ (m.D *ᵥ x) = 0) ∧
    fifth m z κ ⬝ᵥ (m.D⁻¹ *ᵥ r m z 2) = distTo (DV m z κ) (m.D⁻¹ *ᵥ r m z 2) ∧
    0 < distTo (DV m z κ) (m.D⁻¹ *ᵥ r m z 2) := by
  obtain ⟨hp,hu,he,_⟩ := normal_spec (inverse_out ho)
  refine ⟨?_, fun x hx => normal_orth (DV m z κ) _ ⟨x,hx,rfl⟩, he, hp⟩
  simpa only [sq, dotProduct, fifth] using hu

def frame (hd : (crossGram m z κ).det ≠ 0) (ho : r m z 1 ∉ VκSpan m z κ) :
    RealFrame m where
  V := mat (ordered m z κ)
  gram := ordered_gram hd
  g' := fifth m z κ
  unit := (fifth_spec ho).1
  orth j := by
    have hm : ordered m z κ j ∈ VκSpan m z κ := by
      rw [← ordered_span hd]; exact Submodule.subset_span ⟨j,rfl⟩
    have h := (fifth_spec ho).2.1 _ hm
    simp only [dotProduct, DiagModel.D, Matrix.mulVec_diagonal] at h
    exact h

theorem frame_spans (hd : (crossGram m z κ).det ≠ 0) (ho : r m z 1 ∉ VκSpan m z κ) :
    (frame hd ho).spanHstarℝ = HstarSpan m z ∧
    (frame hd ho).spanHstar = HstarSpanC m z ∧
    (frame hd ho).spanV = VκSpanC m z κ := by
  have hh : (frame hd ho).Hstar.col = gs (Hcols m z) := by
    funext i j
    simp [frame, RealFrame.Hstar, Matrix.col, mat, ordered]
  have hr : span ℝ (Set.range (frame hd ho).Hstar.col) = HstarSpan m z := by
    rw [hh]; exact gs_span _
  simp only [RealFrame.spanHstarℝ, RealFrame.spanHstar, RealFrame.spanV, Matrix.range_mulVecLin]
  exact ⟨hr, cx_span_eq (v := (frame hd ho).Hstar.col) (w := Hcols m z) hr,
    cx_span_eq (v := ordered m z κ) (w := Vcols m z κ) (ordered_span hd)⟩

theorem c_pair (m : DiagModel n) (z : RVec n) (j : ℤ) :
    m.c ⬝ᵥ r m z (j+1) = m.w ⬝ᵥ r m z j := by
  rw [← shift, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have he : m.S_fᵀ *ᵥ m.c = m.w := by
    funext i
    rw [DiagModel.S_f, Matrix.diagonal_transpose, Matrix.mulVec_diagonal,
      DiagModel.w, DiagModel.D, Matrix.mulVec_diagonal, DiagModel.c]
    have h := (m.pos i).ne'
    field_simp
    ring
  rw [he]

theorem boundary_tests (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z) :
    m.c ⬝ᵥ r m z 0 ≠ 0 ∧ m.c ⬝ᵥ r m z 2 = 0 := by
  have h0 : m.c ⬝ᵥ r m z 0 = m.w ⬝ᵥ r m z (-1) := by simpa using c_pair m z (-1)
  have h2 : m.c ⬝ᵥ r m z 2 = m.w ⬝ᵥ r m z 1 := c_pair m z 1
  rw [h0, h2]
  exact ⟨negative_pairing m z hn hz hb, w_orth m z hb 1 (by omega)⟩

theorem condB (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z)
    (hd : (crossGram m z κ).det ≠ 0) (ho : r m z 1 ∉ VκSpan m z κ) :
    CondB (frame hd ho) := by
  have hh := (frame_spans hd ho).1
  obtain ⟨h0,h2⟩ := boundary_tests hn hz hb
  constructor
  · intro he
    have hm : r m z 0 ∈ (frame hd ho).spanHstarℝ := by
      rw [hh]; exact Submodule.subset_span ⟨1,rfl⟩
    obtain ⟨a,ha⟩ := hm
    apply h0
    rw [← ha, Matrix.mulVecLin_apply, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      he, zero_dotProduct]
  · refine ⟨r m z 2, ?_, h2, ?_⟩
    · rw [hh]; exact Submodule.subset_span ⟨2,rfl⟩
    · obtain ⟨_,_,he,hp⟩ := fifth_spec ho
      exact he.symm ▸ hp.ne'

theorem frame_good (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z)
    (hk : κ ≠ 0) (hd : (crossGram m z κ).det ≠ 0) (ho : r m z 1 ∉ VκSpan m z κ) :
    FrameGood (frame hd ho) := by
  obtain ⟨_,hH,hV⟩ := frame_spans hd ho
  exact ⟨condA hn hz hb hk hd hH hV, condB hn hz hb hd ho⟩

/-- Both parts of (5.4) hold over both fields throughout a punctured neighborhood. -/
theorem small_tilt (hn : 8 ≤ n) (hz : ∀ i, z i ≠ 0) (hb : Boundary m z) :
    ∀ᶠ k in 𝓝[≠] (0 : ℝ), k ≠ 0 ∧ (crossGram m z k).det ≠ 0 ∧
      r m z 1 ∉ VκSpan m z k ∧ R m z 1 ∉ VκSpanC m z k ∧
      (∀ x ∈ VκSpan m z k, (∀ y ∈ L0Span m z, y ⬝ᵥ x = 0) → x = 0) ∧
      (∀ x ∈ VκSpanC m z k, (∀ y ∈ L0SpanC m z, star y ⬝ᵥ x = 0) → x = 0) := by
  have hi : LinearIndependent ℂ (eightC m z) := eight_independentC m z hn hz hb
  filter_upwards [cross_near m z hn hz] with k h
  refine ⟨h.1,h.2,r1_out hi h.1,r1_outC hi h.1,fun _ => V_inter h.2, ?_⟩
  intro x hx he
  apply V_interC h.2 hx
  intro j
  simpa only [star_cx] using he (cx (Lcols m z j)) (Submodule.subset_span ⟨j,rfl⟩)

/-- L15, §§5.4–5.7. The only input beyond the diagonal model is the
nonvanishing first column and its boundary identities (11.2). -/
theorem result (hn : 8 ≤ n) (m : DiagModel n) (z_f : Fin n → ℝ)
    (hz : ∀ i, z_f i ≠ 0)
    (hb : ∀ j : ℕ, j + 1 < n →
      ∑ i, m.b i * m.δ i * (m.δ i ^ 2) ^ j * z_f i = 0) :
    ∃ fr : RealFrame m, FrameGood fr := by
  obtain ⟨k,hk,hd,ho,_⟩ := (small_tilt (m := m) (z := z_f) hn hz hb).exists
  exact ⟨frame hd ho, frame_good hn hz hb hk hd ho⟩

/-- Direct input for L16, including n = 75. -/
theorem exists_good_frame_of_scalarModel (hn : 8 ≤ n) {a : U37.MomentData n}
    (s : U37.ScalarModel a) :
    ∃ fr : RealFrame (DiagModel.ofScalarModel s), FrameGood fr := by
  obtain ⟨_,_,_,hz,hb⟩ := DiagModel.ofScalarModel_spec s
  exact result hn _ s.z_f hz hb

end
end Compression.Work.L15
