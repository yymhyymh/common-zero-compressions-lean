import Approved
import Nodes.L17
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.PosDef

open Compression Compression.Book Compression.Library
open scoped Matrix Topology Matrix.L2OpNorm
open Matrix (mulVec_mulVec vecMulVec diagonal)
namespace Compression.Work.L18
open L14 L17 U41
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
universe u
variable {n : ℕ} {m : DiagModel n} (fr : RealFrame m) {α β x : ℝ}

abbrev seg := Set.Icc (0 : ℝ) 1
def bℝ (m : DiagModel n) : Row n → ℝ := Fin.cons 0 m.b
def v₁ (j : Fin 3) := ∑ r, m.b r * (m.δ r)⁻¹ * fr.Hstar r j
def v₂ (α β x : ℝ) (j : Fin 3) :=
  ∑ r, gℝ fr α β x r.succ * (m.δ r)⁻¹ * fr.Hstar r j
def w (α β x : ℝ) := v₁ fr ×₃ v₂ fr α β x
def liftH (c : Fin 3 → ℝ) : Row n → ℝ :=
  Fin.cons 0 (fun r => (m.δ r)⁻¹ * (fr.Hstar *ᵥ c) r)
def uℝ (α β x : ℝ) := liftH fr (w fr α β x)
def energy (α β x : ℝ) := uℝ fr α β x ⬝ᵥ uℝ fr α β x
def zℝ (α β x : ℝ) := (Real.sqrt (energy fr α β x))⁻¹ • uℝ fr α β x
def zStar := zℝ fr 0 0 0

theorem g_origin (x : ℝ) : gℝ fr 0 0 x = Fin.cons 0 fr.g' := by
  funext i
  cases i using Fin.cases <;> simp [gℝ, rinv, root, vℝ, k]

theorem v_origin (x : ℝ) : v₂ fr 0 0 x = (rows fr).row 1 := by
  change _ = fr.Hstarᵀ *ᵥ (m.D⁻¹ *ᵥ fr.g')
  funext j
  simp [v₂, g_origin, m.D_inv, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct,
    Matrix.diagonal_apply, mul_assoc, mul_comm, mul_left_comm]

theorem independent (hB : CondB fr) (x : ℝ) :
    LinearIndependent ℝ ![v₁ fr, v₂ fr 0 0 x] := by
  have e : v₁ fr = (rows fr).row 0 := by
    change _ = fr.Hstarᵀ *ᵥ m.c
    funext j
    simp [v₁, DiagModel.c, Matrix.mulVec, dotProduct, mul_assoc, mul_comm, mul_left_comm]
  rw [v_origin, e, linearIndependent_fin2]
  exact linearIndependent_fin2.mp ((condB_iff_independent fr).mp hB)

theorem w_origin (hB : CondB fr) (x : ℝ) :
    w fr 0 0 x = w fr 0 0 0 ∧ w fr 0 0 x ≠ 0 :=
  ⟨by simp only [w, v_origin], crossProduct_ne_zero_iff_linearIndependent.mpr (independent fr hB x)⟩

theorem w_orth (α β x : ℝ) :
    v₁ fr ⬝ᵥ w fr α β x = 0 ∧ v₂ fr α β x ⬝ᵥ w fr α β x = 0 :=
  ⟨dot_self_cross .., dot_cross_self ..⟩

private theorem dot_pos {ι : Type} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v :=
  lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (mt dotProduct_self_eq_zero.mp hv))

theorem energy_origin (hB : CondB fr) (x : ℝ) : 0 < energy fr 0 0 x := by
  apply dot_pos
  intro e
  have he : fr.Hstar *ᵥ w fr 0 0 x = 0 := by
    funext i
    simpa [uℝ, liftH, (m.pos i).ne'] using congrFun e i.succ
  apply (w_origin fr hB x).2
  simpa only [mulVec_mulVec, fr.Hstar_gram, Matrix.one_mulVec, Matrix.mulVec_zero] using
    congrArg (fun y => fr.Hstarᵀ *ᵥ y) he

theorem z_origin (x : ℝ) : zℝ fr 0 0 x = zStar fr := by
  simp only [zStar, zℝ, energy, uℝ, w, v_origin]

private theorem lift_dot (v : Row n → ℝ) (c : Fin 3 → ℝ) :
    v ⬝ᵥ liftH fr c =
      (fun j => ∑ r, v r.succ * (m.δ r)⁻¹ * fr.Hstar r j) ⬝ᵥ c := by
  change _ = ((fun r : Fin n => v r.succ * (m.δ r)⁻¹) ᵥ* fr.Hstar) ⬝ᵥ c
  rw [← Matrix.dotProduct_mulVec]
  simp [dotProduct, liftH, Fin.sum_univ_succ, mul_assoc]

theorem z_unit (he : 0 < energy fr α β x) : zℝ fr α β x ⬝ᵥ zℝ fr α β x = 1 := by
  rw [zℝ, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← mul_inv, ← sq, Real.sq_sqrt he.le]
  exact inv_mul_cancel₀ he.ne'

theorem zStar_unit (hB : CondB fr) : zStar fr ⬝ᵥ zStar fr = 1 :=
  z_unit fr (energy_origin fr hB 0)

theorem z_orth (α β x : ℝ) : zℝ fr α β x 0 = 0 ∧ bℝ m ⬝ᵥ zℝ fr α β x = 0 ∧
    gℝ fr α β x ⬝ᵥ zℝ fr α β x = 0 := by
  simp only [zℝ, uℝ, dotProduct_smul, lift_dot]
  refine ⟨by simp [liftH], ?_, ?_⟩
  · simpa [bℝ, v₁] using congrArg (fun t : ℝ => (Real.sqrt (energy fr α β x))⁻¹ • t)
      (w_orth fr α β x).1
  · rw [show (fun j => ∑ r, gℝ fr α β x r.succ * (m.δ r)⁻¹ * fr.Hstar r j) =
        v₂ fr α β x from rfl, (w_orth fr α β x).2, smul_zero]

theorem z_range (α β x : ℝ) : ∃ c, D_x m x *ᵥ zℝ fr α β x = Hstarℝ fr *ᵥ c := by
  refine ⟨(Real.sqrt (energy fr α β x))⁻¹ • w fr α β x, ?_⟩
  rw [zℝ, Matrix.mulVec_smul, Matrix.mulVec_smul]
  congr 1
  funext i
  rw [D_x, Matrix.mulVec_diagonal]
  cases i using Fin.cases with
  | zero => simp [uℝ, liftH, Hstarℝ, Matrix.mulVec]
  | succ i => simp [uℝ, liftH, Hstarℝ, ← mul_assoc, (m.pos i).ne', Matrix.mulVec]

def projF (α : ℝ) := Fstarℝ fr α * (Fstarℝ fr α)ᵀ

theorem z_exit (ha : 0 < α) (ha' : α < 1) (β x : ℝ) :
    (1 - projF fr α) *ᵥ D_x m x *ᵥ zℝ fr α β x = 0 := by
  obtain ⟨c,hc⟩ := z_range fr α β x
  have e : Hstarℝ fr *ᵥ c = Fstarℝ fr α *ᵥ Fin.cons 0 c := by
    funext i
    rw [← (Fstar_cols fr α).2]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  rw [hc, e, Matrix.sub_mulVec, Matrix.one_mulVec, projF, ← mulVec_mulVec,
    mulVec_mulVec _ _ (Fstarℝ fr α), Fstar_real_gram fr ha ha', Matrix.one_mulVec, sub_self]

private theorem cross_kernel {a b c : Fin 3 → ℝ} (hw : a ×₃ b ≠ 0)
    (ha : a ⬝ᵥ c = 0) (hb : b ⬝ᵥ c = 0) : ∃ t : ℝ, c = t • (a ×₃ b) := by
  have e : c ×₃ (a ×₃ b) = 0 := by
    have e' : c ×₃ (a ×₃ b) = (b ⬝ᵥ c) • a - (a ⬝ᵥ c) • b := by
      funext i; fin_cases i <;> simp [cross_apply, Matrix.vec3_dotProduct] <;> ring
    rw [e', ha, hb, zero_smul, zero_smul, sub_zero]
  classical
  by_contra! h
  exact (crossProduct_ne_zero_iff_linearIndependent.mpr (linearIndependent_fin2.mpr ⟨hw, fun t => (h t).symm⟩)) e

theorem real_kernel (ha : 0 < α) (he : 0 < energy fr α β x) (u : Row n → ℝ)
    (hp : (1 - projF fr α) *ᵥ D_x m x *ᵥ u = 0) (hq : u 0 = 0)
    (hb : bℝ m ⬝ᵥ u = 0) (hg : gℝ fr α β x ⬝ᵥ u = 0) :
    ∃ t : ℝ, u = t • zℝ fr α β x := by
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero, projF, ← mulVec_mulVec] at hp
  let d := (Fstarℝ fr α)ᵀ *ᵥ D_x m x *ᵥ u
  change _ = Fstarℝ fr α *ᵥ d at hp
  have hd : d 0 = 0 := by
    have h := congrFun hp 0
    rw [D_x, Matrix.mulVec_diagonal] at h
    simpa [hq, Fstarℝ, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, headF, ha.ne'] using h.symm
  let c := fun i : Fin 3 => d i.succ
  have hu : u = liftH fr c := by
    funext i
    cases i using Fin.cases with
    | zero => exact hq
    | succ i =>
      have h := congrFun hp i.succ
      rw [D_x, Matrix.mulVec_diagonal, Fin.cons_succ] at h
      rw [liftH, Fin.cons_succ, ← inv_mul_cancel_left₀ (m.pos i).ne' (u i.succ), h]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, hd, Fstarℝ, weight, RealFrame.Hstar,c]
  rw [hu, lift_dot] at hb hg
  have hw : w fr α β x ≠ 0 := by
    intro h
    simp [energy,uℝ,h,liftH, Matrix.mulVec_zero, dotProduct, Fin.sum_univ_succ] at he
  obtain ⟨t,ht⟩ := cross_kernel hw (c := c) (by simpa [bℝ, v₁] using hb) hg
  refine ⟨t * Real.sqrt (energy fr α β x), ?_⟩
  rw [hu, ht, zℝ, smul_smul, mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr he).ne', mul_one]
  funext i
  cases i using Fin.cases <;> simp [liftH,uℝ,w,Matrix.mulVec_smul,mul_left_comm]

def cx {ι κ : Type} (A : Matrix ι κ ℝ) := A.map Complex.ofRealHom

theorem complex_kernel (ha : 0 < α) (he : 0 < energy fr α β x) (u : Row n → ℂ)
    (hp : cx (1 - projF fr α) *ᵥ cx (D_x m x) *ᵥ u = 0) (hq : u 0 = 0)
    (hb : (Complex.ofReal ∘ bℝ m) ⬝ᵥ u = 0)
    (hg : (Complex.ofReal ∘ gℝ fr α β x) ⬝ᵥ u = 0) :
    ∃ t : ℂ, u = t • (Complex.ofReal ∘ zℝ fr α β x) := by
  rw [mulVec_mulVec, cx, cx, ← Matrix.map_mul] at hp
  have h (i : Row n) := congrFun hp i
  obtain ⟨a, ha'⟩ := real_kernel fr ha he (Complex.re ∘ u)
    (by rw [mulVec_mulVec]; funext i; simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using congrArg Complex.re (h i))
    (by simp [hq]) (by simpa [dotProduct,Complex.re_sum] using congrArg Complex.re hb)
    (by simpa [dotProduct,Complex.re_sum] using congrArg Complex.re hg)
  obtain ⟨b, hb'⟩ := real_kernel fr ha he (Complex.im ∘ u)
    (by rw [mulVec_mulVec]; funext i; simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using congrArg Complex.im (h i))
    (by simp [hq]) (by simpa [dotProduct,Complex.im_sum] using congrArg Complex.im hb)
    (by simpa [dotProduct,Complex.im_sum] using congrArg Complex.im hg)
  refine ⟨⟨a,b⟩, ?_⟩
  funext i
  apply Complex.ext
  · simpa using congrFun ha' i
  · simpa using congrFun hb' i

private theorem u_cont {T : Type} [TopologicalSpace T] {p : T} {A B X : T → ℝ}
    (hc : ∀ i, ContinuousAt (fun t => gℝ fr (A t) (B t) (X t) i) p) :
    ContinuousAt (fun t => uℝ fr (A t) (B t) (X t)) p := by
  have hv (j : Fin 3) : ContinuousAt (fun t => v₂ fr (A t) (B t) (X t) j) p := by
    unfold v₂
    fun_prop
  have hw (j : Fin 3) : ContinuousAt (fun t => w fr (A t) (B t) (X t) j) p := by
    fin_cases j <;> simp [w, cross_apply] <;> fun_prop
  apply continuousAt_pi.mpr
  intro i
  cases i using Fin.cases <;> simp only [uℝ, liftH, Fin.cons_zero, Fin.cons_succ, Matrix.mulVec, dotProduct] <;> fun_prop

private theorem en_cont {T : Type} [TopologicalSpace T] {p : T} {v : T → Row n → ℝ}
    (hc : ContinuousAt v p) : ContinuousAt (fun t => v t ⬝ᵥ v t) p := by
  exact (show Continuous (fun y : Row n → ℝ => y ⬝ᵥ y) by unfold dotProduct; fun_prop).continuousAt.comp hc

theorem z_cont (hb : 0 < β) (he : ∀ x ∈ seg, 0 < energy fr α β x) :
    ContinuousOn (zℝ fr α β) seg := by
  intro x hx
  have hu : ContinuousAt (uℝ fr α β) x :=
    u_cont fr (A := fun _ => α) (B := fun _ => β) (X := id)
      (fun i => (continuous_g fr hb i).continuousAt)
  exact (((en_cont hu).sqrt.inv₀ (Real.sqrt_pos.mpr (he x hx)).ne').smul hu).continuousWithinAt

set_option linter.unusedSectionVars false
section ComplexMatrices
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local instance matCStar : CStarAlgebra (Matrix ι ι ℂ) where

private theorem cx_inj : Function.Injective (cx (ι := ι) (κ := ι)) :=
  Matrix.map_injective Complex.ofReal_injective
private theorem cx_mul (A B : Matrix ι ι ℝ) : cx (A * B) = cx A * cx B := Matrix.map_mul
private theorem cx_one : cx (1 : Matrix ι ι ℝ) = 1 :=
  Matrix.map_one _ (map_zero Complex.ofRealHom) (map_one Complex.ofRealHom)
private theorem cx_sub (A B : Matrix ι ι ℝ) : cx (A-B) = cx A - cx B :=
  Matrix.map_sub _ (map_sub Complex.ofRealHom) _ _
private theorem cx_smul (a : ℝ) (A : Matrix ι ι ℝ) : cx (a • A) = a • cx A := by
  ext i j; simp [cx, Complex.real_smul]
private theorem cx_star (A : Matrix ι ι ℝ) : cx Aᵀ = star (cx A) := by
  ext i j; simp [cx, Matrix.star_eq_conjTranspose]
private theorem cx_add (A B : Matrix ι ι ℝ) : cx (A+B) = cx A + cx B :=
  Matrix.map_add _ (map_add Complex.ofRealHom) _ _
private theorem cx_pow (A : Matrix ι ι ℝ) (k : ℕ) : cx (A^k) = cx A ^ k := by
  induction k with
  | zero => simp only [pow_zero, cx_one]
  | succ k ih => rw [pow_succ, cx_mul, ih, pow_succ]

private def realPart (A : Matrix ι ι ℂ) := A.map Complex.re
private theorem cx_cont : Continuous (cx (ι := ι) (κ := ι)) :=
  continuous_id.matrix_map Complex.continuous_ofReal
private theorem re_cont : Continuous (realPart (ι := ι)) :=
  continuous_id.matrix_map Complex.continuous_re
private theorem re_cx (A : Matrix ι ι ℝ) : realPart (cx A) = A := by ext; simp [realPart,cx]

private theorem series_real (A : Matrix ι ι ℝ) :
    ∃ B, cx B = U15.invSqrtOneSub (cx A) := by
  let f := fun k : ℕ => U15.coeff k • (cx A)^k
  change ∃ B, cx B = ∑' k, f k
  by_cases h : Summable f
  · refine ⟨realPart (∑' k, f k), ?_⟩
    have hc : IsClosed {Y : Matrix ι ι ℂ | cx (realPart Y) = Y} :=
      isClosed_eq (cx_cont.comp re_cont) continuous_id
    apply hc.mem_of_tendsto h.hasSum
    apply Filter.Eventually.of_forall
    intro s
    have e : ∃ B, cx B = ∑ k ∈ s, f k := by
      induction s using Finset.induction_on with
      | empty => exact ⟨0, by ext; simp [cx]⟩
      | @insert k s hk ih =>
        obtain ⟨B,hB⟩ := ih
        exact ⟨U15.coeff k • A^k + B, by rw [cx_add, cx_smul, cx_pow, hB, Finset.sum_insert hk]⟩
    obtain ⟨B,hB⟩ := e
    change cx (realPart (∑ k ∈ s, f k)) = _
    rw [← hB, re_cx]
  · exact ⟨0, by rw [tsum_eq_zero_of_not_summable h]; ext; simp [cx]⟩

private def move (Q P : Matrix ι ι ℝ) := realPart (U15.transport (cx Q) (cx P))
private theorem move_spec {Q P : Matrix ι ι ℝ} (hq : Projection (cx Q)) (hp : Projection (cx P))
    (hd : ‖cx P - cx Q‖ < 1) :
    (move Q P)ᵀ * move Q P = 1 ∧ move Q P * Q * (move Q P)ᵀ = P := by
  have he : cx (move Q P) = U15.transport (cx Q) (cx P) := by
    obtain ⟨B,hB⟩ := series_real ((P-Q)^2)
    rw [cx_pow, cx_sub] at hB
    have h : cx ((P*Q+(1-P)*(1-Q))*B) = U15.transport (cx Q) (cx P) := by
      simp only [cx_mul, cx_add, cx_sub, cx_one, hB, U15.transport, U15.linkOp]
    rw [move, ← h, re_cx]
  obtain ⟨hu,_,hv⟩ := U15.transport_spec hq hp hd
  constructor <;> apply cx_inj <;> simp only [cx_mul,cx_star,he,cx_one]
  · exact hu
  · exact hv

private theorem move_at (Q P : Matrix ι ι ℝ) (hd : ‖cx P - cx Q‖ < 1) :
    ContinuousAt (move Q) P := by
  have h := (U15.differentiableAt_invSqrtOneSub
    ((U15.gap_sq hd).1.trans_lt (U15.gap_sq hd).2)).continuousAt
  have k : ContinuousAt (fun R => U15.invSqrtOneSub ((cx R - cx Q)^2)) P :=
    h.comp (f := fun R => (cx R - cx Q)^2) ((cx_cont.continuousAt.sub continuousAt_const).pow 2)
  have l : ContinuousAt (fun R => U15.linkOp (cx Q) (cx R)) P := by
    unfold U15.linkOp
    have := cx_cont (ι := ι)
    fun_prop
  exact re_cont.continuousAt.comp (l.mul k)
end ComplexMatrices

def pair (g z : Row n → ℝ) : Matrix (Row n) (Fin 2) ℝ := Matrix.of fun i => ![g i,z i]
def rest (g z : Row n → ℝ) := 1 - pair g z * (pair g z)ᵀ
def restAt (α β x : ℝ) := rest (gℝ fr α β x) (zℝ fr α β x)
def restStar := restAt fr 0 0 0

private theorem pair_gram {g z : Row n → ℝ} (hg : g ⬝ᵥ g = 1) (hz : z ⬝ᵥ z = 1)
    (ho : g ⬝ᵥ z = 0) : (pair g z)ᵀ * pair g z = 1 := by
  have h' := (dotProduct_comm z g).trans ho
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pair,Matrix.mul_apply,Matrix.one_apply] <;> assumption

private theorem rest_proj {g z : Row n → ℝ} (h : (pair g z)ᵀ * pair g z = 1) :
    Projection (cx (rest g z)) := by
  have e : (pair g z * (pair g z)ᵀ) * (pair g z * (pair g z)ᵀ) = pair g z * (pair g z)ᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pair g z)ᵀ, h, Matrix.one_mul]
  constructor
  · rw [← cx_mul, rest, sub_mul, one_mul, mul_sub, mul_one, e, sub_self, sub_zero]
  · rw [← cx_star, rest, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul,
      Matrix.transpose_transpose]

private theorem rest_cont : Continuous (fun p : (Row n → ℝ) × (Row n → ℝ) => rest p.1 p.2) := by
  have hp : Continuous (fun p : (Row n → ℝ) × (Row n → ℝ) => pair p.1 p.2) := by
    apply continuous_matrix
    intro i j
    fin_cases j <;> simp [pair] <;> fun_prop
  exact continuous_const.sub (hp.matrix_mul hp.matrix_transpose)

structure Small (fr : RealFrame m) (α β r : ℝ) : Prop where
  ha : 0 < α
  ha' : α < 1
  hb : 0 < β
  pos : ∀ x ∈ seg, 0 < energy fr α β x
  near : ∀ x ∈ seg, Real.sqrt ((zℝ fr α β x - zStar fr) ⬝ᵥ (zℝ fr α β x - zStar fr)) < 1/8
  gap : ∀ x ∈ seg, ‖cx (restAt fr α β x) - cx (restStar fr)‖ < 1/2
  coord : ∀ x ∈ seg, ∀ i, |zℝ fr α β x i - zStar fr i| < r
  gcoord : ∀ x ∈ seg, ∀ i, |gℝ fr α β x i - gℝ fr 0 0 0 i| < r

theorem threshold (hB : CondB fr) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ → Small fr α β r := by
  let G := fun p : Params => gℝ fr p.1.1 p.1.2 p.2
  let Z := fun p : Params => zℝ fr p.1.1 p.1.2 p.2
  let D := fun p => Z p - zStar fr
  let E := fun p : Params => energy fr p.1.1 p.1.2 p.2
  let H := fun p => cx (rest (G p) (Z p)) - cx (restStar fr)
  let S := {p : Params | 0 < E p ∧ Real.sqrt (D p ⬝ᵥ D p) < 1/8 ∧ ‖H p‖ < 1/2 ∧
    (∀ i, |Z p i - zStar fr i| < r) ∧ ∀ i, |G p i - gℝ fr 0 0 0 i| < r}
  have hS : {(0,0)} ×ˢ seg ⊆ interior S := by
    rintro ⟨p,x⟩ ⟨hp,_⟩
    change p = _ at hp
    subst p
    let o : Params := ((0,0),x)
    have hc : ContinuousAt G o := by
      apply continuousAt_pi.mpr
      intro i
      have hq : ContinuousAt (fun p : Params => qNormSq fr p.1.1 p.1.2 p.2) o := by
        simp only [qNormSq_formula, k, a, o]
        fun_prop (disch := norm_num)
      apply (hq.sqrt.inv₀ (by simp [o])).mul
      cases i using Fin.cases <;> simp only [vℝ, Fin.cons_zero, Fin.cons_succ, k, a, o] <;>
        fun_prop (disch := norm_num)
    have hu := u_cont fr (A := fun p : Params => p.1.1) (B := fun p => p.1.2)
      (X := fun p => p.2) (p := o) (continuousAt_pi.mp hc)
    have he : ContinuousAt E o := en_cont hu
    have ep : 0 < E o := energy_origin fr hB x
    have hz : ContinuousAt Z o := (he.sqrt.inv₀ (Real.sqrt_pos.mpr ep).ne').smul hu
    have hd : ContinuousAt D o := hz.sub continuousAt_const
    have hh : ContinuousAt H o :=
      (cx_cont.continuousAt.comp (rest_cont.continuousAt.comp (hc.prodMk_nhds hz))).sub continuousAt_const
    have zo : Z o = zStar fr := z_origin fr x
    have go : G o = gℝ fr 0 0 0 := by simp [G,o,g_origin]
    apply mem_interior_iff_mem_nhds.mpr
    change ∀ᶠ p in 𝓝 o, 0 < E p ∧ _ ∧ _ ∧ _ ∧ _
    refine (continuousAt_const.eventually_lt he ep).and <|
      ((en_cont hd).sqrt.eventually_lt continuousAt_const ?_).and <|
      (hh.norm.eventually_lt continuousAt_const ?_).and <|
      Filter.Eventually.and (Filter.eventually_all.mpr fun i =>
        ((continuousAt_pi.mp hz i).sub continuousAt_const).abs.eventually_lt continuousAt_const ?_)
        (Filter.eventually_all.mpr fun i =>
        ((continuousAt_pi.mp hc i).sub continuousAt_const).abs.eventually_lt continuousAt_const ?_)
    · norm_num [D,zo]
    · norm_num [H,zo,go,restStar,restAt,zStar]
    · simpa [zo] using hr
    · simpa [go] using hr
  obtain ⟨U,V,ho,_,hu,hv,huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc isOpen_interior hS
  obtain ⟨δ,hδ,hd⟩ := Metric.isOpen_iff.mp ho (0,0) (hu rfl)
  refine ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _, fun a b ha ha' hb hb' => ?_⟩
  have hm : (a,b) ∈ U := hd (by
    simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, abs_of_pos ha, abs_of_pos hb] using
      And.intro (lt_min_iff.mp ha').1 (lt_min_iff.mp hb').1)
  have k (x) (hx : x ∈ seg) : ((a,b),x) ∈ S :=
    interior_subset (huv (show ((a,b),x) ∈ U ×ˢ V from ⟨hm,hv hx⟩))
  exact ⟨ha,(lt_min_iff.mp ha').2,hb,fun x h => (k x h).1,fun x h => (k x h).2.1,
    fun x h => (k x h).2.2.1,fun x h => (k x h).2.2.2.1,fun x h => (k x h).2.2.2.2⟩

section Completion
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

private theorem complement (A : Matrix ι κ ℝ) (hA : Aᵀ * A = 1)
    (hc : Fintype.card ι = Fintype.card κ + Fintype.card τ) :
    ∃ B : Matrix ι τ ℝ, Bᵀ * B = 1 ∧ B * Bᵀ = 1 - A * Aᵀ := by
  classical
  let v : κ ⊕ τ → EuclideanSpace ℝ ι := Sum.elim
    (fun j => (WithLp.equiv 2 _).symm (A.col j)) (fun _ => 0)
  let s : Set (κ ⊕ τ) := Set.range Sum.inl
  have hv : Orthonormal ℝ (s.restrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨_,j,rfl⟩ ⟨_,k,rfl⟩
    simpa [EuclideanSpace.inner_eq_star_dotProduct, Set.restrict, v, Matrix.mul_apply,
      Matrix.one_apply, Matrix.col, dotProduct, eq_comm] using congrArg (fun T => T k j) hA
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq
    (by simp [hc])
  let T : Matrix ι (κ ⊕ τ) ℝ := Matrix.of fun i j => b j i
  have hT : Tᵀ * T = 1 := by
    ext i j
    simpa [EuclideanSpace.inner_eq_star_dotProduct, T, Matrix.mul_apply,Matrix.one_apply,
      dotProduct, eq_comm] using orthonormal_iff_ite.mp b.orthonormal j i
  have hU := (Matrix.mul_eq_one_comm_of_equiv
    (Fintype.equivOfCardEq (by simp [hc]))).mp hT
  let B := T.submatrix id Sum.inr
  refine ⟨B,?_,?_⟩
  · ext i j
    simpa [B, Matrix.mul_apply, Matrix.one_apply] using congrArg (fun X => X (.inr i) (.inr j)) hT
  · rw [eq_sub_iff_add_eq, add_comm]
    have e (i : ι) (j : κ) : T i (.inl j) = A i j := by
      simp [T,hb (.inl j) ⟨j,rfl⟩,v,Matrix.col]
    ext i j
    simpa only [Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Fintype.sum_sum_type,
      B, Matrix.submatrix_apply, id_eq,e] using congrArg (fun X => X i j) hU
end Completion

open Matrix (fromRows fromCols fromBlocks)
variable {r : ℝ}

def L0ℝ (α : ℝ) := Classical.epsilon fun B : Matrix (Row n) (Fin (n-3)) ℝ =>
  Bᵀ * B = 1 ∧ B * Bᵀ = 1 - projF fr α
def E₀ := Classical.epsilon fun B : Matrix (Row n) (Fin (n-1)) ℝ =>
  Bᵀ * B = 1 ∧ B * Bᵀ = restStar fr

theorem L_spec (ha : 0 < α) (ha' : α < 1) :
    (L0ℝ fr α)ᵀ * L0ℝ fr α = 1 ∧ L0ℝ fr α * (L0ℝ fr α)ᵀ = 1 - projF fr α := by
  have hn := four_le fr
  exact Classical.epsilon_spec (complement _ (Fstar_real_gram fr ha ha')
    (τ := Fin (n-3)) (by simp [L14.Row]; omega))

private theorem gStar_unit : gℝ fr 0 0 0 ⬝ᵥ gℝ fr 0 0 0 = 1 := by
  simpa [g_origin,dotProduct,Fin.sum_univ_succ,sq] using fr.unit

private theorem pairStar (hB : CondB fr) :
    (pair (gℝ fr 0 0 0) (zStar fr))ᵀ * pair (gℝ fr 0 0 0) (zStar fr) = 1 :=
  pair_gram (gStar_unit fr) (zStar_unit fr hB) (z_orth fr 0 0 0).2.2

private theorem E_spec (hB : CondB fr) : (E₀ fr)ᵀ * E₀ fr = 1 ∧ E₀ fr * (E₀ fr)ᵀ = restStar fr := by
  have hn := four_le fr
  exact Classical.epsilon_spec (complement _ (pairStar fr hB)
    (τ := Fin (n-1)) (by simp [L14.Row]; omega))

def lastCol : Fin n := ⟨n-1, by have := four_le fr; omega⟩
def col1 {ι : Type} (v : ι → ℝ) : Matrix ι (Fin 1) ℝ := Matrix.of fun i _ => v i
def jℝ := col1 (Pi.single (lastCol fr) 1)

private def appendLast {k : ℕ} {ι : Type} (A : Matrix ι (Fin (k-1)) ℝ) (z : ι → ℝ) :
    Matrix ι (Fin k) ℝ := by
  cases k with
  | zero => exact 0
  | succ k => exact Matrix.of fun i => Fin.lastCases (z i) (A i)

private theorem append_spec {k : ℕ} {ι : Type} (A : Matrix ι (Fin (k-1)) ℝ) (z : ι → ℝ)
    (j : Fin k) (hj : j.val = k - 1) :
    (appendLast A z).col j = z ∧
    appendLast A z * (appendLast A z)ᵀ = A * Aᵀ + col1 z * (col1 z)ᵀ := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    have e : j = Fin.last k := Fin.ext hj
    subst j
    constructor
    · funext i; simp [appendLast, Matrix.col]
    · ext i l
      rw [Matrix.mul_apply,Fin.sum_univ_castSucc]
      simp [appendLast,Matrix.mul_apply,col1]

private theorem append_cont {k : ℕ} {ι : Type} :
    Continuous (fun p : Matrix ι (Fin (k-1)) ℝ × (ι → ℝ) => appendLast (k := k) p.1 p.2) := by
  cases k with
  | zero => exact continuous_const
  | succ k =>
    apply continuous_matrix
    intro i j
    cases j using Fin.lastCases
    · simpa [appendLast] using (continuous_apply i).comp
        (continuous_snd (X := Matrix ι (Fin k) ℝ) (Y := ι → ℝ))
    · simpa [appendLast] using
        (continuous_fst (X := Matrix ι (Fin k) ℝ) (Y := ι → ℝ)).matrix_elem i _

def M0ℝ (α β x : ℝ) : Matrix (Row n) (Fin n) ℝ :=
  appendLast (k := n) (move (restStar fr) (restAt fr α β x) * E₀ fr) (zℝ fr α β x)

theorem M_last (α β x : ℝ) : (M0ℝ fr α β x).col (lastCol fr) = zℝ fr α β x :=
  (append_spec _ _ (lastCol fr) rfl).1

theorem M_cont (h : Small fr α β r) : ContinuousOn (M0ℝ fr α β) seg := by
  have hg : Continuous (gℝ fr α β) := continuous_pi fun i => continuous_g fr h.hb i
  have hz := z_cont fr h.hb h.pos
  have ht := (rest_cont (n := n)).comp_continuousOn (hg.continuousOn.prodMk hz)
  have hu : ContinuousOn (fun x => move (restStar fr) (restAt fr α β x)) seg := by
    intro t ht'
    have e := move_at (restStar fr) (restAt fr α β t) ((h.gap t ht').trans (by norm_num))
    exact e.comp_continuousWithinAt (f := restAt fr α β) (ht t ht')
  have hm := (show Continuous (fun A : Matrix (Row n) (Row n) ℝ => A * E₀ fr) from
      continuous_id.matrix_mul continuous_const).comp_continuousOn hu
  have k := (append_cont (k := n) (ι := Row n)).comp_continuousOn (hm.prodMk hz)
  exact k

theorem M_spec (hB : CondB fr) (h : Small fr α β r) (hx : x ∈ seg) :
    let A := M0ℝ fr α β x
    let g := col1 (gℝ fr α β x)
    Aᵀ * A = 1 ∧ A * Aᵀ = 1 - g * gᵀ ∧ gᵀ * A = 0 := by
  let g := gℝ fr α β x
  let z := zℝ fr α β x
  let A := M0ℝ fr α β x
  have hp := pair_gram (g_real_unit fr h.hb x) (z_unit fr (h.pos x hx)) (z_orth fr α β x).2.2
  have hu := (move_spec (rest_proj (pairStar fr hB)) (rest_proj hp)
    ((h.gap x hx).trans (by norm_num))).2
  have hm : A * Aᵀ = 1 - col1 g * (col1 g)ᵀ := by
    have e : pair g z * (pair g z)ᵀ = col1 g * (col1 g)ᵀ + col1 z * (col1 z)ᵀ := by
      ext i j; simp [Matrix.mul_apply,Fin.sum_univ_two,pair,col1]
    let U := move (restStar fr) (restAt fr α β x)
    have he : (U * E₀ fr) * (U * E₀ fr)ᵀ = rest g z := by
      rw [Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc U, (E_spec fr hB).2]
      exact hu
    unfold A M0ℝ
    rw [(append_spec (U * E₀ fr) z (lastCol fr) rfl).2, he, rest, e]
    abel
  have ht : fromCols A (col1 g) * (fromCols A (col1 g))ᵀ = 1 := by
    rw [Matrix.transpose_fromCols,Matrix.fromCols_mul_fromRows, hm,sub_add_cancel]
  have hv := (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (show Fintype.card (Row n) = Fintype.card (Fin n ⊕ Fin 1) by simp [L14.Row]))).mp ht
  rw [Matrix.transpose_fromCols,Matrix.fromRows_mul_fromCols] at hv
  refine ⟨?_,hm,?_⟩
  · ext i j
    simpa [Matrix.one_apply] using congrArg (fun T => T (.inl i) (.inl j)) hv
  · ext i j
    simpa [Matrix.one_apply] using congrArg (fun T => T (.inr i) (.inl j)) hv

abbrev Out (n : ℕ) := Fin (n-3) ⊕ Fin 2
def Qbℝ (m : DiagModel n) : Matrix (Row n) (Fin 2) ℝ :=
  Matrix.of fun i => ![(Pi.single (0 : Row n) 1 : Row n → ℝ) i, bℝ m i]
def W0ℝ (α β x : ℝ) : Matrix (Out n) (Fin n) ℝ :=
  fromRows ((L0ℝ fr α)ᵀ * D_x m x * M0ℝ fr α β x) ((Qbℝ m)ᵀ * M0ℝ fr α β x)
def Gℝ (α β x : ℝ) := W0ℝ fr α β x * (W0ℝ fr α β x)ᵀ
def invGℝ (α β x : ℝ) := (Gℝ fr α β x)⁻¹

include fr in
theorem card_out : Fintype.card (Out n) = n-1 := by
  have := four_le fr
  simp [Out]; omega

private theorem Q_read (u : Row n → ℝ) :
    (Qbℝ m)ᵀ *ᵥ u = 0 ↔ u 0 = 0 ∧ bℝ m ⬝ᵥ u = 0 := by
  have a : ((Qbℝ m)ᵀ *ᵥ u) 0 = u 0 := by
    change Pi.single (0 : Row n) (1 : ℝ) ⬝ᵥ u = _
    simp
  have b : ((Qbℝ m)ᵀ *ᵥ u) 1 = bℝ m ⬝ᵥ u := rfl
  rw [← b, ← a]
  exact ⟨fun h => ⟨congrFun h 0,congrFun h 1⟩,fun h => by
    funext i; fin_cases i; exact h.1; exact h.2⟩

private theorem W_zero_iff (α β x : ℝ) (v : Fin n → ℝ) :
    W0ℝ fr α β x *ᵥ v = 0 ↔
    let u := M0ℝ fr α β x *ᵥ v
    (L0ℝ fr α)ᵀ *ᵥ D_x m x *ᵥ u = 0 ∧ u 0 = 0 ∧ bℝ m ⬝ᵥ u = 0 := by
  dsimp only
  rw [← Q_read, W0ℝ, Matrix.fromRows_mulVec]
  simp only [← mulVec_mulVec]
  exact ⟨fun h => ⟨funext fun i => congrFun h (.inl i), funext fun i => congrFun h (.inr i)⟩,
    fun h => by funext i; cases i <;> simp only [Sum.elim_inl,Sum.elim_inr,h.1,h.2,Pi.zero_apply]⟩

theorem W_last (ha : 0 < α) (ha' : α < 1) (β x : ℝ) :
    W0ℝ fr α β x *ᵥ Pi.single (lastCol fr) 1 = 0 := by
  rw [W_zero_iff, Matrix.mulVec_single_one]
  have e : (M0ℝ fr α β x)ᵀ (lastCol fr) = zℝ fr α β x := M_last fr α β x
  rw [e]
  refine ⟨?_, (z_orth fr α β x).1, (z_orth fr α β x).2.1⟩
  have hp := z_exit fr ha ha' β x
  rw [← (L_spec fr ha ha').2, ← mulVec_mulVec] at hp
  simpa only [mulVec_mulVec _ _ (L0ℝ fr α), (L_spec fr ha ha').1, Matrix.one_mulVec,
    Matrix.mulVec_zero] using congrArg (fun v => (L0ℝ fr α)ᵀ *ᵥ v) hp

theorem W_kernel (hB : CondB fr) (h : Small fr α β r) (hx : x ∈ seg) (v : Fin n → ℝ) :
    W0ℝ fr α β x *ᵥ v = 0 ↔ ∃ t : ℝ, v = t • (Pi.single (lastCol fr) 1 : Fin n → ℝ) := by
  constructor
  · intro hv
    obtain ⟨hp,hq,hb⟩ := (W_zero_iff fr α β x v).mp hv
    have hm := M_spec fr hB h hx
    have hg : gℝ fr α β x ⬝ᵥ (M0ℝ fr α β x *ᵥ v) = 0 := by
      change ((col1 (gℝ fr α β x))ᵀ *ᵥ M0ℝ fr α β x *ᵥ v) 0 = 0
      rw [mulVec_mulVec,hm.2.2,Matrix.zero_mulVec]; rfl
    obtain ⟨t,ht⟩ := real_kernel fr h.ha (h.pos x hx) _ (by
      rw [← (L_spec fr h.ha h.ha').2, ← mulVec_mulVec,hp,Matrix.mulVec_zero]) hq hb hg
    have e : zℝ fr α β x = M0ℝ fr α β x *ᵥ Pi.single (lastCol fr) 1 := by
      rw [Matrix.mulVec_single_one]; exact (M_last fr α β x).symm
    rw [e, ← Matrix.mulVec_smul] at ht
    exact ⟨t, by simpa only [mulVec_mulVec,hm.1,Matrix.one_mulVec] using congrArg (fun y => (M0ℝ fr α β x)ᵀ *ᵥ y) ht⟩
  · rintro ⟨t,rfl⟩
    rw [Matrix.mulVec_smul,W_last fr h.ha h.ha',smul_zero]

theorem full_row (hB : CondB fr) (h : Small fr α β r) (hx : x ∈ seg)
    (u : Out n → ℝ) (hu : u ≠ 0) : (W0ℝ fr α β x)ᵀ *ᵥ u ≠ 0 := by
  let T := fromRows (W0ℝ fr α β x) (jℝ fr)ᵀ
  have hk (v) (hv : T *ᵥ v = 0) : v = 0 := by
    unfold T at hv
    rw [Matrix.fromRows_mulVec] at hv
    obtain ⟨t,ht⟩ := (W_kernel fr hB h hx v).mp (funext fun i => congrFun hv (.inl i))
    have he : Pi.single (lastCol fr) (1:ℝ) ⬝ᵥ v = 0 := congrFun hv (.inr 0)
    simp [ht] at he
    rw [ht,he,zero_smul]
  have hi : Function.Injective T.mulVecLin := by
    intro v w e
    exact sub_eq_zero.mp (hk _ (by rw [Matrix.mulVec_sub]; exact sub_eq_zero.mpr e))
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    simp [card_out fr]; have := four_le fr; omega)).mp hi
  obtain ⟨v,hv⟩ := hs (Sum.elim u 0)
  change T *ᵥ v = _ at hv
  unfold T at hv
  rw [Matrix.fromRows_mulVec] at hv
  have e : W0ℝ fr α β x *ᵥ v = u := funext fun i => congrFun hv (.inl i)
  intro he
  apply hu
  apply dotProduct_self_eq_zero.mp
  calc
    _ = u ⬝ᵥ (W0ℝ fr α β x *ᵥ v) := by rw [e]
    _ = 0 := by rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, he, zero_dotProduct]

theorem Wj_zero (ha : 0 < α) (ha' : α < 1) (β x : ℝ) :
    W0ℝ fr α β x * jℝ fr = 0 := by
  ext i j; exact congrFun (W_last fr ha ha' β x) i

theorem Mj_eq (α β x : ℝ) : M0ℝ fr α β x * jℝ fr = col1 (zℝ fr α β x) := by
  ext i j
  change (M0ℝ fr α β x *ᵥ Pi.single (lastCol fr) 1) i = _
  rw [Matrix.mulVec_single_one]; exact congrFun (M_last fr α β x) i

private theorem gram_sym (α β x : ℝ) : (Gℝ fr α β x)ᵀ = Gℝ fr α β x := by
  rw [Gℝ,Matrix.transpose_mul,Matrix.transpose_transpose]

theorem gram_pos (hB : CondB fr) (h : Small fr α β r) (hx : x ∈ seg) :
    (Gℝ fr α β x).PosDef := by
  refine ⟨by rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,gram_sym], ?_⟩
  intro u hu
  rw [star_trivial, Gℝ, ← mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  exact dot_pos (full_row fr hB h hx u hu)

theorem inv_spec (hB : CondB fr) (h : Small fr α β r) (hx : x ∈ seg) :
    Gℝ fr α β x * invGℝ fr α β x = 1 ∧ invGℝ fr α β x * Gℝ fr α β x = 1 ∧
    (invGℝ fr α β x)ᵀ = invGℝ fr α β x := by
  have k := isUnit_iff_ne_zero.mpr (gram_pos fr hB h hx).det_pos.ne'
  exact ⟨Matrix.mul_nonsing_inv _ k, Matrix.nonsing_inv_mul _ k, by
    rw [invGℝ,Matrix.transpose_nonsing_inv,gram_sym]⟩

theorem kernel_projection (hB : CondB fr) (h : Small fr α β r) (hx : x ∈ seg) :
    1 - (W0ℝ fr α β x)ᵀ * invGℝ fr α β x * W0ℝ fr α β x = jℝ fr * (jℝ fr)ᵀ := by
  let W := W0ℝ fr α β x
  let j := jℝ fr
  have hj : jᵀ * j = 1 := by
    ext i k
    fin_cases i; fin_cases k
    change (Pi.single (lastCol fr) 1 : Fin n → ℝ) ⬝ᵥ Pi.single (lastCol fr) (1:ℝ) = _
    simp
  have hz : W * j = 0 := Wj_zero fr h.ha h.ha' β x
  have ht : jᵀ * Wᵀ = 0 := by rw [← Matrix.transpose_mul,hz,Matrix.transpose_zero]
  let e : Fin n ≃ Out n ⊕ Fin 1 := Fintype.equivOfCardEq (by
    have := four_le fr
    rw [Fintype.card_sum,card_out fr,Fintype.card_fin,Fintype.card_fin]; omega)
  have a : fromRows W jᵀ * fromCols (Wᵀ * invGℝ fr α β x) j = 1 := by
    rw [Matrix.fromRows_mul_fromCols,← Matrix.mul_assoc,← Matrix.mul_assoc,
      ht,Matrix.zero_mul,hz,hj,show W * Wᵀ * invGℝ fr α β x = 1 from (inv_spec fr hB h hx).1,
      Matrix.fromBlocks_one]
  have b := (Matrix.fromCols_mul_fromRows_eq_one_comm e _ _ _ _).mpr a
  rw [Matrix.fromCols_mul_fromRows] at b
  exact sub_eq_iff_eq_add.mpr (by rw [add_comm]; exact b.symm)

section Cont
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
  {A : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ τ ℝ}
private theorem cmul (ha : ContinuousOn A seg) (hb : ContinuousOn B seg) :
    ContinuousOn (fun x => A x * B x) seg :=
  continuousOn_iff_continuous_restrict.mpr
    ((continuousOn_iff_continuous_restrict.mp ha).matrix_mul
      (continuousOn_iff_continuous_restrict.mp hb))
private theorem ctrans (ha : ContinuousOn A seg) :
    ContinuousOn (fun x => (A x)ᵀ) seg :=
  continuousOn_iff_continuous_restrict.mpr (continuousOn_iff_continuous_restrict.mp ha).matrix_transpose
private theorem centry (ha : ContinuousOn A seg) (i : ι) (j : κ) :
    ContinuousOn (fun x => A x i j) seg :=
  continuousOn_iff_continuous_restrict.mpr ((continuousOn_iff_continuous_restrict.mp ha).matrix_elem i j)
private theorem cmat (ha : ∀ i j, ContinuousOn (fun x => A x i j) seg) : ContinuousOn A seg :=
  continuousOn_iff_continuous_restrict.mpr (continuous_matrix fun i j =>
    continuousOn_iff_continuous_restrict.mp (ha i j))
end Cont

private theorem D_cont (m : DiagModel n) : ContinuousOn (D_x m) seg := by
  apply Continuous.continuousOn
  apply continuous_matrix
  intro i j
  by_cases h : i = j
  · subst j
    cases i using Fin.cases <;> simp [D_x] <;> fun_prop
  · simp [D_x,Matrix.diagonal_apply,h]; exact continuous_const

theorem W_cont (h : Small fr α β r) : ContinuousOn (W0ℝ fr α β) seg := by
  apply cmat
  rintro (i|i) j
  · exact centry (cmul (cmul (continuousOn_const (c := (L0ℝ fr α)ᵀ)) (D_cont m))
      (M_cont fr h)) i j
  · exact centry (cmul (continuousOn_const (c := (Qbℝ m)ᵀ)) (M_cont fr h)) i j

theorem G_cont (h : Small fr α β r) : ContinuousOn (Gℝ fr α β) seg :=
  cmul (W_cont fr h) (ctrans (W_cont fr h))

theorem inv_cont (hB : CondB fr) (h : Small fr α β r) : ContinuousOn (invGℝ fr α β) seg := by
  intro x hx
  exact (continuousAt_matrix_inv (Gℝ fr α β x) (by
    simp_rw [funext (Ring.inverse_eq_inv (G₀ := ℝ))]
    exact continuousAt_inv₀ (gram_pos fr hB h hx).det_pos.ne')).comp_continuousWithinAt
      (G_cont fr h x hx)

/-- On the real unit sphere we minimize and maximize the same quadratic form. -/
structure Bounds {ι : Type} [Fintype ι] (G : ℝ → Matrix ι ι ℝ) (c C : ℝ) : Prop where
  pos : 0 < c
  le : c ≤ C
  symm : ∀ x ∈ seg, (G x)ᵀ = G x
  quad : ∀ x ∈ seg, ∀ u : ι → ℝ,
    c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (G x *ᵥ u) ∧ u ⬝ᵥ (G x *ᵥ u) ≤ C * (u ⬝ᵥ u)

section Bounds
variable {ι : Type} [Fintype ι] [DecidableEq ι] {G : ℝ → Matrix ι ι ℝ} {c C : ℝ}

private theorem compact_bounds (i : ι) (hc : ContinuousOn G seg)
    (hp : ∀ x ∈ seg, (G x).PosDef) : ∃ c C, Bounds G c C := by
  let S := {u : ι → ℝ | u ⬝ᵥ u = 1}
  have hs : IsCompact S := by
    have hk := isCompact_Icc (a := fun _ : ι => (-1:ℝ)) (b := fun _ => (1:ℝ))
    apply hk.of_isClosed_subset (isClosed_eq (by unfold dotProduct; fun_prop) continuous_const)
    intro u hu
    change u ⬝ᵥ u = 1 at hu
    have h (j : ι) : u j * u j ≤ 1 := by
      rw [← hu]
      exact Finset.single_le_sum (f := fun k => u k * u k)
        (fun k _ => mul_self_nonneg _) (Finset.mem_univ j)
    exact ⟨fun j => by change -1 ≤ u j; nlinarith [h j],fun j => by change u j ≤ 1; nlinarith [h j]⟩
  have hn : (seg ×ˢ S).Nonempty :=
    ⟨(0,Pi.single i 1), ⟨le_rfl,zero_le_one⟩, by change (Pi.single i 1 : ι → ℝ) ⬝ᵥ Pi.single i 1 = 1; simp⟩
  let f := fun p : ℝ × (ι → ℝ) => p.2 ⬝ᵥ (G p.1 *ᵥ p.2)
  have hf : ContinuousOn f (seg ×ˢ S) := by
    have h₁ : Continuous (fun p : Matrix ι ι ℝ × (ι → ℝ) => p.2 ⬝ᵥ (p.1 *ᵥ p.2)) := by
      unfold Matrix.mulVec dotProduct
      have hm := continuous_fst (X := Matrix ι ι ℝ) (Y := ι → ℝ)
      have := hm.matrix_elem
      fun_prop
    exact h₁.comp_continuousOn ((hc.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
      continuous_snd.continuousOn)
  obtain ⟨p,hp',hmin⟩ := (isCompact_Icc.prod hs).exists_isMinOn hn hf
  obtain ⟨q,hq,hmax⟩ := (isCompact_Icc.prod hs).exists_isMaxOn hn hf
  refine ⟨f p, f q, ?_, hmin hq, fun x hx => ?_, ?_⟩
  · have hne : p.2 ≠ 0 := by
      have e : p.2 ⬝ᵥ p.2 = 1 := hp'.2
      intro h; simp [h] at e
    simpa only [star_trivial] using (hp _ hp'.1).2 _ hne
  · simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using (hp x hx).1
  intro x hx u
  by_cases h : u = 0
  · simp [h]
  have hu := dot_pos h
  let a := (Real.sqrt (u ⬝ᵥ u))⁻¹
  have ea : a * a = (u ⬝ᵥ u)⁻¹ := by unfold a; rw [← mul_inv,← sq,Real.sq_sqrt hu.le]
  have hv : (x,a • u) ∈ seg ×ˢ S := by
    refine ⟨hx,?_⟩
    change a • u ⬝ᵥ (a • u) = 1
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,ea,inv_mul_cancel₀ hu.ne']
  have ef : f (x,a • u) = (u ⬝ᵥ (G x *ᵥ u)) / (u ⬝ᵥ u) := by
    simp only [f,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      ← mul_assoc,ea,div_eq_inv_mul]
  exact ⟨(le_div_iff₀ hu).mp ((hmin hv).trans_eq ef),
    (div_le_iff₀ hu).mp (ef.symm.trans_le (hmax hv))⟩

private theorem lower_psd (b : Bounds G c C) (hx : x ∈ seg) :
    (G x - c • (1 : Matrix ι ι ℝ)).PosSemidef := by
  constructor
  · simp [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,b.symm x hx]
  intro u
  rw [star_trivial, Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg]
  exact (b.quad x hx u).1

private theorem upper_psd (b : Bounds G c C) (hx : x ∈ seg) :
    (C • (1 : Matrix ι ι ℝ) - G x).PosSemidef := by
  constructor
  · simp [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial,b.symm x hx]
  intro u
  rw [star_trivial, Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,smul_eq_mul,sub_nonneg]
  exact (b.quad x hx u).2

open scoped ComplexOrder in
private theorem cx_psd {A : Matrix ι ι ℝ} (h : A.PosSemidef) : (cx A).PosSemidef := by
  obtain ⟨T,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp h
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,cx_mul,cx_star,Matrix.star_eq_conjTranspose]
  exact Matrix.posSemidef_iff_eq_transpose_mul_self.mpr ⟨_,rfl⟩

open scoped ComplexOrder in
theorem Bounds.complex (b : Bounds G c C) (hx : x ∈ seg) (u : ι → ℂ) :
    (c : ℂ) * (star u ⬝ᵥ u) ≤ star u ⬝ᵥ (cx (G x) *ᵥ u) ∧
    star u ⬝ᵥ (cx (G x) *ᵥ u) ≤ (C : ℂ) * (star u ⬝ᵥ u) := by
  have a := (cx_psd (lower_psd b hx)).2 u
  have d := (cx_psd (upper_psd b hx)).2 u
  simp only [cx_sub,cx_smul,cx_one,Matrix.sub_mulVec,Matrix.smul_mulVec_assoc,Matrix.one_mulVec,
    dotProduct_sub,dotProduct_smul,Complex.real_smul,sub_nonneg] at a d
  exact ⟨a,d⟩

attribute [local instance] matCStar
local instance matOrd : PartialOrder (Matrix ι ι ℂ) := CStarAlgebra.spectralOrder _
local instance matStarOrd : StarOrderedRing (Matrix ι ι ℂ) := CStarAlgebra.spectralOrderedRing _

private theorem cx_nonneg {A : Matrix ι ι ℝ} (h : A.PosSemidef) : 0 ≤ cx A := by
  obtain ⟨T,rfl⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp h
  rw [Matrix.conjTranspose_eq_transpose_of_trivial,cx_mul,cx_star]
  exact star_mul_self_nonneg _

private def slack (G : ℝ → Matrix ι ι ℝ) (c : ℝ) (x : ℝ) := G x - (c/2) • (1 : Matrix ι ι ℝ)
def sqrtSlackℝ (G : ℝ → Matrix ι ι ℝ) (c C x : ℝ) :=
  realPart (U15.invSqrt (2*C) (cx (slack G c x))) * slack G c x

private theorem disk_bounds (b : Bounds G c C) (hx : x ∈ seg) :
    (c/2) • (1 : Matrix ι ι ℂ) ≤ cx (slack G c x) ∧
    cx (slack G c x) ≤ C • (1 : Matrix ι ι ℂ) := by
  have lo := cx_nonneg (lower_psd b hx)
  have hi := cx_nonneg (upper_psd b hx)
  rw [cx_sub,cx_smul,cx_one,sub_nonneg] at lo hi
  rw [slack,cx_sub,cx_smul,cx_one]
  exact ⟨le_sub_iff_add_le.mpr (by rw [← add_smul,add_halves]; exact lo),
    (sub_le_self _ (smul_nonneg (half_pos b.pos).le zero_le_one)).trans hi⟩

theorem sqrt_spec (b : Bounds G c C) (hx : x ∈ seg) :
    let S := sqrtSlackℝ G c C x
    Sᵀ = S ∧ Sᵀ * S = G x - (c/2) • (1 : Matrix ι ι ℝ) := by
  let A := slack G c x
  obtain ⟨lo,hi⟩ := disk_bounds b hx
  obtain ⟨hs,hm,he,_,_⟩ := U15.invSqrt_spec (half_pos b.pos) lo hi
  have hA : star (cx A) = cx A := by
    rw [← cx_star]; simp [A,slack,b.symm x hx]
  have eq : cx (sqrtSlackℝ G c C x) = U15.invSqrt (2*C) (cx A) * cx A := by
    obtain ⟨B,hB⟩ := series_real (1 - (2*C)⁻¹ • A)
    rw [cx_sub,cx_one,cx_smul] at hB
    have e : U15.invSqrt (2*C) (cx A) = cx ((Real.sqrt (2*C))⁻¹ • B) := by
      rw [cx_smul,hB]; rfl
    change cx (realPart (U15.invSqrt (2*C) (cx A)) * A) = _
    rw [e,re_cx,cx_mul]
  have hS : (sqrtSlackℝ G c C x)ᵀ = sqrtSlackℝ G c C x := by
    apply cx_inj
    rw [cx_star, eq, star_mul, hA, hs, hm]
  refine ⟨hS,?_⟩
  rw [hS]
  apply cx_inj
  rw [cx_mul,eq, Matrix.mul_assoc,← Matrix.mul_assoc (cx A),← hm,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,he,one_mul]
  rfl

theorem sqrt_cont (b : Bounds G c C) (hg : ContinuousOn G seg) :
    ContinuousOn (sqrtSlackℝ G c C) seg := by
  have ha : ContinuousOn (slack G c) seg := hg.sub continuousOn_const
  apply cmul _ ha
  apply re_cont.comp_continuousOn
  intro x hx
  obtain ⟨lo,hi⟩ := disk_bounds b hx
  have hd := (U15.invSqrt_spec (half_pos b.pos) lo hi).2.2.2.2.continuousAt
  exact hd.comp_continuousWithinAt (f := fun t => cx (slack G c t))
    ((cx_cont.comp_continuousOn ha) x hx)
end Bounds

theorem uniform_bounds (hB : CondB fr) (h : Small fr α β r) :
    ∃ c C, Bounds (Gℝ fr α β) c C :=
  compact_bounds (.inr 0) (G_cont fr h) (fun _ hx => gram_pos fr hB h hx)

/-! Continuous functional calculus with the corner unit. All identities need
only hold on the closed interval containing the spectrum. -/
variable {M : Type u} [CStarAlgebra M] (L : LocalModel m M)
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {s h : M}

section Eval
variable {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ]

def ev (s : M) (A : ℝ → Matrix ι κ ℝ) : Matrix ι κ M :=
  Matrix.of fun i j => cornerFC L.e s (fun t => A t i j)
def unitE (ι : Type) [DecidableEq ι] : Matrix ι ι M := diagonal fun _ => L.e

variable {L} {A A' : ℝ → Matrix ι κ ℝ} {B : ℝ → Matrix κ τ ℝ}
private theorem ev_eq (hs : L.Input s h) (e : ∀ t ∈ seg, A t = A' t) :
    ev L s A = ev L s A' := by
  ext i j
  simp only [ev, Matrix.of_apply, cornerFC]
  rw [cfc_congr (show (spectrum ℝ s).EqOn (fun t => A t i j) (fun t => A' t i j)
    from fun t ht => congrArg (fun T => T i j) (e t (spectrum_unit hs ht)))]

private theorem ev_mem (hs : L.Input s h) (A : ℝ → Matrix ι κ ℝ) (i : ι) (j : κ) :
    InCorner L.e (ev L s A i j) := cornerFC_mem L.he hs.s_corner _

private theorem ev_star (hs : L.Input s h) (A : ℝ → Matrix ι κ ℝ) :
    (ev L s A)ᴴ = ev L s (fun t => (A t)ᵀ) := by
  ext i j
  exact cornerFC_star L.he hs.s_corner _

private theorem ev_mul (hs : L.Input s h) (ha : ContinuousOn A seg) (hb : ContinuousOn B seg) :
    ev L s A * ev L s B = ev L s (fun t => A t * B t) := by
  ext i j
  let f := fun k t => A t i k * B t k j
  have hf (k) : ContinuousOn (f k) (spectrum ℝ s) :=
    ((centry ha i k).mul (centry hb k j)).mono (spectrum_unit hs)
  have he : (fun t => ∑ k, f k t) = ∑ k, f k := by funext; simp [Finset.sum_apply]
  rw [Matrix.mul_apply]
  change _ = cornerFC L.e s (fun t => ∑ k, f k t)
  rw [he,cornerFC,cfc_sum f s _ (fun k _ => hf k),Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  exact cornerFC_mul L.he hs.s_corner ((centry ha i k).mono (spectrum_unit hs))
    ((centry hb k j).mono (spectrum_unit hs))

private theorem ev_const (hs : L.Input s h) (A : Matrix ι κ ℝ) :
    ev L s (fun _ => A) = A.map (· • L.e) := by
  ext i j; exact cornerFC_const _ hs.s_sa _

private theorem ev_zero (hs : L.Input s h) :
    ev L s (fun _ => (0 : Matrix ι κ ℝ)) = 0 := by
  rw [ev_const hs]; ext; simp

private theorem ev_one [DecidableEq ι] (hs : L.Input s h) :
    ev L s (fun _ => (1 : Matrix ι ι ℝ)) = unitE L ι := by
  rw [ev_const hs]
  ext i j
  by_cases e : i = j <;> simp [unitE, Matrix.one_apply,Matrix.diagonal_apply,e]

private theorem ev_scale [DecidableEq ι] (hs : L.Input s h) (a : ℝ) :
    ev L s (fun _ => a • (1 : Matrix ι ι ℝ)) = a • unitE L ι := by
  rw [ev_const hs]; ext i j
  by_cases e : i = j <;> simp [unitE, Matrix.one_apply,Matrix.diagonal_apply,e]

private theorem ev_sub (hs : L.Input s h) (ha : ContinuousOn A seg) (hb : ContinuousOn A' seg) :
    ev L s A - ev L s A' = ev L s (fun t => A t - A' t) := by
  ext i j
  simp only [Matrix.sub_apply,ev,Matrix.of_apply,cornerFC,← sub_mul]
  rw [cfc_sub _ _ _ ((centry ha i j).mono (spectrum_unit hs)) ((centry hb i j).mono (spectrum_unit hs))]

private theorem ev_rows (L : LocalModel m M) (s : M) (A : ℝ → Matrix ι κ ℝ)
    (B : ℝ → Matrix τ κ ℝ) :
    fromRows (ev L s A) (ev L s B) = ev L s (fun t => fromRows (A t) (B t)) := by
  ext (i|i) j <;> rfl

private theorem ev_gram (hs : L.Input s h) (ha : ContinuousOn A seg) [DecidableEq κ]
    (hg : ∀ x ∈ seg, (A x)ᵀ * A x = 1) :
    (ev L s A)ᴴ * ev L s A = unitE L κ := by
  rw [ev_star hs,ev_mul hs (ctrans ha) ha,← ev_one hs]
  exact ev_eq hs hg

private theorem ev_range (hs : L.Input s h) (ha : ContinuousOn A seg)
    {D : ℝ → Matrix ι τ ℝ} (hd : ContinuousOn D seg) [DecidableEq ι]
    (hg : ∀ x ∈ seg, A x * (A x)ᵀ = 1 - D x * (D x)ᵀ) :
    ev L s A * (ev L s A)ᴴ = unitE L ι - ev L s D * (ev L s D)ᴴ := by
  rw [ev_star hs,ev_star hs,ev_mul hs ha (ctrans ha),ev_mul hs hd (ctrans hd),
    ← ev_one hs,ev_sub hs continuousOn_const (cmul hd (ctrans hd))]
  exact ev_eq hs hg

private theorem norm_corner (hs : L.Input s h) (f : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (hf : ∀ x ∈ seg, |f x| ≤ a) : ‖cornerFC L.e s f‖ ≤ a := by
  have he : ‖L.e‖ ≤ 1 := by
    have e := CStarRing.norm_star_mul_self (x := L.e)
    rw [L.he.sa,L.he.sq] at e
    nlinarith
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) he).trans
    (norm_cfc_le ha fun x hx => by rw [Real.norm_eq_abs]; exact hf x (spectrum_unit hs hx)))

private theorem uniform_ev (ha : ContinuousOn A seg) :
    ∃ C : ℝ, 0 < C ∧ ∀ {B : Type u} [CStarAlgebra B] (K : LocalModel m B) (s h : B),
      K.Input s h → opNorm (ev K s A) ≤ C := by
  have ex (i : ι) (j : κ) : ∃ a : ℝ, 0 ≤ a ∧ ∀ x ∈ seg, |A x i j| ≤ a := by
    obtain ⟨x,hx,hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.mpr zero_le_one) (centry ha i j).abs
    exact ⟨_,abs_nonneg (A x i j),fun _ hy => hmax hy⟩
  choose a h₁ h₂ using ex
  refine ⟨(∑ j, ∑ i, a i j) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => h₁ i j) one_pos,
    @fun B _ K s h hs => ?_⟩
  refine (opNorm_le_sum _).trans (le_add_of_le_of_nonneg ?_ zero_le_one)
  exact Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ =>
    norm_corner hs _ (h₁ i j) (h₂ i j)
end Eval

def L₀ (α : ℝ) : Cols n (n-3) M := fromRows ((L0ℝ fr α).map (· • L.e)) 0
def M₀ (α β : ℝ) (s : M) : Cols n n M := fromRows 0 (ev L s (M0ℝ fr α β))
def ζ (α β : ℝ) (s : M) : Cols n 1 M := fromRows 0 (ev L s (fun t => col1 (zℝ fr α β t)))
def zStarCol : Cols n 1 M := fromRows 0 ((col1 (zStar fr)).map (· • L.e))
def Z₀ (α β : ℝ) (s : M) := ζ fr L α β s * (ζ fr L α β s)ᴴ
def j_col := (jℝ fr).map (· • L.e)
def W₀ (α β : ℝ) (s : M) : Matrix (Out n) (Fin n) M :=
  fromRows ((L₀ fr L α)ᴴ * L.Xmat s 0 * M₀ fr L α β s) (L.Qbᴴ * M₀ fr L α β s)
def invG (α β : ℝ) (s : M) := ev L s (invGℝ fr α β)
def R_W (α β : ℝ) (s : M) := (W₀ fr L α β s)ᴴ * invG fr L α β s
def S_s (α β : ℝ) (c₀ C : ℝ) (s : M) := ev L s (sqrtSlackℝ (Gℝ fr α β) (2*c₀) C)

variable {L}
private theorem ev_D (hs : L.Input s h) : L.D_s s = ev L s (D_x m) := by
  ext i j
  by_cases e : i = j
  · subst j
    simp only [LocalModel.D_s, ev, D_x, Matrix.of_apply, Matrix.diagonal_apply_eq]
    cases i using Fin.cases
    · simpa using (cornerFC_affine hs.s_corner hs.s_sa 0 1).symm
    · simp [cornerFC_const _ hs.s_sa]
  · simp [LocalModel.D_s,ev,D_x,Matrix.diagonal_apply,e,cornerFC_const _ hs.s_sa]

private theorem ev_Q (hs : L.Input s h) : L.Qb = fromRows 0 (ev L s (fun _ => Qbℝ m)) := by
  rw [ev_const hs]
  ext (i|i) j
  · rfl
  · cases i using Fin.cases <;> fin_cases j <;> simp [LocalModel.Qb,Qbℝ,bℝ]

private theorem ev_L (hs : L.Input s h) (α : ℝ) :
    L₀ fr L α = fromRows (ev L s (fun _ => L0ℝ fr α)) 0 := by rw [ev_const hs]; rfl

theorem W_cfc (hs : L.Input s h) (H : Small fr α β r) :
    W₀ fr L α β s = ev L s (W0ℝ fr α β) := by
  rw [W₀,ev_L fr hs,M₀,ev_Q hs,LocalModel.Xmat,ev_D hs,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,
    Matrix.fromCols_mul_fromBlocks, Matrix.fromCols_mul_fromRows,Matrix.fromCols_mul_fromRows]
  simp only [Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
  rw [ev_star hs,ev_star hs, ev_mul hs continuousOn_const (D_cont m),
    ev_mul hs (cmul continuousOn_const (D_cont m)) (M_cont fr H),
    ev_mul hs continuousOn_const (M_cont fr H), ev_rows]
  rfl

theorem first_rows (hs : L.Input s h) (ha : 0 < α) (ha' : α < 1) :
    ColorRows L (L₀ fr L α) (Pi1 fr L α) := by
  rw [ev_L fr hs]
  have e : Fstar fr L α = ev L s (fun _ => Fstarℝ fr α) := (ev_const hs _).symm
  have h₁ := L_spec fr ha ha'
  constructor
  · rintro (i|i) j
    · exact ev_mem hs _ i j
    · simp [InCorner]
  · rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows,
      Matrix.mul_zero,add_zero]
    exact ev_gram hs continuousOn_const fun _ _ => h₁.1
  · rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromRows_mul_fromCols,
      Matrix.conjTranspose_zero, Matrix.mul_zero,Matrix.zero_mul,Matrix.zero_mul,Pi1,P,e]
    exact congrArg (fun A => fromBlocks A 0 0 0)
      (ev_range hs (A := fun _ => L0ℝ fr α) (D := fun _ => Fstarℝ fr α)
        continuousOn_const continuousOn_const (fun _ _ => h₁.2))

private theorem col_cont {v : ℝ → Row n → ℝ} (hv : ContinuousOn v seg) :
    ContinuousOn (fun t => col1 (v t)) seg := cmat fun i _ => continuousOn_pi.mp hv i

theorem second_rows (hB : CondB fr) (hs : L.Input s h) (H : Small fr α β r) :
    ColorRows L (M₀ fr L α β s) (Pi2 fr L α β s) := by
  have e : gOp fr L α β s = ev L s (fun t => col1 (gℝ fr α β t)) := by
    ext i j; exact gOp_cfc fr hs α H.hb i j
  have hg : ContinuousOn (gℝ fr α β) seg :=
    (continuous_pi fun i => continuous_g fr H.hb i).continuousOn
  unfold M₀
  constructor
  · rintro (i|i) j
    · simp [InCorner]
    · exact ev_mem hs _ i j
  · rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows,
      Matrix.mul_zero,zero_add]
    exact ev_gram hs (M_cont fr H) fun _ hx => (M_spec fr hB H hx).1
  · rw [Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromRows_mul_fromCols,
      Matrix.conjTranspose_zero,Matrix.zero_mul, Matrix.zero_mul, Matrix.mul_zero,Pi2,Gstar,e]
    exact congrArg (fun A => fromBlocks 0 0 0 A)
      (ev_range hs (M_cont fr H) (col_cont hg) fun _ hx => (M_spec fr hB H hx).2.1)

theorem zeta_last (L : LocalModel m M) (α β : ℝ) (s : M) (i : Idx n) :
    ζ fr L α β s i 0 = M₀ fr L α β s i (lastCol fr) := by
  cases i with
  | inl => rfl
  | inr i =>
    have e (t : ℝ) : M0ℝ fr α β t i (lastCol fr) = zℝ fr α β t i :=
      congrFun (M_last fr α β t) i
    simp [ζ,M₀,ev,e,col1]

theorem zeta_eq (hs : L.Input s h) (H : Small fr α β r) :
    ζ fr L α β s = M₀ fr L α β s * j_col fr L := by
  rw [M₀,Matrix.fromRows_mul,Matrix.zero_mul,j_col,← ev_const hs,
    ev_mul hs (M_cont fr H) continuousOn_const]
  exact congrArg (fromRows 0) (ev_eq hs fun t _ => (Mj_eq fr α β t).symm)

theorem zeta_rows (hs : L.Input s h) (H : Small fr α β r) :
    ColorRows L (ζ fr L α β s) (Z₀ fr L α β s) := by
  refine ⟨?_,?_,rfl⟩
  · rintro (i|i) j
    · simp [ζ,InCorner]
    · exact ev_mem hs (fun t => col1 (zℝ fr α β t)) i j
  rw [ζ,Matrix.conjTranspose_fromRows_eq_fromCols_conjTranspose,Matrix.fromCols_mul_fromRows,
      Matrix.mul_zero,zero_add]
  apply ev_gram hs (col_cont (z_cont fr H.hb H.pos))
  intro t ht
  ext i j
  fin_cases i; fin_cases j
  simpa [Matrix.mul_apply,col1,dotProduct] using z_unit fr (H.pos t ht)

theorem zeta_piece (hB : CondB fr) (hs : L.Input s h) (H : Small fr α β r) :
    Piece (Z₀ fr L α β s) (Pi2 fr L α β s) := by
  have hm := second_rows fr hB hs H
  have ha : M₀ fr L α β s * (M₀ fr L α β s)ᴴ * M₀ fr L α β s = M₀ fr L α β s := by
    rw [Matrix.mul_assoc, hm.gram]
    ext i j; rw [Matrix.mul_diagonal, (hm.corner i j).2]
  have hz : Pi2 fr L α β s * ζ fr L α β s = ζ fr L α β s := by
    rw [← hm.range_eq,zeta_eq fr hs H,← Matrix.mul_assoc,ha]
  have hl : Pi2 fr L α β s * Z₀ fr L α β s = Z₀ fr L α β s := by
    rw [Z₀,← Matrix.mul_assoc,hz]
  have hp := (zeta_rows fr hs H).projection
  refine ⟨hp,?_,hl⟩
  have e := congrArg star hl
  rwa [star_mul,hp.sa,hm.projection.sa] at e

theorem gram_cfc (hs : L.Input s h) (H : Small fr α β r) :
    W₀ fr L α β s * (W₀ fr L α β s)ᴴ = ev L s (Gℝ fr α β) := by
  rw [W_cfc fr hs H,ev_star hs,ev_mul hs (W_cont fr H) (ctrans (W_cont fr H))]
  rfl

theorem right_cfc (hs : L.Input s h) (hB : CondB fr) (H : Small fr α β r) :
    R_W fr L α β s = ev L s (fun t => (W0ℝ fr α β t)ᵀ * invGℝ fr α β t) := by
  rw [R_W,W_cfc fr hs H,ev_star hs,invG,ev_mul hs (ctrans (W_cont fr H)) (inv_cont fr hB H)]

theorem inverse_eq (hs : L.Input s h) (hB : CondB fr) (H : Small fr α β r) :
    let W := W₀ fr L α β s
    let V := invG fr L α β s
    W * Wᴴ * V = unitE L (Out n) ∧ V * (W * Wᴴ) = unitE L (Out n) ∧ Vᴴ = V := by
  dsimp only
  rw [gram_cfc fr hs H,invG,ev_mul hs (G_cont fr H) (inv_cont fr hB H),
    ev_mul hs (inv_cont fr hB H) (G_cont fr H),ev_star hs,← ev_one hs]
  exact ⟨ev_eq hs fun _ hx => (inv_spec fr hB H hx).1,
    ev_eq hs fun _ hx => (inv_spec fr hB H hx).2.1,
    ev_eq hs fun _ hx => (inv_spec fr hB H hx).2.2⟩

theorem kernel_eq (hs : L.Input s h) (hB : CondB fr) (H : Small fr α β r) :
    unitE L (Fin n) - (W₀ fr L α β s)ᴴ * invG fr L α β s * W₀ fr L α β s =
      j_col fr L * (j_col fr L)ᴴ := by
  have hw := W_cont fr H
  have hu := inv_cont fr hB H
  rw [W_cfc fr hs H,ev_star hs,invG,ev_mul hs (ctrans hw) hu,
    ev_mul hs (cmul (ctrans hw) hu) hw, ← ev_one hs,
    ev_sub hs continuousOn_const (cmul (cmul (ctrans hw) hu) hw),
    j_col,← ev_const hs,ev_star hs,ev_mul hs continuousOn_const continuousOn_const]
  exact ev_eq hs fun _ hx => kernel_projection fr hB H hx

theorem Wj_eq (hs : L.Input s h) (H : Small fr α β r) :
    W₀ fr L α β s * j_col fr L = 0 := by
  rw [W_cfc fr hs H,j_col,← ev_const hs,ev_mul hs (W_cont fr H) continuousOn_const,
    ← ev_zero hs]
  exact ev_eq hs fun t _ => Wj_zero fr H.ha H.ha' β t

theorem cross_zero (hs : L.Input s h) (H : Small fr α β r) :
    (L₀ fr L α)ᴴ * L.Xmat s 0 * ζ fr L α β s = 0 ∧ L.Qbᴴ * ζ fr L α β s = 0 ∧
    Pi1 fr L α * L.Xmat s 0 * Z₀ fr L α β s = 0 ∧ Z₀ fr L α β s * L.Qb = 0 := by
  have e := Wj_eq fr hs H
  rw [W₀,Matrix.fromRows_mul,Matrix.mul_assoc _ (M₀ fr L α β s),
    Matrix.mul_assoc _ (M₀ fr L α β s),← zeta_eq fr hs H,← Matrix.fromRows_zero] at e
  obtain ⟨a,b⟩ := Matrix.fromRows_inj e
  refine ⟨a,b,?_,?_⟩
  · rw [← (first_rows fr hs H.ha H.ha').range_eq,Z₀, Matrix.mul_assoc (L₀ fr L α),
      ← Matrix.mul_assoc,Matrix.mul_assoc (L₀ fr L α),a, Matrix.mul_zero,Matrix.zero_mul]
  · have k := congrArg Matrix.conjTranspose b
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero] at k
    rw [Z₀,Matrix.mul_assoc,k,Matrix.mul_zero]

variable {c C : ℝ}
theorem gram_square (hs : L.Input s h) (H : Small fr α β r) (b : Bounds (Gℝ fr α β) c C) :
    W₀ fr L α β s * (W₀ fr L α β s)ᴴ - (c/2) • unitE L (Out n) =
    (S_s fr L α β (c/2) C s)ᴴ * S_s fr L α β (c/2) C s := by
  have hc := G_cont fr H
  have hd := sqrt_cont b hc
  rw [gram_cfc fr hs H,← ev_scale hs,ev_sub hs hc continuousOn_const,S_s,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    ev_star hs,ev_mul hs (ctrans hd) hd]
  exact ev_eq hs fun _ hx => (sqrt_spec b hx).2.symm

def tolerance (n : ℕ) (ε : ℝ) := ε / 2 / (Fintype.card (Row n) : ℝ)
theorem zeta_close {ε : ℝ} (hε : 0 < ε) (hs : L.Input s h)
    (H : Small fr α β (tolerance n ε)) :
    opNorm (ζ fr L α β s - zStarCol fr L) < ε := by
  have hd : 0 < (Fintype.card (Row n) : ℝ) := by positivity
  have hr : 0 < tolerance n ε := div_pos (half_pos hε) hd
  have ht := continuousOn_pi.mp (z_cont fr H.hb H.pos)
  have hn (i : Row n) :
      ‖cornerFC L.e s (fun t => zℝ fr α β t i) - zStar fr i • L.e‖ ≤ tolerance n ε := by
    rw [← cornerFC_const L.e hs.s_sa,cornerFC,cornerFC,← sub_mul,
      ← cfc_sub _ _ _ ((ht i).mono (spectrum_unit hs)) continuousOn_const]
    exact norm_corner hs (fun t => zℝ fr α β t i - zStar fr i) hr.le
      fun t hx => (H.coord t hx i).le
  apply lt_of_le_of_lt (opNorm_le_sum _)
  rw [Fintype.sum_unique,Fintype.sum_sum_type]
  simp only [ζ,zStarCol,Matrix.sub_apply, Matrix.fromRows_apply_inl, Matrix.zero_apply,
    sub_self,norm_zero,Finset.sum_const_zero,zero_add]
  calc
    _ ≤ ∑ _i : Row n, tolerance n ε := Finset.sum_le_sum fun i _ => hn i
    _ = ε/2 := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,tolerance,mul_div_cancel₀ _ hd.ne']
    _ < ε := half_lt_self hε

theorem uniform_zeta (hB : CondB fr) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ →
      ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (s h : A), K.Input s h →
        opNorm (ζ fr K α β s - zStarCol fr K) < ε := by
  have he : 0 < tolerance n ε := by unfold tolerance; positivity
  obtain ⟨δ,hd,hle,hk⟩ := threshold fr hB he
  refine ⟨δ,hd,hle,?_⟩
  intro a b ha ha' hb hb' A _ K s h hs
  exact zeta_close fr hε hs (hk a b ha ha' hb hb')

theorem gram_order (hs : L.Input s h) (H : Small fr α β r) (b : Bounds (Gℝ fr α β) c C) :
    CStarMatrix.ofMatrix ((c/2) • unitE L (Out n)) ≤
    CStarMatrix.ofMatrix (W₀ fr L α β s * (W₀ fr L α β s)ᴴ) := by
  apply sub_nonneg.mp
  change 0 ≤ CStarMatrix.ofMatrix (W₀ fr L α β s * (W₀ fr L α β s)ᴴ - (c/2) • unitE L (Out n))
  rw [gram_square fr hs H b]
  exact star_mul_self_nonneg (CStarMatrix.ofMatrix (S_s fr L α β (c/2) C s))

/-- The scalar data and the constants are selected before introducing an algebra. -/
structure ScalarBase (fr : RealFrame m) (α β c₀ C₀ : ℝ) : Prop where
  small : Small fr α β (tolerance n (1/8))
  lower : 0 < c₀
  bounds : Bounds (Gℝ fr α β) (2*c₀) C₀
  upperFrame : (L0ℝ fr α)ᵀ * L0ℝ fr α = 1 ∧ L0ℝ fr α * (L0ℝ fr α)ᵀ = 1 - projF fr α
  zContinuous : ContinuousOn (zℝ fr α β) seg
  zUnit : ∀ x ∈ seg, zℝ fr α β x ⬝ᵥ zℝ fr α β x = 1
  lowerContinuous : ContinuousOn (M0ℝ fr α β) seg
  lowerFrame : ∀ x ∈ seg,
    let A := M0ℝ fr α β x
    let g := col1 (gℝ fr α β x)
    Aᵀ * A = 1 ∧ A * Aᵀ = 1 - g * gᵀ ∧ gᵀ * A = 0
  last : ∀ x, (M0ℝ fr α β x).col (lastCol fr) = zℝ fr α β x
  rank : ∀ x ∈ seg, ∀ u : Out n → ℝ, u ≠ 0 → (W0ℝ fr α β x)ᵀ *ᵥ u ≠ 0
  ker : ∀ x ∈ seg, ∀ v : Fin n → ℝ, W0ℝ fr α β x *ᵥ v = 0 ↔
    ∃ t : ℝ, v = t • (Pi.single (lastCol fr) 1 : Fin n → ℝ)
  invContinuous : ContinuousOn (invGℝ fr α β) seg
  sqrtContinuous : ContinuousOn (sqrtSlackℝ (Gℝ fr α β) (2*c₀) C₀) seg
  projection : ∀ x ∈ seg, 1 - (W0ℝ fr α β x)ᵀ * invGℝ fr α β x * W0ℝ fr α β x =
    jℝ fr * (jℝ fr)ᵀ

/-- Operator coordinates for the moving-kernel construction of L19. -/
structure MovingBase (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M)
    (c₀ C₀ C_W C_inv C_R : ℝ) : Prop where
  base : BasePoint fr L α β s
  first : ColorRows L (L₀ fr L α) (Pi1 fr L α)
  second : ColorRows L (M₀ fr L α β s) (Pi2 fr L α β s)
  third : ColorRows L (N₀ fr L α β s) (Pi3 fr L α β s)
  residual : ColorRows L (ζ fr L α β s) (Z₀ fr L α β s)
  sub : Piece (Z₀ fr L α β s) (Pi2 fr L α β s)
  last : ζ fr L α β s = M₀ fr L α β s * j_col fr L
  coeff : W₀ fr L α β s = ev L s (W0ℝ fr α β)
  square : W₀ fr L α β s * (W₀ fr L α β s)ᴴ - c₀ • unitE L (Out n) =
    (S_s fr L α β c₀ C₀ s)ᴴ * S_s fr L α β c₀ C₀ s
  lower : CStarMatrix.ofMatrix (c₀ • unitE L (Out n)) ≤
    CStarMatrix.ofMatrix (W₀ fr L α β s * (W₀ fr L α β s)ᴴ)
  invRight : W₀ fr L α β s * (W₀ fr L α β s)ᴴ * invG fr L α β s = unitE L (Out n)
  invLeft : invG fr L α β s * (W₀ fr L α β s * (W₀ fr L α β s)ᴴ) = unitE L (Out n)
  invSA : (invG fr L α β s)ᴴ = invG fr L α β s
  right : W₀ fr L α β s * R_W fr L α β s = unitE L (Out n)
  normW : opNorm (W₀ fr L α β s) ≤ C_W
  normInv : opNorm (invG fr L α β s) ≤ C_inv
  normR : opNorm (R_W fr L α β s) ≤ C_R
  kernel : unitE L (Fin n) - (W₀ fr L α β s)ᴴ * invG fr L α β s * W₀ fr L α β s =
    j_col fr L * (j_col fr L)ᴴ
  zero : W₀ fr L α β s * j_col fr L = 0
  zeroX : (L₀ fr L α)ᴴ * L.Xmat s 0 * ζ fr L α β s = 0
  zeroQ : L.Qbᴴ * ζ fr L α β s = 0
  exitX : Pi1 fr L α * L.Xmat s 0 * Z₀ fr L α β s = 0
  exitQ : Z₀ fr L α β s * L.Qb = 0
  close : opNorm (ζ fr L α β s - zStarCol fr L) < 1/8

/-- The factor 2 in ScalarBase.bounds allows a strictly positive slack. -/
theorem result (hB : CondB fr) :
    zStar fr ⬝ᵥ zStar fr = 1 ∧
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ 1 ∧
    ∀ α β : ℝ, 0 < α → α < δ₁ → 0 < β → β < δ₁ →
    ∃ c₀ C₀ C_W C_inv C_R : ℝ, ScalarBase fr α β c₀ C₀ ∧
      0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧
      ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (s h : A), K.Input s h →
        MovingBase fr K α β s c₀ C₀ C_W C_inv C_R := by
  have he : 0 < tolerance n (1/8) := by unfold tolerance; positivity
  obtain ⟨δ,hd,hle,hk⟩ := threshold fr hB he
  refine ⟨zStar_unit fr hB,δ,hd,hle,?_⟩
  intro a b ha ha' hb hb'
  have H := hk a b ha ha' hb hb'
  obtain ⟨d,D,bd⟩ := uniform_bounds fr hB H
  have hi := inv_cont fr hB H
  have hw := W_cont fr H
  obtain ⟨cw,hcw,kw⟩ := uniform_ev.{u} (m := m) hw
  obtain ⟨ci,hci,ki⟩ := uniform_ev.{u} (m := m) hi
  obtain ⟨cr,hcr,kr⟩ := uniform_ev.{u} (m := m) (cmul (ctrans hw) hi)
  refine ⟨d/2,D,cw,ci,cr,?_, half_pos bd.pos, (half_le_self bd.pos.le).trans bd.le,
    hcw,hci,hcr,?_⟩
  · exact {
      small := H
      lower := half_pos bd.pos
      bounds := by rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]; exact bd
      upperFrame := L_spec fr H.ha H.ha'
      zContinuous := z_cont fr H.hb H.pos
      zUnit := fun _ hx => z_unit fr (H.pos _ hx)
      lowerContinuous := M_cont fr H
      lowerFrame := fun _ hx => M_spec fr hB H hx
      last := M_last fr a b
      rank := fun _ hx => full_row fr hB H hx
      ker := fun _ hx => W_kernel fr hB H hx
      invContinuous := hi
      sqrtContinuous := by
        rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
        exact sqrt_cont bd (G_cont fr H)
      projection := fun _ hx => kernel_projection fr hB H hx }
  intro A _ K s h hs
  obtain ⟨right,left,sa⟩ := inverse_eq fr hs hB H
  obtain ⟨e₁,e₂,e₃,e₄⟩ := cross_zero fr hs H
  have hbase := L17.result fr hs H.ha H.ha' H.hb
  exact {
    base := hbase
    first := first_rows fr hs H.ha H.ha'
    second := second_rows fr hB hs H
    third := hbase.colors.rows
    residual := zeta_rows fr hs H
    sub := zeta_piece fr hB hs H
    last := zeta_eq fr hs H
    coeff := W_cfc fr hs H
    square := gram_square fr hs H bd
    lower := gram_order fr hs H bd
    invRight := right
    invLeft := left
    invSA := sa
    right := by rw [R_W, ← Matrix.mul_assoc, right]
    normW := by rw [W_cfc fr hs H]; exact kw K s h hs
    normInv := ki K s h hs
    normR := by rw [right_cfc fr hs hB H]; exact kr K s h hs
    kernel := kernel_eq fr hs hB H
    zero := Wj_eq fr hs H
    zeroX := e₁
    zeroQ := e₂
    exitX := e₃
    exitQ := e₄
    close := zeta_close fr (by norm_num) hs H }

end
end Compression.Work.L18
