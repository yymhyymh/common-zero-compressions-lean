import LowerFive.S4_Coeff
import LowerFive.S4_Kernel

/-! Resolvent expansion. The inverse is constructed by the Borel calculus first.
The two recursions identify its alternating series, with a two-norm remainder. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work Filter
open scoped Topology ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)
variable {t t' : ℝ} (U : Point (s W) t) (Z : Point (s W) t')


def G' := T.a*T.G U.z*T.a
def tailOp := T.ell U + T.ell U*T.G' U*T.ell U
def Y := U.v⁻¹ • T.tailOp U
def Z₀ := T.diag U.A U.K

theorem B_inv : T.Z₀ U * T.B U = T.g ∧ T.B U * T.Z₀ U = T.g := by
  rw [Z₀,B,diag_mul,diag_mul,Point.Bf,Point.Br,mul_inv_cancel₀ U.A_ne,
    mul_inv_cancel₀ U.K_ne,inv_mul_cancel₀ U.A_ne,inv_mul_cancel₀ U.K_ne]
  simp [diag,g]

theorem H_eq :
    T.H = ((1/2:ℝ):ℂ) • T.f + T.a * ((2:ℝ) • W.q T.l - W.w) * T.a := by
  have ⟨_,_,aw,aa⟩ := weight_facts W T.hf T.rw_piece T.orth
  rw [Complex.coe_smul, a, mul_sub, mul_smul_comm, aw, sub_mul, smul_mul_assoc,
    aa,H,third]
  module

theorem factor_pencil :
    T.pencil U.z = T.a * (T.Z₀ U - T.ell U) * T.a := by
  have h : T.ell U = (2:ℝ) • W.q T.l - W.w - U.b • W.w := by
    rw [ell,X₀,X,add_smul,Complex.coe_smul]
    abel
  have ha : T.a * W.w = T.a := by rw [a_def]; exact (T.diag_col _ _).right
  have ca : (c:ℂ)*c = 1/2 := by rw [← Complex.ofReal_mul,c_sq]; norm_num
  have diag : T.a * T.Z₀ U * T.a + U.b • (T.a * T.a) =
      U.z • T.g - ((1/2:ℝ):ℂ) • T.f := by
    rw [a_def,Z₀,diag_mul,diag_mul,diag_mul,ca,
      show (c:ℂ)*U.A*c = (1/2:ℂ)*U.A by rw [← ca]; ring]
    unfold Pullback.diag Point.A Point.K g
    push_cast
    module
  rw [pencil,T.H_eq,h]
  conv =>
    rhs
    rw [mul_sub,mul_sub T.a _ (U.b • W.w),mul_smul_comm _ _ W.w,ha,sub_mul,sub_mul,
      smul_mul_assoc,eq_sub_iff_add_eq.mpr diag]
  abel

theorem G'_corner : InCorner T.g (T.G' U) := by
  have ha : InCorner T.g T.a := by rw [a_def]; exact T.diag_in _ _
  unfold G'
  exact ⟨by rw [← mul_assoc,← mul_assoc,ha.1],by rw [mul_assoc,ha.2]⟩

theorem G'_eq (hz : U.z.im ≠ 0) :
    T.G' U = T.B U + T.B U*T.ell U*T.G' U ∧
    T.G' U = T.B U + T.G' U*T.ell U*T.B U := by
  have cg : InCorner T.g (T.B U) := T.diag_in _ _
  have aC : T.a*T.C U = T.B U := by rw [C,← mul_assoc,T.a_inv.1,cg.1]
  have Ca : T.C U*T.a = T.B U := by
    rw [C,invA,B,diag_comm,mul_assoc,show T.diag (2*c) 1 * T.a = T.g from T.a_inv.2]
    exact cg.2
  have ag : InCorner T.g T.a := by rw [a_def]; exact T.diag_in _ _
  have l : T.C U*T.pencil U.z*T.G U.z*T.a = T.B U := by
    rw [mul_assoc (T.C U) _ (T.G _),(T.G_inv hz).1,mul_assoc,ag.1,Ca]
  have r : T.a*T.G U.z*T.pencil U.z*T.C U = T.B U := by
    rw [mul_assoc T.a,(T.G_inv hz).2,ag.2,aC]
  rw [T.factor_pencil,← mul_assoc (T.C U),← mul_assoc (T.C U),Ca] at l
  rw [T.factor_pencil,mul_assoc (T.a*T.G _),mul_assoc (T.a*_ ) T.a (T.C U),aC] at r
  constructor
  · have h : T.B U*(T.Z₀ U-T.ell U)*T.G' U = T.B U := by
      simpa only [G',mul_assoc] using l
    rw [mul_sub,sub_mul,(T.B_inv U).2,(T.G'_corner U).1,sub_eq_iff_eq_add] at h
    exact h
  · have h : T.G' U*((T.Z₀ U-T.ell U)*T.B U) = T.B U := by
      simpa only [G',mul_assoc] using r
    rw [sub_mul,mul_sub,(T.B_inv U).1,(T.G'_corner U).2,← mul_assoc (T.G' U),
      sub_eq_iff_eq_add] at h
    exact h

theorem tail_eq (hz : U.z.im ≠ 0) :
    T.tailOp U = T.ell U + T.ell U*T.B U*T.tailOp U ∧
    T.tailOp U = T.ell U + T.tailOp U*T.B U*T.ell U := by
  unfold tailOp
  constructor
  · conv => lhs; rw [(T.G'_eq U hz).1]
    simp only [add_mul,mul_add,mul_assoc]
  · conv => lhs; rw [(T.G'_eq U hz).2]
    simp only [add_mul,mul_add,mul_assoc]

theorem V_eq : T.V U = T.ell U + U.m • (T.V U*T.ell U) ∧
    T.V U = T.ell U + U.m • (T.ell U*T.V U) := by
  have hx : InCorner W.w T.X₀ := X_corner W _
  have hv : U.m*U.v = (U.b+(s W:ℂ))/(1-(s W:ℂ)^2) := by
    rw [U.mean,Point.v]
    field_simp [U.bden]
  have hn : 1-(s W:ℂ)^2 ≠ 0 := by exact_mod_cast U.den_pos.ne'
  have h1 : U.m*U.v*(variance W : ℂ) = U.b+s W := by
    rw [hv,variance]
    push_cast
    exact div_mul_cancel₀ _ hn
  have h2 : 1+U.m*U.v*(((2*s W:ℝ):ℂ)-(U.b+s W)) = U.v := by
    rw [hv,Point.v]
    push_cast
    field_simp
    ring
  have comm : T.ell U*T.V U = T.V U*T.ell U := by
    rw [ell,V,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,mul_smul_comm,hx.1,smul_mul_assoc,hx.2]
  rw [comm,and_self]
  have h : T.V U*T.ell U = U.v • ((variance W:ℂ) • W.w +
      (((2*s W:ℝ):ℂ)-(U.b+s W)) • T.X₀) := by
    rw [V,ell,smul_mul_assoc,mul_sub,T.X_sq',mul_smul_comm,hx.2,sub_smul,add_sub_assoc]
  rw [h,smul_smul,smul_add,smul_smul,h1,smul_smul,ell,V]
  conv => lhs; rw [← h2]
  module

theorem recurrence (hz : U.z.im ≠ 0) :
    T.tailOp U = T.V U + T.V U*T.D U*T.tailOp U ∧
    T.tailOp U = T.V U + T.tailOp U*T.D U*T.V U := by
  have hx : InCorner W.w T.X₀ := X_corner W _
  have hv : InCorner W.w (T.V U) := by
    rw [V,InCorner,mul_smul_comm,smul_mul_assoc,hx.1,hx.2]; exact ⟨rfl,rfl⟩
  have hD : T.D U = T.B U - U.m • W.w := by rw [D,ctr,show ν W (T.B U) = U.m from T.diag_trace _ _]
  constructor
  · have h : T.tailOp U + U.m • (T.V U*T.tailOp U) = T.V U + T.V U*T.B U*T.tailOp U := by
      conv => lhs; rw [(T.tail_eq U hz).1]
      conv => rhs; rw [(T.V_eq U).1]
      simp only [mul_add,add_mul,smul_mul_assoc,smul_add,mul_assoc]
      abel
    rw [hD,mul_sub,mul_smul_comm,hv.2,sub_mul,smul_mul_assoc,← add_sub_assoc]
    exact eq_sub_iff_add_eq.mpr h
  · have h : T.tailOp U + U.m • (T.tailOp U*T.V U) = T.V U + T.tailOp U*T.B U*T.V U := by
      conv => lhs; rw [(T.tail_eq U hz).2]
      conv => rhs; rw [(T.V_eq U).2]
      simp only [mul_add,add_mul,mul_smul_comm,smul_add,mul_assoc]
      abel
    rw [hD,mul_sub,mul_smul_comm,sub_mul,smul_mul_assoc,mul_assoc _ W.w,hv.1,← add_sub_assoc]
    exact eq_sub_iff_add_eq.mpr h

theorem v_ne : U.v ≠ 0 :=
  div_ne_zero U.bden (by exact_mod_cast U.den_pos.ne')

theorem tail_scale : U.v • T.Y U = T.tailOp U := smul_inv_smul₀ (v_ne U) _

theorem series (hz : U.z.im ≠ 0) : T.Series (T.d U) (T.Y U) := by
  refine ⟨T.d_zero U,?_,?_,T.d_limit U hz⟩
  · apply smul_right_injective M (v_ne U)
    dsimp only
    rw [T.tail_scale,smul_add,← mul_smul_comm,T.tail_scale]
    simpa only [d,V,mul_smul_comm,smul_mul_assoc] using (T.recurrence U hz).1
  · apply smul_right_injective M (v_ne U)
    dsimp only
    rw [T.tail_scale,smul_add,← smul_mul_assoc,← smul_mul_assoc,T.tail_scale]
    simpa only [d,V,smul_mul_assoc,mul_smul_comm] using (T.recurrence U hz).2

theorem G'_split (hz : U.z.im ≠ 0) :
    T.G' U = T.B U + T.B U*T.tailOp U*T.B U := by
  conv => lhs; rw [(T.G'_eq U hz).1,(T.G'_eq U hz).2]
  simp only [tailOp,mul_add,add_mul,mul_assoc]

theorem G_split (hz : U.z.im ≠ 0) :
    T.G U.z = T.R U + T.C U * (U.v • T.Y U) * T.C U := by
  have ho : T.B U*T.invA = T.C U := T.diag_comm _ _ _ _
  calc
    _ = T.invA*T.G' U*T.invA := by
      rw [G',← mul_assoc,← mul_assoc,T.a_inv.2,(T.G_corner _).1,
        mul_assoc,T.a_inv.1,(T.G_corner _).2]
    _ = _ := by
      rw [T.G'_split U hz,mul_add,add_mul,← mul_assoc T.invA,← mul_assoc T.invA,
        mul_assoc (T.invA*T.B U*T.tailOp U) (T.B U) T.invA,ho,T.tail_scale]
      rfl

theorem G_trace (hz : U.z.im ≠ 0) :
    ν W (T.G U.z) = 2*(s W:ℂ)*U.Bf + (p (s W):ℂ)*U.Br := by
  have hc : T.Color (T.C U) := (T.diag_col _ _).mul (T.B_col U)
  rw [T.G_split U hz,map_add,T.R_trace,ν_cyc W (T.C U * _),← mul_assoc,mul_smul_comm,
    map_smul,(T.series U hz).first (hc.mul hc),smul_zero,add_zero]

theorem term_eq (j : ℕ) :
    U.v • T.term (T.d U) j = T.V U * (T.D U * T.V U)^j := by
  induction j with
  | zero => rw [term,pow_zero,mul_one,V]
  | succ j ih =>
    rw [term,pow_succ',← mul_assoc (T.V U),← mul_assoc (T.V U),mul_assoc (T.V U*T.D U),
      ← ih,d,V]
    simp only [smul_mul_assoc,mul_smul_comm,mul_assoc]

/-- (13.2) in the two-norm, with the indicated order of both endpoint factors. -/
theorem expansion (hz : U.z.im ≠ 0) :
    Tendsto (fun n => F.n2 (T.G' U - (T.B U + ∑ j ∈ Finset.range (n+1),
      T.B U*T.V U*(T.D U*T.V U)^j*T.B U))) atTop (𝓝 0) := by
  let b := U.v • T.B U
  have h (n : ℕ) : T.G' U - (T.B U + ∑ j ∈ Finset.range (n+1),
      T.B U*T.V U*(T.D U*T.V U)^j*T.B U) =
      b * (T.Y U - ∑ j ∈ Finset.range (n+1), T.term (T.d U) j) * T.B U := by
    rw [T.G'_split U hz,← T.tail_scale,add_sub_add_left_eq_sub,mul_sub,sub_mul,
      Finset.mul_sum,Finset.sum_mul]
    unfold b
    simp only [mul_assoc (T.B U) (T.V U),← T.term_eq U,mul_smul_comm,smul_mul_assoc]
  simp only [h]
  apply squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun n => U08.n2_mul_two_sided F b _ (T.B U))
  simpa using (((T.series U hz).converges.const_mul ‖b‖).mul_const ‖T.B U‖)

end Pullback
end Compression.LowerFive.Ch12_14
