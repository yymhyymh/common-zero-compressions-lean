import LowerFive.S4_Series

/-! Diagonal coefficients in the paired algebra. -/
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


def diag (z w : ℂ) := z • T.f + w • T.r
def B := T.diag U.Bf U.Br
def D := ctr W (T.B U)
def d := U.v • T.D U
def V := U.v • T.X₀
def a := weight T.f T.r
def invA := T.diag (2*(c:ℂ)) 1
def C := T.invA*T.B U
def R := T.C U*T.invA
def ell := T.X₀ - ((U.b + s W):ℂ) • W.w

theorem diag_mul (x y z w : ℂ) :
    T.diag x y * T.diag z w = T.diag (x*z) (y*w) := by
  simp only [diag,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,T.hf.proj.sq,
    T.hr.proj.sq,T.orth,rev_prod T.hf.proj T.hr.proj T.orth,smul_zero,
    smul_smul,zero_add,add_zero,mul_comm z x,mul_comm w y]
theorem diag_star (x y : ℂ) : star (T.diag x y) = T.diag (conj x) (conj y) := by
  rw [diag,star_add,star_smul,star_smul,T.hf.proj.sa,T.hr.proj.sa]
  rfl
theorem diag_comm (x y z w : ℂ) : T.diag x y * T.diag z w = T.diag z w * T.diag x y := by
  rw [diag_mul,diag_mul,mul_comm x,mul_comm y]

theorem diag_trace (x y : ℂ) :
    ν W (T.diag x y) = (s W:ℂ)*x + (p (s W):ℂ)*y := by
  rw [diag,map_add,map_smul,map_smul,ν_sa W T.hf.proj.sa,ν_sa W T.hr.proj.sa,
    T.traces.1,T.traces.2.1,smul_eq_mul,smul_eq_mul,mul_comm x,mul_comm y]
  rfl
theorem diag_col (x y : ℂ) : T.Color (T.diag x y) :=
  (T.color_f.smul x).add (T.color_r.smul y)
theorem diag_in (x y : ℂ) : InCorner T.g (T.diag x y) := by
  have hg : T.g = T.diag 1 1 := by simp [g,diag]
  rw [hg, InCorner,diag_mul,diag_mul,one_mul,one_mul,mul_one,mul_one]
  exact ⟨rfl,rfl⟩

theorem B_col : T.Color (T.B U) := T.diag_col _ _
theorem D_zero : T.Centered (T.D U) := (T.B_col U).ctr
theorem d_zero : T.Centered (T.d U) := by
  refine ⟨(T.D_zero U).col.smul _,?_⟩
  rw [d,map_smul,(T.D_zero U).zero,smul_zero]
theorem V_zero : ν W (T.V U) = 0 := by
  rw [V,map_smul, (show T.Run T.X₀ from .single).zero,smul_zero]

theorem D_inner : ν W (star (T.D U) * T.D Z) = U.crossD Z := by
  have h : ν W (T.B U) = U.m := T.diag_trace _ _
  have k : ν W (T.B Z) = Z.m := T.diag_trace _ _
  have st (x : M) : ν W (star x) = star (ν W x) := by
    rw [ν,U08.cornerTau_apply,U08.cornerTau_apply,F.star_eq,star_mul]
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal,mul_comm]
  rw [D,D,ctr,ctr,h,k,star_sub,star_smul,(w_proj W).sa,sub_mul,mul_sub,mul_sub,
    mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,(T.B_col U).adj.right,
    (T.B_col Z).left,(w_proj W).sq,map_sub,map_sub,map_sub,map_smul,map_smul,map_smul,
    map_smul,st,h,k,νw,B,B,diag_star,diag_mul,diag_trace]
  simp only [Point.crossD,smul_eq_mul,Complex.star_def]
  ring

theorem D_moment : ν W (star (T.D U) * T.D U) = (U.d2 : ℂ) := by
  rw [D_inner,Point.crossD,Point.d2]
  push_cast
  rw [← Complex.conj_mul',← Complex.conj_mul',← Complex.conj_mul']
  ring

theorem d_moment :
    (variance W:ℂ)*ν W (star (T.d U) * T.d U) = ((U.d2 * U.v2 : ℝ):ℂ) := by
  rw [d,star_smul,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,D_moment,
    smul_eq_mul,smul_eq_mul,Complex.star_def,← U.V_eq,variance]
  rw [← mul_assoc (conj U.v),Complex.conj_mul']
  push_cast
  ring

theorem V_inner : ν W (star (T.V U) * T.V Z) = U.crossV Z := by
  rw [V,V,star_smul,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    show star T.X₀ = T.X₀ from X_star W _,X_sq',map_add,map_smul,map_smul,
    (show T.Run T.X₀ from .single).zero,νw,smul_zero,add_zero,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one,variance,Point.crossV,Complex.star_def]
  push_cast
  ring

theorem d_inner :
    (variance W:ℂ)*ν W (star (T.d U) * T.d Z) = U.crossD Z * U.crossV Z := by
  rw [d,d,star_smul,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,D_inner,
    smul_eq_mul,smul_eq_mul,Complex.star_def,variance,Point.crossV]
  push_cast
  ring

theorem d_limit (hz : U.z.im ≠ 0) :
    Tendsto (fun n => F.n2 (T.term (T.d U) n)) atTop (𝓝 0) :=
  (T.d_zero U).decay (mul_nonneg U.d_nonneg (by linarith [U.V_lower]))
    (U.strict hz) (T.d_moment U)

theorem a_def : T.a = T.diag c 1 := by
  rw [a,weight,diag,one_smul,Complex.coe_smul,add_comm]
theorem a_inv : T.a*T.invA = T.g ∧ T.invA*T.a = T.g := by
  have h : (c:ℂ)*(2*(c:ℂ)) = 1 := by
    exact_mod_cast (show c*(2*c) = 1 by nlinarith [c_sq])
  rw [a_def,invA,diag_mul,diag_mul,h,mul_comm (2*_ : ℂ),h]
  simp [g,diag]
theorem R_trace : ν W (T.R U) = 2*(s W:ℂ)*U.Bf + (p (s W):ℂ)*U.Br := by
  have h : (2*(c:ℂ))^2 = 2 := by
    exact_mod_cast (show (2*c)^2 = 2 by nlinarith [c_sq])
  rw [R,C,invA,B,diag_mul,diag_mul,diag_trace]
  linear_combination (s W:ℂ)*U.Bf*h

end Pullback
end Compression.LowerFive.Ch12_14
