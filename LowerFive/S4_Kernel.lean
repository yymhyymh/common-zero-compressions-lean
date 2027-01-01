import LowerFive.S4_Series
/-! The Borel inverse in the support corner. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped ComplexConjugate
def kern (z : ℂ) (t : ℝ) := (z-t)⁻¹

theorem valid_cont (x : M) {f : ℝ → ℂ} (h : Continuous f) : ValidBorel x f := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := -‖x‖) (b := ‖x‖)).exists_bound_of_continuousOn h.continuousOn
  exact ⟨h.measurable,C,fun t ht => hC t (abs_le.mp ht)⟩

theorem zsub_ne {z : ℂ} (h : z.im ≠ 0) (t : ℝ) : z-t ≠ 0 := by
  intro e
  apply h
  rw [sub_eq_zero.mp e,Complex.ofReal_im]

theorem kern_cont {z : ℂ} (h : z.im ≠ 0) : Continuous (kern z) :=
  (continuous_const.sub Complex.continuous_ofReal).inv₀ (zsub_ne h)

theorem resolvent_inverse {x : M} (F : II1 M) (hx : star x = x) {z : ℂ} (hz : z.im ≠ 0) :
    (z • (1:M)-x) * F.fc x (kern z) = 1 ∧ F.fc x (kern z)*(z • (1:M)-x) = 1 := by
  have hk := valid_cont x (kern_cont hz)
  have h : F.borel.val x (fun t => z-(t:ℂ)) = z • (1:M)-x := by
    have hm : F.borel.val x (fun t => (-(1:ℂ))*t) = -x := by
      rw [F.borel.prod hx (valid_cont _ continuous_const)
        (valid_cont _ Complex.continuous_ofReal),F.borel.scalar hx,F.borel.coord hx]
      simp
    simp only [sub_eq_add_neg]
    simp only [neg_mul,one_mul] at hm
    rw [F.borel.sum hx (valid_cont _ continuous_const)
      (valid_cont _ Complex.continuous_ofReal.neg),F.borel.scalar hx,hm]
  have hc : ValidBorel x (fun t => z-(t:ℂ)) :=
    valid_cont _ (continuous_const.sub Complex.continuous_ofReal)
  have e : F.borel.val x (fun _ => (1:ℂ)) = 1 := by rw [F.borel.scalar hx,one_smul]
  rw [← h, II1.fc, ← F.borel.prod hx hc hk, ← F.borel.prod hx hk hc,
    show (fun t : ℝ => (z-t)*kern z t) = (fun _ => (1:ℂ)) from funext fun t => mul_inv_cancel₀ (zsub_ne hz t),
    show (fun t : ℝ => kern z t*(z-t)) = (fun _ => (1:ℂ)) from funext fun t => inv_mul_cancel₀ (zsub_ne hz t),
    e]
  exact ⟨rfl,rfl⟩

namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)

def G (z : ℂ) := F.fcCorner T.g T.H (kern z)
def pencil (z : ℂ) := z • T.g - T.H

theorem G_corner (z : ℂ) : InCorner T.g (T.G z) := by
  unfold G II1.fcCorner comp
  exact ⟨by rw [← mul_assoc,← mul_assoc,T.piece.proj.sq], by rw [mul_assoc,T.piece.proj.sq]⟩

theorem G_inv {z : ℂ} (hz : z.im ≠ 0) :
    T.pencil z * T.G z = T.g ∧ T.G z * T.pencil z = T.g := by
  have inc : InCorner T.g T.H := T.inc
  obtain ⟨h,k⟩ := resolvent_inverse F T.selfadj hz
  have a : T.g * (z • (1:M)-T.H) = T.pencil z := by
    rw [mul_sub,mul_smul_comm,mul_one,inc.1,pencil]
  have b : (z • (1:M)-T.H) * T.g = T.pencil z := by
    rw [sub_mul,smul_mul_assoc,one_mul,inc.2,pencil]
  have pg : T.pencil z * T.g = T.pencil z := by rw [← b, mul_assoc,T.piece.proj.sq]
  have gp : T.g * T.pencil z = T.pencil z := by rw [← a, ← mul_assoc,T.piece.proj.sq]
  unfold G II1.fcCorner comp
  constructor
  · rw [← mul_assoc,← mul_assoc,pg,← a,mul_assoc T.g _ (F.fc _ _),h,mul_one,T.piece.proj.sq]
  · rw [mul_assoc,gp,← b,← mul_assoc,mul_assoc T.g (F.fc _ _),k,mul_one,T.piece.proj.sq]

theorem G_star {z : ℂ} (hz : z.im ≠ 0) : star (T.G z) = T.G (conj z) := by
  unfold G II1.fcCorner comp II1.fc
  rw [star_mul,star_mul,T.piece.proj.sa,← F.borel.adj T.selfadj (valid_cont _ (kern_cont hz))]
  simp only [kern,Complex.star_def,map_inv₀,map_sub, Complex.conj_ofReal,mul_assoc]
  rfl

theorem G_diff {z w : ℂ} (hz : z.im ≠ 0) (hw : w.im ≠ 0) :
    T.G w - T.G z = (z-w) • (T.G w*T.G z) := by
  have h : T.pencil z - T.pencil w = (z-w) • T.g := by
    rw [pencil,pencil,sub_smul]; abel
  calc
    _ = T.G w * (T.pencil z - T.pencil w) * T.G z := by
      rw [mul_sub,sub_mul,(T.G_inv hw).2,mul_assoc,(T.G_inv hz).1,
        (T.G_corner _).1,(T.G_corner _).2]
    _ = _ := by rw [h,mul_smul_comm,(T.G_corner _).2,smul_mul_assoc]

end Pullback
end Compression.LowerFive.Ch12_14
