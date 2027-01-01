import LowerFive.S2_Quantile

/-! Real symmetric projection matrices expressed in the polar coordinates
of the original pair. The columns are evaluated by right multiplication
with b and u respectively. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable {F : II1 M} {b u v k a j x y : M}

def matrixP (b u v k : M) := v + u*k + k*star u + u*(b-v)*star u

omit [WStarAlgebra M] in
theorem columns_ext (hu : EquivBy b (1-b) u) (hb : x*b = y*b) (hv : x*u = y*u) : x = y := by
  have he := congrArg (· * star u) hv
  dsimp only at he
  rw [mul_assoc,mul_assoc,hu.final,mul_sub,mul_sub,mul_one,mul_one,hb] at he
  exact sub_left_inj.mp he

omit [WStarAlgebra M] in
theorem cross_zero (hu : EquivBy b (1-b) u) : b*u = 0 := by
  have he := hu.onDst
  rw [sub_mul,one_mul] at he
  exact sub_eq_self.mp he

omit [WStarAlgebra M] in
theorem corner_cross (hu : EquivBy b (1-b) u) (hx : InCorner b x) : x*u = 0 := by
  rw [← hx.2,mul_assoc,cross_zero hu,mul_zero]

omit [WStarAlgebra M] in
theorem matrixP_first (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k) : matrixP b u v k*b = v + u*k := by
  have h : star u*b = 0 := by
    simpa [hb.sa] using congrArg star (cross_zero hu)
  rw [matrixP,add_mul,add_mul,add_mul,hv.2,mul_assoc,hk.2,mul_assoc,h,mul_zero,add_zero,
    mul_assoc,h,mul_zero,add_zero]

omit [WStarAlgebra M] in
theorem matrixP_second (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k) : matrixP b u v k*u = k + u*(b-v) := by
  rw [matrixP,add_mul,add_mul,add_mul,corner_cross hu hv,mul_assoc,corner_cross hu hk,
    mul_zero,zero_add,zero_add,mul_assoc,hu.initial,hk.2,mul_assoc,hu.initial,
    mul_assoc,sub_mul,hb.sq,hv.2]

omit [WStarAlgebra M] in
theorem matrixP_sa (hb : Projection b) (sv : star v=v) (sk : star k=k) (u : M) :
    star (matrixP b u v k) = matrixP b u v k := by
  simp only [matrixP,star_add,star_mul,star_sub,star_star,sv,sk,hb.sa,← mul_assoc]
  abel

omit [WStarAlgebra M] in
theorem matrixP_action (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k)
    (hx : InCorner b x) (y : M) :
    matrixP b u v k * (x + u*y) = (v*x + k*y) + u*(k*x+(b-v)*y) := by
  have he : matrixP b u v k*x = (v+u*k)*x := by
    rw [← matrixP_first hb hu hv hk,mul_assoc,hx.1]
  rw [mul_add,he,← mul_assoc _ u y,matrixP_second hb hu hv hk,add_mul,add_mul,
    mul_add,mul_assoc,mul_assoc]
  abel

omit [WStarAlgebra M] in
theorem matrixP_proj (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k) (sv : star v=v) (sk : star k=k)
    (hsq : k*k=v-v*v) (hm : v*k=k*v) : Projection (matrixP b u v k) := by
  refine ⟨columns_ext hu ?_ ?_,matrixP_sa hb sv sk u⟩
  · rw [mul_assoc,matrixP_first hb hu hv hk,matrixP_action hb hu hv hk hv,hsq,
      add_sub_cancel,sub_mul,hk.1,hm,add_sub_cancel]
  · rw [mul_assoc,matrixP_second hb hu hv hk,matrixP_action hb hu hv hk hk,
      mul_sub,hk.2,hm,add_sub_cancel,hsq,sub_mul,mul_sub,mul_sub,hb.sq,hv.1,hv.2]
    abel_nf

theorem matrixP_trace (F : II1 M) (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k) : F.tr (matrixP b u v k) = F.tr b := by
  have h₀ : star u*b = 0 := by simpa [hb.sa] using congrArg star (cross_zero hu)
  have h₁ : star u*k=0 := by rw [← hk.1,← mul_assoc,h₀,zero_mul]
  rw [matrixP,map_add,map_add,map_add,F.traceFacts.cyclic u k,corner_cross hu hk,map_zero,
    F.traceFacts.cyclic k,h₁,map_zero,F.traceFacts.cyclic _ (star u),← mul_assoc,hu.initial,
    mul_sub,hb.sq,hv.1,map_sub]
  abel

omit [WStarAlgebra M] in
theorem matrixP_difference_sq (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k) (ha : InCorner b a) (hj : InCorner b j)
    (hm : (v-a)*(k-j)=(k-j)*(v-a)) :
    let Y := matrixP b u v k - matrixP b u a j
    let D := (v-a)*(v-a)+(k-j)*(k-j)
    Y*Y = D+u*D*star u := by
  let Y := matrixP b u v k - matrixP b u a j
  let X := v-a
  let Z := k-j
  let D := X*X + Z*Z
  have hX : InCorner b X :=
    ⟨by rw [show X = v-a from rfl,mul_sub,hv.1,ha.1],by rw [show X = v-a from rfl,sub_mul,hv.2,ha.2]⟩
  have hZ : InCorner b Z :=
    ⟨by rw [show Z = k-j from rfl,mul_sub,hk.1,hj.1],by rw [show Z = k-j from rfl,sub_mul,hk.2,hj.2]⟩
  have hd : D*b = D := by unfold D; rw [add_mul,mul_assoc,hX.2,mul_assoc,hZ.2]
  have h₀ : star u*b = 0 := by simpa [hb.sa] using congrArg star (cross_zero hu)
  have hm' : X*Z=Z*X := hm
  have h₁ : Y*b = X+u*Z := by
    unfold Y X Z
    rw [sub_mul,matrixP_first hb hu hv hk,matrixP_first hb hu ha hj,mul_sub]
    abel
  have h₂ : Y*u = Z-u*X := by
    unfold Y Z X
    rw [sub_mul,matrixP_second hb hu hv hk,matrixP_second hb hu ha hj,mul_sub,mul_sub,mul_sub]
    abel
  change Y*Y = D+u*D*star u
  apply columns_ext hu
  · have he : Y*X=(X+u*Z)*X := by rw [← h₁,mul_assoc,hX.1]
    rw [mul_assoc,h₁,mul_add,he,← mul_assoc Y u,h₂,add_mul,sub_mul Z (u*X) Z,mul_assoc u Z X,mul_assoc u X Z,
      hm',add_mul,hd,mul_assoc,h₀,mul_zero,add_zero]
    unfold D
    abel
  · have he : Y*Z=(X+u*Z)*Z := by rw [← h₁,mul_assoc,hZ.1]
    have hdu : D*u = 0 := by rw [← hd,mul_assoc,cross_zero hu,mul_zero]
    rw [mul_assoc,h₂,mul_sub,he,← mul_assoc Y u,h₂,add_mul,sub_mul Z (u*X) X,mul_assoc u Z Z,mul_assoc u X X,
      hm',add_mul,hdu,zero_add,mul_assoc,hu.initial,mul_assoc,hd]
    unfold D
    rw [mul_add]
    abel

omit [WStarAlgebra M] in
theorem matrixP_norm (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k) (ha : InCorner b a) (hj : InCorner b j)
    (sv : star v=v) (sk : star k=k) (sa : star a=a) (sj : star j=j)
    (hm : (v-a)*(k-j)=(k-j)*(v-a)) {ε : ℝ} (he : 0 < ε)
    (hD : ‖(v-a)*(v-a)+(k-j)*(k-j)‖ ≤ ε^2) :
    ‖matrixP b u v k - matrixP b u a j‖ < 2*ε := by
  let Y := matrixP b u v k - matrixP b u a j
  let D := (v-a)*(v-a)+(k-j)*(k-j)
  have hY : star Y=Y := by
    rw [show Y = _ - _ from rfl,star_sub,matrixP_sa hb sv sk,matrixP_sa hb sa sj]
  have hnorm : ‖u‖ ≤ 1 := by
    have hn := CStarRing.norm_star_mul_self (x := u)
    rw [hu.initial] at hn
    nlinarith [proj_norm hb]
  have hD' : ‖u*D*star u‖ ≤ ‖D‖ := by
    calc
      _ ≤ ‖u*D‖ * ‖star u‖ := norm_mul_le _ _
      _ ≤ ‖u*D‖ := mul_le_of_le_one_right (norm_nonneg _) (by rwa [norm_star])
      _ ≤ ‖u‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) hnorm
  have ht : ‖Y‖^2 ≤ 2*ε^2 := by
    rw [pow_two,← CStarRing.norm_star_mul_self,hY,
      show Y*Y = D+u*D*star u from matrixP_difference_sq hb hu hv hk ha hj hm]
    exact (norm_add_le _ _).trans ((add_le_add hD (hD'.trans hD)).trans_eq (two_mul _).symm)
  change ‖Y‖ < _
  nlinarith

end Compression.LowerFive.Ch02_03_04
