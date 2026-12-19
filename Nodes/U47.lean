import Approved
import Nodes.U14
import Nodes.U15
import Nodes.U19
import Nodes.U45
import Nodes.U46

/-! U47 · §13.5–13.7. 调相位，同步旋转与辅助行引理。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U47
open U07 U19 U37 U46
open scoped Matrix
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
universe u
variable {M : Type u} [CStarAlgebra M] {e w x y : M}

private theorem adjC (he : Projection e) (h : InCorner e x) : InCorner e (star x) :=
  ⟨by simpa only [star_mul,he.sa] using congrArg star h.2,
   by simpa only [star_mul,he.sa] using congrArg star h.1⟩

private theorem mulC (h : InCorner e x) (k : InCorner e y) : InCorner e (x*y) :=
  ⟨by rw [← mul_assoc,h.1],by rw [mul_assoc,k.2]⟩

private theorem iC (h : InCorner e x) : InCorner e (Complex.I • x) :=
  ⟨by rw [mul_smul_comm,h.1],by rw [smul_mul_assoc,h.2]⟩

private theorem contract (he : Projection e) (x : M) : ‖e*x‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right (U35.proj_norm he)
    (norm_nonneg x)).trans_eq (one_mul _))

section Polar
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-- 正平方根和占满整个行角的极部分。 -/
structure Polar (e w p H : M) : Prop where
  unitary : CornerUnitary e p
  mem : InCorner e H
  pos : 0 ≤ H
  sa : star H = H
  square : H*H = star w*w
  factor : p*H = w
  gram_bounds : (1/8 : ℝ) • e ≤ star w*w ∧ star w*w ≤ (3/8 : ℝ) • e
  inverse : ∃ K, InCorner e K ∧ K*H=e ∧ H*K=e
  estimate : ‖H - (1/2 : ℝ) • e‖ ≤ 2 * ‖star w*w - (1/4 : ℝ) • e‖

theorem Polar.sqrt_eq {p H : M} (h : Polar e w p H) :
    CFC.sqrt (star w*w) = H := CFC.sqrt_unique h.square h.pos

private theorem interval {d : M} (hd : IsSelfAdjoint d) (hn : ‖d‖ < 1/8) :
    (1/8 : ℝ) • (1 : M) ≤ d + (1/4 : ℝ) • (1 : M) ∧
    d + (1/4 : ℝ) • (1 : M) ≤ (3/8 : ℝ) • (1 : M) := by
  have up {v : M} (hv : IsSelfAdjoint v) (h : ‖v‖ ≤ 1/8) :
      v ≤ (1/8 : ℝ) • (1 : M) := by
    have k := hv.le_algebraMap_norm_self
    rw [Algebra.algebraMap_eq_smul_one] at k
    exact k.trans (smul_le_smul_of_nonneg_right h zero_le_one)
  constructor
  · rw [← sub_le_iff_le_add, ← sub_smul,
      show (1/8 - 1/4 : ℝ) = -(1/8) by norm_num,neg_smul,neg_le]
    exact up hd.neg (by rw [norm_neg]; exact hn.le)
  · rw [← le_sub_iff_add_le, ← sub_smul, show (3/8 - 1/4 : ℝ) = 1/8 by norm_num]
    exact up hd hn.le

private theorem sqrt_bound {J : M} (hj : 0 ≤ J) :
    ‖J - (1/2 : ℝ) • (1 : M)‖ ≤ 2 * ‖J*J - (1/4 : ℝ) • (1 : M)‖ := by
  let A := (1/2 : ℝ) • (1 : M)
  obtain ⟨hu,hb⟩ := U15.positive_inverse (show (0 : ℝ) < 1/2 by norm_num)
    (show A ≤ J + A from le_add_of_nonneg_left hj)
  have eq : (J-A)*(J+A) = J*J - (1/4 : ℝ) • (1 : M) := by
    simp only [A,mul_add,sub_mul,add_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,smul_sub,smul_add,smul_smul]
    norm_num
  rw [← eq, mul_comm (2 : ℝ)]
  calc
    _ = ‖(J-A)*(J+A)*Ring.inverse (J+A)‖ := by
      rw [mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]
    _ ≤ _ := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left
      (hb.trans (by norm_num)) (norm_nonneg _))

/-- 在补角填入 1/4，故可直接使用 U15 的有单位逆根，且误差范数不变。 -/
theorem corner_polar [WStarAlgebra M] (F : II1 M) (he : Projection e)
    (hw : InCorner e w) (hn : ‖star w*w - (1/4 : ℝ) • e‖ < 1/8) :
    ∃ p H, Polar e w p H := by
  let d := star w*w - (1/4 : ℝ) • e
  let X := d + (1/4 : ℝ) • (1 : M)
  have hd : IsSelfAdjoint d := by
    simp only [IsSelfAdjoint,d,star_sub,star_mul,star_star,star_smul,star_trivial,he.sa]
  obtain ⟨lo,hi⟩ := interval hd hn
  let S := U15.invSqrt (2*(3/8)) X
  obtain ⟨ss,sx,ssx,xss,_⟩ := U15.invSqrt_spec (by norm_num) lo hi
  have sp : 0 ≤ S := (U15.invSqrt_cfc (by norm_num) lo hi).1
  let J := X*S
  have js : J*S = 1 := xss
  have sj : S*J = 1 := by rw [show J = X*S from rfl,← mul_assoc,sx,xss]
  let v : Mˣ := ⟨S,J,sj,js⟩
  have jp : 0 ≤ J := CFC.inv_nonneg_of_nonneg v sp
  have jj : J*J = X := by
    change X*S*(X*S) = X
    rw [mul_assoc,sj,mul_one]
  have g := mulC (adjC he hw) hw
  have ex : e*X = star w*w := by
    rw [show X = d + _ from rfl, mul_add,show d = _ - _ from rfl,mul_sub,g.1,
      mul_smul_comm,he.sq,mul_smul_comm,mul_one,sub_add_cancel]
  have xe : X*e = star w*w := by
    rw [show X = d + _ from rfl, add_mul,show d = _ - _ from rfl,sub_mul,g.2,
      smul_mul_assoc,he.sq,smul_mul_assoc,one_mul,sub_add_cancel]
  have ec : Commute e X := ex.trans xe.symm
  have es : Commute e S := U15.invSqrt_commute _ ec
  have ej : Commute e J := ec.mul_right es
  let p := w*S
  let H := e*J
  have hp : InCorner e p :=
    ⟨by rw [show p = w*S from rfl,← mul_assoc,hw.1],
     by rw [show p = w*S from rfl,mul_assoc,← es.eq,← mul_assoc,hw.2]⟩
  have hH : InCorner e H :=
    ⟨by rw [show H = e*J from rfl,← mul_assoc,he.sq],
     by rw [show H = e*J from rfl,mul_assoc,← ej.eq,← mul_assoc,he.sq]⟩
  have pp : star p*p = e := by
    change star (w*S)*(w*S) = e
    rw [star_mul,ss,mul_assoc,← mul_assoc (star w),← ex,mul_assoc e,← mul_assoc,
      ← es.eq,mul_assoc,sj,mul_one]
  have pc := mulC hp (adjC he hp)
  have pf : p*star p = e := by
    apply F.piece_eq (show Piece (p*star p) e from
      ⟨⟨by rw [← mul_assoc,mul_assoc p (star p),pp,hp.2], by rw [star_mul,star_star]⟩,
       pc.2,pc.1⟩) he
    rw [F.traceFacts.cyclic,pp]
  have hpos : 0 ≤ H := by
    have k := conjugate_nonneg jp e
    rwa [he.sa,hH.2] at k
  refine ⟨p,H,⟨hp,pp,pf⟩,hH,hpos,IsSelfAdjoint.of_nonneg hpos,?_,?_,?_,?_,?_⟩
  · change H*(e*J) = _
    rw [← mul_assoc,hH.2,show H = e*J from rfl,mul_assoc,jj,ex]
  · change p*(e*J) = _
    rw [← mul_assoc,hp.2,show p = w*S from rfl,mul_assoc,sj,mul_one]
  · have l := conjugate_le_conjugate lo e
    have u := conjugate_le_conjugate hi e
    change star e * ((1/8 : ℝ) • (1 : M)) * e ≤ star e * X * e at l
    change star e * X * e ≤ star e * ((3/8 : ℝ) • (1 : M)) * e at u
    rw [he.sa,ex,g.2,mul_smul_comm,mul_one,smul_mul_assoc,he.sq] at l u
    exact ⟨l,u⟩
  · have hs : InCorner e (e*S) :=
      ⟨by rw [← mul_assoc,he.sq],by rw [mul_assoc,← es.eq,← mul_assoc,he.sq]⟩
    refine ⟨e*S,hs,?_,?_⟩
    · change e*S*(e*J) = e
      rw [← mul_assoc,hs.2,mul_assoc,sj,mul_one]
    · rw [← mul_assoc,hH.2,show H = e*J from rfl,mul_assoc,js,mul_one]
  · have k := (contract he _).trans (sqrt_bound jp)
    rw [mul_sub,mul_smul_comm,mul_one,jj,show X = d + _ from rfl,add_sub_cancel_right] at k
    exact k

end Polar



/-! §13.6. 先在环境代数中求导，再由有界实线性映射压回角。 -/
abbrev E (e : M) := CornerSA e × CornerSA e
abbrev G (e : M) := CornerSub e

open Complex (I)

private theorem ii (x : M) : I • I • x = -x := by
  rw [smul_smul,Complex.I_mul_I,neg_one_smul]

private theorem normI (x : M) : ‖I • x‖ = ‖x‖ := by rw [norm_smul,Complex.norm_I,one_mul]

def realPart (he : Projection e) : G e →L[ℝ] CornerSA e :=
  let a := (U14.rectCorner e e).subtypeL
  let b := (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap.comp a
  ((1/2 : ℝ) • (a + b)).codRestrict (saSpace e) (by
    intro z
    change InCorner e ((1/2 : ℝ) • (z.val + star z.val)) ∧
      star ((1/2 : ℝ) • (z.val + star z.val)) = (1/2 : ℝ) • (z.val + star z.val)
    exact ⟨(U14.rectCorner e e).smul_mem _ ((U14.rectCorner e e).add_mem
      z.property (adjC he z.property)),by rw [star_smul,star_trivial,star_add,star_star,add_comm]⟩)

def imagPart (he : Projection e) : G e →L[ℝ] CornerSA e :=
  let a := (U14.rectCorner e e).subtypeL
  let b := (starL' ℝ : M ≃L[ℝ] M).toContinuousLinearMap.comp a
  ((1/2 : ℝ) • (I • (b - a))).codRestrict (saSpace e) (by
    intro z
    change InCorner e ((1/2 : ℝ) • I • (star z.val - z.val)) ∧
      star ((1/2 : ℝ) • I • (star z.val - z.val)) = (1/2 : ℝ) • I • (star z.val - z.val)
    refine ⟨(U14.rectCorner e e).smul_mem _ (iC ((U14.rectCorner e e).sub_mem
      (adjC he z.property) z.property)),?_⟩
    rw [star_smul,star_trivial,star_smul,Complex.star_def,Complex.conj_I,star_sub,
      star_star,neg_smul,← smul_neg,neg_sub])

def phaseR (he : Projection e) (a b : ℝ) : G e →L[ℝ] E e :=
  ((2/a) • imagPart he).prod ((-(2/b)) • realPart he)

def invConst (a b : ℝ) := max 1 (max ‖2/a‖ ‖2/b‖)

theorem phaseR_norm (he : Projection e) (a b : ℝ) : ‖phaseR he a b‖ ≤ invConst a b := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_left _ _))
  intro z
  have hi : ‖imagPart he z‖ ≤ ‖z‖ := by
    change ‖(1/2 : ℝ) • I • (star z.val - z.val)‖ ≤ ‖z.val‖
    rw [norm_smul,normI,Real.norm_of_nonneg (by norm_num)]
    linarith only [norm_sub_le (star z.val) z.val,norm_star z.val]
  have hr : ‖realPart he z‖ ≤ ‖z‖ := by
    change ‖(1/2 : ℝ) • (z.val + star z.val)‖ ≤ ‖z.val‖
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)]
    linarith only [norm_add_le z.val (star z.val),norm_star z.val]
  change max ‖(2/a) • imagPart he z‖ ‖(-(2/b)) • realPart he z‖ ≤ _
  rw [norm_smul,norm_smul,norm_neg]
  exact max_le (mul_le_mul (le_max_of_le_right (le_max_left _ _)) hi (norm_nonneg _)
    (le_trans zero_le_one (le_max_left _ _)))
    (mul_le_mul (le_max_of_le_right (le_max_right _ _)) hr (norm_nonneg _)
      (le_trans zero_le_one (le_max_left _ _)))

def mix (he : Projection e) (a b : ℝ) : M × M →L[ℝ] G e :=
  let f := a • ContinuousLinearMap.fst ℝ M M + I • (b • ContinuousLinearMap.snd ℝ M M)
  let g := (ContinuousLinearMap.mul ℝ M e).comp f
  (((ContinuousLinearMap.mul ℝ M).flip e).comp g).codRestrict (U14.rectCorner e e) (by
    intro z
    change InCorner e (e * f z * e)
    exact ⟨by rw [← mul_assoc,← mul_assoc,he.sq],by rw [mul_assoc,he.sq]⟩)

theorem mix_eval (he : Projection e) (a b : ℝ) (hx : InCorner e x) (hy : InCorner e y) :
    (mix he a b (x,y)).val = a • x + I • b • y := by
  change e * (a • x + I • b • y) * e = _
  rw [mul_add,mul_smul_comm,mul_smul_comm,mul_smul_comm,hx.1,hy.1,
    add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,hx.2,hy.2]

private theorem mix_bound (he : Projection e) (a b : ℝ) (z : M × M) :
    ‖mix he a b z‖ ≤ (‖a‖ + ‖b‖) * ‖z‖ := by
  let t := a • z.1 + I • b • z.2
  change ‖e*t*e‖ ≤ _
  calc
    _ ≤ ‖e*t‖ * ‖e‖ := norm_mul_le _ _
    _ ≤ ‖t‖ * 1 := mul_le_mul (contract he _) (U35.proj_norm he) (norm_nonneg _) (norm_nonneg _)
    _ ≤ _ := by
      rw [mul_one,add_mul]
      apply (norm_add_le _ _).trans
      rw [normI,norm_smul,norm_smul]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (norm_nonneg _))

def i₀ (e : M) : E e →L[ℝ] M :=
  I • ((saSpace e).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))
def i₁ (e : M) : E e →L[ℝ] M :=
  I • ((saSpace e).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))

def phaseL (he : Projection e) (a b : ℝ) : E e →L[ℝ] G e :=
  (mix he a b).comp ((1/2 : ℝ) • ((i₀ e).prod (i₁ e)))

theorem phaseL_eval (he : Projection e) (a b : ℝ) (v : E e) :
    (phaseL he a b v).val = I • ((a/2) • v.1.val) - (b/2) • v.2.val := by
  change (mix he a b ((1/2 : ℝ) • I • v.1.val, (1/2 : ℝ) • I • v.2.val)).val = _
  rw [mix_eval he a b ((U14.rectCorner e e).smul_mem _ (iC v.1.property.1))
    ((U14.rectCorner e e).smul_mem _ (iC v.2.property.1)),smul_smul,smul_smul b,
    smul_comm _ I,smul_comm (b * _) I,ii,sub_eq_add_neg,
    ← div_eq_mul_one_div,← div_eq_mul_one_div]

theorem phaseLR (he : Projection e) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    (phaseL he a b).comp (phaseR he a b) = ContinuousLinearMap.id ℝ (G e) := by
  apply ContinuousLinearMap.ext
  intro z
  apply Subtype.ext
  rw [ContinuousLinearMap.comp_apply,phaseL_eval]
  change I • ((a/2) • ((2/a) • (imagPart he z).val)) -
    (b/2) • ((-(2/b)) • (realPart he z).val) = z.val
  rw [smul_smul (a/2),smul_smul (b/2),show a/2 * (2/a) = 1 by field_simp,
    show b/2 * (-(2/b)) = -1 by field_simp; ring,one_smul,neg_one_smul,sub_neg_eq_add]
  change I • ((1/2 : ℝ) • I • (star z.val - z.val)) + (1/2 : ℝ) • (z.val + star z.val) = _
  rw [smul_comm I (1/2 : ℝ),ii,neg_sub,← smul_add,sub_add_add_cancel,
    ← two_smul ℝ,smul_smul,show (1/2 : ℝ)*2 = 1 by norm_num,one_smul]


def phasePhi (he : Projection e) (a b : ℝ) (P N : Fin 2 → M) (t : E e) : G e :=
  mix he a b (U15.expOp (i₀ e t) * P 0 - N 0, U15.expOp (i₁ e t) * P 1 - N 1)

def phaseD (he : Projection e) (a b : ℝ) (P : Fin 2 → M) (t : E e) : E e →L[ℝ] G e :=
  let D := fun (f : E e →L[ℝ] M) (j : Fin 2) =>
    ((fderiv ℝ U15.expOp (f t)).comp f).smulRight (P j)
  (mix he a b).comp ((D (i₀ e) 0).prod (D (i₁ e) 1))

theorem phase_deriv (he : Projection e) (a b : ℝ) (P N : Fin 2 → M) (t : E e) :
    HasFDerivAt (phasePhi he a b P N) (phaseD he a b P t) t := by
  have h (f : E e →L[ℝ] M) (j : Fin 2) :=
    (((((U15.differentiable_expOp (f t)).hasFDerivAt).comp t f.hasFDerivAt).mul_const'
      (P j)).sub_const (N j))
  exact (mix he a b).hasFDerivAt.comp t ((h (i₀ e) 0).prodMk (h (i₁ e) 1))

private theorem term_bound (he : Projection e) {H K V : M} {δ r t : ℝ}
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/2) (hh : ‖H - (1/2 : ℝ) • e‖ ≤ δ)
    (hk : ‖K‖ ≤ t) (ht : t ≤ 1) (hv : ‖V‖ ≤ r) (ve : V * e = V) :
    ‖fderiv ℝ U15.expOp K V * H - (1/2 : ℝ) • V‖ ≤
      (2 + Real.exp 1) * (δ + t) * r := by
  have hH : ‖H‖ ≤ 1 := by
    have h := norm_sub_norm_le H ((1/2 : ℝ) • e)
    rw [norm_smul,Real.norm_of_nonneg (by norm_num)] at h
    linarith only [h,hh,U35.proj_norm he,hs]
  have hd : HasFDerivAt U15.expOp (1 : M →L[ℝ] M) 0 := hasFDerivAt_exp_zero
  have h := (U15.expOp_bounds 1).lipD K (hk.trans ht) (0 : M)
    (show ‖(0 : M)‖ ≤ 1 by simp)
  rw [hd.fderiv,sub_zero] at h
  have hdv : ‖fderiv ℝ U15.expOp K V - V‖ ≤ Real.exp 1 * t * r :=
    ((fderiv ℝ U15.expOp K - 1).le_opNorm V).trans
      (mul_le_mul (h.trans (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le)) hv
        (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans hk)))
  have hr := (norm_nonneg _).trans hv
  have ht' := (norm_nonneg _).trans hk
  rw [show fderiv ℝ U15.expOp K V * H - (1/2 : ℝ) • V =
      (fderiv ℝ U15.expOp K V - V)*H + V*(H-(1/2 : ℝ) • e) by
        rw [sub_mul,mul_sub,mul_smul_comm,ve,sub_add_sub_cancel]]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_mul_le _ _).trans (mul_le_mul hdv hH (norm_nonneg _) (by positivity)))
    ((norm_mul_le _ _).trans (mul_le_mul hv hh (norm_nonneg _) hr))).trans ?_)
  linarith only [show 0 ≤ (δ + 2*t + Real.exp 1 * δ) * r by positivity]

def phaseBound (a b : ℝ) := 1 + (‖a‖ + ‖b‖) * (2 + Real.exp 1)

theorem phase_defect (he : Projection e) (a b : ℝ) {P : Fin 2 → M} {δ : ℝ}
    (hδ : 0 ≤ δ) (hs : δ ≤ 1/2) (hp : ∀ j, ‖P j - (1/2 : ℝ) • e‖ ≤ δ)
    (t : E e) (ht : ‖t‖ ≤ 1) :
    ‖phaseD he a b P t - phaseL he a b‖ ≤ phaseBound a b * (δ + ‖t‖) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold phaseBound; positivity)
  intro v
  let D := fun (f : E e →L[ℝ] M) (j : Fin 2) =>
    fderiv ℝ U15.expOp (f t) (f v) * P j
  let q := (D (i₀ e) 0, D (i₁ e) 1)
  let l := ((1/2 : ℝ) • i₀ e v, (1/2 : ℝ) • i₁ e v)
  change ‖mix he a b q - mix he a b l‖ ≤ _
  rw [← map_sub]
  have h₀ (v : E e) : ‖i₀ e v‖ ≤ ‖v‖ :=
    (normI v.1.val).le.trans (le_max_left _ _)
  have h₁ (v : E e) : ‖i₁ e v‖ ≤ ‖v‖ :=
    (normI v.2.val).le.trans (le_max_right _ _)
  have hq : ‖q-l‖ ≤ (2 + Real.exp 1) * (δ + ‖t‖) * ‖v‖ :=
    max_le (term_bound he hδ hs (hp 0) (h₀ t) ht (h₀ v) (iC v.1.property.1).2)
      (term_bound he hδ hs (hp 1) (h₁ t) ht (h₁ v) (iC v.2.property.1).2)
  apply (mix_bound he a b _).trans
  refine (mul_le_mul_of_nonneg_left hq (by positivity)).trans ?_
  unfold phaseBound
  linarith only [show 0 ≤ (δ + ‖t‖) * ‖v‖ by positivity]

theorem phase_deriv_base (he : Projection e) (a b : ℝ) :
    HasFDerivAt (phasePhi he a b (fun _ => (1/2 : ℝ) • e) (fun _ => (1/2 : ℝ) • e))
      (phaseL he a b) 0 := by
  let P := fun _ : Fin 2 => (1/2 : ℝ) • e
  have h := phase_defect he a b (P := P) (δ := 0) le_rfl (by norm_num)
    (fun j => by simp [P]) 0 (by simp)
  rw [norm_zero,add_zero,mul_zero] at h
  have k : ‖phaseD he a b P 0 - phaseL he a b‖ = 0 :=
    le_antisymm h (norm_nonneg (phaseD he a b P 0 - phaseL he a b))
  have g : phaseD he a b P 0 - phaseL he a b = 0 := by
    exact (@norm_eq_zero (E e →L[ℝ] G e) _ (phaseD he a b P 0 - phaseL he a b)).mp k
  rw [← sub_eq_zero.mp g]
  exact phase_deriv he a b P P 0

theorem phase_residual (he : Projection e) (a b : ℝ) {P N : Fin 2 → M} {δ : ℝ}
    (hδ : 0 ≤ δ) (hp : ∀ j, ‖P j - (1/2 : ℝ) • e‖ ≤ δ)
    (hn : ∀ j, ‖N j - (1/2 : ℝ) • e‖ ≤ δ) :
    ‖phasePhi he a b P N 0‖ ≤ phaseBound a b * δ := by
  have h (j) : ‖P j - N j‖ ≤ 2 * δ := by
    have u := norm_sub_le (P j - (1/2 : ℝ) • e) (N j - (1/2 : ℝ) • e)
    rw [sub_sub_sub_cancel_right] at u
    linarith only [u,hp j,hn j]
  rw [phasePhi,map_zero,map_zero,show U15.expOp (0 : M) = 1 from NormedSpace.exp_zero,
    one_mul,one_mul]
  apply (mix_bound he a b _).trans
  refine (mul_le_mul_of_nonneg_left (show ‖(P 0 - N 0,P 1 - N 1)‖ ≤ 2*δ from
    max_le (h 0) (h 1)) (by positivity)).trans ?_
  unfold phaseBound
  linarith only [hδ,show 0 ≤ (‖a‖ + ‖b‖) * Real.exp 1 * δ by positivity]

def phaseTol (a b : ℝ) :=
  min (1/2) (U14.uniformDelta (phaseBound a b) (invConst a b) 1)

theorem phaseTol_pos (a b : ℝ) : 0 < phaseTol a b :=
  lt_min (by norm_num) (U14.uniformDelta_pos (le_add_of_nonneg_right (by positivity))
    (le_max_left _ _) zero_lt_one)

def oscillate (e T : M) := e * U15.expOp (I • T)

theorem oscillate_unitary (he : Projection e) (T : CornerSA e) :
    CornerUnitary e (oscillate e T.val) := by
  have k : star (I • T.val) = -(I • T.val) := by
    rw [star_smul,Complex.star_def,Complex.conj_I,T.property.2,neg_smul]
  exact (cornerExp he (iC T.property.1) k).2.1

theorem phasePhi_eval (he : Projection e) (a b : ℝ) {P N : Fin 2 → M}
    (p : ∀ j, InCorner e (P j)) (n : ∀ j, InCorner e (N j)) (t : E e) :
    (phasePhi he a b P N t).val = a • (oscillate e t.1.val * P 0 - N 0) +
      I • b • (oscillate e t.2.val * P 1 - N 1) := by
  change e * (a • (U15.expOp (I • t.1.val) * P 0 - N 0) +
    I • b • (U15.expOp (I • t.2.val) * P 1 - N 1)) * e = _
  simp only [add_mul,smul_mul_assoc,sub_mul,mul_assoc,(p _).2,(n _).2,
    mul_add,mul_smul_comm,mul_sub,(n _).1,oscillate]

/-- (13.3)，乘法顺序为角指数左乘正平方根。 -/
theorem solve_moduli (he : Projection e) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0)
    (P N : Fin 2 → M) (p : ∀ j, InCorner e (P j)) (n : ∀ j, InCorner e (N j))
    (hp : ∀ j, ‖P j - (1/2 : ℝ) • e‖ ≤ phaseTol a b)
    (hn : ∀ j, ‖N j - (1/2 : ℝ) • e‖ ≤ phaseTol a b) :
    ∃ t : E e, a • (oscillate e t.1.val * P 0 - N 0) +
      I • b • (oscillate e t.2.val * P 1 - N 1) = 0 := by
  have hB : 1 ≤ phaseBound a b := le_add_of_nonneg_right (by positivity)
  have hC : 1 ≤ invConst a b := le_max_left _ _
  have hd := (phaseTol_pos a b).le
  obtain ⟨_,_,t,_,hz,_⟩ := U14.small_residual_uniform hB hC zero_lt_one hd
    (min_le_right _ _) (phasePhi he a b P N) (phaseL he a b) (phaseR he a b)
    (phaseD he a b P) (phaseLR he ha hb) (phaseR_norm he a b)
    (phase_residual he a b hd hp hn) (fun v _ => phase_deriv he a b P N v)
    (fun v hv => phase_defect he a b hd (min_le_left _ _) hp v
      (by simpa only [Metric.mem_closedBall,dist_zero_right] using hv))
  exact ⟨t,(phasePhi_eval he a b p n t).symm.trans (congrArg (fun z : G e => z.val) hz)⟩


private theorem cuStar (he : Projection e) (h : CornerUnitary e x) :
    CornerUnitary e (star x) :=
  ⟨adjC he h.1,by rw [star_star,h.2.2],by rw [star_star,h.2.1]⟩

private theorem cuMul (hx : CornerUnitary e x) (hy : CornerUnitary e y) :
    CornerUnitary e (x*y) := by
  refine ⟨mulC hx.1 hy.1,?_,?_⟩
  · rw [star_mul,← mul_assoc,mul_assoc (star y),hx.2.1,mul_assoc,hy.1.1,hy.2.1]
  · rw [star_mul,← mul_assoc,mul_assoc x,hy.2.2,hx.1.2,hx.2.2]

private theorem cuNeg (h : CornerUnitary e x) : CornerUnitary e (-x) :=
  ⟨(U14.rectCorner e e).neg_mem h.1,by rw [star_neg,neg_mul_neg,h.2.1],
    by rw [star_neg,neg_mul_neg,h.2.2]⟩

private theorem cuI (h : CornerUnitary e x) : CornerUnitary e (I • x) := by
  refine ⟨iC h.1,?_,?_⟩ <;>
    rw [star_smul,Complex.star_def,Complex.conj_I,neg_smul]
  · rw [neg_mul,smul_mul_assoc,mul_smul_comm,ii,neg_neg,h.2.1]
  · rw [mul_neg,smul_mul_assoc,mul_smul_comm,ii,neg_neg,h.2.2]

private theorem cancelPolar {p H : M} (h : Polar e w p H) :
    star p * w = H := by
  rw [← h.factor,← mul_assoc,h.unitary.2.1,h.mem.1]

/-- 保留极部分、模、相位和四条显式乘子公式。 -/
structure PhaseOut (e : M) (a b : ℝ) (wp wn up un : Fin 2 → M) : Prop where
  pos : ∀ j, CornerUnitary e (up j)
  neg : ∀ j, CornerUnitary e (un j)
  cancel : a • (up 0 * wp 0 + un 0 * wn 0) + b • (up 1 * wp 1 + un 1 * wn 1) = 0
  phases : ∃ (t : E e) (p q H K : Fin 2 → M),
    (∀ j, Polar e (wp j) (p j) (H j)) ∧ (∀ j, Polar e (wn j) (q j) (K j)) ∧
    a • (oscillate e t.1.val * H 0 - K 0) + I • b • (oscillate e t.2.val * H 1 - K 1) = 0 ∧
    up 0 = oscillate e t.1.val * star (p 0) ∧ un 0 = -(e * star (q 0)) ∧
    up 1 = (I • oscillate e t.2.val) * star (p 1) ∧ un 1 = (-I) • (e * star (q 1))

def PhaseAccuracy (a b ε : ℝ) : Prop :=
  ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (_F : II1 M) {e : M},
    Projection e → ∀ wp wn : Fin 2 → M,
    (∀ j, InCorner e (wp j)) → (∀ j, InCorner e (wn j)) →
    (∀ j, ‖star (wp j)*wp j - (1/4 : ℝ) • e‖ < ε) →
    (∀ j, ‖star (wn j)*wn j - (1/4 : ℝ) • e‖ < ε) →
    ∃ up un, PhaseOut e a b wp wn up un

theorem solve_phase {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1/8 ∧ PhaseAccuracy.{u} a b ε := by
  let ε := min (1/8) (phaseTol a b / 2)
  have le : ε ≤ 1/8 := min_le_left _ _
  refine ⟨ε,lt_min (by norm_num) (half_pos (phaseTol_pos a b)),le,?_⟩
  intro M _ _ F e he wp wn cp cn hp hn
  choose p H h using fun j => corner_polar F he (cp j) ((hp j).trans_le le)
  choose q K k using fun j => corner_polar F he (cn j) ((hn j).trans_le le)
  have small {w p H : M} (h : Polar e w p H)
      (l : ‖star w*w - (1/4 : ℝ) • e‖ < ε) :
      ‖H - (1/2 : ℝ) • e‖ ≤ phaseTol a b :=
    h.estimate.trans (by linarith only [l,show ε ≤ phaseTol a b / 2 from min_le_right _ _])
  obtain ⟨t,ht⟩ := solve_moduli he ha hb H K (fun j => (h j).mem) (fun j => (k j).mem)
    (fun j => small (h j) (hp j)) (fun j => small (k j) (hn j))
  let x := oscillate e t.1.val
  let y := oscillate e t.2.val
  let up := ![x * star (p 0), (I • y) * star (p 1)]
  let un := ![-(e * star (q 0)), (-I) • (e * star (q 1))]
  have uq (j) := cuStar he (k j).unitary
  have vp (j) := cuStar he (h j).unitary
  refine ⟨up,un,?_,?_,?_,t,p,q,H,K,h,k,ht,rfl,rfl,rfl,rfl⟩
  · intro j
    fin_cases j
    · exact cuMul (oscillate_unitary he t.1) (vp 0)
    · exact cuMul (cuI (oscillate_unitary he t.2)) (vp 1)
  · intro j
    fin_cases j
    · change CornerUnitary e (-(e * star (q 0)))
      rw [(uq 0).1.1]
      exact cuNeg (uq 0)
    · change CornerUnitary e ((-I) • (e * star (q 1)))
      rw [(uq 1).1.1,neg_smul]
      exact cuNeg (cuI (uq 1))
  · change a • (x * star (p 0) * wp 0 + -(e * star (q 0)) * wn 0) +
      b • ((I • y) * star (p 1) * wp 1 + ((-I) • (e * star (q 1))) * wn 1) = 0
    rw [(uq 0).1.1,(uq 1).1.1,neg_mul,neg_smul,neg_mul,
      mul_assoc x,mul_assoc (I • y),cancelPolar (h 0),cancelPolar (h 1),cancelPolar (k 0),
      smul_mul_assoc I (star _),cancelPolar (k 1),smul_mul_assoc,
      ← sub_eq_add_neg,← sub_eq_add_neg,← smul_sub,smul_comm b I]
    exact ht


/-! §13.5. 四个角酉元的直和，误差行保持不动。 -/
section Rotation
variable {Z Y : M} {v U : Fin 4 → M} {d : Fin 4 → ℝ}

def rotation (Z : M) (v U : Fin 4 → M) :=
  Z + ∑ i, v i * U i * star (v i)

private theorem adjRot (hz : Projection Z) (v U : Fin 4 → M) :
    star (rotation Z v U) = rotation Z v (fun i => star (U i)) := by
  simp only [rotation,star_add,star_sum,star_mul,star_star,hz.sa,mul_assoc]

variable (hv : ColFrame e v) (hz : Projection Z) (sz : frameProj v * Z = 0)
  (hu : ∀ i, CornerUnitary e (U i))
include hv hz sz

private theorem zcol (i) : Z * v i = 0 := by
  rw [← hv.fix i,← mul_assoc,rev_prod hv.projection hz sz,zero_mul]

private theorem rotZ (U : Fin 4 → M) : rotation Z v U * Z = Z := by
  have k (i) : star (v i) * Z = 0 := by
    simpa only [star_mul,hz.sa,star_zero] using congrArg star (zcol hv hz sz i)
  simp only [rotation,add_mul,hz.sq,Finset.sum_mul,mul_assoc,k,mul_zero,
    Finset.sum_const_zero,add_zero]

include hu

theorem rotation_col (i) : rotation Z v U * v i = v i * U i := by
  rw [rotation,add_mul,zcol hv hz sz,zero_add,Finset.sum_mul,Fintype.sum_eq_single i]
  · rw [mul_assoc,(hv.equivBy i).initial,mul_assoc,(hu i).1.2]
  · intro j h
    rw [mul_assoc,hv.gram,if_neg h,mul_zero]

private theorem rotRight :
    rotation Z v U * (frameProj v + Z) = rotation Z v U := by
  rw [mul_add,rotZ hv hz sz,frameProj,Finset.mul_sum]
  simp only [← mul_assoc,rotation_col hv hz sz hu]
  exact add_comm _ _

private theorem rotProduct {V : Fin 4 → M} (h : ∀ i, U i * V i = e) :
    rotation Z v U * rotation Z v V = frameProj v + Z := by
  conv_lhs => rhs; unfold rotation
  rw [mul_add,rotZ hv hz sz,Finset.mul_sum,add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,← mul_assoc,rotation_col hv hz sz hu,mul_assoc (v i),h,hv.onSrc]

theorem rotation_unitary : CornerUnitary (frameProj v + Z) (rotation Z v U) := by
  have h (i) := cuStar hv.proj (hu i)
  have hs := congrArg star (rotRight hv hz sz h)
  have eq : rotation Z v (fun i => star (U i)) = star (rotation Z v U) :=
    (adjRot hz v U).symm
  rw [eq,star_mul,star_add,hv.projection.sa,hz.sa,star_star] at hs
  refine ⟨⟨hs,rotRight hv hz sz hu⟩,?_,?_⟩
  · rw [adjRot hz]
    exact rotProduct hv hz sz h (fun i => (hu i).2.1)
  · rw [adjRot hz]
    exact rotProduct hv hz sz hu (fun i => (hu i).2.2)

omit hu hz sz in
theorem scalar_compression (hd : coords v v Y = Matrix.diagonal (fun i => d i • e)) :
    comp (frameProj v) Y = ∑ i, d i • (v i * star (v i)) := by
  have t (i j) : star (v i) * Y * v j = if i = j then d i • e else 0 :=
    (congrFun (congrFun hd i) j).trans (Matrix.diagonal_apply _ _ _)
  rw [comp,frameProj,Finset.sum_mul,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum,Fintype.sum_eq_single i]
  · rw [← mul_assoc,mul_assoc (v i) (star _),mul_assoc (v i),t,if_pos rfl,
      mul_smul_comm,hv.onSrc,smul_mul_assoc]
  · intro j h
    rw [← mul_assoc,mul_assoc (v i) (star _),mul_assoc (v i),t,if_neg (Ne.symm h),
      mul_zero,zero_mul]

theorem rotation_commute (hs : comp (frameProj v + Z) Y = comp (frameProj v) Y + comp Z Y)
    (hd : coords v v Y = Matrix.diagonal (fun i => d i • e)) :
    rotation Z v U * comp (frameProj v + Z) Y =
      comp (frameProj v + Z) Y * rotation Z v U := by
  let W := rotation Z v U
  have wz : W*Z = Z := rotZ hv hz sz _
  have zw : Z*W = Z := by
    have h : star W * Z = Z := by rw [show W = _ from rfl,adjRot hz,rotZ hv hz sz]
    simpa only [star_mul,hz.sa,star_star] using congrArg star h
  have right (i) : star (v i) * W = U i * star (v i) := by
    have h : star W * v i = v i * star (U i) := by
      rw [show W = rotation Z v U from rfl,adjRot hz]
      exact rotation_col hv hz sz (fun j => cuStar hv.proj (hu j)) i
    simpa only [star_mul,star_star] using congrArg star h
  rw [hs,scalar_compression hv hd,mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    rw [mul_smul_comm,smul_mul_assoc,← mul_assoc,rotation_col hv hz sz hu,
      mul_assoc (v i) (star _),right,mul_assoc]
  · change W * (Z*Y*Z) = Z*Y*Z*W
    rw [← mul_assoc,← mul_assoc,wz,mul_assoc _ Z,zw]

end Rotation


section Transfer
variable {D W Y p q : M}

def move (W p : M) := W*p*star W

private theorem move_add (W p q : M) : move W (p+q) = move W p + move W q := by
  rw [move,mul_add,add_mul]; rfl

private theorem move_image (W w : M) :
    move W (w*star w) = W*w*star (W*w) := by
  rw [move,star_mul,← mul_assoc,← mul_assoc]

private theorem move_mul (h : CornerUnitary D W) (hp : Piece p D) (q : M) :
    move W p * move W q = move W (p*q) := by
  rw [move,move,move,← mul_assoc,← mul_assoc,mul_assoc (W*p),h.2.1,mul_assoc W,
    hp.right,mul_assoc W]

private theorem move_piece (hd : Projection D) (h : CornerUnitary D W) (hp : Piece p D) :
    Piece (move W p) D := by
  have adj := adjC hd h.1
  exact ⟨⟨by rw [move_mul h hp,hp.proj.sq],
    by rw [move,star_mul,star_mul,star_star,hp.proj.sa,mul_assoc]⟩,
    by rw [move,mul_assoc,adj.2],by rw [move,← mul_assoc,← mul_assoc,h.1.1]⟩

private theorem move_orth (h : CornerUnitary D W) (hp : Piece p D) (k : p*q=0) :
    move W p * move W q = 0 := by rw [move_mul h hp,k,move,mul_zero,zero_mul]

private theorem move_trace [WStarAlgebra M] (F : II1 M) (h : CornerUnitary D W)
    (hp : Piece p D) : F.tr (move W p) = F.tr p := by
  rw [move,F.traceFacts.cyclic,← mul_assoc,h.2.1,hp.left]

private theorem move_form (hd : Projection D) (h : CornerUnitary D W)
    (hc : W * comp D Y = comp D Y * W) :
    star W * Y * W = comp D Y := by
  have adj := adjC hd h.1
  calc
    _ = star W * (comp D Y * W) := by
      rw [comp,mul_assoc _ D W,h.1.1,← mul_assoc,← mul_assoc,adj.2]
    _ = _ := by rw [← hc,← mul_assoc,h.2.1,comp,← mul_assoc,← mul_assoc,hd.sq]

private theorem move_zero (hf : star W * Y * W = comp D Y) (hp : Piece p D)
    (k : comp p Y = 0) : comp (move W p) Y = 0 := by
  calc
    _ = W * (p * (star W * Y * W) * p) * star W := by simp only [comp,move,mul_assoc]
    _ = 0 := by
      rw [hf,comp,← mul_assoc p,← mul_assoc p,hp.right,mul_assoc _ D p,hp.left,
        show p*Y*p=0 from k,mul_zero,zero_mul]

private theorem imagePiece (hd : Projection D) (hw : D*w = w)
    (hp : Projection (w*star w)) : Piece (w*star w) D := by
  have ha : star w * D = star w := by simpa only [star_mul,hd.sa] using congrArg star hw
  exact ⟨hp,by rw [mul_assoc,ha],by rw [← mul_assoc,hw]⟩

end Transfer

section Sync
variable [WStarAlgebra M] {F : II1 M} {Y Z A B : M} {v U : Fin 4 → M}
  {ε : ℝ} {d : Fin 4 → ℝ}

/-- 同步搬动后的三个像，保留列本身。 -/
structure Moved (F : II1 M) (e Y S Z w U₁ U₂ : M) : Prop where
  initial : star w*w=e
  scalar : Piece (w*star w) S
  zero : star w*Y*w=0
  first : Piece U₁ (S+Z)
  second : Piece U₂ (S+Z)
  orth : U₁*U₂=0
  orth₁ : U₁*(w*star w)=0
  orth₂ : U₂*(w*star w)=0
  zero₁ : comp U₁ Y=0
  zero₂ : comp U₂ Y=0
  mass₁ : F.tr U₁=5*F.tr Z
  mass₂ : F.tr U₂=5*F.tr Z
  cover : U₁+U₂+w*star w=S+Z

theorem synchronize (hv : ColFrame e v) (hz : Projection Z) (sz : frameProj v*Z=0)
    (hs : comp (frameProj v + Z) Y = comp (frameProj v) Y + comp Z Y)
    (hd : coords v v Y = Matrix.diagonal (fun i => d i • e))
    (hu : ∀ i, CornerUnitary e (U i)) (H : U45.FourRowsOut F e Y Z v ε w A B) :
    let W := rotation Z v U
    CornerUnitary (frameProj v + Z) W ∧
    W * comp (frameProj v + Z) Y = comp (frameProj v + Z) Y * W ∧
    Moved F e Y (frameProj v) Z (W*w) (move W A) (move W B) := by
  let W := rotation Z v U
  let S := frameProj v
  have hD : Projection (S+Z) := merge_proj hv.projection hz sz
  have h : CornerUnitary (S+Z) W := rotation_unitary hv hz sz hu
  have hc := rotation_commute hv hz sz hu hs hd
  have hf := move_form hD h hc
  have ws : (S+Z)*w=w := by rw [add_mul,H.scalar,H.noZ,add_zero]
  have sw : star w*(S+Z)=star w := by
    simpa only [star_mul,hD.sa] using congrArg star ws
  have rw' : (W*w)*star (W*w) = move W (w*star w) := (move_image W w).symm
  have zw : Z*W=Z := by
    have eq : star W * Z = Z := by rw [show W = _ from rfl,adjRot hz,rotZ hv hz sz]
    simpa only [star_mul,hz.sa,star_star] using congrArg star eq
  have sup : S*(W*w)=W*w := by
    have k : (S+Z)*(W*w)=W*w := by rw [← mul_assoc,h.1.1]
    rwa [add_mul,← mul_assoc Z,zw,H.noZ,add_zero] at k
  refine ⟨h,hc,?_,imagePiece hv.projection sup (rw'.symm ▸ (move_piece hD h H.pieceTotal).proj),
    ?_,move_piece hD h H.piece₁,move_piece hD h H.piece₂,move_orth h H.piece₁ H.orth₁₂,
    ?_,?_,move_zero hf H.piece₁ H.zero₁,move_zero hf H.piece₂ H.zero₂,
    (move_trace F h H.piece₁).trans H.mass₁,(move_trace F h H.piece₂).trans H.mass₂,?_⟩
  · rw [star_mul,mul_assoc,← mul_assoc (star W),h.2.1,ws,H.initial]
  · calc
      _ = star w * (star W * Y * W) * w := by simp only [W,star_mul,mul_assoc]
      _ = 0 := by
        rw [hf,comp,← mul_assoc (star w),← mul_assoc (star w),sw,mul_assoc _ (S+Z),ws,H.zero]
  · rw [rw',move_orth h H.piece₁ H.orth₁W]
  · rw [rw',move_orth h H.piece₂ H.orth₂W]
  · rw [rw',← move_add,← move_add,H.cover,move,h.1.2,h.2.2]

end Sync


def posCoord (v : Fin 4 → M) (w : M) : Fin 2 → M :=
  ![star (v 2)*w,star (v 3)*w]

def negCoord (v : Fin 4 → M) (w : M) : Fin 2 → M :=
  ![star (v 1)*w,star (v 0)*w]

def rowUnits (up un : Fin 2 → M) : Fin 4 → M := ![un 1,un 0,up 0,up 1]

variable {a : MomentData 3} {s : ScalarModel a} [WStarAlgebra M] {F : II1 M}
  {R L Y old ext Z z U₁ U₂ : M} {r ε : ℝ}

section Adjust
variable {w₀ A B : M} {up un : Fin 2 → M}

omit [WStarAlgebra M] in
private theorem units_ok {wp wn : Fin 2 → M} {a b : ℝ}
    (h : PhaseOut e a b wp wn up un) : ∀ i, CornerUnitary e (rowUnits up un i) := by
  intro i
  fin_cases i
  · exact h.neg 1
  · exact h.neg 0
  · exact h.pos 0
  · exact h.pos 1

omit [WStarAlgebra M] in
private theorem splitCoord {v : Fin 4 → M} {P : M → Prop}
    (h : ∀ i, P (star (v i)*w₀)) :
    (∀ j, P (posCoord v w₀ j)) ∧ (∀ j, P (negCoord v w₀ j)) := by
  constructor <;> intro j <;> fin_cases j
  · exact h 2
  · exact h 3
  · exact h 1
  · exact h 0

variable (T : AuxThreePairs s F R L Y old ext r e z)
  (hz : Piece Z old)
  (H : U45.FourRowsOut F e Y Z (cols4 s R (L*Y*R) z) ε w₀ A B)
include T hz H

theorem boundary_cancel
    (h : PhaseOut e (c s 0) (c s 1) (posCoord (cols4 s R (L*Y*R) z) w₀)
      (negCoord (cols4 s R (L*Y*R) z) w₀) up un) :
    star (b_A s R (L*Y*R) z) * Y *
      (rotation Z (cols4 s R (L*Y*R) z) (rowUnits up un) * w₀) = 0 := by
  let v := cols4 s R (L*Y*R) z
  let W := rotation Z v (rowUnits up un)
  let p := fun j => up j * posCoord v w₀ j
  let n := fun j => un j * negCoord v w₀ j
  have hc := rotation_col T.frame hz.proj (T.oldSlice hz).2.1 (units_ok h)
  have parts := splitCoord (P := InCorner e) H.coord
  have eq : W*w₀ = ∑ j, (sPos s R (L*Y*R) z j * p j + sNeg s R (L*Y*R) z j * n j) := by
    calc
      _ = W * (∑ i, v i * (star (v i) * w₀)) := congrArg (W * ·) H.expand
      _ = ∑ i, (v i * rowUnits up un i) * (star (v i) * w₀) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_assoc,hc]
      _ = _ := by
        simp only [Fin.sum_univ_four,Fin.sum_univ_two,p,n,negCoord,posCoord,rowUnits,v,
          cols4_order,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_succ,mul_assoc]
        abel
  rw [eq,T.coupling_sum p n (fun j => mulC (h.pos j).1 (parts.1 j))
    (fun j => mulC (h.neg j).1 (parts.2 j)),Fin.sum_univ_two]
  exact h.cancel

/-- 同一 W 搬动三项。给定 U45 的输出即可作此步，不需要 Z 位于上排。 -/
theorem adjust (hp : PhaseAccuracy.{u} (c s 0) (c s 1) ε) :
    let v := cols4 s R (L*Y*R) z
    let S := S_A s R (L*Y*R) z
    ∃ up un, PhaseOut e (c s 0) (c s 1) (posCoord v w₀) (negCoord v w₀) up un ∧
      let W := rotation Z v (rowUnits up un)
      CornerUnitary (S+Z) W ∧ W * comp (S+Z) Y = comp (S+Z) Y * W ∧
      Moved F e Y S Z (W*w₀) (move W A) (move W B) ∧
      star (b_A s R (L*Y*R) z) * Y * (W*w₀) = 0 := by
  have hc := splitCoord (P := InCorner e) H.coord
  have hn := splitCoord (P := fun x => ‖star x*x-(1/4 : ℝ) • e‖ < ε) H.error
  obtain ⟨up,un,h⟩ := hp F T.source _ _ hc.1 hc.2 hn.1 hn.2
  obtain ⟨_,sz,_,_,_,_,_,_,_,_,hs⟩ := T.oldSlice hz
  obtain ⟨hu,hw,hm⟩ := synchronize T.frame hz.proj sz hs T.diag (units_ok h) H
  exact ⟨up,un,h,hu,hw,hm,boundary_cancel T hz H h⟩

end Adjust


/-! §13.7. 四个投影和同侧全部避让等式。 -/

/-- 保留原始三项与相位见证，以便从输出读回构造。 -/
def Realization (s : ScalarModel a) (F : II1 M) (R L Y Z e z w U₁ U₂ : M) : Prop :=
  let v := cols4 s R (L*Y*R) z
  let S := S_A s R (L*Y*R) z
  ∃ (ε : ℝ) (w₀ A B : M) (up un : Fin 2 → M),
    0 < ε ∧ ε ≤ 1/8 ∧ U45.FourRowsOut F e Y Z v ε w₀ A B ∧
    PhaseOut e (c s 0) (c s 1) (posCoord v w₀) (negCoord v w₀) up un ∧
    let W := rotation Z v (rowUnits up un)
    CornerUnitary (S+Z) W ∧ W * comp (S+Z) Y = comp (S+Z) Y * W ∧
    w = W*w₀ ∧ U₁ = move W A ∧ U₂ = move W B

structure AuxLemmaOut (s : ScalarModel a) (F : II1 M) (R L Y old ext Z : M)
    (r : ℝ) (e z w d U₁ U₂ : M) : Prop where
  rows : AuxThreePairs s F R L Y old ext r e z
  realization : Realization s F R L Y Z e z w U₁ U₂
  initial : star w*w=e
  scalar : Piece (w*star w) (S_A s R (L*Y*R) z)
  zeroW : star w*Y*w=0
  bYw : star (b_A s R (L*Y*R) z)*Y*w=0
  wYb : star w*Y*b_A s R (L*Y*R) z=0
  boundaryCross : B_A s R (L*Y*R) z*Y*(w*star w)=0
  d_eq : d = B_A s R (L*Y*R) z + w*star w
  pieceD : Piece d (P_A s R (L*Y*R) z)
  piece₁ : Piece U₁ (S_A s R (L*Y*R) z + Z)
  piece₂ : Piece U₂ (S_A s R (L*Y*R) z + Z)
  projD : Projection d
  projN : Projection (N_A s R (L*Y*R) z)
  proj₁ : Projection U₁
  proj₂ : Projection U₂
  orthDN : d * N_A s R (L*Y*R) z = 0
  orthD₁ : d * U₁ = 0
  orthD₂ : d * U₂ = 0
  orthN₁ : N_A s R (L*Y*R) z * U₁ = 0
  orthN₂ : N_A s R (L*Y*R) z * U₂ = 0
  orth₁₂ : U₁ * U₂ = 0
  cover : d + N_A s R (L*Y*R) z + U₁ + U₂ = P_A s R (L*Y*R) z + Z
  remainder : U₁ + U₂ = S_A s R (L*Y*R) z + Z - w*star w
  traceP : F.tr (P_A s R (L*Y*R) z) = 18*r
  traceD : F.tr d = 6*r
  traceN : F.tr (N_A s R (L*Y*R) z) = 3*r
  trace₁ : F.tr U₁ = 5*r
  trace₂ : F.tr U₂ = 5*r
  zeroD : comp d Y = 0
  zeroN : comp (N_A s R (L*Y*R) z) Y = 0
  zero₁ : comp U₁ Y = 0
  zero₂ : comp U₂ Y = 0
  outN : (R+L-old-P_A s R (L*Y*R) z)*Y*N_A s R (L*Y*R) z=0
  outS : (R+L-old-P_A s R (L*Y*R) z)*Y*S_A s R (L*Y*R) z=0
  outZ : (R+L-old-P_A s R (L*Y*R) z)*Y*Z=0
  out₁ : (R+L-old-P_A s R (L*Y*R) z)*Y*U₁=0
  out₂ : (R+L-old-P_A s R (L*Y*R) z)*Y*U₂=0
  outside : (R+L-old-P_A s R (L*Y*R) z)*Y*(N_A s R (L*Y*R) z + U₁ + U₂)=0
  nY₁ : N_A s R (L*Y*R) z*Y*U₁=0
  nY₂ : N_A s R (L*Y*R) z*Y*U₂=0
  firstYn : U₁*Y*N_A s R (L*Y*R) z=0
  secondYn : U₂*Y*N_A s R (L*Y*R) z=0
  oldP : old*P_A s R (L*Y*R) z=0
  oldD : old*d=0
  oldYp : old*Y*P_A s R (L*Y*R) z=0
  pYold : P_A s R (L*Y*R) z*Y*old=0
  oldYd : old*Y*d=0
  dYold : d*Y*old=0
  extP : ext*P_A s R (L*Y*R) z=0
  extD : ext*d=0
  avoidJ : ∀ J, Piece J old → J*Y*Z=0 → J*Y*U₁=0 ∧ J*Y*U₂=0

omit [WStarAlgebra M] in
private theorem cutR {p q x : M} (h : Piece p q) (k : x*q=0) : x*p=0 := by
  rw [← h.left,← mul_assoc,k,zero_mul]

omit [WStarAlgebra M] in
private theorem imageCross {b w Y : M} (h : star b * Y * w = 0) :
    b*star b*Y*(w*star w)=0 := by
  rw [← mul_assoc,mul_assoc b (star b),mul_assoc b,h,mul_zero,zero_mul]

omit [WStarAlgebra M] in
private theorem zeroD {b w Y : M} (bb : star b * Y * b = 0)
    (bw : star b * Y * w = 0) (wb : star w * Y * b = 0) (ww : star w * Y * w = 0) :
    comp (b*star b+w*star w) Y = 0 := by
  simp only [comp,add_mul,mul_add,imageCross bb,imageCross bw,imageCross wb,imageCross ww,add_zero]

theorem assemble_output (T : AuxThreePairs s F R L Y old ext r e z)
    (hy : star Y=Y) (hz : Piece Z old) (tz : F.tr Z=r) (ho : (R+L-old)*Y*Z=0)
    (m : Moved F e Y (S_A s R (L*Y*R) z) Z w U₁ U₂)
    (hw : star (b_A s R (L*Y*R) z)*Y*w=0)
    (realized : Realization s F R L Y Z e z w U₁ U₂) :
    AuxLemmaOut s F R L Y old ext Z r e z w (B_A s R (L*Y*R) z + w*star w) U₁ U₂ := by
  let P := P_A s R (L*Y*R) z
  let B := B_A s R (L*Y*R) z
  let N := N_A s R (L*Y*R) z
  let S := S_A s R (L*Y*R) z
  let d := B+w*star w
  have wb : star w*Y*b_A s R (L*Y*R) z=0 := by
    simpa only [star_mul,star_star,hy,star_zero,mul_assoc] using congrArg star hw
  have bw := cutR m.scalar T.bs
  have wp := m.scalar.trans T.sPiece
  have dp : Piece d P :=
    ⟨merge_proj T.bPiece.proj m.scalar.proj bw,
      by rw [show d = B + _ from rfl,add_mul,T.bPiece.right,wp.right],
      by rw [show d = B + _ from rfl,mul_add,T.bPiece.left,wp.left]⟩
  obtain ⟨_,_,nz,bz,_⟩ := T.oldSlice hz
  have ns : N*(S+Z)=0 := by rw [mul_add,T.ns,nz,add_zero]
  have bs : B*(S+Z)=0 := by rw [mul_add,T.bs,bz,add_zero]
  have du {U : M} (h : Piece U (S+Z)) (k : U * (w*star w) = 0) : d*U=0 := by
    rw [show d = _ + _ from rfl,add_mul,cutR h bs,rev_prod h.proj m.scalar.proj k,add_zero]
  obtain ⟨on',os,_⟩ := T.outside
  obtain ⟨oz,_,_,cut⟩ := T.exitSlice hz ho
  obtain ⟨o₁,n₁⟩ := cut _ m.first
  obtain ⟨o₂,n₂⟩ := cut _ m.second
  have a₁ : U44.Apart Y N U₁ := ⟨cutR m.first ns,n₁⟩
  have a₂ : U44.Apart Y N U₂ := ⟨cutR m.second ns,n₂⟩
  refine ⟨T,realized,m.initial,m.scalar,m.zero,hw,wb,imageCross hw,rfl,dp,m.first,m.second,
    dp.proj,T.nPiece.proj,m.first.proj,m.second.proj,?_,du m.first m.orth₁,du m.second m.orth₂,
    a₁.orth,a₂.orth,m.orth,?_,eq_sub_iff_add_eq.mpr m.cover,T.traceP,?_,T.traceN,
    m.mass₁.trans (by rw [tz]),m.mass₂.trans (by rw [tz]),
    zeroD T.boundaryZero hw wb m.zero,T.kernel,m.zero₁,m.zero₂,on',os,oz,o₁,o₂,?_,n₁,n₂,
    (a₁.symm hy T.nPiece.proj m.first.proj).cross,(a₂.symm hy T.nPiece.proj m.second.proj).cross,
    T.oldP,cutR dp T.oldP,T.oldYp,T.pYold,dp.restrict T.oldYp,?_,T.extP,cutR dp T.extP,?_⟩
  · rw [add_mul,T.bn,rev_prod T.nPiece.proj m.scalar.proj (cutR m.scalar T.ns),add_zero]
  · rw [T.decomp,add_assoc _ (S_A ..) Z,← m.cover]
    abel
  · rw [map_add,T.traceB,F.traceFacts.cyclic,m.initial,T.traceSource]
    ring
  · rw [mul_add,mul_add,on',o₁,o₂,add_zero,add_zero]
  · change d*Y*old = 0
    rw [← dp.right,mul_assoc d P Y,mul_assoc,T.pYold,mul_zero]
  · intro J hj h
    exact ⟨(T.avoidJ hj h).2 _ m.first,(T.avoidJ hj h).2 _ m.second⟩


/-- 一般正权模型。所有门槛均先于代数、迹、行质量和窗口投影。 -/
theorem aux_row_lemma (a : MomentData 3) (hp : IsAllPos a.w) (s : ScalarModel a) :
    ∃ δ εwin : ℝ, 0 < δ ∧ 0 < εwin ∧ U40.windowError 3 εwin ≤ U40.tolEps a ∧
      ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
        {R L Y old ext Z : M} {r : ℝ} {W : Fin 6 → M},
        Windows F a R L Y old ext r εwin W → Piece Z old → F.tr Z = r →
        F.tr (comp Z Y) = 0 → (R+L-old)*Y*Z = 0 → ‖comp Z Y‖ < δ →
        ∃ e z w d U₁ U₂, AuxLemmaOut s F R L Y old ext Z r e z w d U₁ U₂ := by
  obtain ⟨ε,hε,le,phase⟩ := solve_phase.{u} (c_ne s 0) (c_ne s 1)
  obtain ⟨hl,hr,_⟩ := lam_bounds s
  obtain ⟨δ,hδ,four⟩ := U45.result.{u} hl hr hε
  refine ⟨δ,U40.tolEps a / 5,hδ,div_pos (U40.tolEps_pos a) (by norm_num),?_,?_⟩
  · norm_num [U40.windowError]
    linarith
  intro M _ _ F R L Y old ext Z r W win hz tz tr ho hn
  obtain ⟨e,z,T⟩ := threePairs s F hp win
  obtain ⟨_,sz,_,_,_,zys,_⟩ := T.oldSlice hz
  have rows : U44.ScalarRows e Y (cols4 s R (L*Y*R) z) (lam s 0) (lam s 1) :=
    ⟨T.frame,T.diag⟩
  have centered : U42.Centered F Z (comp Z Y) :=
    ⟨⟨by rw [comp,← mul_assoc,← mul_assoc,hz.proj.sq],
      by rw [comp,mul_assoc _ Z,hz.proj.sq]⟩,
      by rw [comp,star_mul,star_mul,hz.proj.sa,win.sa,mul_assoc],tr⟩
  have apart : U44.Apart Y Z (S_A s R (L*Y*R) z) :=
    ⟨rev_prod T.sPiece.proj hz.proj sz,zys⟩
  obtain ⟨w₀,A,B,H⟩ := four F win.sa rows hz.proj (by rw [T.traceSource,tz]) centered apart hn
  obtain ⟨up,un,h,hu,hc,m,hw⟩ := adjust T hz H phase
  exact ⟨e,z,_,_,_,_,assemble_output T win.sa hz tz ho m hw
    ⟨ε,w₀,A,B,up,un,hε,le,H,h,hu,hc,rfl,rfl,rfl⟩⟩

/-- 六个不同正节点，等权 1/6 的规范模型。 -/
theorem aux_row_lemma_equal (d : Fin 6 → ℝ) (hd : Function.Injective d)
    (hb : ∀ i, 0 < d i ∧ d i < 1) :
    let a := equalMomentData d hd hb
    ∃ δ εwin : ℝ, 0 < δ ∧ 0 < εwin ∧ U40.windowError 3 εwin ≤ U40.tolEps a ∧
      ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
        {R L Y old ext Z : M} {r : ℝ} {W : Fin 6 → M},
        Windows F a R L Y old ext r εwin W → Piece Z old → F.tr Z = r →
        F.tr (comp Z Y) = 0 → (R+L-old)*Y*Z = 0 → ‖comp Z Y‖ < δ →
        ∃ e z w D U₁ U₂, AuxLemmaOut (model a) F R L Y old ext Z r e z w D U₁ U₂ :=
  aux_row_lemma _ (equalPositive d hd hb) (model _)

theorem result :
    (type_of% (@solve_phase.{u})) ∧
    (type_of% (@aux_row_lemma.{u})) ∧
    (type_of% (@aux_row_lemma_equal.{u})) :=
  ⟨@solve_phase, @aux_row_lemma, @aux_row_lemma_equal⟩

end
end Compression.Work.U47
