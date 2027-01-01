import LowerFive.S4_Overlap
import LowerFive.S4_Poisson

/-! Specialization of the two-series estimate to the two actual resolvents. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open scoped ComplexConjugate
def Point.bar {s t : ℝ} (U : Point s t) : Point s t where
  z := conj U.z
  b := conj U.b
  ht := U.ht
  hs := U.hs
  hu := U.hu
  hz := by simpa only [map_sub,Complex.conj_ofReal] using
    (show ‖conj (U.z-t)‖ ≤ 1/1024 by rw [Complex.norm_conj]; exact U.hz)
  eq := cubic_conj U.eq
  hb := by rw [Complex.norm_conj]; exact U.hb
  lo := by rw [Complex.conj_im,abs_neg]; exact U.lo
  hi := by rw [Complex.conj_im,abs_neg]; exact U.hi
  sign := by rw [Complex.conj_im,Complex.conj_im,neg_mul_neg]; exact U.sign

open Compression.Work
open scoped ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} {T : Pullback W}
variable {ι : Type} {a b d x y z : ι → M} {r : ι → ℂ} {m n : ℕ}

variable {d' : ι → M}

theorem Wave.sandwich (h : T.Wave d y) (k : T.Wave d' z) (ang : Angle W d d')
    {A B C D L R : ι → M} (ha : T.Poly a) (hb : T.Poly b)
    (hA : T.Poly A) (hB : T.Poly B) (hC : T.Poly C)
    (hD : T.Poly D) (hL : T.Poly L) (hR : T.Poly R) :
    Bd (av W ((L+A*y*B)*a*(R+C*z*D)*b)) := by
  have e₀ := ((((hL.mul ha).mul hR).mul hb).bd.av_bd W)
  have e₁ := h.one ((((hB.mul ha).mul hR).mul hb).mul hA)
  have e₂ := k.one ((((hD.mul hb).mul hL).mul ha).mul hC)
  have e₃ := h.both k ang ((hB.mul ha).mul hC) ((hD.mul hb).mul hA)
  simp only [mul_add,add_mul,av_add]
  refine (e₀.add ?_).add (Bd.add ?_ ?_)
  · rw [show A*y*B*a*R*b = A*(y*B*a*R*b) by simp only [mul_assoc], av_mul]
    simpa only [mul_assoc] using e₁
  · rw [show L*a*(C*z*D)*b = (L*a*C)*(z*D*b) by simp only [mul_assoc], av_mul]
    simpa only [mul_assoc] using e₂
  · rw [show A*y*B*a*(C*z*D)*b = A*(y*B*a*C*z*D*b) by simp only [mul_assoc],av_mul]
    simpa only [mul_assoc] using e₃

theorem Poly.adj (h : T.Poly x) : T.Poly (star x) := by
  induction h with
  | raw h => exact .raw h.adj
  | add _ _ i j => rw [star_add]; exact .add i j
  | @scale r x k _ ih =>
    have hs : star (r • x) = star r • star x := funext fun i => star_smul (r i) (x i)
    rw [hs]
    apply Poly.scale _ ih
    obtain ⟨C,hc,h⟩ := k
    exact ⟨C,hc,fun i => by change ‖star (r i)‖ ≤ _; rw [norm_star]; exact h i⟩

theorem Color.const {u₀ : M} (h : T.Color u₀) :
    T.Col (fixed (ι:=ι) u₀) := ⟨.const _,fun _ => h⟩

variable (T) {t : ℝ} (U : ι → Point (s W) t)

theorem d_bar (Q : Point (s W) t) : star (T.d Q.bar) = T.d Q := by
  have hf : conj Q.bar.Bf = Q.Bf := by
    simp only [Point.Bf,Point.A,Point.bar,map_inv₀,map_sub,map_mul,map_one,Complex.conj_ofNat,
      starRingEnd_self_apply]
  have hr : conj Q.bar.Br = Q.Br := by
    simp only [Point.Br,Point.K,Point.bar,map_inv₀,map_sub,starRingEnd_self_apply]
  have hv : conj Q.bar.v = Q.v := by
    simp only [Point.v,Point.bar,map_div₀,map_sub,map_one,map_pow,Complex.conj_ofReal,
      starRingEnd_self_apply]
  have hm : conj Q.bar.m = Q.m := by
    rw [Point.m,map_add,map_mul,map_mul,Complex.conj_ofReal,Complex.conj_ofReal,hf,hr]; rfl
  have ht (Z : Point (s W) t) : ν W (T.B Z) = Z.m := T.diag_trace _ _
  rw [d,d,D,D,ctr,ctr,ht,ht,star_smul,star_sub,star_smul,Complex.star_def,
    hv,hm,(w_proj W).sa,B,B,diag_star,hf,hr]

theorem B_family : T.Col (fun i => T.B (U i)) := by
  have h (x : ι → ℂ) (hx : ∀ i, 7/10 < ‖x i‖) : Bd (fun i => (x i)⁻¹) := by
    refine ⟨2,by norm_num,fun i => ?_⟩
    rw [norm_inv,← one_div,div_le_iff₀ (by linarith [hx i] : 0 < ‖x i‖)]
    linarith [hx i]
  exact (T.color_f.const.smul (h (fun i => (U i).A) fun i => (U i).A_norm.1)).add
    (T.color_r.const.smul (h (fun i => (U i).K) fun i => (U i).K_norm.1))

theorem v_family : Bd (fun i => (U i).v) := by
  have hs : s W < 1 := by have := (small_s W).2; unfold s; norm_num at this; linarith
  have hp : 0 < 1 - s W^2 := by nlinarith [show 0 < s W from (small_s W).1]
  refine ⟨3/(1-s W^2),by positivity,fun i => ?_⟩
  have hh : ‖1-(s W:ℂ)^2‖ = 1-s W^2 := by
    rw [show 1-(s W:ℂ)^2 = ((1-s W^2:ℝ):ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg hp.le]
  change ‖(U i).v‖ ≤ _
  rw [Point.v,norm_div,hh]
  apply div_le_div_of_nonneg_right _ hp.le
  apply (norm_sub_le _ _).trans
  rw [norm_one,norm_pow]
  nlinarith [(U i).hb,norm_nonneg (U i).b]

theorem C_family : T.Col (fun i => T.C (U i)) :=
  (T.diag_col _ _).const.mul (T.B_family U)

theorem R_family : T.Col (fun i => T.R (U i)) :=
  (T.C_family U).mul (T.diag_col _ _).const

theorem resolvent_wave (hu : ∀ i, (U i).z.im ≠ 0) :
    T.Wave (fun i => T.d (U i)) (fun i => T.Y (U i)) :=
  ⟨⟨(T.B_family U).ctr.toCol.smul (v_family U),fun i => (T.d_zero (U i)).zero⟩,
    fun i => T.series _ (hu i)⟩

theorem family_split (hu : ∀ i, (U i).z.im ≠ 0) :
    (fun i => T.G (U i).z) =
      (fun i => T.R (U i)) + ((fun i => (U i).v) • (fun i => T.C (U i))) *
      (fun i => T.Y (U i)) * (fun i => T.C (U i)) := by
  funext i
  simp only [Pi.add_apply,Pi.mul_apply,Pi.smul_apply',T.G_split _ (hu i),
    mul_smul_comm,smul_mul_assoc]

/-- All opposite-window pairs, including independent choices of the two signs. -/
abbrev Samples (W : CommonPieceWitness F e) :=
  {u : Point (s W) (1/2) // u.z.im ≠ 0} × {u : Point (s W) (-1/2) // u.z.im ≠ 0}

theorem bounded_trace (U : ι → Point (s W) (1/2)) (Z : ι → Point (s W) (-1/2))
    (hu : ∀ i, (U i).z.im ≠ 0) (hz : ∀ i, (Z i).z.im ≠ 0)
    (ha : T.Poly a) (hb : T.Poly b) :
    Bd (av W ((fun i => T.G (U i).z)*a*(fun i => T.G (Z i).z)*b)) := by
  have h : Angle W (fun i => T.d (U i)) (fun i => T.d (Z i)) := by
    have ps : 0 < s W := (small_s W).1
    have pp : 0 < p (s W) := by
      have h := (small_s W).2
      norm_num at h
      unfold p s
      linarith
    refine ⟨Point.delta (s W),by unfold Point.delta; positivity,fun i => ?_⟩
    change ‖(variance W:ℂ)*ν W (T.d (U i)*T.d (Z i))‖ ≤ _
    rw [← T.d_bar (U i),T.d_inner]
    exact Point.strict_angle (U i).bar (Z i)
      (by simpa only [Point.bar,Complex.conj_im,neg_ne_zero] using hu i) (hz i)
  rw [T.family_split U hu,T.family_split Z hz]
  exact (T.resolvent_wave U hu).sandwich (T.resolvent_wave Z hz) h ha hb
    ((T.C_family U).smul (v_family U)).poly (T.C_family U).poly
    ((T.C_family Z).smul (v_family Z)).poly (T.C_family Z).poly
    (T.R_family U).poly (T.R_family Z).poly

/-- (14.1) in the ambient trace. The bound is allowed to depend on the polynomial. -/
theorem finite_opposite {b : M} (hb : T.Poly (fixed (ι:=Samples W) b)) : T.Opposite b := by
  let U := fun i : Samples W => i.1.val
  let Z := fun i : Samples W => i.2.val
  obtain ⟨C,hc,k⟩ := T.bounded_trace U Z (fun i => i.1.property) (fun i => i.2.property)
    hb hb.adj
  have pos := tw_pos W
  refine ⟨(C+1)*F.tr W.w,by positivity,?_⟩
  intro z w hz hw nz nw
  obtain ⟨p,rfl⟩ := Point.exists_at (Or.inl rfl : (1/2:ℝ) = 1/2 ∨ _) (small_s W).1
    (small_s W).2 hz
  obtain ⟨q,rfl⟩ := Point.exists_at (Or.inr rfl : _ ∨ (-1/2:ℝ) = -1/2) (small_s W).1
    (small_s W).2 hw
  have h := k (⟨p,nz⟩,⟨q,nw⟩)
  change ‖U08.cornerTau F W.w (T.G p.z*b*T.G q.z*star b)‖ ≤ C at h
  rw [U08.norm_cornerTau F (w_proj W) (w_ne W),div_le_iff₀ pos] at h
  linarith only [h,pos]

theorem third_poly : T.Poly (fixed (ι:=ι) (W.q T.l)) := by
  have eq : W.q T.l = ((1/2:ℝ):ℂ) • T.X₀ + (((1-s W)/2:ℝ):ℂ) • W.w := by
    rw [Complex.coe_smul,Complex.coe_smul,X₀,X]
    module
  rw [eq]
  exact (Poly.scale (Bd.const _) T.poly_X).add (Poly.scale (Bd.const _) T.unit_col.poly)

theorem q_poly (i : Fin 3) : T.Poly (fixed (ι:=ι) (W.q i)) := by
  by_cases hi : i = T.l
  · rw [hi]; exact T.third_poly
  have hj : i = T.i ∨ i = T.j := by
    have := T.ij
    have := T.il
    have := T.jl
    omega
  have hm : W.q i ∈ pairAlg W T.i T.j :=
    StarAlgebra.subset_adjoin _ _ (by rcases hj with rfl|rfl <;> simp)
  have h : T.Color (W.q i) := ⟨.mem hm,(qpiece W i).left,(qpiece W i).right⟩
  exact h.const.poly

theorem all_poly {b : M} (hb : b ∈ allAlg W) :
    T.Poly (fixed (ι:=ι) (W.w*b)) ∧ W.w*b = b*W.w := by
  have hw := w_proj W
  unfold allAlg at hb
  induction hb using StarAlgebra.adjoin_induction with
  | mem y hy =>
    have hq (i : Fin 3) : T.Poly (fixed (ι:=ι) (W.w*W.q i)) ∧ W.w*W.q i = W.q i*W.w := by
      rw [(qpiece W i).left,(qpiece W i).right]; exact ⟨T.q_poly i,rfl⟩
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl|rfl
    · rw [hw.sq]; exact ⟨T.unit_col.poly,rfl⟩
    all_goals exact hq _
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
    exact ⟨.scale (Bd.const _) T.unit_col.poly,rfl⟩
  | add x y _ _ h k =>
    rw [mul_add,add_mul]
    exact ⟨.add h.1 k.1,congrArg₂ (·+·) h.2 k.2⟩
  | mul x y _ _ h k =>
    constructor
    · rw [show W.w*(x*y) = W.w*x*(W.w*y) by
        rw [← mul_assoc (W.w*x), mul_assoc W.w x W.w,← h.2,← mul_assoc W.w W.w x,hw.sq,mul_assoc]]
      exact h.1.mul k.1
    · rw [← mul_assoc,h.2,mul_assoc,k.2,← mul_assoc]
  | star x _ h =>
    have e : W.w*star x = star x*W.w := by
      simpa only [star_mul,hw.sa] using congrArg star h.2.symm
    refine ⟨?_,e⟩
    rw [e,← show star (W.w*x) = star x*W.w by rw [star_mul,hw.sa]]
    exact h.1.adj

theorem orthogonal : L2OrthogonalTo F (allAlg W : Set M) T.v := by
  intro b hb
  obtain ⟨h,_⟩ := T.all_poly (ι:=Samples W) hb
  have k := (T.finite_opposite h).orth
  have wv : W.w*T.v = T.v := by
    calc
      _ = W.w*(T.g*T.v) := by rw [T.v_corner.1]
      _ = _ := by rw [← mul_assoc,T.piece.left,T.v_corner.1]
  rwa [star_mul,(w_proj W).sa,mul_assoc,wv] at k

end Pullback
end Compression.LowerFive.Ch12_14
