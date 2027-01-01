import LowerFive.S5_Differential
import Nodes.U20

/-! The diagonal of the independent tensor legs has zero mass over an
atomless corner. The corner measure removes the extraneous atom at zero. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5

open MeasureTheory Set
variable {z : T.A} {p X Y : M} {s t : Set ℝ}

def Tied (T : TensorOpData F) (X : M) (z : T.A) := T.L X * z = right T X * z

theorem tied_sub (hx : Tied T X z) (hy : Tied T Y z) : Tied T (X-Y) z := by
  unfold Tied at *
  rw [map_sub,right_sub,sub_mul,sub_mul,hx,hy]

theorem tied_mul (hx : Tied T X z) (hy : Tied T Y z) : Tied T (X*Y) z := by
  unfold Tied at *
  rw [map_mul,right_mul,mul_assoc,hy,← mul_assoc,commute,mul_assoc,hx,mul_assoc]

theorem tied_support (hs : star X = X) (h : Tied T X z) : Tied T (F.rs X) z := by
  have hL : T.L X * (z - right T (F.rs X) * z) = 0 := by
    rw [mul_sub,← mul_assoc,commute,mul_assoc,h,← mul_assoc,← right_mul,(F.rs_spec _).fix,sub_self]
  have hR : right T X * (z - T.L (F.rs X) * z) = 0 := by
    rw [mul_sub,← mul_assoc,← commute,mul_assoc,← h,← mul_assoc,← map_mul,
      show F.rs X * X = X by rw [← F.ls_star,hs,(F.ls_spec _).fix],sub_self]
  have hl := rs_kill T.FA hL
  have hr := rs_kill T.FA hR
  rw [supportL T hs,mul_sub,← mul_assoc,commute,mul_assoc,sub_eq_zero] at hl
  rw [supportR T hs,mul_sub,sub_eq_zero] at hr
  exact hl.trans hr.symm

theorem tied_pos_of_sq (hp : Library.Pos X) (h : Tied T (X*X) z) : Tied T X z := by
  have hs : star X = X := by obtain ⟨_,rfl⟩ := hp; simp
  let d := (T.L X - right T X) * z
  have hh : (T.L X + right T X) * d = 0 := by
    unfold Tied at h
    rw [map_mul,right_mul] at h
    unfold d
    rw [← mul_assoc,add_mul,mul_sub,mul_sub,commute T X X,sub_add_sub_cancel,sub_mul,h,sub_self]
  have h0 : (T.L X - right T X) * d = 0 := by
    obtain ⟨hl,hr⟩ := kernel_legs T hp hh
    have hfix : F.rs X * X = X := by rw [← F.ls_star,hs,(F.ls_spec _).fix]
    have hl' := congrArg (T.L X * ·) hl
    have hr' := congrArg (right T X * ·) hr
    dsimp only at hl' hr'
    rw [← mul_assoc,← map_mul,(F.rs_spec _).fix,mul_zero] at hl'
    rw [← mul_assoc,← right_mul,hfix,mul_zero] at hr'
    rw [sub_mul,hl',hr',sub_self]
  have hd : d = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    change star ((T.L X - right T X)*z) * d = 0
    rw [star_mul,star_sub,← map_star,← right_star,hs,mul_assoc,h0,mul_zero]
  exact sub_eq_zero.mp ((sub_mul _ _ _).symm.trans hd)

theorem validChi (X : M) (hs : MeasurableSet s) : ValidBorel X (chi s) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const,1,fun _ _ => ?_⟩
  unfold chi
  split <;> simp

theorem validProd {a b : ℝ → ℂ} (ha : ValidBorel X a) (hb : ValidBorel X b) :
    ValidBorel X (fun u => a u * b u) := by
  obtain ⟨l,hl⟩ := ha.2
  obtain ⟨r,hr⟩ := hb.2
  refine ⟨ha.1.mul hb.1,l*r,fun u hu => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hl u hu) (hr u hu) (norm_nonneg _) ((norm_nonneg _).trans (hl u hu))

def delta (a u : ℝ) : ℂ := (u : ℂ) + -(a : ℂ)

theorem validDelta (X : M) (a : ℝ) : ValidBorel X (delta a) := by
  refine ⟨Complex.measurable_ofReal.add measurable_const,‖X‖ + |a|,fun u hu => ?_⟩
  exact (norm_add_le _ _).trans (add_le_add (by simpa using hu) (by simp))

theorem fc_delta (F : II1 M) (hx : star X = X) (a : ℝ) :
    F.borel.val X (delta a) = X - (a:ℂ) • (1:M) := by
  have hc : ValidBorel X (fun u => (u:ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖X‖, fun u hu => by simpa using hu⟩
  have h : ValidBorel X (fun _ => -(a:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  unfold delta
  rw [F.borel.sum hx hc h,F.borel.coord hx,F.borel.scalar hx,neg_smul,sub_eq_add_neg]

theorem scalar_oi (F : II1 M) (a : ℝ) :
    F.spectral ((a:ℂ) • (1:M)) (Ioi a) = 0 := by
  let Y := (a:ℂ) • (1:M)
  have hy : star Y = Y := by simp [Y,star_smul]
  have hv := validDelta Y a
  obtain ⟨hi,he⟩ := F.borel.trace hy (validProd hv hv)
  rw [F.borel.prod hy hv hv,fc_delta F hy,show Y - (a:ℂ) • (1:M) = 0 from sub_self _,
    zero_mul,map_zero] at he
  have hreal : (fun s => RCLike.re (delta a s * delta a s)) = fun s => (s-a)^2 := by
    funext s
    simp [delta,pow_two,sub_eq_add_neg]
  have hint := hi.re
  have hval := integral_re hi
  rw [hreal] at hint
  rw [hreal,← he,map_zero] at hval
  have hae := (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg (s-a)) hint).mp hval
  have hm : F.borel.μ Y (Ioi a) = 0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [hae] with s hs
    exact not_lt.mpr (sub_eq_zero.mp (sq_eq_zero_iff.mp hs)).le
  apply F.proj_zero (F.spectral_proj hy measurableSet_Ioi)
  rw [F.spectral_mass hy measurableSet_Ioi,measureReal_def,hm,ENNReal.toReal_zero]

theorem cut_support (F : II1 M) (hx : star X = X) (a : ℝ) :
    F.rs ((X - (a:ℂ) • (1:M)) * F.spectral X (Ioi a)) = F.spectral X (Ioi a) := by
  let P := F.spectral X (Ioi a)
  have hp : Projection P := F.spectral_proj hx measurableSet_Ioi
  apply (U06.rs_eq_iff F hp _).mpr
  intro k hk hz
  have hi : X * k = k * ((a:ℂ) • (1:M)) := by
    rw [sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at hz
    rw [hz,mul_smul_comm,mul_one]
  have hs : star ((a:ℂ) • (1:M)) = (a:ℂ) • (1:M) := by simp [star_smul]
  have h : P * k = k * F.spectral ((a:ℂ) • (1:M)) (Ioi a) :=
    F.borel.intertwine hx hs hi (validChi _ measurableSet_Ioi) (validChi _ measurableSet_Ioi)
  rwa [hk.left,scalar_oi,mul_zero] at h

theorem tied_cut (hx : star X = X) (h : Tied T X z) (a : ℝ) :
    Tied T (F.spectral X (Ioi a)) z := by
  let f (s : ℝ) := (↑|s-a| : ℂ)
  have hf : ValidBorel X f := by
    refine ⟨Complex.measurable_ofReal.comp (continuous_id.sub (continuous_const (y := a))).abs.measurable,
      ‖X‖ + |a|,fun s hs => ?_⟩
    simp only [f,Complex.norm_real,Real.norm_eq_abs,abs_abs]
    exact (abs_sub _ _).trans (add_le_add hs le_rfl)
  have hpos := F.borel.pos hx hf (by intro s _; simp [f])
  have hd : Tied T (F.borel.val X (delta a)) z := by
    rw [fc_delta F hx]
    exact tied_sub h (by simp only [Tied,map_smul,right_smul,map_one,right_one])
  have hsq : Tied T (F.borel.val X f) z := by
    apply tied_pos_of_sq hpos
    have heq : (fun s => f s * f s) = fun s => delta a s * delta a s := by
      funext s
      simp only [f,delta,← sub_eq_add_neg,← Complex.ofReal_sub,← Complex.ofReal_mul,
        ← sq,← Complex.ofReal_pow,sq_abs]
    rw [← F.borel.prod hx hf hf,heq,F.borel.prod hx (validDelta X a) (validDelta X a)]
    exact tied_mul hd hd
  have heq : (fun s => delta a s * chi (Ioi a) s) =
      fun s => (2:ℂ)⁻¹ * (f s + delta a s) := by
    funext s
    by_cases ht : a < s
    · simp only [delta,f,abs_of_pos (sub_pos.mpr ht),chi,if_pos (mem_Ioi.mpr ht),mul_one,
        Complex.ofReal_sub]
      ring
    · simp only [delta,f,abs_of_nonpos (sub_nonpos.mpr (le_of_not_gt ht)),chi,
        if_neg (show s ∉ Ioi a from ht),mul_zero,Complex.ofReal_neg,Complex.ofReal_sub]
      ring
  let Y := (X - (a:ℂ) • (1:M)) * F.spectral X (Ioi a)
  have hid : Y = F.borel.val X (fun _ => (2:ℂ)⁻¹) *
      (F.borel.val X f + F.borel.val X (delta a)) := by
    have hc : ValidBorel X (fun _ => (2:ℂ)⁻¹) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
    have hv : ValidBorel X (fun s => f s + delta a s) := by
      obtain ⟨b,hb⟩ := hf.2
      obtain ⟨c,hc⟩ := (validDelta X a).2
      exact ⟨hf.1.add (validDelta X a).1,b+c,fun s hs =>
        (norm_add_le _ _).trans (add_le_add (hb s hs) (hc s hs))⟩
    unfold Y II1.spectral II1.fc
    rw [← fc_delta F hx a, ← F.borel.prod hx (validDelta X a) (validChi X measurableSet_Ioi),
      heq,F.borel.prod hx hc hv,F.borel.sum hx hf (validDelta X a)]
  have hy : Tied T Y z := by
    rw [hid,F.borel.scalar hx]
    apply tied_mul (by simp only [Tied,map_smul,right_smul,map_one,right_one])
    unfold Tied at *
    rw [map_add,right_add,add_mul,add_mul,hsq,hd]
  have hs : star Y = Y := by
    have hc : F.spectral X (Ioi a) * X = X * F.spectral X (Ioi a) :=
      F.fc_commute hx rfl (validChi _ measurableSet_Ioi)
    unfold Y
    rw [star_mul,(F.spectral_proj hx measurableSet_Ioi).sa,star_sub,hx,
      mul_sub,sub_mul,hc]
    simp [star_smul,mul_smul_comm,smul_mul_assoc]
  rw [← cut_support F hx a]
  exact tied_support hs hy


theorem spectral_inter (F : II1 M) (hx : star X = X)
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    F.spectral X (s ∩ t) = F.spectral X s * F.spectral X t := by
  have he : chi (s ∩ t) = fun u => chi s u * chi t u := by
    funext u
    by_cases a : u ∈ s <;> by_cases b : u ∈ t <;> simp [chi,a,b]
  unfold II1.spectral II1.fc
  rw [he,F.borel.prod hx (validChi _ hs) (validChi _ ht)]

theorem spectral_diff (F : II1 M) (hx : star X = X)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (h : t ⊆ s) :
    F.spectral X (s \ t) = F.spectral X s - F.spectral X t := by
  have he : (fun u => chi (s \ t) u + chi t u) = chi s := by
    funext u
    by_cases b : u ∈ t
    · simp [chi,b,h b]
    · by_cases a : u ∈ s
      · simp [chi,b,a,show u ∈ s \ t from ⟨a,b⟩]
      · simp [chi,b,a,show u ∉ s \ t from fun h => a h.1]
  apply eq_sub_of_add_eq
  unfold II1.spectral II1.fc
  rw [← F.borel.sum hx (validChi _ (hs.diff ht)) (validChi _ ht),he]

theorem tied_Ioc (hx : star X = X) (h : Tied T X z) {a b : ℝ} (hab : a ≤ b) :
    Tied T (F.spectral X (Ioc a b)) z := by
  have he : Ioc a b = Ioi a \ Ioi b := by ext; simp
  rw [he,spectral_diff F hx measurableSet_Ioi measurableSet_Ioi (Ioi_subset_Ioi hab)]
  exact tied_sub (tied_cut hx h _) (tied_cut hx h _)

theorem tied_rank (hp : Projection p) (h : Tied T p z) :
    T.FA.rk (T.L p * z) ≤ F.tr p ^ 2 := by
  have hf : rect T p p * (T.L p * z) = T.L p * z := by
    rw [rect,commute, mul_assoc,← mul_assoc (T.L p),(projL T hp).sq,h,← mul_assoc,
      (projR T hp).sq]
  have hh := T.FA.rk_mul_left (rect T p p) (T.L p * z)
  rwa [hf,T.FA.rk_proj (rect_proj T hp hp),rect_trace T hp hp,← sq] at hh

theorem halve_measure (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    {a b : ℝ} (hab : a ≤ b) (_hs : MeasurableSet s) (hs' : s ⊆ Ioc a b) :
    ∃ t ∈ Icc a b, μ.real (Ioc a t ∩ s) = μ.real s / 2 := by
  have hc := intervalIntegral.continuousOn_primitive
    (μ := μ.restrict s) (a := a) (b := b) (f := fun _ => (1 : ℝ))
    (integrable_const _).integrableOn
  simp only [setIntegral_const,smul_eq_mul,mul_one,measureReal_restrict_apply measurableSet_Ioc] at hc
  apply intermediate_value_Icc hab hc
  rw [Ioc_self,empty_inter,measureReal_empty,inter_eq_self_of_subset_right hs']
  exact ⟨div_nonneg measureReal_nonneg (by norm_num),half_le_self measureReal_nonneg⟩

/-- No atoms with respect to the corner trace, including at zero. -/
def DiffuseOn (F : II1 M) (p X : M) : Prop :=
  ∀ a : ℝ, F.tr (F.fcCorner p X (chi {a})) = 0

theorem diagonal_bound (hp : Projection p) (hc : InCorner p X) (hx : star X = X)
    (hd : DiffuseOn F p X) (h : Tied T X z) (hP : Tied T p z)
    {a b : ℝ} (hab : a ≤ b) (k : ℕ) (hs : MeasurableSet s) (sub : s ⊆ Ioc a b)
    (hS : Tied T (F.spectral X s) z) :
    T.FA.rk (T.L (F.fcCorner p X (chi s)) * z) ≤
      F.tr (F.fcCorner p X (chi s)) ^ 2 * (1/2:ℝ)^k := by
  let μ := U20.cornerMeasure F p X
  letI : IsFiniteMeasure μ := U20.cornerMeasure_finite F p hx
  letI : NoAtoms μ := ⟨by
    intro t
    have hh : μ.real {t} = 0 := (U20.cornerMeasure_real F hp hc hx (measurableSet_singleton t)).trans
      (hd t)
    exact (ENNReal.toReal_eq_zero_iff _).mp hh |>.resolve_right (measure_ne_top _ _)⟩
  induction k generalizing s with
  | zero =>
    rw [pow_zero,mul_one]
    exact tied_rank (U05.spectral_piece F hp hc hx hs).proj (tied_mul (tied_mul hP hS) hP)
  | succ k ih =>
    obtain ⟨t,ht,hm⟩ := halve_measure μ hab hs sub
    let u := Ioc a t ∩ s
    have hu : MeasurableSet u := measurableSet_Ioc.inter hs
    have hus : u ⊆ s := inter_subset_right
    have hv : MeasurableSet (s \ u) := hs.diff hu
    have hd₁ : Tied T (F.spectral X u) z := by
      rw [show u = Ioc a t ∩ s from rfl,spectral_inter F hx measurableSet_Ioc hs]
      exact tied_mul (tied_Ioc hx h ht.1) hS
    have hd₂ : Tied T (F.spectral X (s \ u)) z := by
      rw [spectral_diff F hx hs hu hus]
      exact tied_sub hS hd₁
    have h₁ := ih hu (hus.trans sub) hd₁
    have h₂ := ih hv (diff_subset.trans sub) hd₂
    let C := fun S => F.fcCorner p X (chi S)
    have ht₁ : F.tr (C u) = F.tr (C s) / 2 := by
      unfold C
      rw [← U20.cornerMeasure_real F hp hc hx hu,← U20.cornerMeasure_real F hp hc hx hs]
      exact hm
    have hspl : C (s \ u) = C s - C u := by
      change comp p (F.spectral X (s \ u)) = comp p (F.spectral X s) - comp p (F.spectral X u)
      rw [spectral_diff F hx hs hu hus,comp_sub]
    have ht₂ : F.tr (C (s \ u)) = F.tr (C s) / 2 := by
      rw [hspl,map_sub,ht₁]; ring
    have hadd := T.FA.rk_add (T.L (C u) * z) (T.L (C (s \ u)) * z)
    rw [← add_mul,← map_add, show C u + C (s \ u) = C s by rw [hspl,add_sub_cancel]] at hadd
    refine hadd.trans ((add_le_add h₁ h₂).trans ?_)
    change F.tr (C u)^2 * _ + F.tr (C (s \ u))^2 * _ ≤ F.tr (C s)^2 * _
    rw [ht₁,ht₂,pow_succ]
    exact le_of_eq (by ring)

theorem diagonal_zero (hp : Projection p) (hc : InCorner p X) (hx : star X = X)
    (hd : DiffuseOn F p X) (h : Tied T X z) (hz : rect T p p * z = z) : z = 0 := by
  obtain ⟨hl,hr⟩ := rect_fix T hp hp hz
  let a := -‖X‖-1
  let b := ‖X‖+1
  have hab : a ≤ b := by unfold a b; linarith [norm_nonneg X]
  have hfull : F.fcCorner p X (chi (Ioc a b)) = p := by
    have h1 : ValidBorel X (fun _ => (1:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
    have he := F.borel.agree hx (validChi X (show MeasurableSet (Ioc a b) from measurableSet_Ioc))
      h1 (by
        intro t ht
        have ht' : t ∈ Ioc a b := by
          obtain ⟨h₁,h₂⟩ := abs_le.mp ht
          unfold a b
          exact ⟨by linarith,by linarith⟩
        simp [chi,ht'])
    rw [II1.fcCorner,II1.fc,he,F.borel.scalar hx,one_smul,comp_id hp]
  have low (k : ℕ) : T.FA.rk z ≤ F.tr p ^ 2 * (1/2:ℝ)^k := by
    have hh := diagonal_bound hp hc hx hd h (show Tied T p z from hl.trans hr.symm)
      hab k measurableSet_Ioc (Subset.refl _) (tied_Ioc hx h hab)
    rwa [hfull,hl] at hh
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).const_mul (F.tr p ^ 2)
  rw [mul_zero] at lim
  exact (U08.rk_eq_zero_iff T.FA z).mp (le_antisymm
    (ge_of_tendsto lim (Filter.Eventually.of_forall low)) (T.FA.rk_nonneg _))

end S5
end Compression.LowerFive

