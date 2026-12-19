import Approved
import Nodes.U25
import Nodes.U29
import Nodes.U30

/-! U31 · §9.4 例外谱配对与有限支撑分支。 -/
open Compression Compression.Book Compression.Library MeasureTheory Filter
open scoped Topology
namespace Compression.Work.U31
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

variable {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {z : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {v : ℝ → ℝ} {φ : ℕ → ℕ} {ν : (ℝ → ℝ) → ℝ} {W : Finset ℝ}

def pW (W : Finset ℝ) : Polynomial ℝ :=
  ∏ a ∈ W, (Polynomial.X - Polynomial.C (a ^ 2))

def symW (W : Finset ℝ) : Set ℝ := {t | |t| ∈ W}

theorem symW_measurable (W : Finset ℝ) : MeasurableSet (symW W) :=
  W.measurableSet.preimage continuous_abs.measurable

private theorem eval_pW (W : Finset ℝ) (t : ℝ) :
    (pW W).eval (t ^ 2) = 0 ↔ ∃ a ∈ W, t ^ 2 = a ^ 2 := by
  simp only [pW, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]

section Transfer
variable (hX : SymInput F.tr X)
  (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u)
include hX h

theorem nuSign_poly (hv : U11.SignFun v) (q : Polynomial ℝ) :
    U30.nuSign F X p u cols v (fun t => q.eval (t ^ 2)) =
      F.tr (Polynomial.aeval (U30.Z F X p u cols v) q) := by
  have st := U30.nuSign_state F X p u cols v
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    have cq : ContinuousOn (fun t : ℝ => q.eval (t ^ 2)) (Set.Icc 0 1) :=
      (q.continuous.comp (continuous_id.pow 2)).continuousOn
    have cr : ContinuousOn (fun t : ℝ => r.eval (t ^ 2)) (Set.Icc 0 1) :=
      (r.continuous.comp (continuous_id.pow 2)).continuousOn
    simp only [Polynomial.eval_add, st.add cq cr, map_add, hq, hr]
  | monomial a c =>
    have ca : ContinuousOn (fun t : ℝ => t ^ (2*a)) (Set.Icc 0 1) := continuousOn_id.pow _
    simp only [Polynomial.eval_monomial, ← pow_mul, st.mul ca c, U30.nuSign_even hX h hv,
      Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, map_smul, smul_eq_mul, U30.Z]

theorem nuSign_square (hv : U11.SignFun v) (q : Polynomial ℝ) :
    U30.nuSign F X p u cols v (fun t => (q.eval (t ^ 2)) ^ 2) =
      F.tr ((Polynomial.aeval (U30.Z F X p u cols v) q) ^ 2) := by
  simpa only [sq, Polynomial.eval_mul, map_mul] using nuSign_poly hX h hv (q * q)

theorem finite_support_mean (ht : U30.GridLimit F X p u cols φ ν)
    (hs : U30.supportSet ν ⊆ (W : Set ℝ)) :
    Tendsto (fun n => U30.gridAvg (φ n) (fun w =>
      F.tr ((Polynomial.aeval (U30.Z F X p u cols w) (pW W)) ^ 2))) atTop (𝓝 0) := by
  have cg : ContinuousOn (fun t : ℝ => ((pW W).eval (t ^ 2)) ^ 2) (Set.Icc 0 1) :=
    (((pW W).continuous.comp (continuous_id.pow 2)).pow 2).continuousOn
  have lim := ht cg
  rw [U30.nu_eq_zero_of_vanish_on_support ht.state cg (by
    intro t st
    rw [(eval_pW W t).mpr ⟨t, hs st, rfl⟩, zero_pow (by decide : 2 ≠ 0)])] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  unfold U30.avg U30.gridAvg
  congr 1
  exact Finset.sum_congr rfl fun x _ => nuSign_square hX h (U30.gridSign_sign _ x) _

/-- 任意实际符号上的精确消失，无须假定 W 含端点。 -/
theorem finite_support_poly_zero (hφ : StrictMono φ) (ht : U30.GridLimit F X p u cols φ ν)
    (hs : U30.supportSet ν ⊆ (W : Set ℝ)) (hv : U11.SignFun v) :
    Polynomial.aeval (U30.Z F X p u cols v) (pW W) = 0 :=
  U29.aeval_Z_eq_zero_of_tr h.base h.coord X (hX 2).1 (pW W) hφ
    (finite_support_mean hX h ht hs) hv

end Transfer


section Spectral
variable (F : II1 M) {e Y : M} {S T : Set ℝ} {a : ℝ}

omit [WStarAlgebra M] in
private theorem validChi (x : M) (hs : MeasurableSet S) : ValidBorel x (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

omit [WStarAlgebra M] in
private theorem coord (x : M) : ValidBorel x (fun t => (t : ℂ)) :=
  ⟨Complex.measurable_ofReal, ‖x‖, fun t ht => by simpa using ht⟩

private theorem spectral_inter (sy : star Y = Y) (hs : MeasurableSet S)
    (ht : MeasurableSet T) :
    F.spectral Y (S ∩ T) = F.spectral Y S * F.spectral Y T := by
  have eq : chi (S ∩ T) = fun t => chi S t * chi T t := by
    funext t
    by_cases s : t ∈ S <;> by_cases r : t ∈ T <;> simp [chi, s, r]
  rw [II1.spectral, eq]
  exact F.borel.prod sy (validChi _ hs) (validChi _ ht)

private theorem spectral_union (sy : star Y = Y) (hs : MeasurableSet S)
    (ht : MeasurableSet T) (d : Disjoint S T) :
    F.spectral Y (S ∪ T) = F.spectral Y S + F.spectral Y T := by
  have eq : chi (S ∪ T) = fun t => chi S t + chi T t := by
    funext t
    by_cases s : t ∈ S
    · simp [chi, s, Set.disjoint_left.mp d s]
    · by_cases r : t ∈ T
      · simp [chi, s, r]
      · simp [chi, s, r, show t ∉ S ∪ T from fun h => h.elim s r]
  rw [II1.spectral, eq]
  exact F.borel.sum sy (validChi _ hs) (validChi _ ht)

private theorem spectral_empty (sy : star Y = Y) : F.spectral Y ∅ = 0 := by
  simp [II1.spectral, II1.fc, show chi ∅ = fun _ => 0 by ext1; simp [chi],
    F.borel.scalar sy]

private theorem spectral_neg (sy : star Y = Y) (W : Finset ℝ) :
    F.spectral (-Y) W = F.spectral Y (Neg.neg ⁻¹' (W : Set ℝ)) := by
  have sn : star (-Y) = -Y := by rw [star_neg, sy]
  induction W using Finset.induction_on with
  | empty => simp only [Finset.coe_empty, Set.preimage_empty, spectral_empty F sn, spectral_empty F sy]
  | @insert a W ha ih =>
    have ea : F.spectral (-Y) {a} = F.spectral Y {-a} := by
      rw [show ({a} : Set ℝ) = Set.Ici a ∩ Set.Iic a by rw [Set.Ici_inter_Iic, Set.Icc_self],
        spectral_inter F sn measurableSet_Ici measurableSet_Iic,
        U23.spectral_neg_Ici F sy, U23.spectral_neg_Iic F sy,
        ← spectral_inter F sy measurableSet_Iic measurableSet_Ici]
      rw [Set.Iic_inter_Ici, Set.Icc_self]
    have pre : Neg.neg ⁻¹' ({a} : Set ℝ) = {-a} := Set.ext fun _ => neg_eq_iff_eq_neg
    have d : Disjoint ({a} : Set ℝ) W := by simp [ha]
    rw [Finset.coe_insert, ← Set.singleton_union, Set.preimage_union,
      spectral_union F sn (measurableSet_singleton _) W.measurableSet d,
      spectral_union F sy ((measurableSet_singleton _).preimage measurable_neg)
        (W.measurableSet.preimage measurable_neg) (d.preimage _), pre, ea, ih]


private theorem modulus_abs (sy : star Y = Y) :
    F.modulus Y = F.fc Y (fun t => Complex.ofReal |t|) := by
  have ab : ValidBorel Y (fun t => Complex.ofReal |t|) :=
    ⟨Complex.measurable_ofReal.comp continuous_abs.measurable, ‖Y‖,
      fun t ht => by simpa using ht⟩
  have ha : F.modulus Y * F.modulus Y = star Y * Y := (F.pol Y).sq
  have hp : 0 ≤ F.modulus Y := by
    obtain ⟨x, hx⟩ := (F.pol Y).pos
    change F.modulus Y = star x*x at hx
    rw [hx]
    exact star_mul_self_nonneg _
  refine (CFC.sqrt_unique ha hp).symm.trans (CFC.sqrt_unique ?_ ?_)
  · have eq : (fun t : ℝ => Complex.ofReal |t| * Complex.ofReal |t|) = fun t : ℝ => (t : ℂ) * t := by
      funext t
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, sq_abs, sq]
    unfold II1.fc
    rw [← F.borel.prod sy ab ab, eq, F.borel.prod sy (coord _) (coord _),
      F.borel.coord sy, sy]
  · obtain ⟨x, hx⟩ := F.borel.pos sy ab (by intro t _; simp)
    unfold II1.fc
    rw [hx]
    exact star_mul_self_nonneg _

/-- 有限表在绝对值下的原像，包含可能的零原子。 -/
theorem spectral_modulus (sy : star Y = Y) (W : Finset ℝ) :
    F.spectral (F.modulus Y) W = F.spectral Y (symW W) := by
  have ab : ValidBorel Y (fun t => Complex.ofReal |t|) :=
    ⟨Complex.measurable_ofReal.comp continuous_abs.measurable, ‖Y‖,
      fun t ht => by simpa using ht⟩
  have sm : star (F.modulus Y) = F.modulus Y := (F.pol Y).sa
  have pos : F.modulus Y * F.spectral Y (Set.Ici 0) = F.spectral Y (Set.Ici 0) * Y := by
    rw [modulus_abs F sy, II1.spectral, F.fc_commute sy rfl (validChi _ measurableSet_Ici)]
    unfold II1.fc
    rw [← F.borel.prod sy ab (validChi _ measurableSet_Ici),
      show (fun t : ℝ => Complex.ofReal |t| * chi (Set.Ici 0) t) =
          fun t : ℝ => (t : ℂ) * chi (Set.Ici 0) t by
        funext t
        by_cases ht : 0 ≤ t
        · rw [abs_of_nonneg ht]
        · simp [chi, ht],
      F.borel.prod sy (coord _) (validChi _ measurableSet_Ici), F.borel.coord sy]
  have neg : F.modulus Y * F.spectral Y (Set.Iio 0) = F.spectral Y (Set.Iio 0) * (-Y) := by
    rw [modulus_abs F sy, II1.spectral, mul_neg,
      F.fc_commute sy rfl (validChi _ measurableSet_Iio)]
    have eq : (fun t : ℝ => Complex.ofReal |t| * chi (Set.Iio 0) t) +
        (fun t : ℝ => (t : ℂ) * chi (Set.Iio 0) t) = fun _ => 0 := by
      funext t
      by_cases ht : t < 0
      · simp [abs_of_neg ht]
      · simp [chi, ht]
    have val : ValidBorel Y (fun t : ℝ => (t : ℂ) * chi (Set.Iio 0) t) := by
      refine ⟨(coord Y).1.mul (validChi Y measurableSet_Iio).1, ‖Y‖, fun t ht => ?_⟩
      by_cases ht' : t < 0 <;> simp [chi, ht', ht]
    have va : ValidBorel Y (fun t : ℝ => Complex.ofReal |t| * chi (Set.Iio 0) t) := by
      refine ⟨ab.1.mul (validChi Y measurableSet_Iio).1, ‖Y‖, fun t ht => ?_⟩
      by_cases ht' : t < 0 <;> simp [chi, ht', ht]
    have hsum := F.borel.sum sy va val
    change (fun t : ℝ => Complex.ofReal |t| * chi (Set.Iio 0) t +
      (t : ℂ) * chi (Set.Iio 0) t) = fun _ => 0 at eq
    rw [eq, F.borel.scalar sy, zero_smul, F.borel.prod sy ab (validChi _ measurableSet_Iio),
      F.borel.prod sy (coord _) (validChi _ measurableSet_Iio), F.borel.coord sy] at hsum
    exact eq_neg_of_add_eq_zero_left hsum.symm
  have splitY : F.spectral Y (Set.Ici 0) + F.spectral Y (Set.Iio 0) = 1 := by
    rw [← spectral_union F sy measurableSet_Ici measurableSet_Iio
      (Set.disjoint_left.mpr fun _ ha hb => (not_lt.mpr (Set.mem_Ici.mp ha)) (Set.mem_Iio.mp hb)),
      show Set.Ici (0:ℝ) ∪ Set.Iio 0 = Set.univ by ext; simp [Set.mem_union, le_or_gt],
      II1.spectral, show chi Set.univ = fun _ => 1 by ext1; simp [chi],
      II1.fc, F.borel.scalar sy, one_smul]
  have h₁ : F.spectral (F.modulus Y) W * F.spectral Y (Set.Ici 0) =
      F.spectral Y (Set.Ici 0) * F.spectral Y W :=
    F.borel.intertwine sm sy pos (validChi _ W.measurableSet) (validChi _ W.measurableSet)
  have h₂ : F.spectral (F.modulus Y) W * F.spectral Y (Set.Iio 0) =
      F.spectral Y (Set.Iio 0) * F.spectral (-Y) W :=
    F.borel.intertwine sm (by rw [star_neg, sy]) neg
      (validChi _ W.measurableSet) (validChi _ W.measurableSet)
  rw [← mul_one (F.spectral (F.modulus Y) W), ← splitY, mul_add, h₁, h₂, spectral_neg F sy,
    ← spectral_inter F sy measurableSet_Ici W.measurableSet,
    ← spectral_inter F sy measurableSet_Iio (W.measurableSet.preimage measurable_neg),
    ← spectral_union F sy (measurableSet_Ici.inter W.measurableSet)
      (measurableSet_Iio.inter (W.measurableSet.preimage measurable_neg))
      (Set.disjoint_left.mpr fun _ ha hb => (not_lt.mpr (Set.mem_Ici.mp ha.1)) (Set.mem_Iio.mp hb.1))]
  congr 1
  ext t
  rcases lt_or_ge t 0 with ht | ht
  · simp [symW, ht, not_le.mpr ht, abs_of_neg ht]
  · simp [symW, ht, not_lt.mpr ht, abs_of_nonneg ht]

def specW (e Y : M) (W : Finset ℝ) := F.fcCorner e (F.modulus Y) (chi W)

theorem specW_eq (e : M) (sy : star Y = Y) (W : Finset ℝ) :
    specW F e Y W = F.fcCorner e Y (chi (symW W)) :=
  congrArg (comp e) (spectral_modulus F sy W)


omit [WStarAlgebra M] in
private theorem valid_real (x : M) {f : ℝ → ℝ} (hf : Continuous f) :
    ValidBorel x (fun t => (f t : ℂ)) := by
  have hc := Complex.continuous_ofReal.comp hf
  obtain ⟨b, hb⟩ := (isCompact_Icc (a := -‖x‖) (b := ‖x‖)).exists_bound_of_continuousOn
    hc.continuousOn
  exact ⟨hc.measurable, b, fun t ht => hb t (abs_le.mp ht)⟩

private theorem spectral_full_of_square {D : M} (hd : 0 ≤ D)
    (hz : F.tr (F.fc D (fun t => Complex.ofReal (((pW (W.filter (0 ≤ ·))).eval
      (t ^ 2)) ^ 2))) = 0) : F.tr (F.spectral D W) = 1 := by
  let T := W.filter (0 ≤ ·)
  let g := fun t : ℝ => ((pW T).eval (t ^ 2)) ^ 2
  have cg : Continuous g := ((pW T).continuous.comp (continuous_id.pow 2)).pow 2
  have sd := (IsSelfAdjoint.of_nonneg hd).star_eq
  haveI := F.borel.prob sd
  obtain ⟨hi, ht⟩ := F.borel.trace sd (valid_real D cg)
  change F.tr (F.borel.val D (fun t => (g t : ℂ))) = 0 at hz
  rw [F.tr_eq_re, ht, integral_complex_ofReal, Complex.ofReal_re] at hz
  have ig : Integrable g (F.borel.μ D) := by
    simpa using hi.re
  have ae0 := (integral_eq_zero_iff_of_nonneg (show 0 ≤ g from fun _ => sq_nonneg _) ig).mp hz
  have full : symW W =ᵐ[F.borel.μ D] Set.univ := by
    filter_upwards [ae0] with t ht'
    have ht0 : (pW T).eval (t ^ 2) = 0 := sq_eq_zero_iff.mp ht'
    obtain ⟨a, ha, he⟩ := (eval_pW T t).mp ht0
    obtain ⟨haW, ha0⟩ := Finset.mem_filter.mp ha
    have et : |t| = a := ((sq_eq_sq_iff_abs_eq_abs _ _).mp he).trans (abs_of_nonneg ha0)
    exact propext (iff_of_true (show t ∈ symW W by simpa [symW, et] using haW) (Set.mem_univ t))
  have md : F.modulus D = D := by
    have hsq : F.modulus D * F.modulus D = star D * D := (F.pol D).sq
    rw [sd] at hsq
    have hp : 0 ≤ F.modulus D := by
      obtain ⟨x, hx⟩ := (F.pol D).pos
      change F.modulus D = star x*x at hx
      rw [hx]
      exact star_mul_self_nonneg _
    exact (CFC.sqrt_unique hsq hp).symm.trans (CFC.sqrt_unique rfl hd)
  have he := spectral_modulus F sd W
  rw [md] at he
  rw [he, F.spectral_mass sd (symW_measurable W), measureReal_congr full, measureReal_univ_eq_one]

end Spectral

private theorem comp_data {e : M} (he : Projection e) (hX : SymInput F.tr X) :
    InCorner e (comp e (X 2)) ∧ star (comp e (X 2)) = comp e (X 2) ∧
    ‖comp e (X 2)‖ ≤ 1 := by
  obtain ⟨sa, sqX, _⟩ := hX 2
  have ne : ‖e‖ ≤ 1 := by
    have k := CStarRing.norm_star_mul_self (x := e)
    rw [he.sa, he.sq] at k
    nlinarith
  have nx : ‖X 2‖ ≤ 1 := by
    have k := CStarRing.norm_star_mul_self (x := X 2)
    rw [sa, sqX] at k
    have h1 := CStarRing.norm_star_mul_self (x := (1 : M))
    rw [star_one, one_mul] at h1
    have : ‖(1 : M)‖ ≤ 1 := by nlinarith
    nlinarith
  refine ⟨(U05.corner_iff he).mpr ⟨_, rfl⟩, ?_, ?_⟩
  · rw [comp, star_mul, star_mul, he.sa, sa, mul_assoc]
  · exact (norm_mul_le _ _).trans (mul_le_one₀
      ((norm_mul_le _ _).trans (mul_le_one₀ ne (norm_nonneg _) nx)) (norm_nonneg _) ne)

/-- 先滤去负表项再使用关于 t² 的多项式的零集，以免引入额外的正根。 -/
theorem finite_support_spec_unit (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u)
    (hφ : StrictMono φ) (ht : U30.GridLimit F X p u cols φ ν)
    (hs : U30.supportSet ν ⊆ (W : Set ℝ)) (hv : U11.SignFun v) :
    let e := U11.half F p u cols v
    let Y := comp e (X 2)
    F.fcCorner e (F.modulus Y) (chi W) = e ∧ F.fcCorner e Y (chi (symW W)) = e := by
  let e := U11.half F p u cols v
  let Y := comp e (X 2)
  let T := W.filter (0 ≤ ·)
  have sub : U30.supportSet ν ⊆ (T : Set ℝ) :=
    fun _ ht => Finset.mem_filter.mpr ⟨hs ht, (U30.supportSet_subset ν ht).1⟩
  have hz := finite_support_poly_zero hX h hφ ht sub hv
  have cg : Continuous (fun t : ℝ => ((pW T).eval (t ^ 2)) ^ 2) :=
    ((pW T).continuous.comp (continuous_id.pow 2)).pow 2
  have full : F.tr (F.spectral (U30.D F X p u cols v) W) = 1 := by
    refine spectral_full_of_square F (D := U30.D F X p u cols v) CFC.sqrt_nonneg ?_
    rw [← U30.nuSign_fc hX h hv cg.continuousOn (valid_real _ cg),
      nuSign_square hX h hv, hz, zero_pow (by decide : 2 ≠ 0), map_zero]
  have he := h.atSign hv
  obtain ⟨cy, sy, _⟩ := comp_data he.proj hX
  have mass := (U30.sign_distribution hX h hv).spectral W.measurableSet
  change F.tr (F.spectral (U30.D F X p u cols v) W) = F.cornerTr e (specW F e Y W) at mass
  rw [full, U05.half_trace F he.tr, specW_eq F e sy] at mass
  have unit := F.piece_eq (U05.spectral_piece F he.proj cy sy (symW_measurable W))
    he.proj (by linarith only [mass, he.tr])
  exact ⟨(specW_eq F e sy W).trans unit, unit⟩


section Atoms
variable (F : II1 M) {e Y : M} {S T : Set ℝ}

def atom (e Y : M) (a : ℝ) := F.fcCorner e Y (chi {a})

private def weight (t : ℝ) := Real.sqrt (1 - t ^ 2)

private theorem weight_cont : Continuous weight := by unfold weight; fun_prop

variable (he : Projection e) (cy : InCorner e Y) (sy : star Y = Y)

include he cy sy

private theorem fc_atom {f : ℝ → ℝ} (cf : Continuous f) (a : ℝ) :
    F.fcCorner e Y (fun t => (f t : ℂ)) * atom F e Y a = f a • atom F e Y a := by
  have v := validChi Y (measurableSet_singleton a)
  have eq : (fun t => (f t : ℂ) * chi {a} t) = fun t => (f a : ℂ) * chi {a} t := by
    funext t
    by_cases ht : t = a <;> simp [chi, ht]
  unfold atom
  rw [← U05.fcCorner_mul F he cy sy (valid_real _ cf) v, eq,
    U05.fcCorner_mul F he cy sy (valid_real _ continuous_const) v,
    U05.fcCorner_const F he sy, smul_mul_assoc, (U05.fcCorner_mem F he _ _).1, Complex.coe_smul]

theorem Y_atom (a : ℝ) : Y * atom F e Y a = a • atom F e Y a := by
  have h := fc_atom F he cy sy continuous_id a
  simpa only [id_eq, II1.fcCorner, comp, II1.fc, F.borel.coord sy, cy.1, cy.2] using h

/-- 用角单位验证平方关系，在原代数中由正平方根唯一性识别 U12 的 G。 -/
theorem root_fcCorner (ny : ‖Y‖ ≤ 1) :
    CFC.sqrt (e - Y * Y) = F.fcCorner e Y (fun t => Complex.ofReal (Real.sqrt (1 - t ^ 2))) := by
  let b := fun t => Complex.ofReal (weight t)
  have vb : ValidBorel Y b := valid_real Y weight_cont
  have vbb : ValidBorel Y (fun t => b t * b t) := by
    simpa only [Complex.ofReal_mul] using valid_real Y (weight_cont.mul weight_cont)
  have vtt : ValidBorel Y (fun t : ℝ => (t : ℂ) * t) := by
    simpa only [Complex.ofReal_mul, id_eq] using valid_real Y (continuous_id.mul continuous_id)
  have sum : (F.fc Y (fun t => b t * b t)) + F.fc Y (fun t : ℝ => (t : ℂ) * t) = 1 := by
    unfold II1.fc
    rw [← F.borel.sum sy vbb vtt]
    have vs := valid_real Y ((weight_cont.mul weight_cont).add
      (continuous_id.mul continuous_id))
    simp only [Complex.ofReal_add, Complex.ofReal_mul, id_eq] at vs
    refine (F.borel.agree sy vs (g := fun _ => 1)
      ⟨measurable_const, 1, fun _ _ => by simp⟩ ?_).trans
        ((F.borel.scalar sy 1).trans (one_smul ℂ _))
    intro t ht
    have nn : 0 ≤ 1 - t ^ 2 := by nlinarith [abs_le.mp (ht.trans ny)]
    unfold weight
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt nn, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      ← sq, sub_add_cancel, Complex.ofReal_one]
  apply CFC.sqrt_unique
  · change F.fcCorner e Y b * F.fcCorner e Y b = _
    rw [← U05.fcCorner_mul F he cy sy vb vb]
    apply eq_sub_of_add_eq
    unfold II1.fc at sum
    rw [F.borel.prod sy (coord _) (coord _), F.borel.coord sy] at sum
    have c := congrArg (comp e) sum
    simpa only [comp, mul_add, add_mul, mul_one, he.sq, ← mul_assoc e Y, cy.1,
      mul_assoc Y Y e, cy.2] using c
  · have hp := F.borel.pos sy vb (by intro t _; simp [b, weight, Real.sqrt_nonneg])
    obtain ⟨x, hx⟩ := hp
    have pos : 0 ≤ F.borel.val Y b := hx.symm ▸ star_mul_self_nonneg x
    simpa only [he.sa] using conjugate_nonneg pos e

theorem G_atom (ny : ‖Y‖ ≤ 1) (a : ℝ) :
    CFC.sqrt (e - Y * Y) * atom F e Y a = Real.sqrt (1 - a ^ 2) • atom F e Y a := by
  rw [root_fcCorner F he cy sy ny]
  exact fc_atom F he cy sy weight_cont a

theorem G_atom_neg (ny : ‖Y‖ ≤ 1) (a : ℝ) :
    CFC.sqrt (e - Y * Y) * atom F e Y (-a) = Real.sqrt (1 - a ^ 2) • atom F e Y (-a) := by
  rw [G_atom F he cy sy ny, neg_sq]

theorem G_atom_zero (ny : ‖Y‖ ≤ 1) :
    CFC.sqrt (e - Y * Y) * atom F e Y 0 = atom F e Y 0 := by
  simp [G_atom F he cy sy ny]

private theorem sep (hs : MeasurableSet S) (ht : MeasurableSet T) (d : Disjoint S T) :
    F.fcCorner e Y (chi S) * F.fcCorner e Y (chi T) = 0 := by
  rw [← U05.fcCorner_mul F he cy sy (validChi _ hs) (validChi _ ht),
    show (fun t => chi S t * chi T t) = fun _ => 0 by
      funext t
      by_cases s : t ∈ S
      · simp [chi, Set.disjoint_left.mp d s]
      · simp [chi, s],
    U05.fcCorner_const F he sy, zero_smul]

omit he cy in
private theorem split_union (e : M) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (d : Disjoint S T) :
    F.fcCorner e Y (chi (S ∪ T)) = F.fcCorner e Y (chi S) + F.fcCorner e Y (chi T) := by
  change comp e (F.spectral Y (S ∪ T)) = comp e (F.spectral Y S) + comp e (F.spectral Y T)
  rw [spectral_union F sy hs ht d, comp, mul_add, add_mul]
  rfl
end Atoms


section Tables
variable (F : II1 M) {e Y : M} {a : ℝ}

private theorem shell_disjoint (ha : a ∉ W) : Disjoint (symW {a}) (symW W) := by
  refine Set.disjoint_left.mpr fun t ht hw => ?_
  have eq : |t| = a := Finset.mem_singleton.mp ht
  exact ha (eq ▸ (show |t| ∈ W from hw))

private theorem shell_add (e : M) (sy : star Y = Y) (ha : a ∉ W) :
    F.fcCorner e Y (chi (symW (insert a W))) =
      F.fcCorner e Y (chi (symW {a})) + F.fcCorner e Y (chi (symW W)) := by
  rw [show symW (insert a W) = symW {a} ∪ symW W by ext; simp [symW]]
  exact split_union F sy e (symW_measurable _) (symW_measurable _) (shell_disjoint ha)

private theorem shell_pos (e : M) (sy : star Y = Y) (ha : 0 < a) :
    F.fcCorner e Y (chi (symW {a})) = atom F e Y a + atom F e Y (-a) := by
  rw [show symW {a} = ({a} : Set ℝ) ∪ {-a} by ext; simp [symW, abs_eq ha.le, or_comm]]
  exact split_union F sy e (measurableSet_singleton _) (measurableSet_singleton _)
    (by simp [show a ≠ -a by linarith])

private theorem shell_zero (e Y : M) :
    F.fcCorner e Y (chi (symW {0})) = atom F e Y 0 := by
  rw [show symW {0} = {0} by ext; simp [symW, abs_eq_zero]]
  rfl

private theorem shell_empty (e : M) (sy : star Y = Y) (h : symW W = ∅) :
    F.fcCorner e Y (chi (symW W)) = 0 := by
  change comp e (F.spectral Y (symW W)) = 0
  rw [h, spectral_empty F sy, comp, mul_zero, zero_mul]

private theorem negative_shell (ha : a < 0) : symW {a} = ∅ := by
  ext t
  simp [symW, (ha.trans_le (abs_nonneg t)).ne']

theorem specW_decomposition (e : M) (sy : star Y = Y) (W : Finset ℝ) :
    specW F e Y W = (if 0 ∈ W then atom F e Y 0 else 0) +
      ∑ a ∈ W.filter (0 < ·), (atom F e Y a + atom F e Y (-a)) := by
  rw [specW_eq F e sy]
  induction W using Finset.induction_on with
  | empty => simp [shell_empty F e sy (show symW ∅ = ∅ by ext; simp [symW])]
  | @insert a W ha ih =>
    rw [shell_add F e sy ha, ih, Finset.filter_insert]
    rcases lt_trichotomy a 0 with h | rfl | h
    · rw [shell_empty F e sy (negative_shell h)]
      simp [not_lt.mpr h.le, h.ne']
    · rw [shell_zero]
      simp [ha]
    · rw [shell_pos F e sy h, if_pos h, Finset.sum_insert (by simp [ha])]
      simp only [Finset.mem_insert, h.ne, false_or]
      abel
end Tables

/-! 每个子块的两片均与 G 交换。此性质在正交和下保持，并给出两个方向的 G 零交叉。 -/
private structure Block (F : II1 M) (Y G P R L : M) : Prop where
  pr : Projection R
  pl : Projection L
  orth : R * L = 0
  sum : R + L = P
  equal : F.tr R = F.tr L
  zr : comp R Y = 0
  zl : comp L Y = 0
  gr : R * G = G * R
  gl : L * G = G * L
  yp : P * Y = Y * P

section Algebra
variable {Y G P Q R L A B : M}

private theorem Block.rightPiece (h : Block F Y G P R L) : Piece R P := by
  rw [← h.sum]
  exact ⟨h.pr, by rw [mul_add, h.pr.sq, h.orth, add_zero],
    by rw [add_mul, h.pr.sq, rev_prod h.pr h.pl h.orth, add_zero]⟩

private theorem Block.leftPiece (h : Block F Y G P R L) : Piece L P := by
  rw [← h.sum]
  exact ⟨h.pl, by rw [mul_add, h.pl.sq, rev_prod h.pr h.pl h.orth, zero_add],
    by rw [add_mul, h.pl.sq, h.orth, zero_add]⟩

omit [WStarAlgebra M] in
private theorem sub_orth (d : P * Q = 0) (r : Piece R P) (a : Piece A Q) : R * A = 0 := by
  rw [← r.right, ← a.left, ← mul_assoc, mul_assoc R P, d, mul_zero, zero_mul]

omit [WStarAlgebra M] in
private theorem sub_cross (d : P * Q = 0) (c : P * Y = Y * P)
    (r : Piece R P) (a : Piece A Q) : R * Y * A = 0 := by
  have z : P * A = 0 := by rw [← a.left, ← mul_assoc, d, zero_mul]
  rw [← r.right, mul_assoc R P Y, c, ← mul_assoc, mul_assoc, z, mul_zero]

private theorem Block.join (h : Block F Y G P R L) (k : Block F Y G Q A B)
    (d : P * Q = 0) : Block F Y G (P + Q) (R + A) (L + B) := by
  have hp : Projection P := h.sum ▸ merge_proj h.pr h.pl h.orth
  have hq : Projection Q := k.sum ▸ merge_proj k.pr k.pl k.orth
  have d' := rev_prod hp hq d
  have r := h.rightPiece
  have l := h.leftPiece
  have a := k.rightPiece
  have b := k.leftPiece
  refine ⟨merge_proj h.pr k.pr (sub_orth d r a), merge_proj h.pl k.pl (sub_orth d l b),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [add_mul, mul_add, mul_add, h.orth, k.orth, sub_orth d r b, sub_orth d' a l]
    simp
  · rw [← h.sum, ← k.sum]
    abel
  · rw [map_add, map_add, h.equal, k.equal]
  · simp only [comp, add_mul, mul_add, sub_cross d h.yp r a, sub_cross d' k.yp a r,
      show R * Y * R = 0 from h.zr, show A * Y * A = 0 from k.zr, add_zero]
  · simp only [comp, add_mul, mul_add, sub_cross d h.yp l b, sub_cross d' k.yp b l,
      show L * Y * L = 0 from h.zl, show B * Y * B = 0 from k.zl, add_zero]
  · rw [add_mul, mul_add, h.gr, k.gr]
  · rw [add_mul, mul_add, h.gl, k.gl]
  · rw [add_mul, mul_add, h.yp, k.yp]

private theorem emptyBlock (F : II1 M) (Y G : M) : Block F Y G 0 0 0 := by
  have zero : Projection (0 : M) := ⟨zero_mul _, star_zero _⟩
  exact ⟨zero, zero, zero_mul _, zero_add _, rfl, by simp [comp], by simp [comp],
    by simp, by simp, by simp⟩

omit [WStarAlgebra M] in
private theorem scalar_comm {a : ℝ} (sg : star G = G) (gp : G * P = a • P)
    (r : Piece R P) : R * G = G * R := by
  have gr : G * R = a • R := by
    rw [← r.left, ← mul_assoc, gp, smul_mul_assoc]
  rw [gr]
  simpa only [star_mul, r.proj.sa, sg, star_smul, star_trivial] using congrArg star gr


private theorem kernelBlock (F : II1 M) (hp : Projection P) (sy : star Y = Y)
    (sg : star G = G) (yp : Y * P = 0) (gp : G * P = P) :
    ∃ R L, Block F Y G P R L := by
  have nn := F.traceFacts.nonneg hp
  obtain ⟨R, r, tr⟩ := F.cuts hp (F.tr P / 2) (by linarith) (by linarith)
  have kill {A : M} (h : Piece A P) : comp A Y = 0 := by
    have z : Y * A = 0 := by rw [← h.left, ← mul_assoc, yp, zero_mul]
    rw [comp, mul_assoc, z, mul_zero]
  have gl : G * P = (1 : ℝ) • P := by rw [gp, one_smul]
  have l := r.compl hp
  refine ⟨R, P - R, r.proj, l.proj, by rw [mul_sub, r.right, r.proj.sq, sub_self],
    add_sub_cancel _ _, by rw [map_sub]; linarith, kill r, kill l,
    scalar_comm sg gl r, scalar_comm sg gl l, ?_⟩
  rw [yp]
  simpa only [star_mul, hp.sa, sy, star_zero] using congrArg star yp

omit [WStarAlgebra M] in
private theorem endpoint_kill {J : M} (p : Projection P) (sj : star J = J)
    (c : J * P = P * J) (sqJ : J * J * P = P) (anti : J * Y = -(Y * J)) :
    comp (U12.endProj P J) Y = 0 := by
  obtain ⟨r, fixed⟩ := U12.endpoint p sj c sqJ
  let R := U12.endProj P J
  have rf : R * J = R := by
    simpa only [star_mul, r.proj.sa, sj] using congrArg star fixed
  have hneg : R * Y * R = -(R * Y * R) := by
    calc
      R * Y * R = R * J * Y * R := by rw [rf]
      _ = -(R * Y * R) := by
        rw [mul_assoc R J, anti, mul_neg, neg_mul, mul_assoc, mul_assoc Y J, fixed, mul_assoc]
  exact (neg_eq_self ℝ M).mp hneg.symm


/-- 图列投影是 v + v* 在 P + Q 内的 ±1 特征投影。 -/
private theorem graphBlock (F : II1 M) {a b : ℝ} (hp : Projection P) (hq : Projection Q)
    (d : P * Q = 0) (sy : star Y = Y) (sg : star G = G)
    (yp : Y * P = a • P) (yq : Y * Q = (-a) • Q)
    (gp : G * P = b • P) (gq : G * Q = b • Q) (ht : F.tr P = F.tr Q) :
    ∃ R L, Block F Y G (P + Q) R L := by
  obtain ⟨v, hv⟩ := F.equivOfTrace hp hq ht
  have pv : P * v = 0 := by rw [← hv.onDst, ← mul_assoc, d, zero_mul]
  have vq : v * Q = 0 := by rw [← hv.onSrc, mul_assoc, d, mul_zero]
  have vv : v * v = 0 := by
    calc
      _ = v * P * v := by rw [hv.onSrc]
      _ = 0 := by rw [mul_assoc, pv, mul_zero]
  have ss : star v * star v = 0 := by rw [← star_mul, vv, star_zero]
  have py : P * Y = a • P := by
    simpa only [star_mul, hp.sa, sy, star_smul, star_trivial] using congrArg star yp
  have qy : Q * Y = (-a) • Q := by
    simpa only [star_mul, hq.sa, sy, star_smul, star_trivial] using congrArg star yq
  have vy : v * Y = a • v := by rw [← hv.onSrc, mul_assoc, py, mul_smul_comm]
  have yv : Y * v = (-a) • v := by rw [← hv.onDst, ← mul_assoc, yq, smul_mul_assoc]
  have ys : Y * star v = a • star v := by
    simpa only [star_mul, sy, star_smul, star_trivial] using congrArg star vy
  have sv : star v * Y = (-a) • star v := by
    simpa only [star_mul, sy, star_smul, star_trivial] using congrArg star yv
  let J := v + star v
  let E := P + Q
  have pe : Projection E := merge_proj hp hq d
  have sj : star J = J := by rw [show J = v + star v from rfl, star_add, star_star, add_comm]
  have sqJ : J * J = E := by
    unfold J E
    rw [add_mul, mul_add, mul_add, vv, ss, hv.initial, hv.final, zero_add, add_zero, add_comm]
  have je : J * E = J := by
    have sp : star v * P = 0 := by
      simpa only [star_mul, hp.sa, star_zero] using congrArg star pv
    have sq : star v * Q = star v := by
      simpa only [star_mul, hq.sa] using congrArg star hv.onDst
    unfold J E
    rw [add_mul, mul_add, mul_add, hv.onSrc, sp, sq, vq, add_zero, zero_add]
  have ej : E * J = J := by simpa only [star_mul, sj, pe.sa] using congrArg star je
  have anti : J * Y = -(Y * J) := by
    unfold J
    rw [add_mul, mul_add, vy, sv, ys, yv, neg_smul, neg_smul, neg_add, neg_neg]
  have tz : F.tr J = 0 := by
    have tv : F.tr v = 0 := by rw [← hv.onSrc, F.traceFacts.cyclic, pv, map_zero]
    have ts : F.tr (star v) = 0 := by
      have off : Q * star v = 0 := by
        simpa only [star_mul, hq.sa, star_zero] using congrArg star vq
      have onQ : star v * Q = star v := by
        simpa only [star_mul, hq.sa] using congrArg star hv.onDst
      rw [← onQ, F.traceFacts.cyclic, off, map_zero]
    rw [show J = v + star v from rfl, map_add, tv, ts, add_zero]
  have c := je.trans ej.symm
  have sqE : J * J * E = E := by rw [sqJ, pe.sq]
  have sn : star (-J) = -J := by rw [star_neg, sj]
  have cn : -J * E = E * -J := by rw [neg_mul, mul_neg, c]
  have sqN : -J * -J * E = E := by rw [neg_mul_neg, sqE]
  have r := (U12.endpoint pe sj c sqE).1
  have l := (U12.endpoint pe sn cn sqN).1
  have er : U12.endProj E J = (1/2 : ℝ) • (E + J) := by
    rw [U12.endProj, mul_smul_comm, mul_add, mul_one, ej]
  have el : U12.endProj E (-J) = (1/2 : ℝ) • (E - J) := by
    rw [U12.endProj_neg, mul_smul_comm, mul_sub, mul_one, ej]
  have sum : U12.endProj E J + U12.endProj E (-J) = E := by
    rw [er, el, ← smul_add, show E + J + (E - J) = E + E by abel,
      smul_add, ← add_smul, add_halves, one_smul]
  have ge : G * E = b • E := by unfold E; rw [mul_add, gp, gq, smul_add]
  refine ⟨_, _, r.proj, l.proj, ?_, sum, ?_, endpoint_kill pe sj c sqE anti,
    endpoint_kill pe sn cn sqN (by rw [neg_mul, mul_neg, anti]),
    scalar_comm sg ge r, scalar_comm sg ge l, ?_⟩
  · rw [eq_sub_of_add_eq' sum, mul_sub, r.right, r.proj.sq, sub_self]
  · rw [er, el, map_smul, map_smul, map_add, map_sub, tz, add_zero, sub_zero]
  · rw [add_mul, mul_add, yp, yq, py, qy]
end Algebra


/-- 只要求正单点测试，不引用网格、极限或支撑假设。 -/
def Balanced (F : II1 M) (e Y : M) (W : Finset ℝ) : Prop :=
  ∀ a ∈ W, 0 < a → F.tr (F.fcCorner e Y (chi {a})) = F.tr (F.fcCorner e Y (chi {-a}))

section Pairing
variable {e Y G R L : M}

private theorem oneBlock (F : II1 M) (he : Projection e) (cy : InCorner e Y)
    (sy : star Y = Y) (ny : ‖Y‖ ≤ 1) (a : ℝ)
    (ht : 0 < a → F.tr (atom F e Y a) = F.tr (atom F e Y (-a))) :
    ∃ R L, Block F Y (CFC.sqrt (e - Y * Y)) (F.fcCorner e Y (chi (symW {a}))) R L := by
  have sg : star (CFC.sqrt (e - Y * Y)) = CFC.sqrt (e - Y * Y) :=
    (IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq
  have pa (t : ℝ) : Projection (atom F e Y t) :=
    (U05.spectral_piece F he cy sy (measurableSet_singleton t)).proj
  rcases lt_trichotomy a 0 with h | rfl | h
  · rw [shell_empty F e sy (negative_shell h)]
    exact ⟨0, 0, emptyBlock ..⟩
  · rw [shell_zero]
    exact kernelBlock F (pa 0) sy sg (by rw [Y_atom F he cy sy, zero_smul])
      (G_atom_zero F he cy sy ny)
  · rw [shell_pos F e sy h]
    have d : atom F e Y a * atom F e Y (-a) = 0 :=
      sep F he cy sy (measurableSet_singleton _) (measurableSet_singleton _)
        (by simp [show a ≠ -a by linarith])
    exact graphBlock F (pa a) (pa (-a)) d sy sg (Y_atom F he cy sy a)
      (Y_atom F he cy sy (-a)) (G_atom F he cy sy ny a) (G_atom_neg F he cy sy ny a) (ht h)

private theorem tableBlock (he : Projection e) (cy : InCorner e Y)
    (sy : star Y = Y) (ny : ‖Y‖ ≤ 1) (ht : Balanced F e Y W) :
    ∃ R L, Block F Y (CFC.sqrt (e - Y * Y)) (F.fcCorner e Y (chi (symW W))) R L := by
  induction W using Finset.induction_on with
  | empty =>
    rw [shell_empty F e sy (by ext; simp [symW])]
    exact ⟨0, 0, emptyBlock ..⟩
  | @insert a W ha ih =>
    obtain ⟨r, l, b⟩ := oneBlock F he cy sy ny a (ht a (Finset.mem_insert_self ..))
    obtain ⟨s, t, c⟩ := ih (fun x hx => ht x (Finset.mem_insert_of_mem hx))
    rw [shell_add F e sy ha]
    exact ⟨r + s, l + t, b.join c (sep F he cy sy (symW_measurable _) (symW_measurable _)
      (shell_disjoint ha))⟩


/-- 两片都在原角内，并保留它们与补角之间的零交叉。 -/
structure ExceptionalSplit (F : II1 M) (e Y G : M) (W : Finset ℝ) (RW LW : M) : Prop where
  pieceR : Piece RW e
  pieceL : Piece LW e
  orth : RW * LW = 0
  sum : RW + LW = F.fcCorner e (F.modulus Y) (chi W)
  sumY : RW + LW = F.fcCorner e Y (chi (symW W))
  equal : F.tr RW = F.tr LW
  zeroR : comp RW Y = 0
  zeroL : comp LW Y = 0
  crossG : RW * G * LW = 0
  crossG' : LW * G * RW = 0
  commY : (RW + LW) * Y = Y * (RW + LW)
  commG : (RW + LW) * G = G * (RW + LW)
  crossYQ_R : RW * Y * (e - (RW + LW)) = 0
  crossYQ_L : LW * Y * (e - (RW + LW)) = 0
  crossGQ_R : RW * G * (e - (RW + LW)) = 0
  crossGQ_L : LW * G * (e - (RW + LW)) = 0
  pieceQ : Piece (e - (RW + LW)) e
  orthRQ : RW * (e - (RW + LW)) = 0
  orthLQ : LW * (e - (RW + LW)) = 0
  commGR : RW * G = G * RW
  commGL : LW * G = G * LW

private theorem Block.toSplit (he : Projection e) (cy : InCorner e Y) (sy : star Y = Y)
    (b : Block F Y G (F.fcCorner e Y (chi (symW W))) R L) :
    ExceptionalSplit F e Y G W R L := by
  have ps := U05.spectral_piece F he cy sy (symW_measurable W)
  have r := b.rightPiece.trans ps
  have l := b.leftPiece.trans ps
  have s : Piece (R + L) e := by rw [b.sum]; exact ps
  have q := s.compl he
  have d : (R + L) * (e - (R + L)) = 0 := by rw [mul_sub, s.right, s.proj.sq, sub_self]
  have rq : Piece R (R + L) := by rw [b.sum]; exact b.rightPiece
  have lq : Piece L (R + L) := by rw [b.sum]; exact b.leftPiece
  have qq : Piece (e - (R + L)) (e - (R + L)) := ⟨q.proj, q.proj.sq, q.proj.sq⟩
  have yc : (R + L) * Y = Y * (R + L) := by rw [b.sum, b.yp]
  have gc : (R + L) * G = G * (R + L) := by rw [add_mul, mul_add, b.gr, b.gl]
  exact ⟨r, l, b.orth, b.sum.trans (specW_eq F e sy W).symm, b.sum, b.equal, b.zr, b.zl,
    by rw [b.gr, mul_assoc, b.orth, mul_zero],
    by rw [b.gl, mul_assoc, rev_prod b.pr b.pl b.orth, mul_zero],
    yc, gc, sub_cross d yc rq qq, sub_cross d yc lq qq, sub_cross d gc rq qq,
    sub_cross d gc lq qq, q, sub_orth d rq qq, sub_orth d lq qq, b.gr, b.gl⟩

/-- 适用于任意有限表，允许负数和区间外的点。 -/
theorem exists_exceptionalSplit (he : Projection e) (cy : InCorner e Y)
    (sy : star Y = Y) (ny : ‖Y‖ ≤ 1) (W : Finset ℝ) (ht : Balanced F e Y W) :
    ∃ RW LW, ExceptionalSplit F e Y (CFC.sqrt (e - Y * Y)) W RW LW := by
  obtain ⟨r, l, b⟩ := tableBlock he cy sy ny ht
  exact ⟨r, l, b.toSplit he cy sy⟩

theorem ExceptionalSplit.corner_equal (b : ExceptionalSplit F e Y G W R L) :
    F.cornerTr e R = F.cornerTr e L := by
  simp only [II1.cornerTr, LinearMap.smul_apply, b.equal]

omit [WStarAlgebra M] in
private theorem reverse_cross {A : M} (p : Projection R) (q : Projection L) (sa : star A = A)
    (h : R * A * L = 0) : L * A * R = 0 := by
  simpa only [star_mul, p.sa, q.sa, sa, star_zero, mul_assoc] using congrArg star h

/-- 补角在左时的四个矩形。镜像图表可直接提供 G 的自伴性。 -/
theorem ExceptionalSplit.reverse_crosses (b : ExceptionalSplit F e Y G W R L)
    (sy : star Y = Y) (sg : star G = G) :
    let Q := e - (R + L)
    Q * Y * R = 0 ∧ Q * Y * L = 0 ∧ Q * G * R = 0 ∧ Q * G * L = 0 :=
  ⟨reverse_cross b.pieceR.proj b.pieceQ.proj sy b.crossYQ_R,
   reverse_cross b.pieceL.proj b.pieceQ.proj sy b.crossYQ_L,
   reverse_cross b.pieceR.proj b.pieceQ.proj sg b.crossGQ_R,
   reverse_cross b.pieceL.proj b.pieceQ.proj sg b.crossGQ_L⟩

theorem ExceptionalSplit.side (b : ExceptionalSplit F e (comp e (X 2)) G W R L)
    (full : R + L = e) : Side X e ![R, L, 0] := by
  have reverse := rev_prod b.pieceR.proj b.pieceL.proj b.orth
  have p0 : Projection (0 : M) := ⟨zero_mul _, star_zero _⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i
    · exact b.pieceR.proj
    · exact b.pieceL.proj
    · exact p0
  · intro i j h
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (h rfl) | exact b.orth | exact reverse | exact mul_zero _ | exact zero_mul _
  · simp [Fin.sum_univ_succ, full]
  · intro i
    fin_cases i
    · exact b.zeroR
    · exact b.zeroL
    · change comp 0 _ = _
      simp [comp]

end Pairing


section Layer
variable {k : ℕ} {w G : M} (hX : SymInput F.tr X)
  (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u)
include h

theorem balanced_of_layerExact (hv : U11.SignFun v) (ex : U25.LayerExact F X p u cols k W v) :
    let e := U11.half F p u cols v
    Balanced F e (comp e (X 2)) W :=
  fun a ha pos => (U25.singleton_mass_iff h hv a).mp (ex.exception a ha pos)

include hX

theorem exceptionalSplit_of_layerExact (hv : U11.SignFun v)
    (ex : U25.LayerExact F X p u cols k W v) :
    let e := U11.half F p u cols v
    let Y := comp e (X 2)
    ∃ RW LW, ExceptionalSplit F e Y (CFC.sqrt (e - Y * Y)) W RW LW := by
  have he := (h.atSign hv).proj
  obtain ⟨cy, sy, ny⟩ := comp_data he hX
  exact exists_exceptionalSplit he cy sy ny W (balanced_of_layerExact h hv ex)

/-- 直接使用给定镜像图表中的 G。 -/
theorem exceptionalSplit_of_chart (hv : U11.SignFun v)
    (ex : U25.LayerExact F X p u cols k W v)
    (chart : U12.MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G) :
    let e := U11.half F p u cols v
    ∃ RW LW, ExceptionalSplit F e (comp e (X 2)) G W RW LW := by
  rw [chart.root.sqrt]
  exact exceptionalSplit_of_layerExact hX h hv ex

theorem finite_support_side (hφ : StrictMono φ) (ht : U30.GridLimit F X p u cols φ ν)
    (hs : U30.supportSet ν ⊆ (W : Set ℝ)) (hv : U11.SignFun v)
    (ex : U25.LayerExact F X p u cols k W v)
    (chart : U12.MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G) :
    let e := U11.half F p u cols v
    ∃ RW LW, ExceptionalSplit F e (comp e (X 2)) G W RW LW ∧
      RW + LW = e ∧ Side X e ![RW, LW, 0] := by
  obtain ⟨R, L, b⟩ := exceptionalSplit_of_chart hX h hv ex chart
  have full := b.sum.trans (finite_support_spec_unit hX h hφ ht hs hv).1
  exact ⟨R, L, b, full, b.side full⟩

theorem rawSix_of_support_subset (hφ : StrictMono φ) (ht : U30.GridLimit F X p u cols φ ν)
    (hs : U30.supportSet ν ⊆ (W : Set ℝ)) : RawSix X := by
  have hξ := U30.gridSign_sign 0 (fun _ => true)
  obtain ⟨c, _, ex⟩ := U25.exists_layerExact hX h hξ (le_refl (U25.layerTestCount 0 W))
  have hv := U23.sphereSign_sign hξ c
  obtain ⟨w, G, chart⟩ := (U12.forVaryingHalf F hX h hv).1
  obtain ⟨R, L, _, _, side⟩ := finite_support_side hX h hφ ht hs hv ex chart
  exact ⟨_, _, w, ![R, L, 0], chart.chart, side⟩

theorem finite_support_rawSix (hφ : StrictMono φ) (ht : U30.GridLimit F X p u cols φ ν)
    (hs : (U30.supportSet ν).Finite) : RawSix X := by
  let W := (U30.finite_support ht.state hs).1.toFinset
  exact rawSix_of_support_subset hX h hφ ht (W := W) (by
    intro t st
    exact ((U30.finite_support ht.state hs).1.mem_toFinset).mpr (Or.inl st))

end Layer

/-- §9.4. 中间的配对命题独立于网格和可变半角。 -/
theorem result (F : II1 M) :
    (∀ {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
      {z : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
      {φ : ℕ → ℕ} {ν : (ℝ → ℝ) → ℝ} {W : Finset ℝ} {v : ℝ → ℝ},
      SymInput F.tr X → U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u →
      StrictMono φ → U30.GridLimit F X p u cols φ ν →
      U30.supportSet ν ⊆ (W : Set ℝ) → U11.SignFun v →
      let e := U11.half F p u cols v
      let Y := comp e (X 2)
      Polynomial.aeval (U30.Z F X p u cols v) (pW W) = 0 ∧
        F.fcCorner e (F.modulus Y) (chi W) = e ∧ F.fcCorner e Y (chi (symW W)) = e) ∧
    (∀ {e Y : M}, Projection e → InCorner e Y → star Y = Y → ‖Y‖ ≤ 1 →
      ∀ W : Finset ℝ, Balanced F e Y W →
        ∃ RW LW, ExceptionalSplit F e Y (CFC.sqrt (e - Y * Y)) W RW LW) ∧
    (∀ {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
      {z : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
      {φ : ℕ → ℕ} {ν : (ℝ → ℝ) → ℝ},
      SymInput F.tr X → U11.VaryingHalf F (X 0) (X 1) J₀ p cols U z Alg u →
      StrictMono φ → U30.GridLimit F X p u cols φ ν → (U30.supportSet ν).Finite → RawSix X) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X J₀ p U u cols z Alg φ ν W v hX h hφ ht hs hv
    exact ⟨finite_support_poly_zero hX h hφ ht hs hv, finite_support_spec_unit hX h hφ ht hs hv⟩
  · intro e Y he cy sy ny W ht
    exact exists_exceptionalSplit he cy sy ny W ht
  · intro X J₀ p U u cols z Alg φ ν hX h hφ ht hs
    exact finite_support_rawSix hX h hφ ht hs

end
end Compression.Work.U31

