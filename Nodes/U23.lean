import Approved
import Nodes.U11
import Nodes.U12
import Nodes.U16
import Nodes.U22
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Compression Compression.Book Compression.Library MeasureTheory Filter
open scoped Topology
namespace Compression.Work.U23

noncomputable section
set_option autoImplicit false

variable {m q r : ℕ} {ξ v w : ℝ → ℝ} {z₀ : Fin (q + 1) → ℝ}

def sphereSign (ξ : ℝ → ℝ) (z : Fin (q + 1) → ℝ) : ℝ → ℝ :=
  U11.mulSign ξ (U11.polySign (U22.polyOfCoeff z))

theorem sphereSign_sign (hξ : U11.SignFun ξ) (z : Fin (q + 1) → ℝ) :
    U11.SignFun (sphereSign ξ z) := U11.mul_poly_sign hξ _

theorem sphereSign_antipodal_ae (ξ : ℝ → ℝ) (hz : z₀ ∈ coordSphere q) :
    volume (U11.diffSet (sphereSign ξ (-z₀)) (-sphereSign ξ z₀)) = 0 := by
  rw [sphereSign, U22.polyOfCoeff_neg]
  exact U11.mul_poly_ae_neg ξ (U22.polyOfCoeff_ne_zero hz)

private theorem eventually_same (ξ : ℝ → ℝ) {t : ℝ} (ht : ¬(U22.polyOfCoeff z₀).IsRoot t) :
    ∀ᶠ z in 𝓝 z₀, sphereSign ξ z t = sphereSign ξ z₀ t := by
  have hc : Continuous (fun z : Fin (q + 1) → ℝ => (U22.polyOfCoeff z).eval t) :=
    (U22.continuous_polyOfCoeff_eval q).comp (continuous_id.prodMk continuous_const)
  rcases lt_or_gt_of_ne (show (U22.polyOfCoeff z₀).eval t ≠ 0 from ht) with hn | hp
  · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hn)] with z h
    simp only [sphereSign, U11.mulSign, U11.polySign, if_neg (not_le.mpr hn),
      if_neg (not_le.mpr (show (U22.polyOfCoeff z).eval t < 0 from h))]
  · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with z h
    simp only [sphereSign, U11.mulSign, U11.polySign, if_pos hp.le,
      if_pos (show 0 < (U22.polyOfCoeff z).eval t from h).le]

theorem tendsto_diffSet_sphereSign (hξ : U11.SignFun ξ) (hz : z₀ ∈ coordSphere q) :
    Tendsto (fun z => (volume (U11.diffSet (sphereSign ξ z) (sphereSign ξ z₀))).toReal)
      (𝓝 z₀) (𝓝 0) := by
  let D := fun z : Fin (q + 1) → ℝ => U11.diffSet (sphereSign ξ z) (sphereSign ξ z₀)
  have hm (z) : MeasurableSet (D z) :=
    U11.measurable_diffSet (sphereSign_sign hξ z) (sphereSign_sign hξ z₀)
  let bound := (Set.Ioc (0 : ℝ) 1).indicator (1 : ℝ → ℝ)
  have hi : Integrable bound volume := by
    exact (integrableOn_const.mpr (Or.inr measure_Ioc_lt_top)).integrable_indicator measurableSet_Ioc
  have he (z) : ∫ t, (D z).indicator (1 : ℝ → ℝ) t = (volume (D z)).toReal :=
    integral_indicator_one (hm z)
  change Tendsto (fun z => (volume (D z)).toReal) _ _
  simp_rw [← he]
  rw [← integral_zero ℝ ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence bound
    (.of_forall fun z => (measurable_const.indicator (hm z)).aestronglyMeasurable)
    (.of_forall fun z => .of_forall fun t => ?_) hi ?_
  · by_cases hd : t ∈ D z
    · simp [bound, hd, show t ∈ Set.Ioc (0 : ℝ) 1 from hd.1]
    · rw [Set.indicator_of_not_mem hd, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  · have hnull := (Polynomial.finite_setOf_isRoot (U22.polyOfCoeff_ne_zero hz)).measure_zero volume
    filter_upwards [compl_mem_ae_iff.mpr hnull] with t ht
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_same ξ (z₀ := z₀) (t := t) ht] with z heq
    exact (Set.indicator_of_not_mem (show t ∉ D z from fun h => h.2 heq) _).symm

def NullInvariant (test : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ v w, U11.SignFun v → U11.SignFun w → volume (U11.diffSet v w) = 0 → test v = test w

def SignOdd (test : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ v, U11.SignFun v → test (-v) = -test v

def SignContinuous (test : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ v, U11.SignFun v → ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ w, U11.SignFun w → (volume (U11.diffSet v w)).toReal < δ → |test v - test w| < ε

theorem balance_odd_tests (hm : m ≤ q) (hξ : U11.SignFun ξ) (g : Fin m → (ℝ → ℝ) → ℝ)
    (he : ∀ i, NullInvariant (g i)) (ho : ∀ i, SignOdd (g i))
    (hc : ∀ i, SignContinuous (g i)) :
    ∃ z ∈ coordSphere q, ∀ i, g i (sphereSign ξ z) = 0 := by
  let test := fun (z : Fin (q + 1) → ℝ) i => g i (sphereSign ξ z)
  have cont : ContinuousOn test (coordSphere q) := by
    apply continuousOn_pi.mpr
    intro i z hz
    apply ContinuousAt.continuousWithinAt
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ, hδ, close⟩ := hc i _ (sphereSign_sign hξ z) ε hε
    filter_upwards [(tendsto_diffSet_sphereSign hξ hz).eventually (gt_mem_nhds hδ)] with y hy
    rw [dist_comm, Real.dist_eq]
    apply close _ (sphereSign_sign hξ y)
    rwa [show U11.diffSet (sphereSign ξ z) (sphereSign ξ y) =
      U11.diffSet (sphereSign ξ y) (sphereSign ξ z) by ext t; simp [U11.diffSet, ne_comm]]
  have odd (z) (hz : z ∈ coordSphere q) : test (-z) = -test z := by
    funext i
    exact (he i _ _ (sphereSign_sign hξ _) (sphereSign_sign hξ z).neg
      (sphereSign_antipodal_ae ξ hz)).trans (ho i _ (sphereSign_sign hξ z))
  obtain ⟨z, hz, zero⟩ := U22.odd_zero_le hm test cont odd
  exact ⟨z, hz, fun i => congrFun zero i⟩

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {Y K p d : M} {S T : Set ℝ} {t : ℝ}

omit [WStarAlgebra M] in
private theorem validChi (Y : M) (hs : MeasurableSet S) : ValidBorel Y (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun _ _ => ?_⟩
  unfold chi
  split <;> simp

private def shift (t s : ℝ) : ℂ := (s : ℂ) + -(t : ℂ)

omit [WStarAlgebra M] in
private theorem validShift (Y : M) (t : ℝ) : ValidBorel Y (shift t) := by
  refine ⟨Complex.measurable_ofReal.add measurable_const, ‖Y‖ + |t|, fun s hs => ?_⟩
  exact (norm_add_le _ _).trans (add_le_add (by simpa using hs) (by simp))

omit [WStarAlgebra M] in
private theorem validProd {f g : ℝ → ℂ} (hf : ValidBorel Y f) (hg : ValidBorel Y g) :
    ValidBorel Y (fun s => f s * g s) := by
  obtain ⟨a, ha⟩ := hf.2
  obtain ⟨b, hb⟩ := hg.2
  refine ⟨hf.1.mul hg.1, a*b, fun s hs => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha s hs) (hb s hs) (norm_nonneg _) ((norm_nonneg _).trans (ha s hs))

private theorem val_shift (hy : star Y = Y) (t : ℝ) :
    F.borel.val Y (shift t) = Y - t • (1 : M) := by
  have hc : ValidBorel Y (fun s => (s : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖Y‖, fun s hs => by simpa using hs⟩
  have ht : ValidBorel Y (fun _ => -(t : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  unfold shift
  rw [F.borel.sum hy hc ht, F.borel.coord hy, F.borel.scalar hy, neg_smul,
    Complex.coe_smul, sub_eq_add_neg]

private theorem scalar_cut_zero (hs : MeasurableSet S) (ht : t ∉ S) :
    F.spectral (t • (1 : M)) S = 0 := by
  let Z := t • (1 : M)
  have hz : star Z = Z := by simp [Z, star_smul]
  have hv := validShift Z t
  obtain ⟨hi, he⟩ := F.borel.trace hz (validProd hv hv)
  rw [F.borel.prod hz hv hv, val_shift F hz, show Z - t • (1 : M) = 0 from sub_self _,
    zero_mul, map_zero] at he
  have hr : (fun s => RCLike.re (shift t s * shift t s)) = fun s => (s - t)^2 := by
    funext s
    change (shift t s * shift t s).re = _
    simp [shift, pow_two, sub_eq_add_neg]
  have hi' := hi.re
  have he' := integral_re hi
  rw [hr] at hi'
  rw [hr, ← he, map_zero] at he'
  have ha := (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg (s - t)) hi').mp he'
  have hzero : F.borel.μ Z S = 0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [ha] with s hs'
    have hst : s = t := sub_eq_zero.mp (sq_eq_zero_iff.mp hs')
    exact hst.symm ▸ ht
  apply F.proj_zero (F.spectral_proj hz hs)
  rw [F.spectral_mass hz hs, measureReal_def, hzero, ENNReal.toReal_zero]

private theorem strict_cut_zero (hy : star Y = Y) (hs : MeasurableSet S) (ht : t ∉ S)
    (hk : F.spectral Y S * K = K) (he : (Y - t • (1 : M)) * K = 0) : K = 0 := by
  have hscalar : star (t • (1 : M)) = t • (1 : M) := by simp [star_smul]
  have hmul : Y * K = K * (t • (1 : M)) := by
    rw [sub_mul, smul_mul_assoc, one_mul] at he
    rw [mul_smul_comm, mul_one, sub_eq_zero.mp he]
  have hinter : F.spectral Y S * K = K * F.spectral (t • (1 : M)) S :=
    F.borel.intertwine hy hscalar hmul (validChi Y hs) (validChi _ hs)
  rwa [hk, scalar_cut_zero F hs ht, mul_zero] at hinter

private theorem shifted_pos (hy : star Y = Y) (hs : MeasurableSet S) (h : S ⊆ Set.Ici t) :
    Compression.Library.Pos ((Y - t • (1 : M)) * F.spectral Y S) := by
  have hv := validShift Y t
  have hi := validChi Y hs
  have hp := F.borel.pos hy (validProd hv hi) (by
    intro s _
    by_cases hm : s ∈ S
    · have hle : t ≤ s := h hm
      simp [chi, hm, shift, ← sub_eq_add_neg, hle]
    · simp [chi, hm])
  rw [F.borel.prod hy hv hi, val_shift F hy] at hp
  exact hp

private theorem shifted_neg (hy : star Y = Y) (hs : MeasurableSet S) (h : S ⊆ Set.Iic t) :
    Compression.Library.Pos (-((Y - t • (1 : M)) * F.spectral Y S)) := by
  have hv := validShift Y t
  have hi := validChi Y hs
  have hn : ValidBorel Y (fun _ => (-1 : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  have hp := F.borel.pos hy (validProd hn (validProd hv hi)) (by
    intro s _
    by_cases hm : s ∈ S
    · have hle : s ≤ t := h hm
      simp [chi, hm, shift, ← sub_eq_add_neg, hle]
    · simp [chi, hm])
  rw [F.borel.prod hy hn (validProd hv hi), F.borel.prod hy hv hi, val_shift F hy,
    F.borel.scalar hy, neg_one_smul, neg_mul, one_mul] at hp
  exact hp

include F in
private theorem pos_cancel {A B : M} (ha : Compression.Library.Pos A)
    (hb : Compression.Library.Pos B) (he : A * K = -(B * K)) : A * K = 0 := by
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  have htrace : F.n2sq (c * K) = -F.n2sq (d * K) := by
    unfold II1.n2sq
    rw [star_mul, star_mul, mul_assoc, mul_assoc (star K) (star d),
      ← mul_assoc (star c), ← mul_assoc (star d), he, mul_neg, map_neg]
  have hc : c * K = 0 := by
    apply F.faithful
    change F.n2sq (c * K) = 0
    linarith only [htrace, F.n2sq_nonneg (c * K), F.n2sq_nonneg (d * K)]
  rw [mul_assoc, hc, mul_zero]

private theorem cut_orth (hy : star Y = Y) (hs : MeasurableSet S) (ht : MeasurableSet T)
    (hout : t ∉ S) (dir : (S ⊆ Set.Ici t ∧ T ⊆ Set.Ici (-t)) ∨
      (S ⊆ Set.Iic t ∧ T ⊆ Set.Iic (-t))) : F.spectral Y S * F.spectral (-Y) T = 0 := by
  have hn : star (-Y) = -Y := by rw [star_neg, hy]
  let P := F.spectral Y S
  let Q := F.spectral (-Y) T
  have comm : P * Q = Q * P := F.fc_commute hy (by
    exact (F.fc_commute hn (by rw [neg_mul, mul_neg]) (validChi _ ht)).symm) (validChi _ hs)
  have hp : P * (P * Q) = P * Q := by rw [← mul_assoc, show P * P = P from (F.spectral_proj hy hs).sq]
  have hq : Q * (P * Q) = P * Q := by rw [← mul_assoc, ← comm, mul_assoc,
    show Q * Q = Q from (F.spectral_proj hn ht).sq]
  have he : (Y - t • (1 : M)) * P * (P * Q) = -((-Y - (-t) • (1 : M)) * Q * (P * Q)) := by
    rw [mul_assoc, hp, mul_assoc _ Q, hq, neg_smul, ← neg_sub', neg_mul, neg_neg]
  apply strict_cut_zero F hy hs hout hp
  rcases dir with ⟨a, b⟩ | ⟨a, b⟩
  · have hz := pos_cancel F (shifted_pos F hy hs a) (shifted_pos F hn ht b) he
    rwa [mul_assoc, hp] at hz
  · have hz := pos_cancel F (shifted_neg F hy hs a) (shifted_neg F hn ht b)
      (K := P * Q) (by rw [neg_mul, neg_mul, he])
    rwa [neg_mul, neg_eq_zero, mul_assoc, hp] at hz

private theorem spectral_compl (hy : star Y = Y) (hs : MeasurableSet S) :
    F.spectral Y Sᶜ = 1 - F.spectral Y S := by
  apply eq_sub_of_add_eq
  have he : (fun s => chi Sᶜ s + chi S s) = fun _ => (1 : ℂ) := by
    funext s
    by_cases hm : s ∈ S <;> simp [chi, hm]
  unfold II1.spectral II1.fc
  rw [← F.borel.sum hy (validChi Y hs.compl) (validChi Y hs), he, F.borel.scalar hy, one_smul]

theorem spectral_neg_Ioi (hy : star Y = Y) (t : ℝ) :
    F.spectral (-Y) (Set.Ioi t) = F.spectral Y (Set.Iio (-t)) := by
  have hn : star (-Y) = -Y := by rw [star_neg, hy]
  have left := cut_orth F hn (S := Set.Ioi t) (T := (Set.Iio (-t))ᶜ)
    measurableSet_Ioi measurableSet_Iio.compl (t := t) (by simp)
    (.inl ⟨Set.Ioi_subset_Ici_self, by simp⟩)
  have right := cut_orth F hy (S := Set.Iio (-t)) (T := (Set.Ioi t)ᶜ)
    measurableSet_Iio measurableSet_Ioi.compl (t := -t) (by simp)
    (.inr ⟨Set.Iio_subset_Iic_self, by simp⟩)
  rw [neg_neg, spectral_compl F hy measurableSet_Iio, mul_sub, mul_one, sub_eq_zero] at left
  rw [spectral_compl F hn measurableSet_Ioi, mul_sub, mul_one, sub_eq_zero] at right
  apply left.trans
  simpa only [star_mul, (F.spectral_proj hn measurableSet_Ioi).sa,
    (F.spectral_proj hy measurableSet_Iio).sa] using congrArg star right.symm

theorem spectral_neg_Iio (hy : star Y = Y) (t : ℝ) :
    F.spectral (-Y) (Set.Iio t) = F.spectral Y (Set.Ioi (-t)) := by
  simpa only [neg_neg] using (spectral_neg_Ioi F (show star (-Y) = -Y by rw [star_neg, hy]) (-t)).symm

theorem spectral_neg_Iic (hy : star Y = Y) (t : ℝ) :
    F.spectral (-Y) (Set.Iic t) = F.spectral Y (Set.Ici (-t)) := by
  rw [← Set.compl_Ioi, ← Set.compl_Iio, spectral_compl F (by rw [star_neg, hy]) measurableSet_Ioi,
    spectral_compl F hy measurableSet_Iio, spectral_neg_Ioi F hy]

theorem spectral_neg_Ici (hy : star Y = Y) (t : ℝ) :
    F.spectral (-Y) (Set.Ici t) = F.spectral Y (Set.Iic (-t)) := by
  simpa only [neg_neg] using (spectral_neg_Iic F (show star (-Y) = -Y by rw [star_neg, hy]) (-t)).symm

theorem spectralMeasure_neg (hy : star Y = Y) :
    F.borel.μ (-Y) = (F.borel.μ Y).map Neg.neg := by
  have hn : star (-Y) = -Y := by rw [star_neg, hy]
  letI := F.borel.prob hn
  letI := F.borel.prob hy
  apply Measure.ext_of_Iic
  intro t
  have pre : Neg.neg ⁻¹' Set.Iic t = Set.Ici (-t) := by
    ext s
    change -s ≤ t ↔ -t ≤ s
    exact neg_le
  rw [Measure.map_apply measurable_neg measurableSet_Iic, pre]
  apply (ENNReal.toReal_eq_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa only [F.spectral_mass hn measurableSet_Iic, F.spectral_mass hy measurableSet_Ici,
    measureReal_def] using congrArg F.tr (spectral_neg_Iic F hy t)

theorem tr_fcCorner_neg (hp : Projection p) (hc : InCorner p Y) (hy : star Y = Y)
    (hs : MeasurableSet S) :
    F.tr (F.fcCorner p (-Y) (chi S)) = F.tr (F.fcCorner p Y (chi (Neg.neg ⁻¹' S))) := by
  have hn : star (-Y) = -Y := by rw [star_neg, hy]
  have cn : InCorner p (-Y) := by simp [InCorner, hc.1, hc.2]
  have ht := hs.preimage (measurable_neg : Measurable (Neg.neg : ℝ → ℝ))
  have he : F.tr (F.spectral (-Y) S) = F.tr (F.spectral Y (Neg.neg ⁻¹' S)) := by
    rw [F.spectral_mass hn hs, F.spectral_mass hy ht, spectralMeasure_neg F hy,
      measureReal_def, measureReal_def, Measure.map_apply measurable_neg hs]
  have hz : (0 : ℝ) ∈ Neg.neg ⁻¹' S ↔ (0 : ℝ) ∈ S := by
    change -(0 : ℝ) ∈ S ↔ _
    rw [neg_zero]
  rw [II1.spectral, II1.spectral, F.fc_corner hp cn hn (validChi _ hs),
    F.fc_corner hp hc hy (validChi _ ht), map_add, map_add,
    show chi (Neg.neg ⁻¹' S) 0 = chi S 0 by
      unfold chi
      split <;> split <;> first | rfl | tauto,
    add_left_inj] at he
  exact he

theorem intervalMass_equiv {q w : M} (hw : EquivBy q p w) (hc : InCorner q d)
    (hd : star d = d) (mirror : w * d * star w = -Y) (hs : MeasurableSet S) :
    U16.intervalMass F q d S = U16.intervalMass F p Y (Neg.neg ⁻¹' S) := by
  have hp : Projection p := by
    refine ⟨?_, by rw [← hw.final, star_mul, star_star]⟩
    calc p * p = p * (w * star w) := by rw [hw.final]
         _ = p := by rw [← mul_assoc, hw.onDst, hw.final]
  have hq : Projection q := by
    refine ⟨?_, by rw [← hw.initial, star_mul, star_star]⟩
    calc q * q = (star w * w) * q := by rw [hw.initial]
         _ = q := by rw [mul_assoc, hw.onSrc, hw.initial]
  have hn : star (-Y) = -Y := by rw [← mirror, star_mul, star_star, star_mul, hd, mul_assoc]
  have hy : star Y = Y := by simpa only [star_neg, neg_inj] using hn
  have cy : InCorner p Y := by
    have hl : p * (-Y) = -Y := by rw [← mirror, ← mul_assoc, ← mul_assoc, hw.onDst]
    rw [mul_neg, neg_inj] at hl
    exact ⟨hl, by simpa only [star_mul, hy, hp.sa] using congrArg star hl⟩
  have inter : -Y * w = w * d := by rw [← mirror, mul_assoc, hw.initial, mul_assoc, hc.2]
  have cut : F.fc (-Y) (chi S) * w = w * F.fc d (chi S) :=
    F.borel.intertwine hn hd inter (validChi _ hs) (validChi _ hs)
  have reduce {a : M} (ha : Projection a) (b : M) : F.tr (comp a b) = F.tr (b * a) := by
    rw [comp, mul_assoc, F.traceFacts.cyclic a, mul_assoc, ha.sq]
  unfold U16.intervalMass
  rw [← tr_fcCorner_neg F hp cy hy hs, II1.fcCorner, II1.fcCorner, reduce hq, reduce hp,
    ← hw.initial, ← hw.final, ← mul_assoc _ w, cut, mul_assoc w, F.traceFacts.cyclic w, mul_assoc]

variable {X : Fin 3 → M} {J₀ U u : M} {cols : Fin 2 → M} {flag : Scale F p U}
  {Alg : NonUnitalStarSubalgebra ℂ M}

def posMass (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  let e := U11.half F p u cols v
  U16.cornerIntervalMass F e (comp e (X 2)) S

def negMass (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  posMass F X p u cols v (Neg.neg ⁻¹' S)

def upperTailPos (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ)
    (I : Set ℝ) (x : ℝ) : ℝ := posMass F X p u cols v (I ∩ Set.Ioi x)

def upperTailNeg (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ)
    (I : Set ℝ) (x : ℝ) : ℝ := negMass F X p u cols v (I ∩ Set.Ioi x)

def massDiff (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) (S : Set ℝ) : ℝ :=
  posMass F X p u cols v S - negMass F X p u cols v S

omit [WStarAlgebra M] in
private theorem comp_sa {C : M} (hp : Projection p) (hc : star C = C) :
    star (comp p C) = comp p C := by rw [comp, star_mul, star_mul, hp.sa, hc, mul_assoc]

inductive ElemSet : Set ℝ → Prop
  | Ioo (a b : ℝ) : ElemSet (Set.Ioo a b)
  | Ioc (a b : ℝ) : ElemSet (Set.Ioc a b)
  | Ico (a b : ℝ) : ElemSet (Set.Ico a b)
  | Icc (a b : ℝ) : ElemSet (Set.Icc a b)
  | singleton (a : ℝ) : ElemSet {a}

theorem ElemSet.measurable (hs : ElemSet S) : MeasurableSet S := by
  cases hs with
  | Ioo => exact measurableSet_Ioo
  | Ioc => exact measurableSet_Ioc
  | Ico => exact measurableSet_Ico
  | Icc => exact measurableSet_Icc
  | singleton => exact measurableSet_singleton _

def DisjointElemUnion (r : ℕ) (S : Set ℝ) : Prop :=
  ∃ E : Fin r → Set ℝ, (∀ i, ElemSet (E i)) ∧
    Pairwise (fun i j => Disjoint (E i) (E j)) ∧ S = ⋃ i, E i

theorem ElemSet.one (hs : ElemSet S) : DisjointElemUnion 1 S :=
  ⟨fun _ => S, fun _ => hs, fun _ _ hne => (hne (Subsingleton.elim _ _)).elim, by ext; simp⟩

theorem DisjointElemUnion.measurable (hs : DisjointElemUnion r S) : MeasurableSet S := by
  obtain ⟨E, he, _, rfl⟩ := hs
  exact MeasurableSet.iUnion fun i => (he i).measurable

theorem ElemSet.inter_Ioi (hs : ElemSet S) (x : ℝ) : ElemSet (S ∩ Set.Ioi x) := by
  cases hs with
  | Ioo a b =>
    rw [show Set.Ioo a b ∩ Set.Ioi x = Set.Ioo (max a x) b by
      ext s; simp [max_lt_iff, and_right_comm]]
    exact .Ioo _ _
  | Ioc a b =>
    rw [show Set.Ioc a b ∩ Set.Ioi x = Set.Ioc (max a x) b by
      ext s; simp [max_lt_iff, and_right_comm]]
    exact .Ioc _ _
  | Ico a b =>
    rcases lt_or_ge x a with h | h
    · rw [Set.inter_eq_left.mpr (show Set.Ico a b ⊆ Set.Ioi x from fun _ hs => h.trans_le hs.1)]
      exact .Ico _ _
    · rw [show Set.Ico a b ∩ Set.Ioi x = Set.Ioo x b by
        ext s; exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨h.trans k.1.le, k.2⟩, k.1⟩⟩]
      exact .Ioo _ _
  | Icc a b =>
    rcases lt_or_ge x a with h | h
    · rw [Set.inter_eq_left.mpr (show Set.Icc a b ⊆ Set.Ioi x from fun _ hs => h.trans_le hs.1)]
      exact .Icc _ _
    · rw [show Set.Icc a b ∩ Set.Ioi x = Set.Ioc x b by
        ext s; exact ⟨fun k => ⟨k.2, k.1.2⟩, fun k => ⟨⟨h.trans k.1.le, k.2⟩, k.1⟩⟩]
      exact .Ioc _ _
  | singleton a =>
    by_cases h : x < a
    · rw [Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr (show a ∈ Set.Ioi x from h))]
      exact .singleton _
    · rw [show {a} ∩ Set.Ioi x = ∅ by ext s; simp; aesop, ← Set.Ioo_self a]
      exact .Ioo _ _

theorem DisjointElemUnion.inter_Ioi (hs : DisjointElemUnion r S) (x : ℝ) :
    DisjointElemUnion r (S ∩ Set.Ioi x) := by
  obtain ⟨E, he, hd, rfl⟩ := hs
  exact ⟨fun i => E i ∩ Set.Ioi x, fun i => (he i).inter_Ioi x,
    fun _ _ hij => (hd hij).mono Set.inter_subset_left Set.inter_subset_left, Set.iUnion_inter _ _⟩

private theorem full_additive (hy : star Y = Y) {E : Fin r → Set ℝ}
    (he : ∀ i, ElemSet (E i)) (hd : Pairwise (fun i j => Disjoint (E i) (E j))) :
    U16.intervalMass F 1 Y (⋃ i, E i) = ∑ i, U16.intervalMass F 1 Y (E i) := by
  letI := F.borel.prob hy
  have eq (S : Set ℝ) (hs : MeasurableSet S) : U16.intervalMass F 1 Y S = (F.borel.μ Y).real S := by
    rw [U16.intervalMass, (U05.fc_one F Y (chi S)).1]
    exact F.spectral_mass hy hs
  rw [eq _ (MeasurableSet.iUnion fun i => (he i).measurable),
    measureReal_iUnion_fintype hd (fun i => (he i).measurable)]
  exact Finset.sum_congr rfl fun i _ => (eq _ (he i).measurable).symm

private theorem full_bound {Z : M} (hy : star Y = Y) (hz : star Z = Z) (hs : ElemSet S) :
    |U16.intervalMass F 1 Y S - U16.intervalMass F 1 Z S| ≤ 2 * F.rk (Y - Z) := by
  have bd := ((U16.result F).1 (h := 1) ⟨one_mul _, star_one _⟩ ⟨one_mul _, mul_one _⟩
    ⟨one_mul _, mul_one _⟩ hy hz).2.2.1
  cases hs with
  | Ioo => exact bd.1 _ _
  | Ioc => exact bd.2.1 _ _
  | Ico => exact bd.2.2.1 _ _
  | Icc => exact bd.2.2.2.1 _ _
  | singleton => exact bd.2.2.2.2 _

private theorem full_union_bound {Z : M} (hy : star Y = Y) (hz : star Z = Z)
    (hs : DisjointElemUnion r S) :
    |U16.intervalMass F 1 Y S - U16.intervalMass F 1 Z S| ≤ r * (2 * F.rk (Y - Z)) := by
  obtain ⟨E, he, hd, rfl⟩ := hs
  rw [full_additive F hy he hd, full_additive F hz he hd, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin r, 2 * F.rk (Y - Z) := Finset.sum_le_sum fun i _ => full_bound F hy hz (he i)
    _ = _ := by simp

variable {F} (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)
include h

theorem massDiff_ae_eq (hv : U11.SignFun v) (hw : U11.SignFun w)
    (he : volume (U11.diffSet v w) = 0) (S : Set ℝ) :
    massDiff F X p u cols v S = massDiff F X p u cols w S := by
  simp only [massDiff, negMass, posMass, (h.congr hv hw he).2.2.1]

include hX

theorem posMass_neg_eq_negMass (hv : U11.SignFun v) (hs : MeasurableSet S) :
    posMass F X p u cols (-v) S = negMass F X p u cols v S := by
  obtain ⟨unit, root, chart⟩ := (U12.forVaryingHalf F hX h hv).1
  have hd := chart.chart.rp
  have eq := intervalMass_equiv F chart.equiv ((U05.corner_iff hd).mpr ⟨X 2, rfl⟩)
    (comp_sa hd (hX 2).1) chart.mirror hs
  simp only [negMass, posMass, U16.cornerIntervalMass, F.cornerTr_apply,
    (h.atSign hv.neg).tr, (h.atSign hv).tr]
  rw [(h.atSign hv).swap]
  exact congrArg (fun a : ℝ => a / (1/2)) eq

theorem negMass_neg_eq_posMass (hv : U11.SignFun v) (hs : MeasurableSet S) :
    negMass F X p u cols (-v) S = posMass F X p u cols v S := by
  simpa only [neg_neg] using (posMass_neg_eq_negMass hX h hv.neg hs).symm

theorem massDiff_neg (hv : U11.SignFun v) (hs : MeasurableSet S) :
    massDiff F X p u cols (-v) S = -massDiff F X p u cols v S := by
  rw [massDiff, massDiff, posMass_neg_eq_negMass hX h hv hs, negMass_neg_eq_posMass hX h hv hs,
    neg_sub]

theorem posMass_lipschitz (hv : U11.SignFun v) (hw : U11.SignFun w) (hs : DisjointElemUnion r S) :
    |posMass F X p u cols v S - posMass F X p u cols w S| ≤
      8 * r * (volume (U11.diffSet v w)).toReal := by
  have left := h.atSign hv
  have right := h.atSign hw
  have sy := comp_sa left.proj (hX 2).1
  have sz := comp_sa right.proj (hX 2).1
  have sub := U16.intervalMass_sub_eq_full F left.proj right.proj (left.tr.trans right.tr.symm)
    ((U05.corner_iff left.proj).mpr ⟨X 2, rfl⟩) ((U05.corner_iff right.proj).mpr ⟨X 2, rfl⟩)
    sy sz hs.measurable
  have rank := U16.rk_comp_sub_le F (U11.half F p u cols v) (U11.half F p u cols w) (X 2)
  rw [U11.rk_half_sub h.base h.coord hv hw] at rank
  have bd := (full_union_bound F sy sz hs).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left rank (by norm_num : (0:ℝ) ≤ 2))
      (Nat.cast_nonneg r))
  simp only [posMass, U16.cornerIntervalMass, U05.half_trace F left.tr, U05.half_trace F right.tr]
  rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  unfold U16.intervalMass at sub
  rw [sub]
  unfold U16.intervalMass at bd
  linarith only [bd]

theorem negMass_lipschitz (hv : U11.SignFun v) (hw : U11.SignFun w) (hs : DisjointElemUnion r S) :
    |negMass F X p u cols v S - negMass F X p u cols w S| ≤
      8 * r * (volume (U11.diffSet v w)).toReal := by
  rw [← posMass_neg_eq_negMass hX h hv hs.measurable, ← posMass_neg_eq_negMass hX h hw hs.measurable]
  simpa only [show U11.diffSet (-v) (-w) = U11.diffSet v w by ext; simp [U11.diffSet]] using
    posMass_lipschitz hX h hv.neg hw.neg hs

theorem massDiff_lipschitz (hv : U11.SignFun v) (hw : U11.SignFun w) (hs : DisjointElemUnion r S) :
    |massDiff F X p u cols v S - massDiff F X p u cols w S| ≤
      16 * r * (volume (U11.diffSet v w)).toReal := by
  rw [massDiff, massDiff, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (posMass_lipschitz hX h hv hw hs)
    (negMass_lipschitz hX h hv hw hs)).trans ?_)
  exact le_of_eq (by ring)

theorem elem_lipschitz (hv : U11.SignFun v) (hw : U11.SignFun w) (hs : ElemSet S) :
    let α := (volume (U11.diffSet v w)).toReal
    |posMass F X p u cols v S - posMass F X p u cols w S| ≤ 8 * α ∧
    |negMass F X p u cols v S - negMass F X p u cols w S| ≤ 8 * α ∧
    |massDiff F X p u cols v S - massDiff F X p u cols w S| ≤ 16 * α := by
  simpa using And.intro (posMass_lipschitz hX h hv hw hs.one)
    (And.intro (negMass_lipschitz hX h hv hw hs.one) (massDiff_lipschitz hX h hv hw hs.one))

theorem upperTail_lipschitz (hv : U11.SignFun v) (hw : U11.SignFun w)
    (hs : DisjointElemUnion r S) (x : ℝ) :
    let bound := 8 * r * (volume (U11.diffSet v w)).toReal
    |upperTailPos F X p u cols v S x - upperTailPos F X p u cols w S x| ≤ bound ∧
    |upperTailNeg F X p u cols v S x - upperTailNeg F X p u cols w S x| ≤ bound :=
  ⟨posMass_lipschitz hX h hv hw (hs.inter_Ioi x), negMass_lipschitz hX h hv hw (hs.inter_Ioi x)⟩

theorem massDiff_continuous (hs : DisjointElemUnion r S) :
    SignContinuous (fun v => massDiff F X p u cols v S) := by
  intro v hv ε hε
  have hp : 0 < 16 * (r : ℝ) + 1 := by positivity
  refine ⟨ε / (16 * r + 1), div_pos hε hp, ?_⟩
  intro w hw hwδ
  refine (massDiff_lipschitz hX h hv hw hs).trans_lt ?_
  have hδ := (lt_div_iff₀ hp).mp hwδ
  linarith only [hδ, ENNReal.toReal_nonneg (a := volume (U11.diffSet v w))]

theorem balance_massDiff (hm : m ≤ q) (hξ : U11.SignFun ξ) (I : Fin m → Set ℝ)
    (hi : ∀ i, ∃ r, DisjointElemUnion r (I i)) :
    ∃ z ∈ coordSphere q, ∀ i, posMass F X p u cols (sphereSign ξ z) (I i) =
      negMass F X p u cols (sphereSign ξ z) (I i) := by
  obtain ⟨z, hz, zero⟩ := balance_odd_tests hm hξ (fun i v => massDiff F X p u cols v (I i))
    (fun i _ _ hv hw he => massDiff_ae_eq h hv hw he (I i))
    (fun i _ hv => massDiff_neg hX h hv (hi i).choose_spec.measurable)
    (fun i => massDiff_continuous hX h (hi i).choose_spec)
  exact ⟨z, hz, fun i => sub_eq_zero.mp (zero i)⟩

theorem balance_singleton (hm : m ≤ q) (hξ : U11.SignFun ξ) (a : Fin m → ℝ) :
    ∃ z ∈ coordSphere q, ∀ i,
      let e := U11.half F p u cols (sphereSign ξ z)
      let Y := comp e (X 2)
      F.tr (F.fcCorner e Y (chi {a i})) = F.tr (F.fcCorner e Y (chi {-a i})) := by
  obtain ⟨z, hz, eq⟩ := balance_massDiff hX h hm hξ (fun i => {a i})
    (fun i => ⟨1, (ElemSet.singleton (a i)).one⟩)
  refine ⟨z, hz, fun i => ?_⟩
  have pre : Neg.neg ⁻¹' {a i} = ({-a i} : Set ℝ) := by
    ext s
    change -s = a i ↔ s = -a i
    exact neg_eq_iff_eq_neg
  have he := eq i
  simp only [negMass, posMass, pre, U16.cornerIntervalMass,
    U05.half_trace F (h.atSign (sphereSign_sign hξ z)).tr] at he
  exact mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) he

theorem result (hm : m ≤ q) (hξ : U11.SignFun ξ) :
    (∀ z : Fin (q + 1) → ℝ, U11.SignFun (sphereSign ξ z)) ∧
    (∀ z₀ ∈ coordSphere q,
      volume (U11.diffSet (sphereSign ξ (-z₀)) (-sphereSign ξ z₀)) = 0 ∧
      Tendsto (fun z => (volume (U11.diffSet (sphereSign ξ z) (sphereSign ξ z₀))).toReal)
        (𝓝 z₀) (𝓝 0)) ∧
    (∀ g : Fin m → (ℝ → ℝ) → ℝ, (∀ i, NullInvariant (g i)) → (∀ i, SignOdd (g i)) →
      (∀ i, SignContinuous (g i)) → ∃ z ∈ coordSphere q, ∀ i, g i (sphereSign ξ z) = 0) ∧
    (∀ v, U11.SignFun v → ∀ S, MeasurableSet S →
      posMass F X p u cols (-v) S = negMass F X p u cols v S ∧
      negMass F X p u cols (-v) S = posMass F X p u cols v S ∧
      massDiff F X p u cols (-v) S = -massDiff F X p u cols v S) ∧
    (∀ v w, U11.SignFun v → U11.SignFun w → ∀ r S, DisjointElemUnion r S →
      let α := (volume (U11.diffSet v w)).toReal
      |posMass F X p u cols v S - posMass F X p u cols w S| ≤ 8 * r * α ∧
      |negMass F X p u cols v S - negMass F X p u cols w S| ≤ 8 * r * α ∧
      |massDiff F X p u cols v S - massDiff F X p u cols w S| ≤ 16 * r * α) ∧
    (∀ I : Fin m → Set ℝ, (∀ i, ∃ r, DisjointElemUnion r (I i)) →
      ∃ z ∈ coordSphere q, ∀ i, posMass F X p u cols (sphereSign ξ z) (I i) =
        negMass F X p u cols (sphereSign ξ z) (I i)) ∧
    (∀ a : Fin m → ℝ, ∃ z ∈ coordSphere q, ∀ i,
      let e := U11.half F p u cols (sphereSign ξ z)
      let Y := comp e (X 2)
      F.tr (F.fcCorner e Y (chi {a i})) = F.tr (F.fcCorner e Y (chi {-a i}))) :=
  ⟨sphereSign_sign hξ, fun _ hz => ⟨sphereSign_antipodal_ae ξ hz, tendsto_diffSet_sphereSign hξ hz⟩,
    balance_odd_tests hm hξ, fun _ hv _ hs => ⟨posMass_neg_eq_negMass hX h hv hs,
      negMass_neg_eq_posMass hX h hv hs, massDiff_neg hX h hv hs⟩,
    fun _ _ hv hw _ _ hs => ⟨posMass_lipschitz hX h hv hw hs, negMass_lipschitz hX h hv hw hs,
      massDiff_lipschitz hX h hv hw hs⟩, balance_massDiff hX h hm hξ, balance_singleton hX h hm hξ⟩

end
end Compression.Work.U23
