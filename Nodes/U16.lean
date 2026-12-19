import Approved
import Nodes.U05
import Nodes.U06

open Compression Compression.Book Compression.Library MeasureTheory
namespace Compression.Work.U16

noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {h X Y K : M} {S T : Set ℝ} {t : ℝ}

def openTailProj (h X : M) (t : ℝ) : M := F.fcCorner h X (chi (Set.Ioi t))
def closedTailProj (h X : M) (t : ℝ) : M := F.fcCorner h X (chi (Set.Ici t))
def openTail (h X : M) (t : ℝ) : ℝ := F.tr (openTailProj F h X t)
def closedTail (h X : M) (t : ℝ) : ℝ := F.tr (closedTailProj F h X t)
def intervalMass (h X : M) (S : Set ℝ) : ℝ := F.tr (F.fcCorner h X (chi S))
def cornerOpenTail (h X : M) (t : ℝ) : ℝ := F.cornerTr h (openTailProj F h X t)
def cornerClosedTail (h X : M) (t : ℝ) : ℝ := F.cornerTr h (closedTailProj F h X t)
def cornerIntervalMass (h X : M) (S : Set ℝ) : ℝ := F.cornerTr h (F.fcCorner h X (chi S))
def cornerRk (h X : M) : ℝ := F.cornerTr h (F.ls X)

omit [WStarAlgebra M] in
private theorem validChi (X : M) (hS : MeasurableSet S) : ValidBorel X (chi S) := by
  classical
  refine ⟨Measurable.ite hS measurable_const measurable_const, 1, fun s _ => ?_⟩
  unfold chi
  split <;> simp

private theorem mass_add (hx : star X = X) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (h : M) {f : ℝ → ℂ} (he : (fun s => chi S s + chi T s) = f) :
    intervalMass F h X S + intervalMass F h X T = F.tr (F.fcCorner h X f) := by
  unfold intervalMass II1.fcCorner comp II1.fc
  rw [← he, F.borel.sum hx (validChi X hS) (validChi X hT), mul_add, add_mul, map_add]

private theorem mass_compl (hh : Projection h) (hx : star X = X) (hS : MeasurableSet S) :
    intervalMass F h X S + intervalMass F h X Sᶜ = F.tr h := by
  have he : (fun s => chi S s + chi Sᶜ s) = fun _ => (1 : ℂ) := by
    funext s
    by_cases hs : s ∈ S <;> simp [chi, hs]
  rw [mass_add F hx hS hS.compl h he, U05.fcCorner_const F hh hx, one_smul]

private def shift (t s : ℝ) : ℂ := (s : ℂ) + -(t : ℂ)

omit [WStarAlgebra M] in
private theorem validShift (X : M) (t : ℝ) : ValidBorel X (shift t) := by
  refine ⟨Complex.measurable_ofReal.add measurable_const, ‖X‖ + |t|, fun s hs => ?_⟩
  unfold shift
  exact (norm_add_le _ _).trans (add_le_add (by simpa using hs) (by simp))

private theorem val_shift (hx : star X = X) (t : ℝ) :
    F.borel.val X (shift t) = X - t • (1 : M) := by
  have hc : ValidBorel X (fun s => (s : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖X‖, fun s hs => by simpa using hs⟩
  have ht : ValidBorel X (fun _ => -(t : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  unfold shift
  rw [F.borel.sum hx hc ht, F.borel.coord hx, F.borel.scalar hx, neg_smul,
    Complex.coe_smul, sub_eq_add_neg]

omit [WStarAlgebra M] in
private theorem validProd {f g : ℝ → ℂ} (hf : ValidBorel X f) (hg : ValidBorel X g) :
    ValidBorel X (fun s => f s * g s) := by
  obtain ⟨r, hr⟩ := hf.2
  obtain ⟨u, hu⟩ := hg.2
  refine ⟨hf.1.mul hg.1, r * u, fun s hs => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hr s hs) (hu s hs) (norm_nonneg _) ((norm_nonneg _).trans (hr s hs))

private theorem scalar_cut_zero (hS : MeasurableSet S) (ht : t ∉ S) :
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
    filter_upwards [ha] with s hs
    have hst : s = t := sub_eq_zero.mp (sq_eq_zero_iff.mp hs)
    exact hst.symm ▸ ht
  apply F.proj_zero (F.spectral_proj hz hS)
  rw [F.spectral_mass hz hS, measureReal_def, hzero, ENNReal.toReal_zero]

private theorem shifted_pos (hx : star X = X) (hS : MeasurableSet S) (hs : S ⊆ Set.Ici t) :
    Compression.Library.Pos ((X - t • (1 : M)) * F.spectral X S) := by
  have hv := validShift X t
  have hi := validChi X hS
  have hp := F.borel.pos hx (validProd hv hi) (by
    intro s _
    by_cases hmem : s ∈ S
    · have hle : t ≤ s := hs hmem
      simp [chi, hmem, shift, ← sub_eq_add_neg, hle]
    · simp [chi, hmem])
  rw [F.borel.prod hx hv hi, val_shift F hx] at hp
  exact hp

private theorem shifted_neg (hy : star Y = Y) (hS : MeasurableSet S) (hs : S ⊆ Set.Iic t) :
    Compression.Library.Pos (-((Y - t • (1 : M)) * F.spectral Y S)) := by
  have hv := validShift Y t
  have hi := validChi Y hS
  have hn : ValidBorel Y (fun _ => (-1 : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  have hp := F.borel.pos hy (validProd hn (validProd hv hi)) (by
    intro s _
    by_cases hmem : s ∈ S
    · have hle : s ≤ t := hs hmem
      simp [chi, hmem, shift, ← sub_eq_add_neg, hle]
    · simp [chi, hmem])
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

private theorem spectral_fix (hh : Projection h) (cx : InCorner h X) (hx : star X = X)
    (hS : MeasurableSet S) (hk : Piece K (F.fcCorner h X (chi S))) : F.spectral X S * K = K := by
  have kh := hk.trans (U05.spectral_piece F hh cx hx hS)
  rw [II1.spectral, (U05.fc_extension F hh cx hx (validChi X hS)).2, add_mul,
    hk.left, smul_mul_assoc, sub_mul, one_mul, kh.left, sub_self, smul_zero, add_zero]

private theorem strict_cut_zero (hx : star X = X) (hS : MeasurableSet S) (ht : t ∉ S)
    (hk : F.spectral X S * K = K) (he : (X - t • (1 : M)) * K = 0) : K = 0 := by
  have hscalar : star (t • (1 : M)) = t • (1 : M) := by simp [star_smul]
  have hmul : X * K = K * (t • (1 : M)) := by
    rw [sub_mul, smul_mul_assoc, one_mul] at he
    rw [mul_smul_comm, mul_one, sub_eq_zero.mp he]
  have hinter : F.spectral X S * K = K * F.spectral (t • (1 : M)) S :=
    F.borel.intertwine hx hscalar hmul (validChi X hS) (validChi _ hS)
  rwa [hk, scalar_cut_zero F hS ht, mul_zero] at hinter

private theorem triple_zero (hx : star X = X) (hy : star Y = Y) (hS : MeasurableSet S)
    (above : S ⊆ Set.Ici t) (below : Sᶜ ⊆ Set.Iic t)
    (hp : F.spectral X S * K = K) (hq : F.spectral Y Sᶜ * K = K)
    (hn : (X - Y) * K = 0) : K = 0 := by
  have he : (X - t • (1 : M)) * K = (Y - t • (1 : M)) * K := by
    rw [sub_mul] at hn
    rw [sub_mul, sub_mul, sub_eq_zero.mp hn]
  have hz := pos_cancel F (shifted_pos F hx hS above) (shifted_neg F hy hS.compl below)
    (K := K) (by rw [neg_mul, neg_neg, mul_assoc, hp, mul_assoc, hq, he])
  rw [mul_assoc, hp] at hz
  by_cases ht : t ∈ S
  · exact strict_cut_zero F hy hS.compl (not_not.mpr ht) hq (he.symm.trans hz)
  · exact strict_cut_zero F hx hS ht hp hz

private theorem cut_sub_le (hh : Projection h) (cx : InCorner h X) (cy : InCorner h Y)
    (hx : star X = X) (hy : star Y = Y) (hS : MeasurableSet S)
    (above : S ⊆ Set.Ici t) (below : Sᶜ ⊆ Set.Iic t) :
    intervalMass F h X S - intervalMass F h Y S ≤ F.rk (X - Y) := by
  have hp := U05.spectral_piece F hh cx hx hS
  have hq := U05.spectral_piece F hh cy hy hS.compl
  obtain ⟨N, hn, hz, tn, _⟩ := U06.kernelIn F hh (X - Y)
  rw [sub_mul, cx.2, cy.2] at tn
  obtain ⟨D, dp, dq, _, _, td⟩ := U06.meet_in F hh hp hq
  obtain ⟨K, kd, kn, _, _, tk⟩ := U06.meet_in F hh (dp.trans hp) hn
  have hk := triple_zero F hx hy hS above below
    (spectral_fix F hh cx hx hS (kd.trans dp))
    (spectral_fix F hh cy hy hS.compl (kd.trans dq))
    (by rw [← kn.left, ← mul_assoc, hz, zero_mul])
  rw [hk, map_zero, tn] at tk
  have tc := mass_compl F hh hy hS
  unfold intervalMass at tc ⊢
  linarith only [tk, td, tc]

private theorem rk_swap (X Y : M) : F.rk (Y - X) ≤ F.rk (X - Y) := by
  simpa only [neg_mul, one_mul, neg_sub] using F.rk_mul_right (-1) (X - Y)

theorem openTail_sub_le (hh : Projection h) (cx : InCorner h X) (cy : InCorner h Y)
    (hx : star X = X) (hy : star Y = Y) (t : ℝ) :
    openTail F h X t - openTail F h Y t ≤ F.rk (X - Y) :=
  cut_sub_le F hh cx cy hx hy (S := Set.Ioi t) (t := t) measurableSet_Ioi
    Set.Ioi_subset_Ici_self (by simp)

theorem abs_openTail_sub_le (hh : Projection h) (cx : InCorner h X) (cy : InCorner h Y)
    (hx : star X = X) (hy : star Y = Y) (t : ℝ) :
    |openTail F h X t - openTail F h Y t| ≤ F.rk (X - Y) :=
  abs_sub_le_iff.mpr ⟨openTail_sub_le F hh cx cy hx hy t,
    (openTail_sub_le F hh cy cx hy hx t).trans (rk_swap F X Y)⟩

theorem closedTail_sub_le (hh : Projection h) (cx : InCorner h X) (cy : InCorner h Y)
    (hx : star X = X) (hy : star Y = Y) (t : ℝ) :
    closedTail F h X t - closedTail F h Y t ≤ F.rk (X - Y) :=
  cut_sub_le F hh cx cy hx hy (S := Set.Ici t) (t := t) measurableSet_Ici
    Set.Subset.rfl (by simp)

theorem abs_closedTail_sub_le (hh : Projection h) (cx : InCorner h X) (cy : InCorner h Y)
    (hx : star X = X) (hy : star Y = Y) (t : ℝ) :
    |closedTail F h X t - closedTail F h Y t| ≤ F.rk (X - Y) :=
  abs_sub_le_iff.mpr ⟨closedTail_sub_le F hh cx cy hx hy t,
    (closedTail_sub_le F hh cy cx hy hx t).trans (rk_swap F X Y)⟩

private theorem mass_diff (hx : star X = X) (hS : MeasurableSet S) (hT : MeasurableSet T)
    (hts : T ⊆ S) (h : M) :
    intervalMass F h X (S \ T) = intervalMass F h X S - intervalMass F h X T := by
  apply eq_sub_of_add_eq
  apply mass_add F hx (hS.diff hT) hT h
  funext s
  by_cases hs : s ∈ T
  · simp [chi, hs, hts hs]
  · by_cases hin : s ∈ S
    · have hd : s ∈ S \ T := ⟨hin, hs⟩
      simp [chi, hd, hin, hs]
    · have hd : s ∉ S \ T := fun hm => hin hm.1
      simp [chi, hd, hin, hs]

private theorem diff_bound (hx : star X = X) (hy : star Y = Y)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (nested : T ⊆ S ∨ S ⊆ T)
    (hs : |intervalMass F h X S - intervalMass F h Y S| ≤ F.rk (X - Y))
    (ht : |intervalMass F h X T - intervalMass F h Y T| ≤ F.rk (X - Y)) :
    |intervalMass F h X (S \ T) - intervalMass F h Y (S \ T)| ≤ 2 * F.rk (X - Y) := by
  rcases nested with hts | hst
  · rw [mass_diff F hx hS hT hts, mass_diff F hy hS hT hts, sub_sub_sub_comm, two_mul]
    exact (abs_sub _ _).trans (add_le_add hs ht)
  · have he : chi ∅ = fun _ => (0 : ℂ) := by funext s; simp [chi]
    rw [Set.diff_eq_empty.mpr hst]
    unfold intervalMass II1.fcCorner II1.fc
    rw [he, F.borel.scalar hx, F.borel.scalar hy, sub_self, abs_zero]
    exact mul_nonneg (by norm_num) (F.rk_nonneg _)

section SameCorner
variable (hh : Projection h) (cx : InCorner h X) (cy : InCorner h Y)
  (hx : star X = X) (hy : star Y = Y)
include hh cx cy hx hy

theorem abs_intervalMass_Ioo_sub_le (a b : ℝ) :
    |intervalMass F h X (Set.Ioo a b) - intervalMass F h Y (Set.Ioo a b)| ≤ 2 * F.rk (X - Y) := by
  rw [← Set.Ioi_diff_Ici]
  exact diff_bound F hx hy measurableSet_Ioi measurableSet_Ici
    ((lt_or_ge a b).imp Set.Ici_subset_Ioi.mpr Set.Ioi_subset_Ici)
    (abs_openTail_sub_le F hh cx cy hx hy a) (abs_closedTail_sub_le F hh cx cy hx hy b)

theorem abs_intervalMass_Ioc_sub_le (a b : ℝ) :
    |intervalMass F h X (Set.Ioc a b) - intervalMass F h Y (Set.Ioc a b)| ≤ 2 * F.rk (X - Y) := by
  rw [← Set.Ioi_diff_Ioi]
  exact diff_bound F hx hy measurableSet_Ioi measurableSet_Ioi
    ((le_total a b).imp Set.Ioi_subset_Ioi Set.Ioi_subset_Ioi)
    (abs_openTail_sub_le F hh cx cy hx hy a) (abs_openTail_sub_le F hh cx cy hx hy b)

theorem abs_intervalMass_Ico_sub_le (a b : ℝ) :
    |intervalMass F h X (Set.Ico a b) - intervalMass F h Y (Set.Ico a b)| ≤ 2 * F.rk (X - Y) := by
  rw [← Set.Ici_diff_Ici]
  exact diff_bound F hx hy measurableSet_Ici measurableSet_Ici
    ((le_total a b).imp Set.Ici_subset_Ici.mpr Set.Ici_subset_Ici.mpr)
    (abs_closedTail_sub_le F hh cx cy hx hy a) (abs_closedTail_sub_le F hh cx cy hx hy b)

theorem abs_intervalMass_Icc_sub_le (a b : ℝ) :
    |intervalMass F h X (Set.Icc a b) - intervalMass F h Y (Set.Icc a b)| ≤ 2 * F.rk (X - Y) := by
  rw [← Set.Ici_diff_Ioi]
  exact diff_bound F hx hy measurableSet_Ici measurableSet_Ioi
    ((le_or_gt a b).imp Set.Ioi_subset_Ici Set.Ici_subset_Ioi.mpr)
    (abs_closedTail_sub_le F hh cx cy hx hy a) (abs_openTail_sub_le F hh cx cy hx hy b)

theorem abs_intervalMass_singleton_sub_le (t : ℝ) :
    |intervalMass F h X {t} - intervalMass F h Y {t}| ≤ 2 * F.rk (X - Y) := by
  simpa only [Set.Icc_self] using abs_intervalMass_Icc_sub_le F hh cx cy hx hy t t

variable (hne : h ≠ 0)
include hne

omit cx cy hx hy in
private theorem normalize {r : ℝ} (bound : |F.tr X - F.tr Y| ≤ r) :
    |F.cornerTr h X - F.cornerTr h Y| ≤ r / F.tr h := by
  have ht := F.proj_pos hh hne
  rw [F.cornerTr_apply, F.cornerTr_apply, ← sub_div, abs_div, abs_of_pos ht]
  exact div_le_div_of_nonneg_right bound ht.le

theorem abs_cornerOpenTail_sub_le (t : ℝ) :
    |cornerOpenTail F h X t - cornerOpenTail F h Y t| ≤ cornerRk F h (X - Y) := by
  rw [cornerRk, F.cornerTr_apply]
  exact normalize F hh hne (abs_openTail_sub_le F hh cx cy hx hy t)

theorem cornerOpenTail_sub_le (t : ℝ) :
    cornerOpenTail F h X t - cornerOpenTail F h Y t ≤ cornerRk F h (X - Y) :=
  (abs_sub_le_iff.mp (abs_cornerOpenTail_sub_le F hh cx cy hx hy hne t)).1

theorem abs_cornerClosedTail_sub_le (t : ℝ) :
    |cornerClosedTail F h X t - cornerClosedTail F h Y t| ≤ cornerRk F h (X - Y) := by
  rw [cornerRk, F.cornerTr_apply]
  exact normalize F hh hne (abs_closedTail_sub_le F hh cx cy hx hy t)

theorem cornerClosedTail_sub_le (t : ℝ) :
    cornerClosedTail F h X t - cornerClosedTail F h Y t ≤ cornerRk F h (X - Y) :=
  (abs_sub_le_iff.mp (abs_cornerClosedTail_sub_le F hh cx cy hx hy hne t)).1

omit cx cy hx hy in
private theorem normalize_interval
    (bound : |intervalMass F h X S - intervalMass F h Y S| ≤ 2 * F.rk (X - Y)) :
    |cornerIntervalMass F h X S - cornerIntervalMass F h Y S| ≤ 2 * cornerRk F h (X - Y) := by
  rw [cornerRk, F.cornerTr_apply, ← mul_div_assoc]
  exact normalize F hh hne bound

theorem abs_cornerIntervalMass_Ioo_sub_le (a b : ℝ) :
    |cornerIntervalMass F h X (Set.Ioo a b) - cornerIntervalMass F h Y (Set.Ioo a b)| ≤
      2 * cornerRk F h (X - Y) :=
  normalize_interval F hh hne (abs_intervalMass_Ioo_sub_le F hh cx cy hx hy a b)

theorem abs_cornerIntervalMass_Ioc_sub_le (a b : ℝ) :
    |cornerIntervalMass F h X (Set.Ioc a b) - cornerIntervalMass F h Y (Set.Ioc a b)| ≤
      2 * cornerRk F h (X - Y) :=
  normalize_interval F hh hne (abs_intervalMass_Ioc_sub_le F hh cx cy hx hy a b)

theorem abs_cornerIntervalMass_Ico_sub_le (a b : ℝ) :
    |cornerIntervalMass F h X (Set.Ico a b) - cornerIntervalMass F h Y (Set.Ico a b)| ≤
      2 * cornerRk F h (X - Y) :=
  normalize_interval F hh hne (abs_intervalMass_Ico_sub_le F hh cx cy hx hy a b)

theorem abs_cornerIntervalMass_Icc_sub_le (a b : ℝ) :
    |cornerIntervalMass F h X (Set.Icc a b) - cornerIntervalMass F h Y (Set.Icc a b)| ≤
      2 * cornerRk F h (X - Y) :=
  normalize_interval F hh hne (abs_intervalMass_Icc_sub_le F hh cx cy hx hy a b)

theorem abs_cornerIntervalMass_singleton_sub_le (t : ℝ) :
    |cornerIntervalMass F h X {t} - cornerIntervalMass F h Y {t}| ≤ 2 * cornerRk F h (X - Y) :=
  normalize_interval F hh hne (abs_intervalMass_singleton_sub_le F hh cx cy hx hy t)

end SameCorner

theorem rk_comp_sub_le (p q C : M) : F.rk (comp p C - comp q C) ≤ 2 * F.rk (p - q) := by
  have he : comp p C - comp q C = (p - q) * C * p + q * C * (p - q) := by
    rw [comp, comp, sub_mul, sub_mul, mul_sub, sub_add_sub_cancel]
  rw [he, two_mul]
  exact (F.rk_add _ _).trans (add_le_add
    ((F.rk_mul_left _ _).trans (F.rk_mul_left _ _)) (F.rk_mul_right _ _))

variable {p q C : M}

theorem intervalMass_sub_eq_full (hp : Projection p) (hq : Projection q)
    (he : F.tr p = F.tr q) (cx : InCorner p X) (cy : InCorner q Y)
    (hx : star X = X) (hy : star Y = Y) (hS : MeasurableSet S) :
    intervalMass F p X S - intervalMass F q Y S =
      intervalMass F 1 X S - intervalMass F 1 Y S := by
  unfold intervalMass
  rw [(U05.fc_one F X (chi S)).1, (U05.fc_one F Y (chi S)).1,
    (U05.fc_extension F hp cx hx (validChi X hS)).2,
    (U05.fc_extension F hq cy hy (validChi Y hS)).2, map_add, map_add]
  by_cases hz : 0 ∈ S
  · rw [show chi S 0 = 1 by simp [chi, hz], one_smul, one_smul, map_sub, map_sub,
      F.traceFacts.one, he, add_sub_add_right_eq_sub]
  · rw [show chi S 0 = 0 by simp [chi, hz], zero_smul, zero_smul, add_sub_add_right_eq_sub]

omit [WStarAlgebra M] in
private theorem comp_sa (hp : Projection p) (hc : star C = C) : star (comp p C) = comp p C := by
  rw [comp, star_mul, star_mul, hp.sa, hc, mul_assoc]

omit [WStarAlgebra M] in
private theorem in_one (X : M) : InCorner 1 X := ⟨one_mul _, mul_one _⟩

section EqualCorners
variable (hp : Projection p) (hq : Projection q) (he : F.tr p = F.tr q) (hc : star C = C)
include hp hq he hc

theorem abs_openTail_comp_sub_le (t : ℝ) :
    |openTail F p (comp p C) t - openTail F q (comp q C) t| ≤ 2 * F.rk (p - q) := by
  change |intervalMass F p (comp p C) (Set.Ioi t) - intervalMass F q (comp q C) (Set.Ioi t)| ≤ _
  rw [intervalMass_sub_eq_full F hp hq he ((U05.corner_iff hp).mpr ⟨C, rfl⟩)
    ((U05.corner_iff hq).mpr ⟨C, rfl⟩) (comp_sa hp hc) (comp_sa hq hc) measurableSet_Ioi]
  exact (abs_openTail_sub_le F ⟨one_mul _, star_one _⟩ (in_one _) (in_one _)
    (comp_sa hp hc) (comp_sa hq hc) t).trans (rk_comp_sub_le F p q C)

theorem abs_closedTail_comp_sub_le (t : ℝ) :
    |closedTail F p (comp p C) t - closedTail F q (comp q C) t| ≤ 2 * F.rk (p - q) := by
  change |intervalMass F p (comp p C) (Set.Ici t) - intervalMass F q (comp q C) (Set.Ici t)| ≤ _
  rw [intervalMass_sub_eq_full F hp hq he ((U05.corner_iff hp).mpr ⟨C, rfl⟩)
    ((U05.corner_iff hq).mpr ⟨C, rfl⟩) (comp_sa hp hc) (comp_sa hq hc) measurableSet_Ici]
  exact (abs_closedTail_sub_le F ⟨one_mul _, star_one _⟩ (in_one _) (in_one _)
    (comp_sa hp hc) (comp_sa hq hc) t).trans (rk_comp_sub_le F p q C)

omit hp hq hc in
private theorem half_bound (half : F.tr p = 1 / 2) (bound : |F.tr X - F.tr Y| ≤ 2 * F.rk (p - q)) :
    |F.cornerTr p X - F.cornerTr q Y| ≤ 4 * F.rk (p - q) := by
  rw [U05.half_trace F half, U05.half_trace F (he.symm.trans half), ← mul_sub,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [bound]

theorem abs_cornerOpenTail_comp_sub_le (half : F.tr p = 1 / 2) (t : ℝ) :
    |cornerOpenTail F p (comp p C) t - cornerOpenTail F q (comp q C) t| ≤ 4 * F.rk (p - q) :=
  half_bound F he half (abs_openTail_comp_sub_le F hp hq he hc t)

theorem abs_cornerClosedTail_comp_sub_le (half : F.tr p = 1 / 2) (t : ℝ) :
    |cornerClosedTail F p (comp p C) t - cornerClosedTail F q (comp q C) t| ≤ 4 * F.rk (p - q) :=
  half_bound F he half (abs_closedTail_comp_sub_le F hp hq he hc t)

end EqualCorners

def IntervalBounds (m₁ m₂ : Set ℝ → ℝ) (r : ℝ) : Prop :=
  (∀ a b, |m₁ (Set.Ioo a b) - m₂ (Set.Ioo a b)| ≤ 2 * r) ∧
  (∀ a b, |m₁ (Set.Ioc a b) - m₂ (Set.Ioc a b)| ≤ 2 * r) ∧
  (∀ a b, |m₁ (Set.Ico a b) - m₂ (Set.Ico a b)| ≤ 2 * r) ∧
  (∀ a b, |m₁ (Set.Icc a b) - m₂ (Set.Icc a b)| ≤ 2 * r) ∧
  (∀ t, |m₁ {t} - m₂ {t}| ≤ 2 * r)

theorem result :
    (∀ {h X Y : M}, Projection h → InCorner h X → InCorner h Y → star X = X → star Y = Y →
      (∀ t, |openTail F h X t - openTail F h Y t| ≤ F.rk (X - Y)) ∧
      (∀ t, |closedTail F h X t - closedTail F h Y t| ≤ F.rk (X - Y)) ∧
      IntervalBounds (intervalMass F h X) (intervalMass F h Y) (F.rk (X - Y)) ∧
      (h ≠ 0 →
        (∀ t, |cornerOpenTail F h X t - cornerOpenTail F h Y t| ≤ cornerRk F h (X - Y)) ∧
        (∀ t, |cornerClosedTail F h X t - cornerClosedTail F h Y t| ≤ cornerRk F h (X - Y)) ∧
        IntervalBounds (cornerIntervalMass F h X) (cornerIntervalMass F h Y) (cornerRk F h (X - Y)))) ∧
    (∀ p q C : M, F.rk (comp p C - comp q C) ≤ 2 * F.rk (p - q)) ∧
    (∀ {p q C : M}, Projection p → Projection q → F.tr p = F.tr q → star C = C →
      (∀ t, |openTail F p (comp p C) t - openTail F q (comp q C) t| ≤ 2 * F.rk (p - q)) ∧
      (∀ t, |closedTail F p (comp p C) t - closedTail F q (comp q C) t| ≤ 2 * F.rk (p - q)) ∧
      (F.tr p = 1 / 2 →
        (∀ t, |cornerOpenTail F p (comp p C) t - cornerOpenTail F q (comp q C) t| ≤ 4 * F.rk (p - q)) ∧
        (∀ t, |cornerClosedTail F p (comp p C) t - cornerClosedTail F q (comp q C) t| ≤ 4 * F.rk (p - q)))) := by
  refine ⟨?_, rk_comp_sub_le F, ?_⟩
  · intro h X Y hh cx cy hx hy
    refine ⟨abs_openTail_sub_le F hh cx cy hx hy, abs_closedTail_sub_le F hh cx cy hx hy,
      ⟨abs_intervalMass_Ioo_sub_le F hh cx cy hx hy, abs_intervalMass_Ioc_sub_le F hh cx cy hx hy,
       abs_intervalMass_Ico_sub_le F hh cx cy hx hy, abs_intervalMass_Icc_sub_le F hh cx cy hx hy,
       abs_intervalMass_singleton_sub_le F hh cx cy hx hy⟩, ?_⟩
    intro hne
    exact ⟨abs_cornerOpenTail_sub_le F hh cx cy hx hy hne,
      abs_cornerClosedTail_sub_le F hh cx cy hx hy hne,
      abs_cornerIntervalMass_Ioo_sub_le F hh cx cy hx hy hne,
      abs_cornerIntervalMass_Ioc_sub_le F hh cx cy hx hy hne,
      abs_cornerIntervalMass_Ico_sub_le F hh cx cy hx hy hne,
      abs_cornerIntervalMass_Icc_sub_le F hh cx cy hx hy hne,
      abs_cornerIntervalMass_singleton_sub_le F hh cx cy hx hy hne⟩
  · intro p q C hp hq he hc
    exact ⟨abs_openTail_comp_sub_le F hp hq he hc, abs_closedTail_comp_sub_le F hp hq he hc,
      fun half => ⟨abs_cornerOpenTail_comp_sub_le F hp hq he hc half,
        abs_cornerClosedTail_comp_sub_le F hp hq he hc half⟩⟩

end
end Compression.Work.U16
