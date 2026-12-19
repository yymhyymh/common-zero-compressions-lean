import Approved
import Nodes.U04
import Nodes.U07
import Nodes.U10
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Polynomial

open Compression Compression.Book Compression.Library MeasureTheory
namespace Compression.Work.U11
noncomputable section
set_option autoImplicit false

def SignFun (v : ℝ → ℝ) : Prop := Measurable v ∧ ∀ t, v t = 1 ∨ v t = -1

def diffSet (v w : ℝ → ℝ) := {t ∈ Set.Ioc (0 : ℝ) 1 | v t ≠ w t}

variable {v w : ℝ → ℝ}

theorem SignFun.neg (hv : SignFun v) : SignFun (-v) := by
  refine ⟨hv.1.neg, fun t => ?_⟩
  rcases hv.2 t with ht | ht <;> simp [ht]

theorem measurable_diffSet (hv : SignFun v) (hw : SignFun w) : MeasurableSet (diffSet v w) :=
  measurableSet_Ioc.inter (measurableSet_eq_fun hv.1 hw.1).compl

variable {M : Type*} [CStarAlgebra M] {p u U A B J₀ : M} {cols : Fin 2 → M}

private theorem validChi (u : M) {S : Set ℝ} (hs : MeasurableSet S) : ValidBorel u (chi S) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

private theorem validSign (u : M) (hv : SignFun v) : ValidBorel u (fun t => (v t : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp hv.1, 1, fun t _ => ?_⟩
  rcases hv.2 t with ht | ht <;> simp [ht]

variable [WStarAlgebra M] {F : II1 M} {z : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}

theorem uniform_measure (hp : Projection p) (hc : U04.Coordinate z Alg u) :
    (F.borel.μ u).restrict (Set.Ioc 0 1) =
      ENNReal.ofReal (F.tr p) • volume.restrict (Set.Ioc 0 1) := by
  have hu := hc.2.2.1
  letI := F.borel.prob hu
  apply Measure.ext_of_Ioc
  intro lo hi _
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Ioc,
    Measure.restrict_apply measurableSet_Ioc, Set.Ioc_inter_Ioc]
  rcases le_total (min hi 1) (max lo 0) with h | h
  · rw [Set.Ioc_eq_empty_of_le h, measure_empty, measure_empty, mul_zero]
  have mass := (U04.interval z hp hc (le_max_right lo 0) h (min_le_right hi 1)).2
  rw [F.spectral_mass hu measurableSet_Ioc, measureReal_def, mul_comm] at mass
  rw [Real.volume_Ioc, ← ENNReal.ofReal_mul (F.traceFacts.nonneg hp), ← mass,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem spectral_trace (hp : Projection p) (hc : U04.Coordinate z Alg u)
    {S : Set ℝ} (hs : MeasurableSet S) (sub : S ⊆ Set.Ioc 0 1) :
    F.tr (F.spectral u S) = (volume S).toReal * F.tr p := by
  have mass := congrArg (fun μ : Measure ℝ => μ S) (uniform_measure hp hc)
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs, Set.inter_eq_left.mpr sub] at mass
  rw [F.spectral_mass hc.2.2.1 hs, measureReal_def, mass, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (F.traceFacts.nonneg hp), mul_comm]

private theorem corner_fc (hp : Projection p) (hc : U04.Coordinate z Alg u)
    {f : ℝ → ℂ} (hf : ValidBorel u f) : F.fcCorner p u f = F.fc u f * p := by
  have inside := hc.2.1
  rw [II1.fcCorner, comp, ← F.fc_commute hc.2.2.1 (inside.2.trans inside.1.symm) hf,
    mul_assoc, hp.sq]

theorem spectral_unit (hp : Projection p) (hc : U04.Coordinate z Alg u) :
    F.spectral u (Set.Ioc 0 1) = p := by
  have full := (U04.interval z hp hc (le_refl 0) zero_le_one (le_refl 1)).1
  simpa only [one_mul, zero_mul, z.top, z.zero, sub_zero] using full

theorem corner_chi (hp : Projection p) (hc : U04.Coordinate z Alg u)
    {S : Set ℝ} (hs : MeasurableSet S) :
    F.fcCorner p u (chi S) = F.spectral u (S ∩ Set.Ioc 0 1) := by
  rw [corner_fc hp hc (validChi u hs), ← spectral_unit hp hc]
  unfold II1.spectral II1.fc
  rw [← F.borel.prod hc.2.2.1 (validChi u hs) (validChi u measurableSet_Ioc)]
  congr 1
  funext t
  by_cases ht : t ∈ S <;> simp [chi, ht]

theorem corner_trace (hp : Projection p) (hc : U04.Coordinate z Alg u)
    {S : Set ℝ} (hs : MeasurableSet S) :
    F.tr (F.fcCorner p u (chi S)) = (volume (S ∩ Set.Ioc 0 1)).toReal * F.tr p := by
  rw [corner_chi hp hc hs]
  exact spectral_trace hp hc (hs.inter measurableSet_Ioc) Set.inter_subset_right

def signOp (F : II1 M) (p u : M) (v : ℝ → ℝ) := F.fcCorner p u (fun t => (v t : ℂ))

theorem signOp_corner (hp : Projection p) (F : II1 M) (u : M) (v : ℝ → ℝ) :
    InCorner p (signOp F p u v) := by
  unfold signOp II1.fcCorner comp
  exact ⟨by rw [← mul_assoc, ← mul_assoc, hp.sq], by rw [mul_assoc, hp.sq]⟩

theorem signOp_sa (hp : Projection p) (hc : U04.Coordinate z Alg u) (hv : SignFun v) :
    star (signOp F p u v) = signOp F p u v := by
  unfold signOp II1.fcCorner comp II1.fc
  rw [star_mul, star_mul, hp.sa, ← F.borel.adj hc.2.2.1 (validSign u hv), ← mul_assoc]
  simp only [Complex.star_def, Complex.conj_ofReal]

theorem signOp_sq (hp : Projection p) (hc : U04.Coordinate z Alg u) (hv : SignFun v) :
    signOp F p u v * signOp F p u v = p := by
  have hu := hc.2.2.1
  have vv := validSign u hv
  have eq : (fun t => (v t : ℂ) * (v t : ℂ)) = fun _ => (1 : ℂ) := by
    funext t
    rcases hv.2 t with ht | ht <;> simp [ht]
  conv_lhs => lhs; rw [signOp, corner_fc hp hc vv]
  rw [mul_assoc, (signOp_corner hp F u v).1, signOp, corner_fc hp hc vv, ← mul_assoc,
    II1.fc, ← F.borel.prod hu vv vv, eq, F.borel.scalar hu, one_smul, one_mul]

theorem signOp_comm (hp : Projection p) (hc : U04.Coordinate z Alg u) (hU : InCorner p U)
    (hv : SignFun v) : signOp F p u v * U = U * signOp F p u v := by
  rw [signOp, corner_fc hp hc (validSign u hv), mul_assoc, hU.1,
    F.fc_commute hc.2.2.1 hc.2.2.2.1 (validSign u hv), ← mul_assoc, ← F.fc_commute hc.2.2.1
      hc.2.2.2.1 (validSign u hv), mul_assoc, hU.2]

theorem signOp_neg (hp : Projection p) (hc : U04.Coordinate z Alg u) (hv : SignFun v) :
    signOp F p u (-v) = -signOp F p u v := by
  apply eq_neg_of_add_eq_zero_left
  unfold signOp
  rw [corner_fc hp hc (validSign u hv.neg), corner_fc hp hc (validSign u hv), ← add_mul,
    II1.fc, II1.fc, ← F.borel.sum hc.2.2.1 (validSign u hv.neg) (validSign u hv)]
  simp only [Pi.neg_apply, Complex.ofReal_neg, neg_add_cancel, F.borel.scalar hc.2.2.1,
    zero_smul, zero_mul]

theorem diff_piece (hp : Projection p) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) (hw : SignFun w) : Piece (F.spectral u (diffSet v w)) p := by
  rw [← spectral_unit hp hc]
  exact F.borel.mono hc.2.2.1 (measurable_diffSet hv hw) measurableSet_Ioc (fun _ ht => ht.1)

theorem signOp_sub (hp : Projection p) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) (hw : SignFun w) :
    signOp F p u v - signOp F p u w =
      signOp F p u v * (F.spectral u (diffSet v w) + F.spectral u (diffSet v w)) := by
  let mask := fun (f : ℝ → ℝ) (S : Set ℝ) (t : ℝ) => (f t : ℂ) * chi S t
  let unit := Set.Ioc (0 : ℝ) 1
  let delta := mask v (diffSet v w)
  have valid {f : ℝ → ℝ} (hf : SignFun f) {S : Set ℝ} (hs : MeasurableSet S) :
      ValidBorel u (mask f S) := by
    refine ⟨(validSign u hf).1.mul (validChi u hs).1, 1, fun t _ => ?_⟩
    rcases hf.2 t with ht | ht <;> by_cases h : t ∈ S <;> simp [mask, chi, ht, h]
  have vd := valid hv (measurable_diffSet hv hw)
  have twice : ValidBorel u (fun t => delta t + delta t) := by
    obtain ⟨bound, hb⟩ := vd.2
    exact ⟨vd.1.add vd.1, bound+bound, fun t ht =>
      (norm_add_le _ _).trans (add_le_add (hb t ht) (hb t ht))⟩
  have pointwise : mask v unit = fun t => delta t + delta t + mask w unit t := by
    funext t
    by_cases h : t ∈ unit
    · rcases hv.2 t with hv' | hv' <;> rcases hw.2 t with hw' | hw' <;>
        norm_num [mask, delta, chi, diffSet, h.1, h.2, h, hv', hw']
    · have outside : ¬(0 < t ∧ t ≤ 1) := h
      simp [mask, delta, chi, diffSet, outside, h]
  have hu := hc.2.2.1
  have cut {f : ℝ → ℝ} (hf : SignFun f) : signOp F p u f = F.borel.val u (mask f unit) := by
    rw [signOp, corner_fc hp hc (validSign u hf), ← spectral_unit hp hc]
    exact (F.borel.prod hu (validSign u hf) (validChi u measurableSet_Ioc)).symm
  have onDiff : signOp F p u v * F.spectral u (diffSet v w) = F.borel.val u delta := by
    rw [signOp, corner_fc hp hc (validSign u hv), mul_assoc, (diff_piece hp hc hv hw).left]
    exact (F.borel.prod hu (validSign u hv) (validChi u (measurable_diffSet hv hw))).symm
  rw [mul_add, onDiff, cut hv, cut hw, pointwise, F.borel.sum hu twice (valid hw measurableSet_Ioc),
    F.borel.sum hu vd vd, add_sub_cancel_right]

theorem signOp_ae_eq (hp : Projection p) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) (hw : SignFun w) (he : volume (diffSet v w) = 0) :
    signOp F p u v = signOp F p u w := by
  have hz := F.proj_zero (diff_piece hp hc hv hw).proj (by
    rw [spectral_trace hp hc (measurable_diffSet hv hw) (fun _ ht => ht.1), he,
      ENNReal.toReal_zero, zero_mul])
  apply sub_eq_zero.mp
  rw [signOp_sub hp hc hv hw, hz, add_zero, mul_zero]

private def diag (cols : Fin 2 → M) (first second : M) : M :=
  U07.assemble cols cols ![![first, 0], ![0, second]]

def J (F : II1 M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) : M :=
  diag cols (signOp F p u v) (-signOp F p u v)

def half (F : II1 M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) : M :=
  U10.half (J F p u cols v)

def half' (F : II1 M) (p u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) : M :=
  1 - half F p u cols v

theorem J_neg (hp : Projection p) (hc : U04.Coordinate z Alg u) (cols : Fin 2 → M)
    (hv : SignFun v) : J F p u cols (-v) = -J F p u cols v := by
  simp [J, signOp_neg hp hc hv, diag, U07.assemble, Fin.sum_univ_two]
  exact add_comm _ _

theorem half_neg (hp : Projection p) (hc : U04.Coordinate z Alg u) (cols : Fin 2 → M)
    (hv : SignFun v) : half F p u cols (-v) = 1 - half F p u cols v := by
  apply eq_sub_of_add_eq
  rw [half, half, J_neg hp hc cols hv, U10.half, U10.half, ← smul_add,
    show (1 + -J F p u cols v) + (1 + J F p u cols v) = (1:M)+1 by abel,
    smul_add, ← add_smul, add_halves, one_smul]

theorem half'_neg (hp : Projection p) (hc : U04.Coordinate z Alg u) (cols : Fin 2 → M)
    (hv : SignFun v) : half' F p u cols (-v) = half F p u cols v := by
  rw [half', half_neg hp hc cols hv, sub_sub_cancel]

section Matrix
omit [WStarAlgebra M]
variable {first second left right : M}

private theorem entries (hf : InCorner p first) (hs : InCorner p second) :
    ∀ row col, InCorner p ((![![first, 0], ![0, second]] : Matrix (Fin 2) (Fin 2) M) row col) := by
  intro row col
  fin_cases row <;> fin_cases col <;> simp [InCorner, hf.1, hf.2, hs.1, hs.2]

private theorem diag_mul (frame : U07.ColFrame p cols) (first second : M)
    (hl : InCorner p left) (hr : InCorner p right) :
    diag cols first second * diag cols left right = diag cols (first*left) (second*right) := by
  unfold diag
  rw [U07.assemble_mul cols cols frame _ (entries hl hr)]
  congr 1
  ext row col
  fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem diag_anti (frame : U07.ColFrame p cols) (full : U07.frameProj cols = 1)
    {X : M} (coords : U07.coords cols cols X = ![![0,left], ![right,0]])
    (hf : InCorner p first) (hl : first*left = left*first) (hr : first*right = right*first) :
    diag cols first (-first) * X = -X * diag cols first (-first) := by
  have inj : Function.Injective (U07.coords cols cols) := by
    intro src dst he
    have recover (arg : M) := U07.assemble_coords cols cols (X := arg) (by simp [full])
    rw [← recover src, he, recover]
  have prod (src dst : M) : U07.coords cols cols (src*dst) =
      U07.coords cols cols src * U07.coords cols cols dst := by
    simpa only [full, mul_one] using U07.coords_mul cols cols cols src dst
  have neg : U07.coords cols cols (-X) = -U07.coords cols cols X := by
    ext row col
    simp [U07.coords]
  have hn : InCorner p (-first) := by simp [InCorner, hf.1, hf.2]
  apply inj
  rw [prod, prod, neg, coords, diag, U07.coords_assemble frame frame (entries hf hn)]
  ext row col
  fin_cases row <;> fin_cases col <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hl, hr]
end Matrix

theorem commonFlip (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) : U10.CommonFlip A B (J F p u cols v) := by
  have hin := signOp_corner base.proj F u v
  have hn : InCorner p (-signOp F p u v) := by simp [InCorner, hin.1, hin.2]
  have sa := signOp_sa base.proj hc hv
  have comm := signOp_comm base.proj hc base.corner hv
  have adj : signOp F p u v * star U = star U * signOp F p u v := by
    simpa only [star_mul, sa] using congrArg star comm.symm
  unfold J
  refine ⟨?_, ?_, diag_anti base.frame base.full base.coordsA hin (hin.2.trans hin.1.symm)
    (hin.2.trans hin.1.symm), diag_anti base.frame base.full base.coordsB hin comm adj⟩
  · simp [diag, U07.assemble, Fin.sum_univ_two, sa, mul_assoc]
  · rw [diag_mul base.frame _ _ hin hn, neg_mul_neg, signOp_sq base.proj hc hv]
    simpa [diag, U07.assemble, Fin.sum_univ_two, base.frame.onSrc, U07.frameProj] using base.full

theorem baseline (pair : U10.SymPair F A B) (base : U10.Baseline F A B J₀ p cols U)
    (hc : U04.Coordinate z Alg u) (hv : SignFun v) :
    let target := half F p u cols v
    U10.Baseline F A B (J F p u cols v) target ![target, A*target] (target*B*A*target) :=
  U10.baseline F pair (commonFlip base hc hv)

def changeProj (F : II1 M) (u : M) (cols : Fin 2 → M) (v w : ℝ → ℝ) : M :=
  diag cols (F.spectral u (diffSet v w)) (F.spectral u (diffSet v w))

theorem changeProj_spec (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) (hw : SignFun w) :
    Projection (changeProj F u cols v w) ∧
    F.tr (changeProj F u cols v w) = (volume (diffSet v w)).toReal := by
  have hd := diff_piece base.proj hc hv hw
  have hin : InCorner p (F.spectral u (diffSet v w)) := ⟨hd.left, hd.right⟩
  unfold changeProj
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [diag_mul base.frame _ _ hin hin, hd.proj.sq]
  · simp [diag, U07.assemble, Fin.sum_univ_two, hd.proj.sa, mul_assoc]
  · rw [diag, U07.tr_assemble F base.frame (entries hin hin), Fin.sum_univ_two]
    change F.tr (F.spectral u (diffSet v w)) + F.tr (F.spectral u (diffSet v w)) = _
    rw [spectral_trace base.proj hc (measurable_diffSet hv hw) (fun _ ht => ht.1), base.tr]
    ring

theorem J_sub (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) (hw : SignFun w) :
    J F p u cols v - J F p u cols w =
      J F p u cols v * changeProj F u cols v w + J F p u cols v * changeProj F u cols v w := by
  have hd := diff_piece base.proj hc hv hw
  have hin : InCorner p (F.spectral u (diffSet v w)) := ⟨hd.left, hd.right⟩
  have diff : J F p u cols v - J F p u cols w =
      diag cols (signOp F p u v - signOp F p u w) (-(signOp F p u v - signOp F p u w)) := by
    simp [J, diag, U07.assemble, Fin.sum_univ_two, mul_sub, sub_mul]
    abel
  rw [diff, signOp_sub base.proj hc hv hw, J, changeProj, diag_mul base.frame _ _ hin hin]
  simp [diag, U07.assemble, Fin.sum_univ_two, mul_add, add_mul]
  abel

theorem half_sub (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) (hw : SignFun w) :
    half F p u cols v - half F p u cols w = J F p u cols v * changeProj F u cols v w := by
  rw [half, half, U10.half, U10.half, ← smul_sub, add_sub_add_left_eq_sub,
    J_sub base hc hv hw, smul_add, ← add_smul, add_halves, one_smul]

private theorem rk_double (F : II1 M) (arg : M) : F.rk (arg + arg) = F.rk arg := by
  apply le_antisymm
  · simpa only [add_mul, one_mul] using F.rk_mul_right (1+1) arg
  · simpa only [smul_mul_assoc, one_mul, smul_add, ← add_smul, add_halves, one_smul] using
      F.rk_mul_right ((1/2 : ℝ) • (1:M)) (arg + arg)

theorem rk_half_sub (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) (hw : SignFun w) :
    F.rk (half F p u cols v - half F p u cols w) = (volume (diffSet v w)).toReal := by
  obtain ⟨proj, mass⟩ := changeProj_spec base hc hv hw
  rw [half_sub base hc hv hw, ← mass, ← F.rk_proj proj]
  refine le_antisymm (F.rk_mul_right _ _) ?_
  have bound := F.rk_mul_right (J F p u cols v) (J F p u cols v * changeProj F u cols v w)
  rwa [← mul_assoc, (commonFlip base hc hv).sq, one_mul] at bound

theorem rk_J_sub (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
    (hv : SignFun v) (hw : SignFun w) :
    F.rk (J F p u cols v - J F p u cols w) = (volume (diffSet v w)).toReal := by
  rw [J_sub base hc hv hw, rk_double, ← half_sub base hc hv hw, rk_half_sub base hc hv hw]

theorem ae_eq (hp : Projection p) (hc : U04.Coordinate z Alg u) (cols : Fin 2 → M)
    (hv : SignFun v) (hw : SignFun w) (he : volume (diffSet v w) = 0) :
    J F p u cols v = J F p u cols w ∧ half F p u cols v = half F p u cols w ∧
    half' F p u cols v = half' F p u cols w := by
  simp only [half', half, J, signOp_ae_eq hp hc hv hw he, and_self]

variable {N : ℕ} {σ τ : Fin N → Bool}

def gridCell (idx : Fin N) : Set ℝ := Set.Ioc ((idx.val : ℝ)/N) (((idx.val : ℝ)+1)/N)

private def positiveCells (σ : Fin N → Bool) : Set ℝ :=
  ⋃ idx, if σ idx then gridCell idx else ∅

def dyadicSign (σ : Fin N → Bool) (t : ℝ) : ℝ := by
  classical
  exact if t ∈ positiveCells σ then 1 else -1

theorem dyadicSign_sign (σ : Fin N → Bool) : SignFun (dyadicSign σ) := by
  classical
  have hm : MeasurableSet (positiveCells σ) := by
    apply MeasurableSet.iUnion
    intro idx
    split
    · exact measurableSet_Ioc
    · exact MeasurableSet.empty
  refine ⟨Measurable.ite hm measurable_const measurable_const, fun t => ?_⟩
  unfold dyadicSign
  split <;> simp

private theorem grid_unique {idx pos : Fin N} {t : ℝ} (hi : t ∈ gridCell idx)
    (hj : t ∈ gridCell pos) : idx = pos := by
  have disj {src dst : Fin N} (hs : t ∈ gridCell src) (hd : t ∈ gridCell dst)
      (hlt : src < dst) : False := by
    have step : (src.val : ℝ) + 1 ≤ dst.val := by exact_mod_cast (show src.val+1 ≤ dst.val from hlt)
    exact (not_lt_of_ge (hs.2.trans (div_le_div_of_nonneg_right step (by positivity)))) hd.1
  exact le_antisymm (le_of_not_gt (disj hj hi)) (le_of_not_gt (disj hi hj))

private theorem mem_pos {t : ℝ} : t ∈ positiveCells σ ↔ ∃ idx, t ∈ gridCell idx ∧ σ idx = true := by
  simp [positiveCells, and_comm]

theorem dyadicSign_on (σ : Fin N → Bool) {idx : Fin N} {t : ℝ} (ht : t ∈ gridCell idx) :
    dyadicSign σ t = if σ idx then 1 else -1 := by
  have iff : t ∈ positiveCells σ ↔ σ idx = true := by
    rw [mem_pos]
    exact ⟨fun ⟨pos, hp, he⟩ => (grid_unique ht hp).symm ▸ he, fun he => ⟨idx, ht, he⟩⟩
  simp [dyadicSign, iff]

theorem dyadic_diff (idx : Fin N) (hne : σ idx ≠ τ idx) (same : ∀ pos, pos ≠ idx → σ pos = τ pos) :
    diffSet (dyadicSign σ) (dyadicSign τ) = gridCell idx := by
  ext t
  constructor
  · intro h
    by_contra outside
    have eq : t ∈ positiveCells σ ↔ t ∈ positiveCells τ := by
      rw [mem_pos, mem_pos]
      apply exists_congr
      intro pos
      by_cases he : pos = idx
      · simp [he, outside]
      · rw [same pos he]
    apply h.2
    by_cases hs : t ∈ positiveCells σ
    · simp [dyadicSign, hs, eq.mp hs]
    · simp [dyadicSign, hs, mt eq.mpr hs]
  · intro ht
    have hn : 0 < (N : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt idx.isLt
    refine ⟨⟨lt_of_le_of_lt (by positivity) ht.1, ht.2.trans ((div_le_one hn).mpr ?_)⟩, ?_⟩
    · exact_mod_cast idx.isLt
    · rw [dyadicSign_on σ ht, dyadicSign_on τ ht]
      cases hs : σ idx <;> cases ht' : τ idx <;> norm_num [hs, ht'] at hne ⊢

theorem dyadic_rank (base : U10.Baseline F A B J₀ p cols U) (hc : U04.Coordinate z Alg u)
    (idx : Fin N) (hne : σ idx ≠ τ idx) (same : ∀ pos, pos ≠ idx → σ pos = τ pos) :
    F.rk (half F p u cols (dyadicSign σ) - half F p u cols (dyadicSign τ)) = 1 / (N : ℝ) ∧
    F.rk (J F p u cols (dyadicSign σ) - J F p u cols (dyadicSign τ)) = 1 / (N : ℝ) := by
  rw [rk_half_sub base hc (dyadicSign_sign σ) (dyadicSign_sign τ),
    rk_J_sub base hc (dyadicSign_sign σ) (dyadicSign_sign τ), and_self, dyadic_diff idx hne same,
    gridCell, Real.volume_Ioc, ← sub_div, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]

def polySign (poly : Polynomial ℝ) (t : ℝ) : ℝ := if 0 ≤ poly.eval t then 1 else -1

def mulSign (v w : ℝ → ℝ) (t : ℝ) : ℝ := v t * w t

theorem polySign_sign (poly : Polynomial ℝ) : SignFun (polySign poly) := by
  refine ⟨Measurable.ite (measurableSet_le measurable_const poly.continuous.measurable)
    measurable_const measurable_const, fun t => ?_⟩
  unfold polySign
  split <;> simp

theorem mulSign_sign (hv : SignFun v) (hw : SignFun w) : SignFun (mulSign v w) := by
  refine ⟨hv.1.mul hw.1, fun t => ?_⟩
  rcases hv.2 t with ht | ht <;> rcases hw.2 t with hs | hs <;> simp [mulSign, ht, hs]

theorem mul_poly_sign (hv : SignFun v) (poly : Polynomial ℝ) : SignFun (mulSign v (polySign poly)) :=
  mulSign_sign hv (polySign_sign poly)

variable {poly : Polynomial ℝ}

theorem polySign_diff (poly : Polynomial ℝ) :
    diffSet (polySign (-poly)) (-polySign poly) = Set.Ioc 0 1 ∩ {t | poly.IsRoot t} := by
  ext t
  rcases lt_trichotomy (poly.eval t) 0 with ht | ht | ht
  · simp [diffSet, polySign, Polynomial.IsRoot, ht.ne, ht.le, not_le.mpr ht]
  · norm_num [diffSet, polySign, Polynomial.IsRoot, ht]
  · simp [diffSet, polySign, Polynomial.IsRoot, ht.ne', ht.le, not_le.mpr ht]

theorem polySign_finite (hne : poly ≠ 0) :
    (diffSet (polySign (-poly)) (-polySign poly)).Finite := by
  rw [polySign_diff]
  exact (Polynomial.finite_setOf_isRoot hne).subset Set.inter_subset_right

theorem polySign_ae_neg (hne : poly ≠ 0) : volume (diffSet (polySign (-poly)) (-polySign poly)) = 0 :=
  (polySign_finite hne).measure_zero volume

theorem mul_poly_ae_neg (v : ℝ → ℝ) (hne : poly ≠ 0) :
    volume (diffSet (mulSign v (polySign (-poly))) (-mulSign v (polySign poly))) = 0 := by
  refine measure_mono_null ?_ (polySign_ae_neg hne)
  intro t ht
  refine ⟨ht.1, fun he => ht.2 ?_⟩
  simp only [mulSign, Pi.neg_apply, he, mul_neg]

theorem poly_antipodal (hp : Projection p) (hc : U04.Coordinate z Alg u) (cols : Fin 2 → M)
    (hv : SignFun v) (hne : poly ≠ 0) :
    J F p u cols (mulSign v (polySign (-poly))) = -J F p u cols (mulSign v (polySign poly)) ∧
    half F p u cols (mulSign v (polySign (-poly))) = 1 - half F p u cols (mulSign v (polySign poly)) := by
  have hs := mul_poly_sign hv poly
  obtain ⟨hj, hf, _⟩ := ae_eq hp hc cols (mul_poly_sign hv (-poly)) hs.neg (mul_poly_ae_neg v hne)
  exact ⟨hj.trans (J_neg hp hc cols hs), hf.trans (half_neg hp hc cols hs)⟩

structure SignHalf (F : II1 M) (A B p U u : M) (cols : Fin 2 → M) (v : ℝ → ℝ) : Prop where
  corner : InCorner p (signOp F p u v)
  sa : star (signOp F p u v) = signOp F p u v
  sq : signOp F p u v * signOp F p u v = p
  comm : signOp F p u v * U = U * signOp F p u v
  opNeg : signOp F p u (-v) = -signOp F p u v
  flipNeg : J F p u cols (-v) = -J F p u cols v
  swap : half F p u cols (-v) = half' F p u cols v
  swap' : half' F p u cols (-v) = half F p u cols v
  flip : U10.CommonFlip A B (J F p u cols v)
  chart : let target := half F p u cols v
          U10.Baseline F A B (J F p u cols v) target ![target, A*target] (target*B*A*target)
  proj : Projection (half F p u cols v)
  compl : Projection (half' F p u cols v)
  tr : F.tr (half F p u cols v) = 1/2
  trCompl : F.tr (half' F p u cols v) = 1/2
  conj : A * half F p u cols v * A = half' F p u cols v
  zeroA : comp (half F p u cols v) A = 0
  zeroB : comp (half F p u cols v) B = 0
  zeroA' : comp (half' F p u cols v) A = 0
  zeroB' : comp (half' F p u cols v) B = 0

theorem half_spec (pair : U10.SymPair F A B) (base : U10.Baseline F A B J₀ p cols U)
    (hc : U04.Coordinate z Alg u) (hv : SignFun v) : SignHalf F A B p U u cols v := by
  have chart := baseline pair base hc hv
  exact ⟨signOp_corner base.proj F u v, signOp_sa base.proj hc hv, signOp_sq base.proj hc hv,
    signOp_comm base.proj hc base.corner hv, signOp_neg base.proj hc hv, J_neg base.proj hc cols hv,
    half_neg base.proj hc cols hv, half'_neg base.proj hc cols hv, chart.toCommonFlip, chart,
    chart.proj, chart.compl, chart.tr, chart.trCompl, chart.first.conj, chart.first.left,
    chart.second.left, chart.first.right, chart.second.right⟩

structure VaryingHalf (F : II1 M) (A B J₀ p : M) (cols : Fin 2 → M) (U : M)
    (z : Scale F p U) (Alg : NonUnitalStarSubalgebra ℂ M) (u : M) : Prop where
  base : U10.Baseline F A B J₀ p cols U
  env : U04.Environment F z Alg
  coord : U04.Coordinate z Alg u
  uniform : (F.borel.μ u).restrict (Set.Ioc 0 1) =
    ENNReal.ofReal (F.tr p) • volume.restrict (Set.Ioc 0 1)
  mass : ∀ {S : Set ℝ}, MeasurableSet S →
    F.tr (F.fcCorner p u (chi S)) = (volume (S ∩ Set.Ioc 0 1)).toReal * F.tr p
  atSign : ∀ {v}, SignFun v → SignHalf F A B p U u cols v
  congr : ∀ {v w}, SignFun v → SignFun w → volume (diffSet v w) = 0 →
    signOp F p u v = signOp F p u w ∧ J F p u cols v = J F p u cols w ∧
    half F p u cols v = half F p u cols w ∧ half' F p u cols v = half' F p u cols w
  rankHalf : ∀ {v w}, SignFun v → SignFun w →
    F.rk (half F p u cols v - half F p u cols w) = (volume (diffSet v w)).toReal
  rankJ : ∀ {v w}, SignFun v → SignFun w →
    F.rk (J F p u cols v - J F p u cols w) = (volume (diffSet v w)).toReal
  grid : ∀ {N : ℕ} (σ : Fin N → Bool), SignFun (dyadicSign σ) ∧
    ∀ {idx : Fin N} {t : ℝ}, t ∈ gridCell idx → dyadicSign σ t = if σ idx then 1 else -1
  single : ∀ {N : ℕ} {σ τ : Fin N → Bool} (idx : Fin N), σ idx ≠ τ idx →
    (∀ pos, pos ≠ idx → σ pos = τ pos) →
    F.rk (half F p u cols (dyadicSign σ) - half F p u cols (dyadicSign τ)) = 1 / (N : ℝ) ∧
    F.rk (J F p u cols (dyadicSign σ) - J F p u cols (dyadicSign τ)) = 1 / (N : ℝ)
  polynomial : ∀ poly, SignFun (polySign poly)
  product : ∀ {v}, SignFun v → ∀ poly, SignFun (mulSign v (polySign poly))
  antipodal : ∀ {v}, SignFun v → ∀ {poly : Polynomial ℝ}, poly ≠ 0 →
    J F p u cols (mulSign v (polySign (-poly))) = -J F p u cols (mulSign v (polySign poly)) ∧
    half F p u cols (mulSign v (polySign (-poly))) = 1 - half F p u cols (mulSign v (polySign poly))

theorem ofBaseline (pair : U10.SymPair F A B) (base : U10.Baseline F A B J₀ p cols U) :
    ∃ (z : Scale F p U) (Alg : NonUnitalStarSubalgebra ℂ M) (u : M),
      VaryingHalf F A B J₀ p cols U z Alg u := by
  obtain ⟨flag, algebra, coord, env, hc⟩ := U04.uniformCoordinate F base.proj base.corner base.normal
  exact ⟨flag, algebra, coord, base, env, hc, uniform_measure base.proj hc,
    fun hs => corner_trace base.proj hc hs, fun hv => half_spec pair base hc hv,
    fun hv hw he => ⟨signOp_ae_eq base.proj hc hv hw he, ae_eq base.proj hc cols hv hw he⟩,
    fun hv hw => rk_half_sub base hc hv hw, fun hv hw => rk_J_sub base hc hv hw,
    fun σ => ⟨dyadicSign_sign σ, fun ht => dyadicSign_on σ ht⟩,
    fun idx hne same => dyadic_rank base hc idx hne same, polySign_sign,
    fun hv => mul_poly_sign hv, fun {_} hv {_} hne => poly_antipodal base.proj hc cols hv hne⟩

theorem result (F : II1 M) (pair : U10.SymPair F A B) :
    ∃ (J₀ p : M) (cols : Fin 2 → M) (U : M) (z : Scale F p U)
      (Alg : NonUnitalStarSubalgebra ℂ M) (u : M), VaryingHalf F A B J₀ p cols U z Alg u := by
  obtain ⟨flip, src, frame, upper, base, _⟩ := U10.result F pair
  exact ⟨flip, src, frame, upper, ofBaseline pair base⟩

end
end Compression.Work.U11
