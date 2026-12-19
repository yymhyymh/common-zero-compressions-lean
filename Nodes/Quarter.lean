import Approved
import Nodes.U03
import Nodes.U23

open Compression Compression.Book Compression.Library MeasureTheory
namespace Compression.Work.Quarter

noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] {p e T A B C : M}

private theorem oneProj : Projection (1 : M) := ⟨one_mul _, star_one _⟩

private theorem complement (hp : Projection p) : Projection (1 - p) :=
  (Piece.compl (show Piece p 1 from ⟨hp, mul_one _, one_mul _⟩) oneProj).proj

private theorem corner (hp : Projection p) (T : M) : InCorner p (comp p T) :=
  (U05.corner_iff hp).mpr ⟨T, rfl⟩

private theorem compSA (hp : Projection p) (hs : star T = T) : star (comp p T) = comp p T := by
  rw [comp, star_mul, star_mul, hp.sa, hs, mul_assoc]

private theorem nested (he : Piece e p) (T : M) : comp e (comp p T) = comp e T := by
  unfold comp
  rw [← mul_assoc e, ← mul_assoc e, he.right, mul_assoc _ p, he.left]

private theorem inheritZero (he : Piece e p) (hz : comp p T = 0) : comp e T = 0 := by
  rw [← nested he, hz, comp, mul_zero, zero_mul]

private theorem valid (T : M) {S : Set ℝ} (hs : MeasurableSet S) : ValidBorel T (chi S) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun _ _ => ?_⟩
  unfold chi
  split <;> simp

private theorem coordValid (T : M) : ValidBorel T (fun t => (t : ℂ)) :=
  ⟨Complex.measurable_ofReal, ‖T‖, fun t ht => by simpa using ht⟩

private theorem separated {f : M} (he : Piece e p) (hf : Piece f (1-p)) :
    e * f = 0 := by
  have hz : e * (1-p) = 0 := by rw [mul_sub, mul_one, he.right, sub_self]
  rw [← hf.left, ← mul_assoc, hz, zero_mul]

variable [WStarAlgebra M] (F : II1 M)

private abbrev high (T : M) := F.spectral T (Set.Ioi 0)

private theorem highCorner (hp : Projection p) (hc : InCorner p T) (hs : star T = T) :
    high F T = F.fcCorner p T (chi (Set.Ioi 0)) :=
  F.fc_corner_zero hp hc hs (valid T measurableSet_Ioi) (by simp [chi])

private theorem lowCorner (hp : Projection p) (hc : InCorner p T) (hs : star T = T) :
    high F (-T) = F.fcCorner p T (chi (Set.Iio 0)) := by
  rw [high, U23.spectral_neg_Ioi F hs, neg_zero]
  exact F.fc_corner_zero hp hc hs (valid T measurableSet_Iio) (by simp [chi])

private theorem highPiece (hp : Projection p) (hc : InCorner p T) (hs : star T = T) :
    Piece (high F T) p := by
  rw [highCorner F hp hc hs]
  exact U05.spectral_piece F hp hc hs measurableSet_Ioi

private theorem gram (hs : star T = T) :
    ∃ a : M, high F T * a = a ∧ star a * a = T * high F T := by
  let root : ℝ → ℂ := fun t => Real.sqrt t
  have vr : ValidBorel T root := by
    refine ⟨Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable, Real.sqrt ‖T‖,
      fun t ht => ?_⟩
    unfold root
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self t).trans ht)
  have vi := valid T (S := Set.Ioi 0) measurableSet_Ioi
  refine ⟨F.borel.val T root, ?_, ?_⟩ <;> unfold high II1.spectral II1.fc
  · rw [← F.borel.prod hs vi vr]
    congr 1
    funext t
    by_cases ht : 0 < t
    · simp [chi, ht]
    · simp [chi, ht, root, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
  · have adj : (fun t => star (root t)) = root := by funext t; simp [root]
    have sq : (fun t => root t * root t) = fun t : ℝ => (t : ℂ) * chi (Set.Ioi 0) t := by
      funext t
      by_cases ht : 0 < t
      · unfold root
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
        simp [chi, ht]
      · simp [root, chi, ht, Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
    rw [← F.borel.adj hs vr, adj, ← F.borel.prod hs vr vr, sq, F.borel.prod hs (coordValid T) vi,
      F.borel.coord hs]

private theorem strictHigh (hs : star T = T) {x : M} (fix : high F T * x = x)
    (le : F.tr (star x * T * x) ≤ 0) : x = 0 := by
  obtain ⟨a, _, sq⟩ := gram F hs
  have zero : a * x = 0 := by
    apply F.faithful
    apply le_antisymm _ (F.positive _)
    change F.tr (star (a * x) * (a * x)) ≤ 0
    rw [star_mul, mul_assoc, ← mul_assoc (star a), sq, mul_assoc T, fix, ← mul_assoc]
    exact le
  have eq : T * x = x * 0 := by
    rw [mul_zero, ← fix, ← mul_assoc, ← sq, mul_assoc, zero, mul_zero]
  have hi : high F T * x = x * F.fc 0 (chi (Set.Ioi 0)) :=
    F.borel.intertwine hs (star_zero M) eq (valid T measurableSet_Ioi) (valid _ measurableSet_Ioi)
  rw [fix, F.fc_zero (valid (0 : M) (S := Set.Ioi 0) measurableSet_Ioi).1] at hi
  simpa [chi] using hi

private theorem highBound (hp : Projection p) (hc : InCorner p T) (hs : star T = T)
    (he : Piece e p) (hz : comp e T = 0) : F.tr e + F.tr (high F T) ≤ F.tr p := by
  obtain ⟨k, ke, kh, _, _, bound⟩ := U06.meet_in F hp he (highPiece F hp hc hs)
  have hk := strictHigh F hs kh.left (by
    rw [ke.proj.sa, show k * T * k = 0 from inheritZero ke hz, map_zero])
  rw [hk, map_zero] at bound
  exact sub_nonpos.mp bound

theorem inertia_upper (hp : Projection p) (hc : InCorner p T) (hs : star T = T)
    (he : Piece e p) (hz : comp e T = 0) :
    F.tr e ≤ F.tr p - max (F.tr (F.fcCorner p T (chi (Set.Ioi 0))))
      (F.tr (F.fcCorner p T (chi (Set.Iio 0)))) := by
  rw [← highCorner F hp hc hs, ← lowCorner F hp hc hs, le_sub_iff_add_le, add_max, max_le_iff]
  exact ⟨highBound F hp hc hs he hz, highBound F hp
    (by simp [InCorner, hc.1, hc.2]) (by rw [star_neg, hs]) he
    (by simpa [comp] using congrArg Neg.neg hz)⟩

private theorem splitSpectrum (hs : star T = T) :
    high F T + high F (-T) + F.spectral T {0} = 1 := by
  have vp := valid T (S := Set.Ioi 0) measurableSet_Ioi
  have vn := valid T (S := Set.Iio 0) measurableSet_Iio
  have vz := valid T (measurableSet_singleton 0)
  have vs : ValidBorel T (fun t => chi (Set.Ioi 0) t + chi (Set.Iio 0) t) := by
    refine ⟨vp.1.add vn.1, 2, fun t _ => ?_⟩
    simp only [chi]
    split <;> split <;> norm_num [← two_mul]
  have eq : (fun t => chi (Set.Ioi 0) t + chi (Set.Iio 0) t + chi {0} t) = fun _ => (1 : ℂ) := by
    funext t
    rcases lt_trichotomy t 0 with ht | ht | ht
    · simp [chi, ht, ht.le, ht.ne]
    · simp [chi, ht]
    · simp [chi, ht, ht.le, ht.ne']
  rw [high, high, U23.spectral_neg_Ioi F hs, neg_zero]
  unfold II1.spectral II1.fc
  rw [← F.borel.sum hs vp vn, ← F.borel.sum hs vs vz, eq, F.borel.scalar hs, one_smul]

theorem inertia_identity (hp : Projection p) (hc : InCorner p T) (hs : star T = T) :
    F.tr p - max (F.tr (F.fcCorner p T (chi (Set.Ioi 0))))
      (F.tr (F.fcCorner p T (chi (Set.Iio 0)))) =
    F.tr (F.fcCorner p T (chi {0})) + min (F.tr (F.fcCorner p T (chi (Set.Ioi 0))))
      (F.tr (F.fcCorner p T (chi (Set.Iio 0)))) := by
  rw [← highCorner F hp hc hs, ← lowCorner F hp hc hs, U05.kernel_eq F hp hc hs, map_sub,
    map_sub, F.traceFacts.one]
  have total := congrArg F.tr (splitSpectrum F hs)
  rw [map_add, map_add, F.traceFacts.one] at total
  linarith only [total, min_add_max (F.tr (high F T)) (F.tr (high F (-T)))]

private theorem gramKernel {a b r s : M} (hp : Projection p) (hr : Projection r)
    (hs : Projection s) (ha : r * a = a) (hb : s * b = b) (le : F.tr s ≤ F.tr r)
    {t : ℝ} (ht : 0 ≤ t) (bound : t ≤ F.tr p - F.tr r) :
    ∃ e, Piece e p ∧ F.tr e = t ∧ comp e (star a * a) = comp e (star b * b) := by
  obtain ⟨d, v, hd, hv⟩ := F.compareProj hs hr le
  obtain ⟨e, he, te, zero⟩ := F.kernelSlice hp hr (a - v * b) t ht bound
  have fix : r * v = v := by rw [← hv.onDst, ← mul_assoc, hd.left]
  rw [mul_sub, ha, ← mul_assoc r, fix, sub_mul, mul_assoc v] at zero
  have eq := sub_eq_zero.mp zero
  have aux (x : M) : comp e (star x * x) = star (x * e) * (x * e) := by
    simp only [comp, star_mul, he.proj.sa, mul_assoc]
  refine ⟨e, he, te, ?_⟩
  rw [aux, aux, eq, star_mul v, mul_assoc, ← mul_assoc (star v), hv.initial, ← mul_assoc s, hb]

private theorem inertiaCut (hp : Projection p) (hc : InCorner p T) (hs : star T = T)
    {t : ℝ} (ht : 0 ≤ t) (pos : t ≤ F.tr p - F.tr (high F T))
    (neg : t ≤ F.tr p - F.tr (high F (-T))) :
    ∃ e, Piece e p ∧ F.tr e = t ∧ comp e T = 0 := by
  have hn : star (-T) = -T := by rw [star_neg, hs]
  have hpos := highPiece F hp hc hs
  have hneg := highPiece F hp (show InCorner p (-T) by simp [InCorner, hc.1, hc.2]) hn
  obtain ⟨a, ha, sa⟩ := gram F hs
  obtain ⟨b, hb, sb⟩ := gram F hn
  have zero : T * F.spectral T {0} = 0 := by
    have eq : (fun t : ℝ => (t : ℂ) * chi {0} t) = fun _ => (0 : ℂ) := by
      funext t
      by_cases h : t = 0 <;> simp [chi, h]
    have hx := F.borel.prod hs (coordValid T) (valid T (measurableSet_singleton 0))
    rw [eq, F.borel.scalar hs, zero_smul, F.borel.coord hs] at hx
    exact hx.symm
  have decomp : star a * a - star b * b = T := by
    rw [sa, sb, neg_mul, sub_neg_eq_add, ← mul_add, ← add_zero (T * _), ← zero,
      ← mul_add, splitSpectrum F hs, mul_one]
  suffices ∃ e, Piece e p ∧ F.tr e = t ∧ comp e (star a * a) = comp e (star b * b) by
    obtain ⟨e, he, te, eq⟩ := this
    exact ⟨e, he, te, by rw [← decomp, comp_sub, eq, sub_self]⟩
  rcases le_total (F.tr (high F (-T))) (F.tr (high F T)) with le | le
  · exact gramKernel F hp hpos.proj hneg.proj ha hb le ht pos
  · obtain ⟨e, he, te, eq⟩ := gramKernel F hp hneg.proj hpos.proj hb ha le ht neg
    exact ⟨e, he, te, eq.symm⟩

theorem inertia_attained (hp : Projection p) (hc : InCorner p T) (hs : star T = T) :
    ∃ e : M, Piece e p ∧ comp e T = 0 ∧
      F.tr e = F.tr (F.fcCorner p T (chi {0})) +
        min (F.tr (F.fcCorner p T (chi (Set.Ioi 0)))) (F.tr (F.fcCorner p T (chi (Set.Iio 0)))) := by
  rw [← inertia_identity F hp hc hs, ← highCorner F hp hc hs, ← lowCorner F hp hc hs]
  have pos := F.piece_trace (highPiece F hp hc hs) hp
  have neg := F.piece_trace (highPiece F hp (show InCorner p (-T) by simp [InCorner, hc.1, hc.2])
    (by rw [star_neg, hs])) hp
  obtain ⟨e, he, te, hz⟩ := inertiaCut F hp hc hs (sub_nonneg.mpr (max_le pos neg))
    (sub_le_sub_left (le_max_left _ _) _) (sub_le_sub_left (le_max_right _ _) _)
  exact ⟨e, he, hz, te⟩

def stepSign (t s : ℝ) : ℝ := if s ≤ t then -1 else 1

private theorem sign (t : ℝ) : U11.SignFun (stepSign t) := by
  refine ⟨Measurable.ite (measurableSet_Iic (a := t)) measurable_const measurable_const, ?_⟩
  intro s
  unfold stepSign
  split <;> simp

private theorem stepDist {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (volume (U11.diffSet (stepSign s) (stepSign t))).toReal = |s - t| := by
  have eq : U11.diffSet (stepSign s) (stepSign t) = Set.Ioc (min s t) (max s t) := by
    ext x
    simp only [U11.diffSet, Set.mem_setOf_eq, Set.mem_Ioc, stepSign, min_lt_iff, le_max_iff]
    rcases le_or_gt x s with h | h <;> rcases le_or_gt x t with k | k
    · simp [h, k, not_lt.mpr h, not_lt.mpr k]
    · norm_num [h, not_le.mpr k, k, lt_of_le_of_lt ht.1 k, h.trans hs.2]
    · norm_num [k, not_le.mpr h, h, lt_of_le_of_lt hs.1 h, k.trans ht.2]
    · simp [not_le.mpr h, not_le.mpr k]
  rw [eq, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (min_le_max))]
  rcases le_total s t with h | h
  · rw [min_eq_left h, max_eq_right h, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_left h, abs_of_nonneg (sub_nonneg.mpr h)]

private theorem equalPoint (a b : ℝ → ℝ) (ha : ContinuousOn a (Set.Icc 0 1))
    (hb : ContinuousOn b (Set.Icc 0 1)) (he : a 1 = b 0) (hf : b 1 = a 0) :
    ∃ t, a t = b t := by
  have hc : ContinuousOn (fun t => a t - b t) (Set.Icc 0 1) := ha.sub hb
  suffices 0 ∈ (fun t => a t - b t) '' Set.Icc (0 : ℝ) 1 by
    obtain ⟨t, _, eq⟩ := this
    exact ⟨t, sub_eq_zero.mp eq⟩
  rcases le_total (a 0) (b 0) with le | le
  · apply intermediate_value_Icc zero_le_one hc
    exact ⟨by linarith, by linarith⟩
  · apply intermediate_value_Icc' zero_le_one hc
    exact ⟨by linarith, by linarith⟩

private theorem continuousMass (hs : star T = T) (path : ℝ → M)
    (hp : ∀ t, Projection (path t)) (ht : ∀ t, F.tr (path t) = 1/2)
    (rank : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F.rk (path s - path t) = |s-t|) :
    ContinuousOn (fun t => F.tr (high F (comp (path t) T))) (Set.Icc 0 1) := by
  apply LipschitzOnWith.continuousOn (K := 2)
  apply LipschitzOnWith.of_dist_le_mul
  intro s h₁ t h₂
  have le := U16.abs_openTail_comp_sub_le F (hp s) (hp t) ((ht s).trans (ht t).symm) hs 0
  rw [rank s h₁ t h₂] at le
  simp only [Real.dist_eq, NNReal.coe_ofNat, highCorner F (hp s) (corner (hp s) T) (compSA (hp s) hs),
    highCorner F (hp t) (corner (hp t) T) (compSA (hp t) hs)]
  exact le

private theorem balancedHalf (pair : U10.SymPair F A B) (hs : star T = T) :
    ∃ p, Projection p ∧ F.tr p = 1/2 ∧ comp p A = 0 ∧ comp p B = 0 ∧
      comp (1-p) A = 0 ∧ comp (1-p) B = 0 ∧
      F.tr (high F (comp p T)) = F.tr (high F (comp (1-p) T)) := by
  obtain ⟨flip, src, cols, upper, scale, alg, u, path⟩ := U11.result F pair
  let left := fun t => U11.half F src u cols (stepSign t)
  let right := fun t => 1 - left t
  have rank : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      F.rk (left s - left t) = |s-t| := by
    intro s hs t ht
    exact (path.rankHalf (sign s) (sign t)).trans (stepDist hs ht)
  have cl := continuousMass F hs left (fun t => (path.atSign (sign t)).proj)
    (fun t => (path.atSign (sign t)).tr) rank
  have cr := continuousMass F hs right (fun t => (path.atSign (sign t)).compl)
    (fun t => (path.atSign (sign t)).trCompl) (by
      intro s hs t ht
      rw [show right s - right t = left t - left s by unfold right; abel, rank t ht s hs, abs_sub_comm])
  have endSign : U11.diffSet (stepSign 1) (-stepSign 0) = ∅ := by
    apply Set.Subset.antisymm _ (Set.empty_subset _)
    rintro x ⟨⟨hx, hy⟩, ne⟩
    exfalso
    exact ne (by simp [stepSign, hy, not_le.mpr hx])
  have swap : left 1 = right 0 :=
    (path.congr (sign 1) (sign 0).neg (by rw [endSign, measure_empty])).2.2.1.trans
      (path.atSign (sign 0)).swap
  have rev : right 1 = left 0 := by change 1 - left 1 = _; rw [swap]; exact sub_sub_cancel _ _
  obtain ⟨t, eq⟩ := equalPoint _ _ cl cr (by rw [swap]) (by rw [rev])
  have spec := path.atSign (sign t)
  exact ⟨left t, spec.proj, spec.tr, spec.zeroA, spec.zeroB, spec.zeroA', spec.zeroB', eq⟩

theorem quarter_existence_sym {X : Fin 3 → M} (hX : SymInput F.tr X) :
    ∃ e f : M, Projection e ∧ Projection f ∧ e * f = 0 ∧
      F.tr e = 1 / 4 ∧ F.tr f = 1 / 4 ∧ ZeroOn X e ∧ ZeroOn X f := by
  have pair : U10.SymPair F (X 0) (X 1) :=
    ⟨(hX 0).1, (hX 0).2.1, (hX 0).2.2, (hX 1).1, (hX 1).2.1, (hX 1).2.2⟩
  have hs := (hX 2).1
  obtain ⟨p, hp, tp, pa, pb, qa, qb, eq⟩ := balancedHalf F pair hs
  have hq := complement hp
  have tq : F.tr (1-p) = 1/2 := by rw [map_sub, F.traceFacts.one, tp]; norm_num
  obtain ⟨w, G, chart⟩ := U12.mirrorChart F hX hp tp pa pb qa qb
  have mirror {S : Set ℝ} := U23.intervalMass_equiv F (S := S) chart.equiv (corner hq (X 2)) (compSA hq hs)
    chart.mirror
  have mp := mirror (S := Set.Ioi 0) measurableSet_Ioi
  have mn := mirror (S := Set.Iio 0) measurableSet_Iio
  rw [show Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 by ext; simp] at mp
  rw [show Neg.neg ⁻¹' Set.Iio (0 : ℝ) = Set.Ioi 0 by ext; simp] at mn
  unfold U16.intervalMass at mp mn
  rw [← highCorner F hq (corner hq _) (compSA hq hs), ← lowCorner F hp (corner hp _) (compSA hp hs)] at mp
  rw [← lowCorner F hq (corner hq _) (compSA hq hs), ← highCorner F hp (corner hp _) (compSA hp hs)] at mn
  have total := inertia_identity F hp (corner hp _) (compSA hp hs)
  rw [← highCorner F hp (corner hp _) (compSA hp hs), ← lowCorner F hp (corner hp _) (compSA hp hs),
    ← mp, ← eq, min_self, max_self] at total
  have nonneg := F.traceFacts.nonneg (U05.spectral_piece F hp (corner hp _) (compSA hp hs)
    (measurableSet_singleton 0)).proj
  obtain ⟨e, he, te, ce⟩ := inertiaCut F hp (corner hp _) (compSA hp hs) (t := 1/4)
    (by norm_num) (by linarith) (by linarith)
  obtain ⟨f, hf, tf, cf⟩ := inertiaCut F hq (corner hq _) (compSA hq hs) (t := 1/4)
    (by norm_num) (by linarith) (by linarith)
  rw [nested he] at ce
  rw [nested hf] at cf
  refine ⟨e, f, he.proj, hf.proj, separated he hf, te, tf, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact inheritZero he pa
    · exact inheritZero he pb
    · exact ce
  · intro i
    fin_cases i
    · exact inheritZero hf qa
    · exact inheritZero hf qb
    · exact cf

theorem quarter_existence_half {P : Fin 3 → M} (hP : HalfInput F.tr P) :
    ∃ e f : M, Projection e ∧ Projection f ∧ e * f = 0 ∧
      F.tr e = 1 / 4 ∧ F.tr f = 1 / 4 ∧
      (∀ i, comp e (P i) = (1 / 2 : ℝ) • e) ∧
      (∀ i, comp f (P i) = (1 / 2 : ℝ) • f) := by
  obtain ⟨e, f, he, hf, ef, te, tf, ce, cf⟩ := quarter_existence_sym F (U01.center_sym_II1 F hP)
  exact ⟨e, f, he, hf, ef, te, tf, fun i => (centered_zero_iff he i).mp (ce i),
    fun i => (centered_zero_iff hf i).mp (cf i)⟩

theorem quarter_sharpness_half :
    ∃ P : Fin 3 → M, HalfInput F.tr P ∧ (∀ i j, P i * P j = P j * P i) ∧
      ∀ e, Projection e → (∀ i, comp e (P i) = (1/2 : ℝ) • e) → F.tr e ≤ 1/4 := by
  obtain ⟨Q, hQ, tQ⟩ := U03.four_atoms F
  obtain ⟨hP, sum⟩ := U03.pair_sums F hQ tQ
  refine ⟨fun i => Q 0 + Q i.succ, hP, ?_, ?_⟩
  · have comm (i j : Fin 4) : Commute (Q i) (Q j) := by
      by_cases h : i = j
      · subst j; exact Commute.refl _
      · exact (hQ.sep i j h).trans (hQ.sep j i (Ne.symm h)).symm
    intro i j
    exact ((comm 0 0).add_right (comm 0 j.succ)).add_left
      ((comm i.succ 0).add_right (comm i.succ j.succ))
  · intro e he hc
    exact tetrahedron_bound F.traceFacts he (hQ.proj 0) (tQ 0) sum (hc 0) (hc 1) (hc 2)

theorem quarter_sharpness_sym :
    ∃ X : Fin 3 → M, SymInput F.tr X ∧ (∀ i j, X i * X j = X j * X i) ∧
      ∀ e, Projection e → ZeroOn X e → F.tr e ≤ 1/4 := by
  obtain ⟨P, hp, comm, bound⟩ := quarter_sharpness_half F
  refine ⟨center P, U01.center_sym_II1 F hp, ?_, fun e he hz =>
    bound e he (fun i => (centered_zero_iff he i).mp (hz i))⟩
  intro i j
  simp only [center, two_smul, sub_mul, mul_sub, add_mul, mul_add, mul_one, one_mul, comm i j]
  abel

theorem corollary_two :
    (∀ A B : M, U10.SymPair F A B → ∃ e f, Projection e ∧ Projection f ∧ e * f = 0 ∧
      e + f = 1 ∧ F.tr e = 1/2 ∧ F.tr f = 1/2 ∧ comp e A = 0 ∧ comp e B = 0 ∧
      comp f A = 0 ∧ comp f B = 0) ∧
    (∀ A : M, star A = A → A * A = 1 → F.tr A = 0 →
      ∀ e, Projection e → comp e A = 0 → F.tr e ≤ 1/2) := by
  constructor
  · intro A B pair
    obtain ⟨flip, p, cols, upper, spec, _⟩ := U10.result F pair
    exact ⟨p, 1-p, spec.proj, spec.compl, by rw [mul_sub, mul_one, spec.proj.sq, sub_self],
      add_sub_cancel _ _, spec.tr, spec.trCompl, spec.first.left, spec.second.left,
      spec.first.right, spec.second.right⟩
  · intro A sa sq tr e he hz
    have hp : Projection (U10.half A) := by
      rw [(U10.half_spectral F sa sq).1]
      exact F.spectral_proj sa measurableSet_Ioi
    have le := compression_trace_le F.traceFacts he hp (t := 1/2) (by norm_num)
      (by rw [U10.half, comp_smul, comp_add, comp_id he, hz, add_zero])
    simpa [U10.half, F.traceFacts.one, tr] using le

def varTraceBound (α : ℝ) : ℝ :=
  if α = 0 then 1 / 4
  else if |α| = 1 then 1 / 2
  else min ((1 - |α|) / 4) (|α| / 2)

private theorem parallelogram (x y : M) :
    F.n2sq (x + y) ≤ 2 * (F.n2sq x + F.n2sq y) := by
  have hn := F.n2sq_nonneg (x - y)
  simp only [II1.n2sq, star_sub, star_add, sub_mul, add_mul, mul_add, mul_sub, map_sub, map_add] at hn ⊢
  linarith

private theorem n2proj (hp : Projection p) (x : M) :
    F.n2sq (p * x) = F.tr (star x * p * x) := by
  rw [II1.n2sq, star_mul, hp.sa, ← mul_assoc, mul_assoc _ p p, hp.sq]

private theorem negEstimate {P k : M} {q : ℝ} (hp : Projection p) (hP : Projection P)
    (fix : high F (comp p (q • (1 : M) - P)) * k = p * k) :
    F.n2sq (P * (p * k)) ≤ q * F.n2sq (p * k) := by
  have sa : star (q • (1 : M) - P) = q • (1 : M) - P := by simp [star_smul, hP.sa]
  obtain ⟨a, _, eq⟩ := gram F (compSA hp sa)
  have hn := F.n2sq_nonneg (a * k)
  rw [II1.n2sq, star_mul, mul_assoc, ← mul_assoc (star a), eq, mul_assoc (comp _ _), fix,
    ← mul_assoc (comp _ _), (corner hp _).2, comp_sub, comp_smul, comp_id hp,
    sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, map_sub, map_smul, smul_eq_mul] at hn
  rw [n2proj F hP, n2proj F hp, star_mul, hp.sa]
  simp only [comp, mul_assoc] at hn ⊢
  exact sub_nonneg.mp hn

private theorem sumBound {P : M} {q : ℝ} (hp : Projection p) (hP : Projection P) (hq : q < 1/2) :
    F.tr (high F (comp p (q • (1 : M) - P))) +
      F.tr (high F (comp (1-p) (q • (1 : M) - P))) ≤ 1 - F.tr P := by
  let D := q • (1 : M) - P
  have sa : star D = D := by simp [D, star_smul, hP.sa]
  have hr := complement hp
  let a := high F (comp p D)
  let b := high F (comp (1-p) D)
  have ha : Piece a p := highPiece F hp (corner hp D) (compSA hp sa)
  have hb : Piece b (1-p) := highPiece F hr (corner hr D) (compSA hr sa)
  obtain ⟨k, hk, kp, _, _, bound⟩ := U06.meet F (merge_proj ha.proj hb.proj (separated ha hb)) hP
  have fa : a * k = p * k := by
    have pb : p * b = 0 := separated ⟨hp, hp.sq, hp.sq⟩ hb
    calc
      _ = p * ((a+b) * k) := by rw [← mul_assoc, mul_add, ha.left, pb, add_zero]
      _ = _ := by rw [hk.left]
  have fb : b * k = (1-p) * k := by
    rw [sub_mul, one_mul, ← fa, eq_sub_iff_add_eq, add_comm, ← add_mul, hk.left]
  have first := negEstimate F (q := q) hp hP fa
  have second := negEstimate F (q := q) hr hP fb
  have lower := parallelogram F (P * (p*k)) (P * ((1-p)*k))
  rw [← mul_add, ← add_mul, add_sub_cancel, one_mul, kp.left, II1.n2sq, hk.proj.sa, hk.proj.sq] at lower
  have sum : F.n2sq (p*k) + F.n2sq ((1-p)*k) = F.tr k := by
    rw [n2proj F hp, n2proj F hr, ← map_add, ← add_mul, ← mul_add, add_sub_cancel,
      mul_one, hk.proj.sa, hk.proj.sq]
  have small : F.tr k ≤ 0 := by
    by_contra! pos
    have le := add_le_add first second
    rw [← mul_add, sum] at le
    nlinarith only [le, lower, mul_lt_mul_of_pos_right hq pos]
  rw [map_add] at bound
  change F.tr a + F.tr b ≤ _
  linarith only [bound, small]

private theorem singleBound {P : M} {q : ℝ} (hp : Projection p) (hP : Projection P) (hq : 0 ≤ q) :
    F.tr (high F (-(comp p (q • (1 : M) - P)))) ≤ F.tr P := by
  have sa : star (-(comp p (q • (1 : M) - P))) = -(comp p (q • (1 : M) - P)) := by
    rw [star_neg, compSA hp (by simp [star_smul, hP.sa])]
  have ha := highPiece F hp (by simpa only [InCorner, mul_neg, neg_mul, neg_inj] using
    (corner hp (q • (1 : M) - P))) sa
  obtain ⟨k, hk, kp, _, _, bound⟩ := U06.meet F ha.proj (complement hP)
  have zero : P * k = 0 := by
    have eq := kp.left
    rw [sub_mul, one_mul] at eq
    exact sub_eq_self.mp eq
  have kz := strictHigh F sa hk.left (by
    rw [hk.proj.sa, mul_neg, neg_mul, show k * comp p (q • (1 : M) - P) * k =
      comp k (q • (1 : M) - P) from nested (hk.trans ha) _, comp_sub, comp_smul,
      comp_id hk.proj, comp, mul_assoc, zero, mul_zero, sub_zero, map_neg, map_smul, smul_eq_mul]
    exact neg_nonpos.mpr (mul_nonneg hq (F.traceFacts.nonneg hk.proj)))
  rw [kz, map_zero, map_sub, F.traceFacts.one] at bound
  linarith only [bound]

private theorem projectionPair (pair : U10.SymPair F A B) {P : M} (hP : Projection P)
    {q t : ℝ} (tr : F.tr P = q) (hq : 0 ≤ q) (small : q < 1/2)
    (ht : 0 ≤ t) (lo : t ≤ q/2) (hi : t ≤ 1/2-q) :
    ∃ e f : M, Projection e ∧ Projection f ∧ e * f = 0 ∧ F.tr e = t ∧ F.tr f = t ∧
      comp e A = 0 ∧ comp e B = 0 ∧ comp e P = q • e ∧
      comp f A = 0 ∧ comp f B = 0 ∧ comp f P = q • f := by
  let D := q • (1 : M) - P
  have sa : star D = D := by simp [D, star_smul, hP.sa]
  obtain ⟨p, hp, tp, pa, pb, ra, rb, eq⟩ := balancedHalf F pair sa
  have hr := complement hp
  have tr' : F.tr (1-p) = 1/2 := by rw [map_sub, F.traceFacts.one, tp]; norm_num
  have total : F.tr (high F (comp p D)) + F.tr (high F (comp (1-p) D)) ≤ 1 - q := by
    simpa only [tr] using sumBound F hp hP small
  have cut {r : M} (hr : Projection r) (mass : F.tr r = 1/2)
      (bound : F.tr (high F (comp r D)) ≤ (1-q)/2) :
      ∃ e, Piece e r ∧ F.tr e = t ∧ comp e P = q • e := by
    have other : F.tr (high F (-(comp r D))) ≤ q := (singleBound F hr hP hq).trans_eq tr
    obtain ⟨e, he, te, ce⟩ := inertiaCut F hr (corner hr D) (compSA hr sa) ht
      (by linarith only [mass, bound, lo]) (by linarith only [mass, other, hi])
    rw [nested he] at ce
    unfold D at ce
    rw [comp_sub, comp_smul, comp_id he.proj] at ce
    exact ⟨e, he, te, (sub_eq_zero.mp ce).symm⟩
  obtain ⟨e, he, te, ce⟩ := cut hp tp (by linarith only [eq, total])
  obtain ⟨f, hf, tf, cf⟩ := cut hr tr' (by linarith only [eq, total])
  exact ⟨e, f, he.proj, hf.proj, separated he hf, te, tf, inheritZero he pa, inheritZero he pb,
    ce, inheritZero hf ra, inheritZero hf rb, cf⟩

private theorem negativeExistence {α : ℝ} (lower : -1 ≤ α) (upper : α < 0)
    (pair : U10.SymPair F A B) (hC : star C = C ∧ C*C = 1) (tc : F.tr C = α) :
    ∃ e f : M, Projection e ∧ Projection f ∧ e * f = 0 ∧
      F.tr e = varTraceBound α ∧ F.tr f = varTraceBound α ∧
      comp e A = 0 ∧ comp e B = 0 ∧ comp e C = α • e ∧
      comp f A = 0 ∧ comp f B = 0 ∧ comp f C = α • f := by
  let q := (1 + α) / 2
  have hp : Projection (U10.half C) := by
    rw [(U10.half_spectral F hC.1 hC.2).1]
    exact F.spectral_proj hC.1 measurableSet_Ioi
  have tp : F.tr (U10.half C) = q := by
    rw [U10.half, map_smul, smul_eq_mul, map_add, F.traceFacts.one, tc]
    unfold q
    ring
  have convert {e : M} (he : Projection e) (hc : comp e (U10.half C) = q • e) :
      comp e C = α • e := by
    have eq : C = (2 : ℝ) • U10.half C - 1 := by unfold U10.half; module
    calc
      _ = comp e ((2 : ℝ) • U10.half C - 1) := congrArg (comp e) eq
      _ = _ := by rw [comp_sub, comp_smul, comp_id he, hc]; unfold q; module
  rcases lower.eq_or_lt with eq | lt
  · subst eq
    have zero := F.proj_zero hp (by rw [tp]; unfold q; norm_num)
    have null (x : M) : comp x (U10.half C) = q • x := by rw [zero]; norm_num [q, comp]
    obtain ⟨e, f, he, hf, ef, _, te, tf, ea, eb, fa, fb⟩ := (corollary_two F).1 A B pair
    rw [show varTraceBound (-1) = 1/2 by norm_num [varTraceBound]]
    exact ⟨e, f, he, hf, ef, te, tf, ea, eb, convert he (null e), fa, fb, convert hf (null f)⟩
  · have bound : varTraceBound α = min (q/2) (1/2-q) := by
      rw [varTraceBound, if_neg upper.ne, abs_of_neg upper, if_neg (by linarith : -α ≠ 1)]
      unfold q
      congr 1 <;> ring
    have hq : 0 ≤ q := by unfold q; linarith
    have small : q < 1/2 := by unfold q; linarith
    rw [bound]
    obtain ⟨e, f, he, hf, ef, te, tf, ea, eb, ec, fa, fb, fc⟩ := projectionPair F pair hp tp hq small
      (le_min (by linarith : 0 ≤ q/2) (by linarith : 0 ≤ 1/2-q)) (min_le_left _ _) (min_le_right _ _)
    exact ⟨e, f, he, hf, ef, te, tf, ea, eb, convert he ec, fa, fb, convert hf fc⟩

theorem variable_trace_existence {α : ℝ} (hα : -1 ≤ α ∧ α ≤ 1)
    (hA : star A = A ∧ A*A = 1) (hB : star B = B ∧ B*B = 1) (hC : star C = C ∧ C*C = 1)
    (ta : F.tr A = 0) (tb : F.tr B = 0) (tc : F.tr C = α) :
    ∃ e f : M, Projection e ∧ Projection f ∧ e * f = 0 ∧
      F.tr e = varTraceBound α ∧ F.tr f = varTraceBound α ∧
      comp e A = 0 ∧ comp e B = 0 ∧ comp e C = α • e ∧
      comp f A = 0 ∧ comp f B = 0 ∧ comp f C = α • f := by
  have pair : U10.SymPair F A B := ⟨hA.1, hA.2, ta, hB.1, hB.2, tb⟩
  rcases lt_trichotomy α 0 with neg | zero | pos
  · exact negativeExistence F hα.1 neg pair hC tc
  · subst zero
    have hx : SymInput F.tr ![A, B, C] := by
      intro i
      fin_cases i
      · exact ⟨hA.1, hA.2, ta⟩
      · exact ⟨hB.1, hB.2, tb⟩
      · exact ⟨hC.1, hC.2, tc⟩
    obtain ⟨e, f, he, hf, ef, te, tf, ce, cf⟩ := quarter_existence_sym F hx
    simp only [zero_smul, varTraceBound, if_true]
    exact ⟨e, f, he, hf, ef, te, tf, ce 0, ce 1, ce 2, cf 0, cf 1, cf 2⟩
  · obtain ⟨e, f, he, hf, ef, te, tf, ea, eb, ec, fa, fb, fc⟩ :=
      negativeExistence F (neg_le_neg hα.2) (neg_lt_zero.mpr pos) pair (C := -C)
        ⟨by rw [star_neg, hC.1], by rw [neg_mul_neg, hC.2]⟩ (by rw [map_neg, tc])
    simp only [varTraceBound, abs_neg, neg_eq_zero] at te tf
    simp only [comp, mul_neg, neg_mul, neg_smul, neg_inj] at ec fc
    exact ⟨e, f, he, hf, ef, te, tf, ea, eb, ec, fa, fb, fc⟩

def TraceObstruction (α t : ℝ) : Prop :=
  ∃ A B C : M, (star A = A ∧ A*A = 1) ∧ (star B = B ∧ B*B = 1) ∧
    (star C = C ∧ C*C = 1) ∧ F.tr A = 0 ∧ F.tr B = 0 ∧ F.tr C = α ∧
    ∀ e, Projection e → comp e A = 0 → comp e B = 0 → comp e C = α • e → F.tr e ≤ t

private theorem fromProjections {R S P : M} {q t : ℝ}
    (hr : Projection R) (hs : Projection S) (hp : Projection P)
    (tr : F.tr R = 1/2) (ts : F.tr S = 1/2) (tp : F.tr P = q)
    (bound : ∀ e, Projection e → comp e R = (1/2 : ℝ) • e → comp e S = (1/2 : ℝ) • e →
      comp e P = q • e → F.tr e ≤ t) : TraceObstruction F (2*q-1) t := by
  let sym := fun x : M => (2 : ℝ) • x - 1
  have spec {x : M} (hx : Projection x) : star (sym x) = sym x ∧ sym x * sym x = 1 := by
    constructor
    · simp [sym, star_smul, hx.sa]
    · unfold sym
      rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hx.sq, one_mul, mul_one]
      module
  have trace (x : M) : F.tr (sym x) = 2 * F.tr x - 1 := by
    unfold sym
    rw [map_sub, map_smul, smul_eq_mul, F.traceFacts.one]
  refine ⟨sym R, sym S, sym P, spec hr, spec hs, spec hp, by rw [trace, tr]; norm_num,
    by rw [trace, ts]; norm_num, by rw [trace, tp], ?_⟩
  intro e he er es ep
  apply bound e he
  · exact (centered_zero_iff (P := fun _ => R) he 0).mp er
  · exact (centered_zero_iff (P := fun _ => S) he 0).mp es
  · unfold sym at ep
    rw [comp_sub, comp_smul, comp_id he] at ep
    calc
      _ = (1/2 : ℝ) • (((2 : ℝ) • comp e P - e) + e) := by module
      _ = _ := by rw [ep]; module

private theorem projectionExamples {q : ℝ} (hq : 0 < q) (small : q < 1/2) :
    TraceObstruction F (2*q-1) (q/2) ∧ TraceObstruction F (2*q-1) (1/2-q) := by
  obtain ⟨P, hp, tp⟩ := F.dimensionRange q hq.le (by linarith)
  have hc := complement hp
  have tc : F.tr (1-P) = 1-q := by rw [map_sub, F.traceFacts.one, tp]
  constructor
  · obtain ⟨a, ha, ta⟩ := F.cuts hp (q/2) (by linarith) (by linarith)
    obtain ⟨b, hb, tb⟩ := F.cuts hc ((1-q)/2) (by linarith) (by linarith)
    have hd := hb.compl hc
    apply fromProjections F (merge_proj ha.proj hb.proj (separated ha hb))
      (merge_proj ha.proj hd.proj (separated ha hd)) hp
      (by rw [map_add, ta, tb]; ring) (by rw [map_add, map_sub, tc, ta, tb]; ring) tp
    intro e he er es ep
    apply (compression_trace_le F.traceFacts he ha.proj (t := q/2) (by linarith) _).trans_eq ta
    rw [comp_add] at er
    rw [comp_add, comp_sub, comp_sub, comp_id he, ep] at es
    calc
      _ = (1/2 : ℝ) • ((comp e a + comp e b) +
          (comp e a + (e - q • e - comp e b)) - (e - q • e)) := by module
      _ = _ := by rw [er, es]; module
  · obtain ⟨d, hd, td⟩ := F.cuts hc (1/2-q) (by linarith) (by linarith)
    have hr := merge_proj hp hd.proj (separated ⟨hp, hp.sq, hp.sq⟩ hd)
    have tr : F.tr (P+d) = 1/2 := by rw [map_add, tp, td]; ring
    apply fromProjections F hr hr hp tr tr tp
    intro e he er _ ep
    apply (compression_trace_le F.traceFacts he hd.proj (t := 1/2-q) (by linarith) _).trans_eq td
    rw [comp_add, ep] at er
    rw [sub_smul, ← er, add_sub_cancel_left]

private theorem reflectObstruction {α t : ℝ} (h : TraceObstruction F α t) :
    TraceObstruction F (-α) t := by
  obtain ⟨A, B, C, ha, hb, hc, ta, tb, tc, bound⟩ := h
  refine ⟨A, B, -C, ha, hb, ⟨by rw [star_neg, hc.1], by rw [neg_mul_neg, hc.2]⟩,
    ta, tb, by rw [map_neg, tc], ?_⟩
  intro e he ea eb ec
  apply bound e he ea eb
  simpa only [comp, mul_neg, neg_mul, neg_smul, neg_inj] using ec

theorem variable_trace_sharpness {α : ℝ} (hα : -1 < α ∧ α < 1 ∧ α ≠ 0) :
    TraceObstruction F α ((1 - |α|) / 4) ∧ TraceObstruction F α (|α| / 2) := by
  have pos := abs_pos.mpr hα.2.2
  have lt : |α| < 1 := abs_lt.mpr ⟨hα.1, hα.2.1⟩
  obtain ⟨first, second⟩ := projectionExamples F (q := (1-|α|)/2) (by linarith) (by linarith)
  rw [show 2*((1-|α|)/2)-1 = -|α| by ring] at first second
  rw [show (1-|α|)/2/2 = (1-|α|)/4 by ring] at first
  rw [show 1/2-(1-|α|)/2 = |α|/2 by ring] at second
  rcases le_total α 0 with neg | nonneg
  · rw [show -|α| = α by rw [abs_of_nonpos neg, neg_neg]] at first second
    exact ⟨first, second⟩
  · have one := reflectObstruction F first
    have two := reflectObstruction F second
    rw [neg_neg, abs_of_nonneg nonneg] at one two
    rw [abs_of_nonneg nonneg]
    exact ⟨one, two⟩

theorem result :
    (∀ X : Fin 3 → M, SymInput F.tr X →
      ∃ e f : M, Projection e ∧ Projection f ∧ e * f = 0 ∧ F.tr e = 1/4 ∧ F.tr f = 1/4 ∧
        ZeroOn X e ∧ ZeroOn X f) ∧
    (∃ X : Fin 3 → M, SymInput F.tr X ∧ (∀ i j, X i * X j = X j * X i) ∧
      ∀ e, Projection e → ZeroOn X e → F.tr e ≤ 1/4) ∧
    ((∀ A B : M, U10.SymPair F A B → ∃ e f, Projection e ∧ Projection f ∧ e * f = 0 ∧
        e + f = 1 ∧ F.tr e = 1/2 ∧ F.tr f = 1/2 ∧ comp e A = 0 ∧ comp e B = 0 ∧
        comp f A = 0 ∧ comp f B = 0) ∧
      (∀ A : M, star A = A → A * A = 1 → F.tr A = 0 →
        ∀ e, Projection e → comp e A = 0 → F.tr e ≤ 1/2)) ∧
    (∀ α : ℝ, -1 ≤ α ∧ α ≤ 1 → ∀ A B C : M,
      (star A = A ∧ A*A = 1) → (star B = B ∧ B*B = 1) → (star C = C ∧ C*C = 1) →
      F.tr A = 0 → F.tr B = 0 → F.tr C = α →
      ∃ e f : M, Projection e ∧ Projection f ∧ e * f = 0 ∧
        F.tr e = varTraceBound α ∧ F.tr f = varTraceBound α ∧
        comp e A = 0 ∧ comp e B = 0 ∧ comp e C = α • e ∧
        comp f A = 0 ∧ comp f B = 0 ∧ comp f C = α • f) ∧
    (∀ α : ℝ, -1 < α ∧ α < 1 ∧ α ≠ 0 →
      TraceObstruction F α ((1 - |α|) / 4) ∧ TraceObstruction F α (|α| / 2)) :=
  ⟨fun _ => quarter_existence_sym F, quarter_sharpness_sym F, corollary_two F,
    fun _ hα _ _ _ => variable_trace_existence F hα, fun _ => variable_trace_sharpness F⟩

end
end Compression.Work.Quarter
