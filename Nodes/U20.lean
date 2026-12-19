import Approved
import Nodes.U04
import Nodes.U06
import Nodes.U07
import Nodes.U09
import Nodes.U19
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Data.Fin.Tuple.Sort

/-! U20 · 小秩有理有限谱逼近。所有秩与质量均用全迹。
只在实直线上取可数交。算子、换基和切迹全为有限构造。 -/
open Compression Compression.Book Compression.Library MeasureTheory Filter Topology
namespace Compression.Work.U20
open U07
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
  {h X : M} {m : ℕ} {S T : Set ℝ}

/-! ### 角内谱投影与零点的质量 -/
private def P (h X : M) (S : Set ℝ) := F.fcCorner h X (chi S)

omit [WStarAlgebra M] in
private theorem valid (X : M) (hs : MeasurableSet S) : ValidBorel X (chi S) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

section Spectral
variable (hh : Projection h) (hc : InCorner h X) (hx : star X = X)
include hh hc hx

private theorem P_eq (hs : MeasurableSet S) : P F h X S = F.spectral X S * h := by
  unfold P II1.fcCorner comp II1.spectral
  rw [← F.fc_commute hx (hc.2.trans hc.1.symm) (valid X hs), mul_assoc, hh.sq]

private theorem P_piece (hs : MeasurableSet S) : Piece (P F h X S) h := by
  have com : F.spectral X S * h = h * F.spectral X S :=
    F.fc_commute hx (hc.2.trans hc.1.symm) (valid X hs)
  rw [P_eq F hh hc hx hs]
  have a := F.spectral_proj hx hs
  refine ⟨⟨?_,?_⟩, by rw [mul_assoc,hh.sq], by rw [← mul_assoc,← com,mul_assoc,hh.sq]⟩
  · rw [← mul_assoc, mul_assoc _ h, ← com, ← mul_assoc, a.sq, mul_assoc, hh.sq]
  · rw [star_mul,hh.sa,a.sa,com]

private theorem P_mul (hs : MeasurableSet S) (ht : MeasurableSet T) :
    P F h X S * P F h X T = P F h X (S ∩ T) := by
  rw [P_eq F hh hc hx hs, mul_assoc, (P_piece F hh hc hx ht).left,
    P_eq F hh hc hx ht, ← mul_assoc, P_eq F hh hc hx (hs.inter ht)]
  have eq : (fun t => chi S t * chi T t) = chi (S ∩ T) := by
    funext t
    by_cases a : t ∈ S <;> by_cases b : t ∈ T <;> simp [chi,a,b]
  unfold II1.spectral II1.fc
  rw [← F.borel.prod hx (valid X hs) (valid X ht), eq]

private theorem P_sub (hs : MeasurableSet S) (ht : MeasurableSet T) (st : S ⊆ T) :
    Piece (P F h X S) (P F h X T) :=
  ⟨(P_piece F hh hc hx hs).proj, by rw [P_mul F hh hc hx hs ht, Set.inter_eq_self_of_subset_left st],
    by rw [P_mul F hh hc hx ht hs, Set.inter_eq_self_of_subset_right st]⟩

private theorem P_red (hs : MeasurableSet S) :
    P F h X S * X = X * P F h X S := by
  have c : F.spectral X S * X = X * F.spectral X S := F.fc_commute hx rfl (valid X hs)
  rw [P_eq F hh hc hx hs, mul_assoc,hc.1,c,← mul_assoc,← c,mul_assoc,hc.2]

omit hh hc in
private theorem P_empty (h : M) : P F h X ∅ = 0 := by
  have eq : chi ∅ = fun _ => 0 := by ext1 t; simp [chi]
  simp [P, II1.fcCorner, comp, II1.fc, eq, F.borel.scalar hx]

omit hc in
private theorem P_univ : P F h X Set.univ = h := by
  have eq : chi Set.univ = fun _ => 1 := by ext1 t; simp [chi]
  simp [P, II1.fcCorner, comp, II1.fc, eq, F.borel.scalar hx,hh.sq]

omit hh hc in
private theorem P_union (h : M) (hs : MeasurableSet S) (ht : MeasurableSet T) (d : Disjoint S T) :
    P F h X (S ∪ T) = P F h X S + P F h X T := by
  have eq : chi (S ∪ T) = fun t => chi S t + chi T t := by
    funext t
    by_cases a : t ∈ S
    · simp [chi,a,Set.disjoint_left.mp d a]
    · by_cases b : t ∈ T
      · simp [chi,a,b]
      · simp [chi,a,b,show t ∉ S ∪ T from fun h => h.elim a b]
  unfold P II1.fcCorner comp II1.fc
  rw [eq,F.borel.sum hx (valid X hs) (valid X ht),mul_add,add_mul]

private theorem P_sep (hs : MeasurableSet S) (ht : MeasurableSet T) (d : Disjoint S T) :
    P F h X S * P F h X T = 0 := by
  rw [P_mul F hh hc hx hs ht,Set.disjoint_iff_inter_eq_empty.mp d,P_empty F hx]

/-- 局部标量误差。半径零时同时给出单点的精确公式。 -/
private theorem window (hs : MeasurableSet S) {a r : ℝ} (hr : 0 ≤ r)
    (ha : ∀ t ∈ S, |t-a| ≤ r) : ‖X * P F h X S - a • P F h X S‖ ≤ r := by
  have idv : ValidBorel X (fun t => (t : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖X‖, fun t ht => by simpa using ht⟩
  have cv : ValidBorel X (fun _ => -(a : ℂ)) := ⟨measurable_const,_, fun _ _ => le_rfl⟩
  have dv : ValidBorel X (fun t => (t : ℂ) + -(a : ℂ)) := by
    refine ⟨idv.1.add cv.1, ‖X‖ + |a|, fun t ht => (norm_add_le _ _).trans ?_⟩
    simpa using ht
  have bd (t : ℝ) (_ : |t| ≤ ‖X‖) : ‖((t : ℂ) + -(a : ℂ)) * chi S t‖ ≤ r := by
    by_cases tS : t ∈ S
    · simpa [chi,tS,← sub_eq_add_neg,← Complex.ofReal_sub] using ha t tS
    · simpa [chi,tS] using hr
  have b := F.borel.bound hx ⟨dv.1.mul (valid X hs).1,r,bd⟩ bd
  rw [F.borel.prod hx dv (valid X hs),F.borel.sum hx idv cv,F.borel.coord hx,
    F.borel.scalar hx,neg_smul,Complex.coe_smul,← sub_eq_add_neg,sub_mul,smul_mul_assoc,one_mul] at b
  have nh : ‖h‖ ≤ 1 := by
    have e : ‖h‖ * ‖h‖ = ‖h‖ := by rw [← CStarRing.norm_star_mul_self, hh.sa, hh.sq]
    nlinarith
  rw [P_eq F hh hc hx hs,← mul_assoc,← smul_mul_assoc,← sub_mul]
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) nh).trans b)

end Spectral

def cornerMeasure (h X : M) : Measure ℝ :=
  (F.borel.μ X).restrict ({0} : Set ℝ)ᶜ +
    ENNReal.ofReal (F.tr (F.fcCorner h X (chi {0}))) • Measure.dirac 0

theorem cornerMeasure_finite (h : M) (hx : star X = X) :
    IsFiniteMeasure (cornerMeasure F h X) := by
  haveI := F.borel.prob hx
  unfold cornerMeasure
  haveI : IsFiniteMeasure (ENNReal.ofReal (F.tr (F.fcCorner h X (chi {0}))) •
      Measure.dirac (0 : ℝ)) := by
    constructor
    simp [Measure.smul_apply]
  infer_instance

theorem cornerMeasure_real (hh : Projection h) (hc : InCorner h X) (hx : star X = X)
    (hs : MeasurableSet S) :
    (cornerMeasure F h X).real S = F.tr (F.fcCorner h X (chi S)) := by
  classical
  haveI := F.borel.prob hx
  have hm := hs.inter (measurableSet_singleton (0 : ℝ)).compl
  have part : (F.borel.μ X).real (S ∩ {0}ᶜ) = F.tr (P F h X (S ∩ {0}ᶜ)) := by
    rw [← F.spectral_mass hx hm, II1.spectral, F.fc_corner_zero hh hc hx (valid X hm)
      (by simp [chi])]
    rfl
  have nn : 0 ≤ F.tr (P F h X {0}) :=
    F.traceFacts.nonneg (P_piece F hh hc hx (measurableSet_singleton _)).proj
  change (cornerMeasure F h X).real S = F.tr (P F h X S)
  unfold cornerMeasure
  rw [measureReal_add_apply (by finiteness) (by rw [Measure.smul_apply,smul_eq_mul]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),measureReal_restrict_apply hs,part, measureReal_def,
    Measure.smul_apply,Measure.dirac_apply,smul_eq_mul]
  by_cases z : 0 ∈ S
  · have hpart : P F h X S = P F h X (S ∩ {0}ᶜ) + P F h X {0} := by
      rw [← P_union F hx h hm (measurableSet_singleton _) (Set.disjoint_left.mpr fun _ ht => ht.2), show S ∩ {0}ᶜ ∪ {0} = S by ext t; by_cases a : t = 0 <;> simp [a,z]]
    unfold P at nn
    rw [Set.indicator_of_mem z, Pi.one_apply,mul_one, ENNReal.toReal_ofReal nn,hpart,map_add]
    rfl
  · have sub : S ⊆ ({0} : Set ℝ)ᶜ := by intro t ht he; exact z ((Set.mem_singleton_iff.mp he) ▸ ht)
    rw [Set.indicator_of_not_mem z, mul_zero, ENNReal.toReal_zero, add_zero,
      Set.inter_eq_self_of_subset_left sub]

theorem cornerMeasure_univ (hh : Projection h) (hc : InCorner h X) (hx : star X = X) :
    (cornerMeasure F h X).real Set.univ = F.tr h :=
  (cornerMeasure_real F hh hc hx MeasurableSet.univ).trans (congrArg F.tr (P_univ F hh hx))

/-! ### 标量测度。截取原子，在无原子部分取等质量的窄窗。 -/
section Measures
variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def atoms := {a : ℝ | 0 < μ {a}}

theorem atoms_countable : (atoms μ).Countable :=
  Measure.countable_meas_level_set_pos (μ := μ) (measurable_id : Measurable (id : ℝ → ℝ))

def diffuse := μ.restrict (atoms μ)ᶜ

instance diffuse_noAtoms : NoAtoms (diffuse μ) := by
  constructor
  intro a
  rw [diffuse, Measure.restrict_apply (measurableSet_singleton _)]
  by_cases ha : a ∈ atoms μ
  · rw [show {a} ∩ (atoms μ)ᶜ = ∅ by ext x; by_cases e : x = a <;> simp [e,ha], measure_empty]
  · exact measure_mono_null Set.inter_subset_left (nonpos_iff_eq_zero.mp (le_of_not_gt ha))

instance diffuse_finite : IsFiniteMeasure (diffuse μ) := by unfold diffuse; infer_instance

omit [IsFiniteMeasure μ] in
private theorem diffuse_eq (hs : MeasurableSet S) (sub : S ⊆ (atoms μ)ᶜ) :
    (diffuse μ).real S = μ.real S := by
  rw [diffuse,measureReal_restrict_apply hs, Set.inter_eq_self_of_subset_left sub]

theorem finite_atoms {ε : ℝ} (he : 0 < ε) :
    ∃ A : Finset ℝ, ↑A ⊆ atoms μ ∧ μ.real (atoms μ \ ↑A) < ε := by
  classical
  rcases (atoms μ).eq_empty_or_nonempty with h|h
  · exact ⟨∅, by simp, by simpa [h] using he⟩
  obtain ⟨f,hf⟩ := (atoms_countable μ).exists_eq_range h
  let B (n : ℕ) := (Finset.range n).image f
  have sub (n) : (B n : Set ℝ) ⊆ atoms μ := by
    rw [hf]
    exact fun t ht => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; exact Set.mem_range_self _
  have mono : Monotone (fun n => (B n : Set ℝ)) :=
    fun _ _ h => Finset.coe_subset.mpr (Finset.image_subset_image (Finset.range_mono h))
  have eq : (⋃ n, (B n : Set ℝ)) = atoms μ := by
    refine Set.Subset.antisymm (Set.iUnion_subset sub) ?_
    rw [hf]
    rintro _ ⟨i,rfl⟩
    exact Set.mem_iUnion.mpr ⟨i+1, Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩⟩
  have lim := tendsto_measure_iUnion_atTop (μ := μ) mono
  rw [eq] at lim
  have l : Tendsto (fun n => μ.real (B n)) atTop (𝓝 (μ.real (atoms μ))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim
  obtain ⟨n,hn⟩ := (l.eventually (lt_mem_nhds (sub_lt_self _ he))).exists
  refine ⟨B n,sub n,?_⟩
  rw [measureReal_diff (sub n) (B n).measurableSet]
  exact sub_lt_comm.mp hn

variable [NoAtoms μ]

private theorem support_points (hs : 0 < μ.real S) (n : ℕ) :
    ∃ x : Fin n → ℝ, StrictMono x ∧ ∀ i, ∀ r : ℝ, 0 < r →
      0 < μ.real (S ∩ Set.Ioo (x i - r) (x i + r)) := by
  let ν := μ.restrict S
  let I := {U : Set ℝ // IsOpen U ∧ ν U = 0}
  let B := ⋃ i : I, i.val
  obtain ⟨J,hJ,eq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i : I => i.val)
    (fun i => i.property.1)
  have null : ν B = 0 := by
    unfold B
    rw [← eq]
    exact (measure_biUnion_null_iff hJ).mpr fun i _ => i.property.2
  have inf : (Bᶜ).Infinite := by
    intro fin
    have hu := measure_union_null null (fin.measure_zero ν)
    rw [Set.union_compl_self,show ν = μ.restrict S from rfl, Measure.restrict_apply_univ] at hu
    exact hs.ne' (by simp [measureReal_def,hu])
  obtain ⟨t,sub,card⟩ := inf.exists_subset_card_eq n
  refine ⟨_,(t.orderEmbOfFin card).strictMono,fun i r hr => ?_⟩
  let a := t.orderEmbOfFin card i
  have out : a ∉ B := sub (t.orderEmbOfFin_mem card i)
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have z : ν (Set.Ioo (a-r) (a+r)) = 0 := by
    rw [show ν = μ.restrict S from rfl,Measure.restrict_apply measurableSet_Ioo,Set.inter_comm]
    exact hz
  exact out (Set.mem_iUnion.mpr ⟨⟨_,isOpen_Ioo,z⟩,sub_lt_self _ hr,lt_add_of_pos_right _ hr⟩)

private theorem slice {a b c : ℝ} (hab : a ≤ b) (hs : MeasurableSet S)
    (sub : S ⊆ Set.Ioo a b) (hc : 0 ≤ c) (le : c ≤ μ.real S) :
    ∃ T ⊆ S, MeasurableSet T ∧ μ.real T = c := by
  have cont := intervalIntegral.continuousOn_primitive
    (μ := μ.restrict S) (a := a) (b := b) (f := fun _ => (1 : ℝ))
    (integrable_const _).integrableOn
  simp only [setIntegral_const,smul_eq_mul,mul_one,
    measureReal_restrict_apply measurableSet_Ioc] at cont
  have mem : c ∈ Set.Icc (μ.real (Set.Ioc a a ∩ S)) (μ.real (Set.Ioc a b ∩ S)) := by
    rw [Set.Ioc_self,Set.empty_inter,measureReal_empty,
      Set.inter_eq_self_of_subset_right (sub.trans Set.Ioo_subset_Ioc_self)]
    exact ⟨hc,le⟩
  obtain ⟨t,_,e⟩ := intermediate_value_Icc hab cont mem
  exact ⟨_,Set.inter_subset_right,measurableSet_Ioc.inter hs,e⟩

end Measures

private theorem windows (μ : Measure ℝ) [IsFiniteMeasure μ] [NoAtoms μ]
    (hm : 0 < m) (hs : MeasurableSet S) {x : Fin (m+1) → ℝ} (mono : StrictMono x)
    (pos : ∀ i, ∀ r : ℝ, 0 < r → 0 < μ.real (S ∩ Set.Ioo (x i-r) (x i+r)))
    {δ : ℝ} (hd : 0 < δ) :
    ∃ (r b : ℝ) (E : Fin (m+1) → Set ℝ), 0 < r ∧ ((m+1 : ℕ) : ℝ) * r < δ ∧ 0 < b ∧
      (∀ i, MeasurableSet (E i) ∧ E i ⊆ S ∧ μ.real (E i) = b ∧ ∀ t ∈ E i, |t-x i| ≤ r) ∧
      Pairwise (fun i j => Disjoint (E i) (E j)) := by
  have ne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0,hm⟩,Finset.mem_univ _⟩
  let g := fun i : Fin m => (x i.succ - x i.castSucc) / 2
  have gp : 0 < Finset.univ.inf' ne g := (Finset.lt_inf'_iff ne).mpr fun i _ =>
    half_pos (sub_pos.mpr (mono (Fin.castSucc_lt_succ i)))
  obtain ⟨r,hr,lt⟩ := exists_between (lt_min (div_pos hd (by positivity :
    0 < ((m+1 : ℕ) : ℝ))) gp)
  have gap (i j : Fin (m+1)) (ij : i < j) : x i + r < x j - r := by
    obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (ij.trans_le (Fin.le_last _)))
    have l : r < (x k.succ - x k.castSucc) / 2 :=
      (Finset.lt_inf'_iff ne).mp (lt_min_iff.mp lt).2 k (Finset.mem_univ _)
    linarith [mono.monotone (show k.succ ≤ j from ij)]
  let A i := S ∩ Set.Ioo (x i-r) (x i+r)
  let w i := μ.real (A i)
  let b := Finset.univ.inf' Finset.univ_nonempty w
  have bp : 0 < b := (Finset.lt_inf'_iff _).mpr fun i _ => pos i r hr
  choose E sub meas mass using fun i => slice μ (a := x i-r) (b := x i+r)
    (by linarith) (hs.inter measurableSet_Ioo) Set.inter_subset_right bp.le
    (show b ≤ μ.real (A i) from Finset.inf'_le w (Finset.mem_univ i))
  refine ⟨r,b,E,hr,?_,bp,fun i => ⟨meas i,(sub i).trans Set.inter_subset_left,mass i,?_⟩,?_⟩
  · rw [mul_comm]
    exact (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp lt).1
  · intro t ht
    obtain ⟨_,l,u⟩ := sub i ht
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro t hi hj
    obtain ⟨_,li,ui⟩ := sub i hi
    obtain ⟨_,lj,uj⟩ := sub j hj
    rcases lt_or_gt_of_ne hij with h|h
    · exact not_le.mpr (gap i j h) (lj.trans ui).le
    · exact not_le.mpr (gap j i h) (li.trans uj).le

/-! ### 有限正交和与箭头压缩 -/
section Algebra
omit [WStarAlgebra M]
private theorem sumPiece {ι : Type} [Fintype ι] {p : ι → M}
    (hp : OrthogonalFamily p) (sub : ∀ i, Piece (p i) h) : Piece (∑ i, p i) h := by
  refine ⟨(U09.finite_orthogonal_sum hp Finset.univ).1,?_,?_⟩
  · simp only [Finset.sum_mul,fun i => (sub i).right]
  · simp only [Finset.mul_sum,fun i => (sub i).left]

private theorem apart {a b p q : M} (ha : Piece a p) (hb : Piece b q) (z : p*q = 0) :
    a*b = 0 := by
  rw [← ha.right,← hb.left,mul_assoc,← mul_assoc p,z,zero_mul,mul_zero]

private theorem liftDiag {n : ℕ} {e : M} {v : Fin n → M} (hv : ColFrame e v)
    (x : Fin n → ℝ) :
    U18.liftReal (e := e) v (Matrix.diagonal x) = ∑ i, x i • (v i * star (v i)) := by
  unfold U18.liftReal assemble
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i]
  · simp [mul_smul_comm,smul_mul_assoc,hv.onSrc]
  · intro j hj
    simp [Matrix.diagonal_apply_ne _ hj.symm]

private theorem rotate {e : M} {v : Fin (m+1) → M} (hv : ColFrame e v)
    {x : Fin (m+1) → ℝ} {y : Fin m → ℝ} {δ c : ℝ} (hd : 0 < δ)
    (solve : U19.ModeA.{u} true x y δ c) (hc : InCorner (frameProj v) X) (hx : star X = X)
    (near : ‖X - U18.liftReal (e := e) v (Matrix.diagonal x)‖ ≤ δ) :
    ∃ w : Fin (m+1) → M, ColFrame e w ∧ frameProj w = frameProj v ∧
      let A := ∑ i : Fin m, w i.castSucc * star (w i.castSucc)
      A * X * A = ∑ i : Fin m, y i • (w i.castSucc * star (w i.castSucc)) := by
  let D := Matrix.of fun i j => Matrix.diagonal y i j • e
  have dc (i j) : InCorner e (D i j) := by
    constructor <;> simp [D,mul_smul_comm,smul_mul_assoc,hv.proj.sq]
  have ds (i j) : D j i = star (D i j) := by
    by_cases h : i = j
    · subst j; simp [D,star_smul,hv.proj.sa]
    · simp [D,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (Ne.symm h)]
  obtain ⟨K,_,hu,hit⟩ := solve hv X hc hx near D dc ds
    (by intro i j; simpa [D] using hd.le)
  let U := U19.basis true (U19.orth e v x y) (frameProj v * U15.expOp K)
  change U19.CornerUnitary (frameProj v) U at hu
  change ∀ i j : Fin m, star (v i.castSucc) * (star U * X * U) * v j.castSucc = D i j at hit
  let w i := U * v i
  have hw : ColFrame e w := by
    apply ColFrame.of_gram hv.proj
    intro i j
    rw [show w i = U * v i from rfl, show w j = U * v j from rfl, star_mul,
      mul_assoc,← mul_assoc (star U), hu.2.1, hv.fix,hv.gram]
  refine ⟨w,hw,?_,?_⟩
  · calc
      frameProj w = U * frameProj v * star U := by
        simp only [w,frameProj,Finset.mul_sum,Finset.sum_mul,star_mul,mul_assoc]
      _ = frameProj v := by rw [hu.1.2,hu.2.2]
  · have entry (i j : Fin m) : star (w i.castSucc) * X * w j.castSucc = D i j := by
      simpa only [w,star_mul,mul_assoc] using hit i j
    dsimp only
    rw [Finset.sum_mul,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    have term (j : Fin m) : w i.castSucc * star (w i.castSucc) * X *
        (w j.castSucc * star (w j.castSucc)) = w i.castSucc * D i j * star (w j.castSucc) := by
      rw [← entry]; simp only [mul_assoc]
    simp only [term]
    rw [Fintype.sum_eq_single i]
    · simp [D,mul_smul_comm,smul_mul_assoc,hw.onSrc]
    · intro j hj; simp [D,Matrix.diagonal_apply_ne _ hj.symm]
end Algebra

private theorem dropLast {e : M} {w : Fin (m+1) → M} (hw : ColFrame e w)
    (hc : InCorner (frameProj w) X) :
    let A := ∑ i : Fin m, w i.castSucc * star (w i.castSucc)
    F.rk (X - A * X * A) ≤ 2 * F.tr e := by
  intro A
  let B := w (Fin.last m) * star (w (Fin.last m))
  have eq : A + B = frameProj w := (Fin.sum_univ_castSucc (fun i => w i * star (w i))).symm
  have left := hc.1
  have right := hc.2
  rw [← eq, add_mul] at left
  rw [← eq, mul_add] at right
  have split : X - A * X * A = B * X + A * X * B := by
    calc
      _ = B * X + (A * X - A * X * A) := by rw [← add_sub_assoc,add_comm (B*X),left]
      _ = _ := by rw [mul_assoc A X A,← mul_sub,show X - X*A = X*B by rw [sub_eq_iff_eq_add,add_comm,right],mul_assoc A X B]
  rw [split, two_mul]
  have hb : F.rk B = F.tr e :=
    (F.rk_proj (hw.orthogonal.proj _)).trans (hw.tr_row F _)
  exact (U06.rk_add F _ _).trans (add_le_add ((F.rk_mul_left _ _).trans_eq hb)
    ((F.rk_mul_right _ _).trans_eq hb))

/-- 一个谱组，记录清零后的 m 条行及相对于组质量的秩损耗。 -/
def ArrowGroup (h X : M) (m : ℕ) (G : Set ℝ) : Prop :=
  let Q := F.fcCorner h X (chi G)
  MeasurableSet G ∧ 0 < F.tr Q ∧
    ∃ (q : Fin m → M) (y : Fin m → ℝ), OrthogonalFamily q ∧
      (∀ i, Piece (q i) Q) ∧
      F.rk (Q * X * Q - ∑ i, y i • q i) ≤ 2 / ((m+1 : ℕ) : ℝ) * F.tr Q

private theorem groupOfBands (hh : Projection h) (hc : InCorner h X) (hx : star X = X)
    {x : Fin (m+1) → ℝ} {y : Fin m → ℝ} {δ c r b : ℝ} (hd : 0 < δ)
    (solve : U19.ModeA.{u} true x y δ c) (hr : 0 < r) (small : ((m+1 : ℕ) : ℝ) * r < δ)
    (hb : 0 < b) (E : Fin (m+1) → Set ℝ) (meas : ∀ i, MeasurableSet (E i))
    (mass : ∀ i, (cornerMeasure F h X).real (E i) = b)
    (bound : ∀ i, ∀ t ∈ E i, |t-x i| ≤ r) (dis : Pairwise (fun i j => Disjoint (E i) (E j))) :
    ArrowGroup F h X m (⋃ i, E i) := by
  haveI := cornerMeasure_finite F h hx
  let p i := P F h X (E i)
  let Q := P F h X (⋃ i, E i)
  have hg := MeasurableSet.iUnion meas
  have hQ : Projection Q := (P_piece F hh hc hx hg).proj
  have hp : OrthogonalFamily p :=
    ⟨fun i => (P_piece F hh hc hx (meas i)).proj,
      fun i j hij => P_sep F hh hc hx (meas i) (meas j) (dis hij)⟩
  have tp (i) : F.tr (p i) = b :=
    (cornerMeasure_real F hh hc hx (meas i)).symm.trans (mass i)
  have tq : F.tr Q = ((m+1 : ℕ) : ℝ) * b := by
    refine (cornerMeasure_real F hh hc hx hg).symm.trans ?_
    rw [measureReal_iUnion_fintype dis meas]
    simp [mass,nsmul_eq_mul]
  have total : ∑ i, p i = Q := by
    refine F.piece_eq (sumPiece hp (fun i =>
      P_sub F hh hc hx (meas i) hg (Set.subset_iUnion E i))) hQ ?_
    simp [map_sum,tp,tq,nsmul_eq_mul]
  obtain ⟨v,hv,dst⟩ := exists_colFrame F (hp.proj 0) hp (fun i => (tp i).trans (tp 0).symm)
  have fv : frameProj v = Q := by simp only [frameProj,dst,total]
  let Z := Q * X * Q
  have ze : Z = X * Q := by
    have red : Q * X = X * Q := P_red F hh hc hx hg
    rw [show Z = Q * X * Q from rfl,red,mul_assoc,hQ.sq]
  have zc : InCorner (frameProj v) Z := by
    rw [fv]; unfold Z
    exact ⟨by rw [← mul_assoc,← mul_assoc,hQ.sq],by rw [mul_assoc,hQ.sq]⟩
  have zs : star Z = Z := by simp only [Z,star_mul,hQ.sa,hx,mul_assoc]
  have near : ‖Z - U18.liftReal (e := p 0) v (Matrix.diagonal x)‖ ≤ δ := by
    rw [liftDiag hv,ze,← total,Finset.mul_sum,← Finset.sum_sub_distrib]
    simp only [dst]
    apply le_trans _ small.le
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
      norm_sum_le_of_le Finset.univ (f := fun i => X * p i - x i • p i) (n := fun _ => r)
        (fun i _ => window F hh hc hx (meas i) hr.le (bound i))
  obtain ⟨w,hw,fw,eq⟩ := rotate hv hd solve zc zs near
  let q i := w (Fin.castSucc (n := m) i) * star (w i.castSucc)
  have subs (i) : Piece (q i) Q := by
    rw [← fv,← fw]
    exact (U09.finite_orthogonal_sum hw.orthogonal Finset.univ).2 i.castSucc (Finset.mem_univ _)
  have loss := dropLast F hw (X := Z) (by rw [fw]; exact zc)
  dsimp only at loss eq
  rw [eq,tp] at loss
  refine ⟨hg, show 0 < F.tr Q by rw [tq]; positivity,q,y,
    ⟨fun i => hw.orthogonal.proj _,fun i j ij =>
      hw.orthogonal.sep _ _ (fun h => ij (Fin.castSucc_injective _ h))⟩,subs,loss.trans_eq ?_⟩
  change 2 * b = 2 / ((m+1 : ℕ) : ℝ) * F.tr Q
  rw [tq,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

/-- 在任一正质量的无原子余集中取一个组。扰动门槛先于半径与行质量选取。 -/
theorem extract_arrow_group (hh : Projection h) (hc : InCorner h X) (hx : star X = X)
    (hm : 0 < m) (hs : MeasurableSet S) (sub : S ⊆ (atoms (cornerMeasure F h X))ᶜ)
    (pos : 0 < (diffuse (cornerMeasure F h X)).real S) :
    ∃ G ⊆ S, ArrowGroup F h X m G := by
  haveI := cornerMeasure_finite F h hx
  let ν := diffuse (cornerMeasure F h X)
  obtain ⟨x,mono,supp⟩ := support_points ν pos (m+1)
  let y (i : Fin m) := (x i.castSucc + x i.succ) / 2
  have inter : U18.StrictInterlace x y := by
    intro i
    unfold y
    constructor <;> linarith [mono (Fin.castSucc_lt_succ i)]
  obtain ⟨δ,c,hd,_,solve⟩ := U19.solve_modeA_from_diag.{u} inter
  obtain ⟨r,b,E,hr,small,hb,H,dis⟩ := windows ν hm hs mono supp hd
  exact ⟨_,Set.iUnion_subset fun i => (H i).2.1,groupOfBands F hh hc hx hd solve hr small hb E
    (fun i => (H i).1) (fun i =>
      (diffuse_eq _ (H i).1 ((H i).2.1.trans sub)).symm.trans (H i).2.2.1)
    (fun i => (H i).2.2.2) dis⟩

/-! ### 有限步贪心。状态记录已覆盖集，递减的是它在 S 内的补集。 -/
private theorem greedy (μ : Measure ℝ) [IsFiniteMeasure μ] (hs : MeasurableSet S)
    (group ok : Set ℝ → Prop) (empty : ok ∅)
    (add : ∀ A G, ok A → MeasurableSet A → group G → Disjoint A G → ok (A ∪ G))
    (find : ∀ E ⊆ S, MeasurableSet E → 0 < μ.real E →
      ∃ G ⊆ E, group G ∧ MeasurableSet G ∧ 0 < μ.real G)
    {ε : ℝ} (he : 0 < ε) :
    ∃ A ⊆ S, MeasurableSet A ∧ ok A ∧ μ.real (S \ A) < ε := by
  classical
  by_contra fail
  let State := {A : Set ℝ // A ⊆ S ∧ MeasurableSet A ∧ ok A}
  let rem := fun A : State => S \ A.val
  have big (A : State) : ε ≤ μ.real (rem A) := le_of_not_gt fun h =>
    fail ⟨_,A.property.1,A.property.2.1,A.property.2.2,h⟩
  have next (A : State) : ∃ B : State, rem B ⊆ rem A ∧
      ∀ G ⊆ rem A, group G → MeasurableSet G → μ.real G / 2 ≤ μ.real (rem A) - μ.real (rem B) := by
    let V := {t : ℝ | ∃ G ⊆ rem A, group G ∧ MeasurableSet G ∧ μ.real G = t}
    have bd : BddAbove V := by
      refine ⟨μ.real (rem A),?_⟩
      rintro _ ⟨G,sub,_,_,rfl⟩
      exact measureReal_mono sub
    obtain ⟨G,sub,hg,mg,pg⟩ := find (rem A) Set.diff_subset (hs.diff A.property.2.1)
      (he.trans_le (big A))
    have mem : μ.real G ∈ V := ⟨G,sub,hg,mg,rfl⟩
    have sp := pg.trans_le (le_csSup bd mem)
    obtain ⟨_,⟨B,bs,hb,mb,rfl⟩,high⟩ := exists_lt_of_lt_csSup
      (Set.nonempty_of_mem mem) (half_lt_self sp)
    have d : Disjoint A.val B := Set.disjoint_left.mpr fun _ a b => (bs b).2 a
    let C : State := ⟨A.val ∪ B,Set.union_subset A.property.1 (bs.trans Set.diff_subset),
      A.property.2.1.union mb,add _ _ A.property.2.2 A.property.2.1 hb d⟩
    have eq : rem C = rem A \ B := by
      change S \ (A.val ∪ B) = (S \ A.val) \ B
      ext t; simp only [Set.mem_diff,Set.mem_union]; tauto
    refine ⟨C,eq.symm ▸ Set.diff_subset,?_⟩
    intro T ts ht mt
    rw [eq,measureReal_diff bs mb,sub_sub_cancel]
    exact (div_le_div_of_nonneg_right (le_csSup bd (show μ.real T ∈ V from
      ⟨T,ts,ht,mt,rfl⟩)) (by norm_num : (0 : ℝ) ≤ 2)).trans high.le
  choose step hstep using next
  let A : ℕ → State := Nat.rec ⟨∅,Set.empty_subset _,MeasurableSet.empty,empty⟩ (fun _ a => step a)
  let E n := rem (A n)
  have anti : Antitone E := antitone_nat_of_succ_le fun n => (hstep (A n)).1
  have meas (n) : MeasurableSet (E n) := hs.diff (A n).property.2.1
  have lim : Tendsto (fun n => μ.real (E n)) atTop (𝓝 (μ.real (⋂ n, E n))) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (tendsto_measure_iInter_atTop (μ := μ) (fun n => (meas n).nullMeasurableSet)
        anti ⟨0,measure_ne_top _ _⟩)
  have pos := he.trans_le (ge_of_tendsto lim (Eventually.of_forall fun n => big (A n)))
  obtain ⟨G,sub,hg,mg,pg⟩ := find _ ((Set.iInter_subset E 0).trans Set.diff_subset)
    (MeasurableSet.iInter meas) pos
  have impossible := ge_of_tendsto (lim.sub (lim.comp (tendsto_add_atTop_nat 1)))
    (Eventually.of_forall fun n => (hstep (A n)).2 G (sub.trans (Set.iInter_subset E n)) hg mg)
  rw [sub_self] at impossible
  exact not_le.mpr (half_pos pg) impossible

private theorem rk_zero : F.rk 0 = 0 := by
  rw [F.rk_proj (show Projection (0 : M) from ⟨zero_mul _,star_zero _⟩),map_zero]

private def Good (h X : M) (c : ℝ) (S : Set ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (p : ι → M) (l : ι → ℝ),
    OrthogonalFamily p ∧ (∀ i, Piece (p i) (P F h X S)) ∧
    F.rk (X * P F h X S - ∑ i, l i • p i) ≤ c * F.tr (P F h X S)

private theorem good_empty (h : M) (hx : star X = X) (c : ℝ) : Good F h X c ∅ := by
  refine ⟨Fin 0,inferInstance,fun _ => 0,fun _ => 0,
    ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i,?_⟩
  simp [P_empty F hx,rk_zero F]

section Combine
variable (hh : Projection h) (hc : InCorner h X) (hx : star X = X)
include hh hc hx

private theorem good_union {c : ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T)
    (d : Disjoint S T) (a : Good F h X c S) (b : Good F h X c T) :
    Good F h X c (S ∪ T) := by
  obtain ⟨ι,fi,p,l,hp,sp,ap⟩ := a
  obtain ⟨κ,fk,q,k,hq,sq,aq⟩ := b
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim p q,Sum.elim l k,⟨?_,?_⟩,?_,?_⟩
  · rintro (i|i)
    · exact hp.proj i
    · exact hq.proj i
  · rintro (i|i) (j|j) ij
    · exact hp.sep _ _ (fun h => ij (congrArg Sum.inl h))
    · exact apart (sp i) (sq j) (P_sep F hh hc hx hs ht d)
    · exact apart (sq i) (sp j) (P_sep F hh hc hx ht hs d.symm)
    · exact hq.sep _ _ (fun h => ij (congrArg Sum.inr h))
  · rintro (i|i)
    · exact (sp i).trans (P_sub F hh hc hx hs (hs.union ht) Set.subset_union_left)
    · exact (sq i).trans (P_sub F hh hc hx ht (hs.union ht) Set.subset_union_right)
  · rw [Fintype.sum_sum_type, P_union F hx h hs ht d,mul_add,add_sub_add_comm,map_add,mul_add]
    exact (F.rk_add _ _).trans (add_le_add ap aq)

private theorem good_atoms {c : ℝ} (hn : 0 ≤ c) (A : Finset ℝ) :
    Good F h X c ↑A := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa only [Finset.coe_empty] using good_empty F h hx c
  | @insert a A ha ih =>
    rw [Finset.coe_insert,← Set.singleton_union]
    have ms := measurableSet_singleton a
    refine good_union F hh hc hx ms A.measurableSet (by simp [ha]) ?_ ih
    have pr := (P_piece F hh hc hx ms).proj
    have eq := norm_le_zero_iff.mp (window F hh hc hx ms (a := a) le_rfl
      (by intro t ht; simp [Set.mem_singleton_iff.mp ht]))
    refine ⟨Fin 1,inferInstance,fun _ => P F h X {a},fun _ => a,
      ⟨fun _ => pr,fun i j ij => (ij (Subsingleton.elim i j)).elim⟩,
      fun _ => ⟨pr,pr.sq,pr.sq⟩,?_⟩
    rw [Fin.sum_univ_one,eq,rk_zero]
    exact mul_nonneg hn (F.traceFacts.nonneg pr)

private theorem good_diffuse (hm : 0 < m) {ε : ℝ} (he : 0 < ε) :
    let μ := cornerMeasure F h X
    ∃ A ⊆ (atoms μ)ᶜ, MeasurableSet A ∧ Good F h X (2 / ((m+1 : ℕ) : ℝ)) A ∧
      μ.real ((atoms μ)ᶜ \ A) < ε := by
  intro μ
  haveI : IsFiniteMeasure μ := cornerMeasure_finite F h hx
  let c := 2 / ((m+1 : ℕ) : ℝ)
  refine greedy μ (atoms_countable μ).measurableSet.compl (ArrowGroup F h X m)
    (Good F h X c) (good_empty F h hx c) ?_ ?_ he
  · intro A G ga ma g d
    obtain ⟨mg,_,q,y,hq,sq,loss⟩ := g
    refine good_union F hh hc hx ma mg d ga ⟨Fin m,inferInstance,q,y,hq,sq,?_⟩
    have eq : P F h X G * X * P F h X G = X * P F h X G := by
      rw [P_red F hh hc hx mg,mul_assoc,(P_piece F hh hc hx mg).proj.sq]
    rw [← eq]
    exact loss
  · intro E es me pe
    obtain ⟨G,gs,hg⟩ := extract_arrow_group F hh hc hx hm me es
      (by rw [diffuse_eq _ me es]; exact pe)
    exact ⟨G,gs,hg,hg.1,by rw [show μ = cornerMeasure F h X from rfl,
      cornerMeasure_real F hh hc hx hg.1]; exact hg.2.1⟩

end Combine

private theorem denominator (a : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ a / ((n+1 : ℕ) : ℝ) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt (a / ε)
  refine ⟨n+1,by omega,(div_lt_iff₀ (by positivity)).mpr ?_⟩
  rw [mul_comm,← div_lt_iff₀ he]
  push_cast
  linarith

private theorem finiteSpec (hh : Projection h) (hc : InCorner h X) (hx : star X = X)
    {γ : ℝ} (hg : 0 < γ) :
    ∃ (R : ℕ) (p : Fin R → M) (l : Fin R → ℝ),
      OrthogonalFamily p ∧ (∀ i, Piece (p i) h) ∧
      F.rk (X - ∑ i, l i • p i) < 2 * γ / 3 := by
  let μ := cornerMeasure F h X
  haveI : IsFiniteMeasure μ := cornerMeasure_finite F h hx
  obtain ⟨m,hm,small⟩ := denominator (2 * F.tr h) (show 0 < γ / 3 by positivity)
  let c := 2 / ((m+1 : ℕ) : ℝ)
  have hn : 0 ≤ c := by unfold c; positivity
  have he : 0 < γ / 6 := by positivity
  obtain ⟨A,asub,ta⟩ := finite_atoms μ he
  obtain ⟨B,bsub,mb,gb,tb⟩ := good_diffuse F hh hc hx hm he
  let U := (A : Set ℝ) ∪ B
  have mu := A.measurableSet.union mb
  have dis : Disjoint (A : Set ℝ) B := Set.disjoint_left.mpr fun _ a b => bsub b (asub a)
  obtain ⟨ι,fi,p,l,hp,sp,loss⟩ :=
    good_union F hh hc hx A.measurableSet mb dis (good_atoms F hh hc hx hn A) gb
  have tail : μ.real Uᶜ < γ / 3 := by
    have sub : Uᶜ ⊆ (atoms μ \ ↑A) ∪ ((atoms μ)ᶜ \ B) := by
      intro t ht
      by_cases h : t ∈ atoms μ
      · exact Or.inl ⟨h,fun x => ht (Or.inl x)⟩
      · exact Or.inr ⟨h,fun x => ht (Or.inr x)⟩
    refine (measureReal_mono sub).trans_lt ((measureReal_union_le _ _).trans_lt ?_)
    change μ.real ((atoms μ)ᶜ \ B) < γ/6 at tb
    linarith only [ta,tb]
  have pu := P_piece F hh hc hx mu
  have small' : c * F.tr (P F h X U) < γ / 3 := by
    apply (mul_le_mul_of_nonneg_left (F.piece_trace pu hh) hn).trans_lt
    unfold c
    rwa [div_mul_eq_mul_div]
  have rem : F.rk (X * P F h X Uᶜ) < γ / 3 := by
    refine (F.rk_mul_right _ _).trans_lt ?_
    rw [F.rk_proj (P_piece F hh hc hx mu.compl).proj]
    exact (cornerMeasure_real F hh hc hx mu.compl).symm.trans_lt tail
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,p ∘ e,l ∘ e,⟨fun i => hp.proj _,fun i j hij => hp.sep _ _ (e.injective.ne hij)⟩,
    fun i => (sp _).trans pu,?_⟩
  have eq : X * P F h X U + X * P F h X Uᶜ = X := by
    rw [← mul_add,← P_union F hx h mu mu.compl disjoint_compl_right,
      Set.union_compl_self,P_univ F hh hx,hc.2]
  rw [show (∑ i, (l ∘ e) i • (p ∘ e) i) = ∑ i, l i • p i from
    e.sum_comp (fun i => l i • p i),← eq,add_sub_right_comm]
  refine (F.rk_add _ _).trans_lt ?_
  linarith only [loss.trans_lt small', rem]

/-! ### 共同分母。分母外置，两个接口共用同一个 D 和同一个 X₀。 -/
def RationalFiniteSpec (h X : M) (γ : ℝ) (X₀ : M) (D : ℕ) : Prop :=
  0 < D ∧ F.rk (X - X₀) < γ ∧
  ∃ (N : ℕ) (q : Fin N → M) (lam : Fin N → ℝ) (num : Fin N → ℕ),
    OrthogonalFamily q ∧ (∑ i, q i) = h ∧ (∑ i, num i) = D ∧
    (∀ i, F.tr (q i) = (num i : ℝ) / D * F.tr h) ∧ X₀ = ∑ i, lam i • q i

def EqualRowApprox (h X : M) (γ : ℝ) (X₀ : M) (D : ℕ) : Prop :=
  0 < D ∧ F.rk (X - X₀) < γ ∧
  ∃ (q : Fin D → M) (mu : Fin D → ℝ) (e : M) (v : Fin D → M),
    OrthogonalFamily q ∧ (∑ i, q i) = h ∧
    (∀ i, F.tr (q i) = F.tr h / D) ∧ Monotone mu ∧ X₀ = (∑ i, mu i • q i) ∧
    ColFrame e v ∧ F.tr e = F.tr h / D ∧ (∀ i, v i * star (v i) = q i) ∧
    frameProj v = h ∧ X₀ = U18.liftReal (e := e) v (Matrix.diagonal mu)

omit [WStarAlgebra M] in
private theorem consOrth {n : ℕ} {a : M} {p : Fin n → M} (ha : Projection a)
    (hp : OrthogonalFamily p) (z : ∀ i, a * p i = 0) :
    OrthogonalFamily (Fin.cons a p : Fin (n+1) → M) := by
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => simpa only [Fin.cons_succ] using hp.proj i
  · intro i j ij
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ]
    · exact (ij rfl).elim
    · exact z _
    · exact rev_prod ha (hp.proj _) (z _)
    · exact hp.sep _ _ (fun h => ij (congrArg Fin.succ h))

private theorem rk_sum {n : ℕ} (a : Fin n → M) :
    F.rk (∑ i, a i) ≤ ∑ i, F.rk (a i) := by
  induction n with
  | zero => simp [rk_zero F]
  | succ n ih =>
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    exact (F.rk_add _ _).trans (add_le_add le_rfl (ih (fun i => a i.succ)))

private theorem floorCut {p : M} (hp : Projection p) (th : 0 < F.tr h)
    {D : ℕ} (hd : 0 < D) :
    ∃ q, Piece q p ∧ F.tr q = (⌊(D : ℝ) * F.tr p / F.tr h⌋₊ : ℝ) * (F.tr h / D) ∧
      F.tr (p-q) ≤ F.tr h / D := by
  have dp : 0 < (D : ℝ) := by exact_mod_cast hd
  let t := (D : ℝ) * F.tr p / F.tr h
  have tn : 0 ≤ t := div_nonneg (mul_nonneg dp.le (F.traceFacts.nonneg hp)) th.le
  have tp : 0 < F.tr h / D := div_pos th dp
  have eq : t * (F.tr h / D) = F.tr p := by unfold t; field_simp
  have ub := (mul_le_mul_of_nonneg_right (Nat.floor_le tn) tp.le).trans_eq eq
  obtain ⟨q,hq,mq⟩ := U04.traceCuts F hp _ (mul_nonneg (Nat.cast_nonneg _) tp.le) ub
  refine ⟨q,hq,mq,?_⟩
  rw [map_sub,mq]
  have b := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one t) tp
  rw [eq,add_mul,one_mul] at b
  exact (sub_lt_iff_lt_add'.mpr b).le

private theorem trim {γ : ℝ} (hh : Projection h) (th : 0 < F.tr h) (hg : 0 < γ)
    {R : ℕ} {p : Fin R → M} (l : Fin R → ℝ) (hp : OrthogonalFamily p)
    (sub : ∀ i, Piece (p i) h) (loss : F.rk (X - ∑ i, l i • p i) < 2 * γ / 3) :
    ∃ X₀ D, RationalFiniteSpec F h X γ X₀ D := by
  obtain ⟨d,_,small⟩ := denominator (R * F.tr h) (show 0 < γ / 3 by positivity)
  let D := d+1
  have hd : 0 < D := Nat.succ_pos _
  have dp : 0 < (D : ℝ) := by exact_mod_cast hd
  let t := F.tr h / D
  have tp : 0 < t := div_pos th dp
  have total : (D : ℝ) * t = F.tr h := by unfold t; field_simp
  let c i := ⌊(D : ℝ) * F.tr (p i) / F.tr h⌋₊
  choose q hq mass diff using fun i => floorCut F (hp.proj i) th hd
  have mq (i) : F.tr (q i) = (c i : ℝ) * t := mass i
  have oq : OrthogonalFamily q :=
    ⟨fun i => (hq i).proj, fun i j ij => apart (hq i) (hq j) (hp.sep i j ij)⟩
  let Q := ∑ i, q i
  have sq : Piece Q h := sumPiece oq fun i => (hq i).trans (sub i)
  have trace : F.tr Q = ((∑ i, c i : ℕ) : ℝ) * t := by
    simp only [Q,map_sum,mq,Nat.cast_sum,Finset.sum_mul]
  have le : ∑ i, c i ≤ D := by
    have hle := F.piece_trace sq hh
    rw [trace,← total] at hle
    exact_mod_cast (le_of_mul_le_mul_right hle tp)
  have z (i) : (h-Q) * q i = 0 := by
    rw [sub_mul,((hq i).trans (sub i)).left,
      show Q * q i = q i from ((U09.finite_orthogonal_sum oq Finset.univ).2 i
        (Finset.mem_univ _)).left,sub_self]
  let X₀ := ∑ i, l i • q i
  have budget : F.rk ((∑ i, l i • p i) - X₀) < γ / 3 := by
    unfold X₀
    rw [← Finset.sum_sub_distrib]
    refine (rk_sum F _).trans_lt (lt_of_le_of_lt (b := ∑ _ : Fin R, t)
      (Finset.sum_le_sum fun i _ => ?_) ?_)
    · have pr := ((hq i).compl (hp.proj i)).proj
      rw [← smul_sub,show l i • (p i - q i) = (l i • (1 : M)) * (p i - q i)
        by rw [smul_mul_assoc,one_mul]]
      exact (F.rk_mul_right _ _).trans ((F.rk_proj pr).trans_le (diff i))
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      unfold t
      rw [← mul_div_assoc]
      exact small
  refine ⟨X₀,D,hd,?_,R+1,Fin.cons (h-Q) q,Fin.cons 0 l,Fin.cons (D-∑ i, c i) c,
    consOrth (sq.compl hh).proj oq z,?_,?_,?_,?_⟩
  · rw [← sub_add_sub_cancel X (∑ i, l i • p i) X₀]
    exact (F.rk_add _ _).trans_lt (by linarith only [loss,budget])
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Q,sub_add_cancel]
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Nat.sub_add_cancel le]
  · intro i
    cases i using Fin.cases with
    | zero =>
      rw [Fin.cons_zero,Fin.cons_zero,map_sub,trace,Nat.cast_sub le,div_mul_eq_mul_div,
        mul_div_assoc,sub_mul,total]
    | succ i =>
      rw [Fin.cons_succ,Fin.cons_succ,mq,div_mul_eq_mul_div,mul_div_assoc]
  · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,zero_smul,zero_add,X₀]

/-! ### 把各分子细分成等迹行。零分子由忠实性处理。 -/
private theorem splitRows {p : M} (hp : Projection p) {t : ℝ} (ht : 0 ≤ t)
    (n : ℕ) (mass : F.tr p = n * t) :
    ∃ q : Fin n → M, OrthogonalFamily q ∧ (∑ i, q i) = p ∧
      ∀ i, Piece (q i) p ∧ F.tr (q i) = t := by
  induction n generalizing p with
  | zero =>
    have eq := F.proj_zero hp (by simpa using mass)
    exact ⟨fun _ => 0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,by simp [eq],
      fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at mass
    obtain ⟨a,ha,ta⟩ := U04.traceCuts F hp t ht (by
      rw [mass]
      exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) ht))
    have rem := ha.compl hp
    obtain ⟨q,oq,sq,mq⟩ := ih rem.proj (by rw [map_sub,mass,ta,add_sub_cancel_right])
    have sep (i) : a * q i = 0 := by
      rw [← (mq i).1.left,← mul_assoc,mul_sub,ha.right,ha.proj.sq,sub_self,zero_mul]
    refine ⟨Fin.cons a q,consOrth ha.proj oq sep,?_,?_⟩
    · simp only [Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,sq,add_sub_cancel]
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨ha,ta⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨(mq i).1.trans rem,(mq i).2⟩

variable {F : II1 M} {γ : ℝ} {X₀ : M} {D : ℕ}

/-- 每片原封不动，分子和分母一起放大。 -/
theorem RationalFiniteSpec.multiple (a : RationalFiniteSpec F h X γ X₀ D)
    {k : ℕ} (hk : 0 < k) : RationalFiniteSpec F h X γ X₀ (D*k) := by
  obtain ⟨hd,loss,N,q,l,c,oq,sq,sc,mq,eq⟩ := a
  refine ⟨Nat.mul_pos hd hk,loss,N,q,l,fun i => c i * k,oq,sq,?_,?_,eq⟩
  · rw [← Finset.sum_mul,sc]
  · intro i
    rw [mq,Nat.cast_mul,Nat.cast_mul,mul_div_mul_right _ _ (by positivity)]

/-- 分割、展平、排序。列与谱片按同一个置换编号。 -/
theorem RationalFiniteSpec.equalRows (a : RationalFiniteSpec F h X γ X₀ D) :
    EqualRowApprox F h X γ X₀ D := by
  classical
  obtain ⟨hd,loss,N,p,l,c,op,sp,sc,mp,eq⟩ := a
  let t := F.tr h / D
  have hh : Projection h := sp ▸ (U09.finite_orthogonal_sum op Finset.univ).1
  have tp : 0 ≤ t := div_nonneg (F.traceFacts.nonneg hh) (Nat.cast_nonneg _)
  have mass (i) : F.tr (p i) = c i * t := by
    rw [mp,div_mul_eq_mul_div,mul_div_assoc]
  choose r ort total sub using fun i => splitRows F (op.proj i) tp (c i) (mass i)
  let I := Σ i, Fin (c i)
  let q : I → M := fun a => r a.1 a.2
  let f : I → ℝ := fun a => l a.1
  have oq : OrthogonalFamily q := by
    refine ⟨fun i => (ort i.1).proj i.2,?_⟩
    rintro ⟨i,s⟩ ⟨j,u⟩ ne
    by_cases e : i = j
    · subst j
      exact (ort i).sep s u (fun h => ne (by rw [h]))
    · exact apart (sub i s).1 (sub j u).1 (op.sep _ _ e)
  have sum : ∑ i, q i = h := by
    unfold q I
    rw [Fintype.sum_sigma]
    simp only [total,sp]
  have diag : ∑ i, f i • q i = X₀ := by
    unfold f q I
    rw [Fintype.sum_sigma]
    simp only [← Finset.smul_sum,total,eq]
  have card : Fintype.card I = D := by simp [I,Fintype.card_sigma,sc]
  let b : Fin D ≃ I := (Fintype.equivFinOfCardEq card).symm
  let σ := (Tuple.sort (f ∘ b)).trans b
  let Q := q ∘ σ
  let mu := f ∘ σ
  have O : OrthogonalFamily Q :=
    ⟨fun i => oq.proj _,fun i j hij => oq.sep _ _ (σ.injective.ne hij)⟩
  have tr (i) : F.tr (Q i) = t := (sub (σ i).1 (σ i).2).2
  have S : ∑ i, Q i = h := (σ.sum_comp q).trans sum
  have L : X₀ = ∑ i, mu i • Q i := ((σ.sum_comp (fun i => f i • q i)).trans diag).symm
  let i₀ : Fin D := ⟨0,hd⟩
  obtain ⟨v,hv,dst⟩ := exists_colFrame F (O.proj i₀) O (fun i => (tr i).trans (tr i₀).symm)
  refine ⟨hd,loss,Q,mu,Q i₀,v,O,S,tr,Tuple.monotone_sort (f ∘ b),L,hv,tr i₀,dst,?_,?_⟩
  · simp only [frameProj,dst,S]
  · rw [liftDiag hv]
    simp only [dst,L]

variable (F : II1 M)

/-- 有理裁剪。零角取分母一和唯一的零片。 -/
theorem rational_approx (hh : Projection h) (hc : InCorner h X) (hx : star X = X)
    (hg : 0 < γ) : ∃ X₀ D, RationalFiniteSpec F h X γ X₀ D := by
  rcases (F.traceFacts.nonneg hh).eq_or_lt with z|th
  · have hz := F.proj_zero hh z.symm
    have xz : X = 0 := by rw [← hc.1,hz,zero_mul]
    refine ⟨0,1,by decide,by simpa only [xz,sub_zero,rk_zero F] using hg,
      1,fun _ => h,fun _ => 0,fun _ => 1,
      ⟨fun _ => hh,fun i j ij => (ij (Subsingleton.elim i j)).elim⟩,?_,?_,?_,?_⟩ <;> simp
  obtain ⟨_,_,l,hp,sub,loss⟩ := finiteSpec F hh hc hx hg
  exact trim F hh th hg l hp sub loss

/-- U20。相同的近似元、相同的分母，秩误差严格小于给定正容差。 -/
theorem result (hh : Projection h) (hc : InCorner h X) (hx : star X = X) (hg : 0 < γ) :
    ∃ (X₀ : M) (D : ℕ), 0 < D ∧ InCorner h X₀ ∧ star X₀ = X₀ ∧
      RationalFiniteSpec F h X γ X₀ D ∧ EqualRowApprox F h X γ X₀ D ∧
      F.rk (X - X₀) < γ := by
  obtain ⟨Y,d,a⟩ := rational_approx F hh hc hx hg
  refine ⟨Y,d,a.1,?_,?_,a,a.equalRows,a.2.1⟩
  · obtain ⟨_,_,N,q,l,_,oq,sq,_,_,diag⟩ := a
    have sub (i) : Piece (q i) h := by
      rw [← sq]
      exact (U09.finite_orthogonal_sum oq Finset.univ).2 i (Finset.mem_univ _)
    rw [diag]
    constructor
    · simp only [Finset.mul_sum,mul_smul_comm,fun i => (sub i).left]
    · simp only [Finset.sum_mul,smul_mul_assoc,fun i => (sub i).right]
  · obtain ⟨_,_,_,q,l,_,oq,_,_,_,diag⟩ := a
    rw [diag]
    simp only [star_sum,star_smul,star_trivial,fun i => (oq.proj i).sa]

end
end Compression.Work.U20
