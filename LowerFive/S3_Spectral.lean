import LowerFive.S3_Endpoints
import Mathlib.MeasureTheory.Measure.Regular
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open MeasureTheory Filter
open scoped Classical

/-- A common finite partition for two scalar measures on a compact interval.
Large atoms are separated from their punctured neighborhoods. -/
theorem small_cells (μ ν : Measure ℝ) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (K : Set ℝ) (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (n : ℕ) (S : Fin n → Set ℝ), (∀ i, MeasurableSet (S i)) ∧
      Pairwise (fun i j => Disjoint (S i) (S j)) ∧ K ⊆ ⋃ i, S i ∧
      ∀ i, (∃ t, S i ⊆ {t}) ∨ (μ.real (S i) ≤ δ ∧ ν.real (S i) ≤ δ) := by
  have localCover (ρ : Measure ℝ) [IsFiniteMeasure ρ] (x : ℝ) :
      ∃ U : Set ℝ, x ∈ U ∧ IsOpen U ∧ ρ.real (U \ {x}) < δ := by
    obtain ⟨U,hU,ho,_,ht⟩ := (measurableSet_singleton x).exists_isOpen_diff_lt
      (measure_ne_top ρ _) (by positivity : ENNReal.ofReal δ ≠ 0)
    exact ⟨U,hU rfl,ho,ENNReal.toReal_lt_of_lt_ofReal ht⟩
  choose U hu ou tu using localCover μ
  choose V hv ov tv using localCover ν
  let O (x : ℝ) := U x ∩ V x
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover O (fun x => (ou x).inter (ov x))
    (fun x _ => Set.mem_iUnion.mpr ⟨x,hu x,hv x⟩)
  let f (p : (↥s) × Bool) := if p.2 then ({p.1.val} : Set ℝ) else O p.1.val \ {p.1.val}
  let n := Fintype.card ((↥s) × Bool)
  let E : Fin n ≃ ((↥s) × Bool) := (Fintype.equivFin _).symm
  let g (i) := f (E i)
  have meas (i) : MeasurableSet (g i) := by
    unfold g f O
    split
    · exact measurableSet_singleton _
    · exact ((ou _).measurableSet.inter (ov _).measurableSet).diff (measurableSet_singleton _)
  refine ⟨n,disjointed g,?_,disjoint_disjointed g,?_,?_⟩
  · intro i
    rw [disjointed_eq_inter_compl]
    exact (meas i).inter (MeasurableSet.iInter fun j =>
      MeasurableSet.iInter fun _ => (meas j).compl)
  · rw [iUnion_disjointed]
    intro x hx
    obtain ⟨y,hy,xy⟩ := Set.mem_iUnion₂.mp (hs hx)
    apply Set.mem_iUnion.mpr
    by_cases e : x=y
    · exact ⟨E.symm (⟨y,hy⟩,true),by simp [g,f,e]⟩
    · exact ⟨E.symm (⟨y,hy⟩,false),by simpa [g,f,e] using xy⟩
  · intro i
    have sub := disjointed_subset g i
    unfold g f at sub
    split at sub
    · exact Or.inl ⟨_,sub⟩
    · right
      exact ⟨(measureReal_mono (sub.trans (Set.diff_subset_diff_left Set.inter_subset_left))).trans
        (tu _).le,(measureReal_mono (sub.trans (Set.diff_subset_diff_left Set.inter_subset_right))).trans
        (tv _).le⟩

theorem chi_ok (Y : M) {s : Set ℝ} (hs : MeasurableSet s) : ValidBorel Y (chi s) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun _ _ => ?_⟩
  unfold chi
  split <;> simp

theorem spectral_partition (F : II1 M) {x : M} (hx : star x=x)
    {n : ℕ} {s : Fin n → Set ℝ} (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (fun i j => Disjoint (s i) (s j)))
    (ht : ∀ t : ℝ, |t| ≤ ‖x‖ → t ∈ ⋃ i, s i) :
    Partition 1 (fun i => F.spectral x (s i)) := by
  refine ⟨fun i => F.spectral_proj hx (hs i),?_,?_⟩
  · intro i j hij
    have z : (fun t => chi (s i) t * chi (s j) t) = fun _ => (0:ℂ) := by
      funext t
      by_cases h : t ∈ s i
      · simp [chi,Set.disjoint_left.mp (hd hij) h]
      · simp [chi,h]
    unfold II1.spectral II1.fc
    rw [← F.borel.prod hx (chi_ok _ (hs i)) (chi_ok _ (hs j)),z,F.borel.scalar hx,zero_smul]
  · have hsum (u : Finset (Fin n)) :
        F.spectral x (⋃ i ∈ u, s i) = ∑ i ∈ u, F.spectral x (s i) := by
      induction u using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty,show (⋃ i ∈ (∅:Finset (Fin n)), s i)=∅ by simp,II1.spectral,II1.fc,
          show chi ∅ = fun _ => (0:ℂ) by funext t; simp [chi],F.borel.scalar hx,zero_smul]
      | @insert i u hi ih =>
        have hu : MeasurableSet (⋃ j ∈ u, s j) :=
          MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hs j
        have h : chi (s i ∪ ⋃ j ∈ u, s j) = fun t => chi (s i) t + chi (⋃ j ∈ u, s j) t := by
          funext t
          by_cases hti : t ∈ s i
          · have hn : t ∉ ⋃ j ∈ u, s j := by
              intro e
              obtain ⟨j,hj,htj⟩ := Set.mem_iUnion₂.mp e
              exact Set.disjoint_left.mp (hd (by rintro rfl; contradiction : i ≠ j)) hti htj
            simp only [chi,Set.mem_union,hti,hn,true_or,if_true,if_false,add_zero]
          · simp only [chi,Set.mem_union,hti,false_or,if_false,zero_add]
        rw [Finset.sum_insert hi,← ih,show (⋃ j ∈ insert i u, s j) = s i ∪ ⋃ j ∈ u, s j by simp]
        exact (congrArg (F.fc x) h).trans (F.borel.sum hx (chi_ok _ (hs i)) (chi_ok _ hu))
    rw [← hsum]
    simp only [Finset.mem_univ,Set.iUnion_true]
    have he := F.borel.agree hx (chi_ok _ (MeasurableSet.iUnion hs))
      (show ValidBorel x (fun _ => (1:ℂ)) from ⟨measurable_const,_,fun _ _ => le_rfl⟩)
      (fun t h => by simp [chi,ht t h])
    rw [F.borel.scalar hx,one_smul] at he
    exact he


theorem spectral_scalar (F : II1 M) {x : M} (hx : star x=x) {s : Set ℝ}
    (hs : MeasurableSet s) {t : ℝ} (ht : s ⊆ {t}) :
    x * F.spectral x s = t • F.spectral x s := by
  have p : Piece (F.spectral x s) (F.spectral x {t}) :=
    F.borel.mono hx hs (measurableSet_singleton t) ht
  calc
    _ = x*(F.spectral x {t}*F.spectral x s) := by rw [p.left]
    _ = _ := by rw [← mul_assoc,spectral_eigen F hx,smul_mul_assoc,p.left]

structure Window (F : II1 M) (x : M) (δ : ℝ) {n : ℕ} (p : Fin n → M) : Prop where
  parts : Partition 1 p
  commute : ∀ i, x * p i = p i * x
  resolve : ∀ i, (∃ t : ℝ, x * p i = t • p i) ∨ F.tr (p i) ≤ δ

theorem two_windows (F : II1 M) {x : M} (hx : star x=x) {δ : ℝ} (hd : 0 < δ) :
    ∃ (n : ℕ) (p q : Fin n → M), Window F x δ p ∧ Window F x δ q ∧
      (∀ y, x*y = y*x → ∀ i, p i * y = y * p i ∧ q i * y = y * q i) ∧
      (∀ y, x*y = -(y*x) → ∀ i, p i * y = y * q i ∧ q i * y = y * p i) := by
  have hy : star (-x) = -x := by rw [star_neg,hx]
  letI := F.borel.prob hx
  letI := F.borel.prob hy
  obtain ⟨n,s,hs,disj,cover,fine⟩ := small_cells (F.borel.μ x) (F.borel.μ (-x))
    _ (isCompact_Icc (a := -‖x‖) (b := ‖x‖)) hd
  let p (i) := F.spectral x (s i)
  let q (i) := F.spectral (-x) (s i)
  have comm (y : M) (he : x*y=y*x) (i) : p i*y=y*p i ∧ q i*y=y*q i :=
    ⟨F.fc_commute hx he (chi_ok _ (hs i)),
      F.fc_commute hy (by rw [neg_mul,mul_neg,he]) (chi_ok _ (hs i))⟩
  refine ⟨n,p,q,⟨spectral_partition F hx hs disj (fun t h => cover (abs_le.mp h)),
    fun i => (comm x rfl i).1.symm,?_⟩,⟨spectral_partition F hy hs disj (fun t h =>
      cover (abs_le.mp (by rwa [norm_neg] at h))),fun i => (comm x rfl i).2.symm,?_⟩,comm,?_⟩
  · intro i
    rcases fine i with ⟨t,ht⟩|h
    · exact Or.inl ⟨t,spectral_scalar F hx (hs i) ht⟩
    · exact Or.inr ((F.spectral_mass hx (hs i)).le.trans h.1)
  · intro i
    rcases fine i with ⟨t,ht⟩|h
    · have he := spectral_scalar F hy (hs i) ht
      rw [neg_mul,neg_eq_iff_eq_neg] at he
      exact Or.inl ⟨-t,by rw [neg_smul]; exact he⟩
    · exact Or.inr ((F.spectral_mass hy (hs i)).le.trans h.2)
  · intro y he i
    exact ⟨F.borel.intertwine hx hy (by rw [mul_neg,he]) (chi_ok _ (hs i)) (chi_ok _ (hs i)),
      F.borel.intertwine hy hx (by rw [neg_mul,he,neg_neg]) (chi_ok _ (hs i)) (chi_ok _ (hs i))⟩

