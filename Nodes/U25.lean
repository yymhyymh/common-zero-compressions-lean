import Nodes.U24

open Compression Compression.Book Compression.Library MeasureTheory Filter Set
open scoped Topology
namespace Compression.Work.U25

noncomputable section
set_option autoImplicit false

open U24

section Scalar

def EqualSlices (ν₁ ν₂ : Measure ℝ) (m : ℕ) : Prop :=
  ∀ j : Fin m, quantileInt ν₁ (j.val / (m : ℝ)) ((j.val + 1 : ℝ) / m) =
    quantileInt ν₂ (j.val / (m : ℝ)) ((j.val + 1 : ℝ) / m)

variable {ν₁ ν₂ : Measure ℝ} [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] {m : ℕ}

private theorem grid_gap {a b H : ℝ} (ha : 0 ≤ a) (hb : b ≤ H) (hm : 0 < m)
    (gap : 2 * H / m < b - a) (hH : 0 ≤ H) :
    ∃ j : Fin m, a < j.val / (m : ℝ) * H ∧
      j.val / (m : ℝ) * H < (j.val + 1 : ℝ) / m * H ∧ (j.val + 1 : ℝ) / m * H < b := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hp : 0 < H := by
    by_contra! hn
    linarith [div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hH) hm'.le]
  let width := H / m
  have hw : 0 < width := div_pos hp hm'
  let idx := ⌊a / width⌋₊ + 1
  have hi : (idx : ℝ) = (⌊a / width⌋₊ : ℝ) + 1 := by simp [idx]
  have hl : a < (idx : ℝ) * width := by
    rw [hi, ← div_lt_iff₀ hw]
    exact Nat.lt_floor_add_one _
  have hr : ((idx : ℝ) + 1) * width < b := by
    have hf := (le_div_iff₀ hw).mp (Nat.floor_le (div_nonneg ha hw.le))
    rw [hi]
    rw [mul_div_assoc] at gap
    change 2 * width < b - a at gap
    linarith
  have hmid : (idx : ℝ) * width < (idx + 1 : ℝ) * width := by linarith
  have hidx : idx < m := by
    have he : (m : ℝ) * width = H := mul_div_cancel₀ _ hm'.ne'
    have ht := lt_of_mul_lt_mul_right ((hmid.trans hr).trans_le (hb.trans he.ge)) hw.le
    exact_mod_cast ht
  refine ⟨⟨idx, hidx⟩, ?_⟩
  have eq (y : ℝ) : y / m * H = y * width := by unfold width; ring
  rw [eq, eq]
  exact ⟨hl, hmid, hr⟩

private theorem tail_sub_le (hm : 0 < m) (he : totalMass ν₁ = totalMass ν₂)
    (hs : EqualSlices ν₁ ν₂ m) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    upperTail ν₁ x - upperTail ν₂ x ≤ 2 * totalMass ν₁ / m := by
  by_contra! gap
  obtain ⟨j, hl, hmid, hr⟩ := grid_gap (a := upperTail ν₂ x) measureReal_nonneg
    (upperTail_le_totalMass ν₁ hx.1) hm gap (totalMass_nonneg ν₁)
  let lo := j.val / (m : ℝ) * totalMass ν₁
  let hi := (j.val + 1 : ℝ) / m * totalMass ν₁
  let μ := volume.restrict (Ioo lo hi)
  haveI : (ae μ).NeBot := ae_neBot.mpr (mt Measure.restrict_eq_zero.mp
    (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hmid)).ne'))
  have hmem : ∀ᵐ u ∂μ, u ∈ Ioo lo hi := ae_restrict_mem measurableSet_Ioo
  have hlow : 0 ≤ lo := (show 0 ≤ upperTail ν₂ x from measureReal_nonneg).trans hl.le
  have hint (ν : Measure ℝ) : Integrable (quantile ν) μ := by
    refine (integrable_const (1 : ℝ)).mono' (quantile_measurable ν).aestronglyMeasurable ?_
    filter_upwards [hmem] with u hu
    have hb := quantile_mem_Icc ν (hlow.trans hu.1.le)
    rw [Real.norm_eq_abs, abs_of_nonneg hb.1]
    exact hb.2
  have strict : ∀ᵐ u ∂μ, quantile ν₂ u < quantile ν₁ u := by
    filter_upwards [hmem] with u hu
    have hu0 := hlow.trans hu.1.le
    have hle : quantile ν₂ u ≤ x := le_of_not_gt fun ht =>
      (not_lt.mpr (hl.trans hu.1).le) ((lt_quantile_iff ν₂ hx hu0).mp ht)
    exact hle.trans_lt ((lt_quantile_iff ν₁ hx hu0).mpr (hu.2.trans hr))
  have ha : 0 ≤ j.val / (m : ℝ) := by positivity
  have eq := hs j
  rw [quantileInt_eq_integral_quantile ν₁ ha, quantileInt_eq_integral_quantile ν₂ ha,
    ← he] at eq
  have hz : ∫ u, quantile ν₁ u - quantile ν₂ u ∂μ = 0 := by
    rw [integral_sub (hint ν₁) (hint ν₂)]
    exact sub_eq_zero.mpr eq
  have hzero := (integral_eq_zero_iff_of_nonneg_ae
    (strict.mono fun _ ht => sub_nonneg.mpr ht.le) ((hint ν₁).sub (hint ν₂))).mp hz
  obtain ⟨u, hu, heq⟩ := (strict.and hzero).exists
  exact (sub_pos.mpr hu).ne' heq

theorem upperTail_diff_le (hm : 0 < m) (he : totalMass ν₁ = totalMass ν₂)
    (hs : EqualSlices ν₁ ν₂ m) : ∀ x ∈ Icc (0 : ℝ) 1,
    |upperTail ν₁ x - upperTail ν₂ x| ≤ 2 * totalMass ν₁ / m := by
  intro x hx
  have rev := tail_sub_le hm he.symm (fun j => (hs j).symm) hx
  rw [← he] at rev
  exact abs_sub_le_iff.mpr ⟨tail_sub_le hm he hs hx, rev⟩

theorem closedTail_diff_le (hm : 0 < m) (he : totalMass ν₁ = totalMass ν₂)
    (hs : EqualSlices ν₁ ν₂ m) : ∀ x ∈ Icc (0 : ℝ) 1,
    |ν₁.real (Icc x 1) - ν₂.real (Icc x 1)| ≤ 2 * totalMass ν₁ / m := by
  intro x hx
  rcases hx.1.eq_or_lt with hz | hp
  · subst x
    rw [show ν₁.real (Icc 0 1) = ν₂.real (Icc 0 1) from he, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (totalMass_nonneg ν₁)) (Nat.cast_nonneg _)
  apply le_of_tendsto ((upperTail_leftLimit ν₁ x).sub (upperTail_leftLimit ν₂ x)).abs
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hp)] with n hn
  exact upperTail_diff_le hm he hs _ ⟨sub_nonneg.mpr hn.le,
    (sub_le_self _ (by positivity)).trans hx.2⟩

private theorem upper_cut {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Icc 0 1)) (t : ℝ) :
    let S := {x ∈ Icc (0 : ℝ) 1 | t < φ x}
    S = ∅ ∨ ∃ a ∈ Icc (0 : ℝ) 1, S = Ioc a 1 ∨ S = Icc a 1 := by
  intro S
  rcases S.eq_empty_or_nonempty with he | hn
  · exact .inl he
  have hb : BddBelow S := ⟨0, fun _ hx => hx.1.1⟩
  have ha : sInf S ∈ Icc (0 : ℝ) 1 := ⟨le_csInf hn (fun _ hx => hx.1.1),
    (csInf_le hb hn.choose_spec).trans hn.choose_spec.1.2⟩
  have hsub : S ⊆ Icc (sInf S) 1 := fun _ hx => ⟨csInf_le hb hx, hx.1.2⟩
  refine .inr ⟨_, ha, ?_⟩
  by_cases hm : sInf S ∈ S
  · exact .inr (Subset.antisymm hsub fun _ hx =>
      have hy := mem_Icc.mpr ⟨ha.1.trans hx.1, hx.2⟩
      ⟨hy, hm.2.trans_le (hφ.monotoneOn ha hy hx.1)⟩)
  · left
    refine Subset.antisymm (fun y hy => ⟨(hsub hy).1.lt_of_ne (fun eq => hm (eq.symm ▸ hy)),
      (hsub hy).2⟩) ?_
    intro y hy
    obtain ⟨b, hbs, hby⟩ := exists_lt_of_csInf_lt hn hy.1
    have hmem := mem_Icc.mpr ⟨ha.1.trans hy.1.le, hy.2⟩
    exact ⟨hmem, hbs.2.trans (hφ hbs.1 hmem hby)⟩

theorem reparam_tail_diff_le (hm : 0 < m) (he : totalMass ν₁ = totalMass ν₂)
    (hs : EqualSlices ν₁ ν₂ m) {φ : ℝ → ℝ} (hφ : StrictMonoOn φ (Icc 0 1)) (t : ℝ) :
    |ν₁.real {x ∈ Icc 0 1 | t < φ x} - ν₂.real {x ∈ Icc 0 1 | t < φ x}| ≤
      2 * totalMass ν₁ / m := by
  rcases upper_cut hφ t with hz | ⟨a, ha, heq | heq⟩
  · rw [hz, measureReal_empty, measureReal_empty, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (totalMass_nonneg ν₁)) (Nat.cast_nonneg _)
  · rw [heq]; exact upperTail_diff_le hm he hs a ha
  · rw [heq]; exact closedTail_diff_le hm he hs a ha

theorem real_Ioi_diff_le (hm : 0 < m) (he : totalMass ν₁ = totalMass ν₂)
    (hs : EqualSlices ν₁ ν₂ m) (h₁ : ν₁ (Icc 0 1)ᶜ = 0) (h₂ : ν₂ (Icc 0 1)ᶜ = 0)
    (x : ℝ) : |ν₁.real (Ioi x) - ν₂.real (Ioi x)| ≤ 2 * totalMass ν₁ / m := by
  have eq (ν : Measure ℝ) (hsupp : ν (Icc 0 1)ᶜ = 0) :
      ν.real (Ioi x) = ν.real {y ∈ Icc 0 1 | x < id y} := by
    calc
      _ = (ν.restrict (Icc 0 1)).real (Ioi x) := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
      _ = _ := by rw [measureReal_restrict_apply measurableSet_Ioi, inter_comm]; rfl
  rw [eq ν₁ h₁, eq ν₂ h₂]
  exact reparam_tail_diff_le hm he hs (strictMono_id.strictMonoOn _) x

theorem real_Ici_diff_le (hm : 0 < m) (he : totalMass ν₁ = totalMass ν₂)
    (hs : EqualSlices ν₁ ν₂ m) (h₁ : ν₁ (Icc 0 1)ᶜ = 0) (h₂ : ν₂ (Icc 0 1)ᶜ = 0)
    (x : ℝ) : |ν₁.real (Ici x) - ν₂.real (Ici x)| ≤ 2 * totalMass ν₁ / m := by
  have eq (ν : Measure ℝ) (hsupp : ν (Icc 0 1)ᶜ = 0) :
      ν.real (Ici x) = ν.real (Icc (max x 0) 1) := by
    calc
      _ = (ν.restrict (Icc 0 1)).real (Ici x) := by
        rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)]
      _ = _ := by
        rw [measureReal_restrict_apply measurableSet_Ici, show Ici x ∩ Icc 0 1 =
          Icc (max x 0) 1 by ext; simp [max_le_iff, and_assoc]]
  rw [eq ν₁ h₁, eq ν₂ h₂]
  rcases le_or_gt (max x 0) 1 with hx | hx
  · exact closedTail_diff_le hm he hs _ ⟨le_max_right _ _, hx⟩
  · rw [Icc_eq_empty_of_lt hx, measureReal_empty, measureReal_empty, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (totalMass_nonneg ν₁)) (Nat.cast_nonneg _)

theorem firstMoment_eq (hm : 0 < m) (hs : EqualSlices ν₁ ν₂ m) :
    quantileInt ν₁ 0 1 = quantileInt ν₂ 0 1 := by
  have partialEq (n : ℕ) (hn : n ≤ m) :
      quantileInt ν₁ 0 (n / (m : ℝ)) = quantileInt ν₂ 0 (n / (m : ℝ)) := by
    induction n with
    | zero => simp [quantileInt_eq_integral_quantile _ (le_refl (0 : ℝ))]
    | succ n ih =>
      have hl : 0 ≤ n / (m : ℝ) := by positivity
      have hr : n / (m : ℝ) ≤ (n + 1 : ℝ) / m :=
        div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      rw [Nat.cast_succ, ← quantileInt_add_adjacent ν₁ hl hr,
        ← quantileInt_add_adjacent ν₂ hl hr, ih (by omega)]
      exact congrArg (_ + ·) (hs ⟨n, hn⟩)
  simpa [div_self (show (m : ℝ) ≠ 0 by positivity)] using partialEq m le_rfl

theorem integral_eq (hm : 0 < m) (hs : EqualSlices ν₁ ν₂ m) :
    (∫ x in Icc (0 : ℝ) 1, x ∂ν₁) = ∫ x in Icc (0 : ℝ) 1, x ∂ν₂ := by
  rw [← quantileInt_firstMoment, ← quantileInt_firstMoment, firstMoment_eq hm hs]

end Scalar

section Grid

private theorem elem_inter_Iio {S : Set ℝ} (hs : U23.ElemSet S) (x : ℝ) :
    U23.ElemSet (S ∩ Iio x) := by
  cases hs with
  | Ioo a b => rw [Ioo_inter_Iio]; exact .Ioo _ _
  | Ico a b => rw [Ico_inter_Iio]; exact .Ico _ _
  | Ioc a b =>
    rcases lt_or_ge b x with h | h
    · rw [inter_eq_left.mpr (show Ioc a b ⊆ Iio x from fun _ hy => hy.2.trans_lt h)]
      exact .Ioc _ _
    · rw [show Ioc a b ∩ Iio x = Ioo a x from Set.ext fun _ =>
        ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.le.trans h⟩, hy.2⟩⟩]
      exact .Ioo _ _
  | Icc a b =>
    rcases lt_or_ge b x with h | h
    · rw [inter_eq_left.mpr (show Icc a b ⊆ Iio x from fun _ hy => hy.2.trans_lt h)]
      exact .Icc _ _
    · rw [show Icc a b ∩ Iio x = Ico a x from Set.ext fun _ =>
        ⟨fun hy => ⟨hy.1.1, hy.2⟩, fun hy => ⟨⟨hy.1, hy.2.le.trans h⟩, hy.2⟩⟩]
      exact .Ico _ _
  | singleton a =>
    by_cases h : a < x
    · rw [inter_eq_left.mpr (singleton_subset_iff.mpr (show a ∈ Iio x from h))]
      exact .singleton _
    · rw [show {a} ∩ Iio x = ∅ by ext y; simp; aesop, ← Ioo_self a]
      exact .Ioo _ _

private theorem sdiff_point {r : ℕ} {S : Set ℝ} (hs : U23.DisjointElemUnion r S) (a : ℝ) :
    ∃ n, U23.DisjointElemUnion n (S \ {a}) := by
  obtain ⟨E, he, hd, rfl⟩ := hs
  let D : Fin r ⊕ Fin r → Set ℝ := Sum.elim (fun i => E i ∩ Iio a) (fun i => E i ∩ Ioi a)
  have elem : ∀ i, U23.ElemSet (D i) := by
    rintro (i | i)
    · exact elem_inter_Iio (he i) a
    · exact (he i).inter_Ioi a
  have sep : Pairwise (fun i j => Disjoint (D i) (D j)) := by
    rintro (i | i) (j | j) hij
    · exact (hd (mt (congrArg Sum.inl) hij)).mono inter_subset_left inter_subset_left
    · exact Set.disjoint_left.mpr fun _ hx hy => lt_asymm (mem_Iio.mp hx.2) (mem_Ioi.mp hy.2)
    · exact Set.disjoint_left.mpr fun _ hx hy => lt_asymm (mem_Ioi.mp hx.2) (mem_Iio.mp hy.2)
    · exact (hd (mt (congrArg Sum.inr) hij)).mono inter_subset_left inter_subset_left
  let e := Fintype.equivFin (Fin r ⊕ Fin r)
  refine ⟨_, D ∘ e.symm, fun i => elem _, fun _ _ hij => sep (e.symm.injective.ne hij), ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hne⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rcases lt_or_gt_of_ne (show x ≠ a from hne) with hlt | hgt
    · apply mem_iUnion.mpr
      refine ⟨e (.inl i), ?_⟩
      rw [Function.comp_apply, e.symm_apply_apply]
      exact ⟨hi, hlt⟩
    · apply mem_iUnion.mpr
      refine ⟨e (.inr i), ?_⟩
      rw [Function.comp_apply, e.symm_apply_apply]
      exact ⟨hi, hgt⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    rw [Function.comp_apply] at hi
    generalize e.symm i = idx at hi
    cases idx with
    | inl j => exact ⟨mem_iUnion.mpr ⟨j, hi.1⟩, (mem_Iio.mp hi.2).ne⟩
    | inr j => exact ⟨mem_iUnion.mpr ⟨j, hi.1⟩, (mem_Ioi.mp hi.2).ne'⟩

theorem sdiff_finset_disjointElemUnion {r : ℕ} {S : Set ℝ} (hs : U23.DisjointElemUnion r S)
    (W : Finset ℝ) : ∃ r', U23.DisjointElemUnion r' (S \ (W : Set ℝ)) := by
  induction W using Finset.induction_on with
  | empty => simpa using (show ∃ n, U23.DisjointElemUnion n S from ⟨_, hs⟩)
  | @insert a W _ ih =>
    obtain ⟨n, hn⟩ := ih
    rw [Finset.coe_insert, show S \ insert a (W : Set ℝ) = (S \ (W : Set ℝ)) \ {a} by
      ext; simp; tauto]
    exact sdiff_point hn a

def dyadicCell (k : ℕ) (j : Fin (2 ^ k)) : Set ℝ :=
  Ioc (j.val / (2 ^ k : ℝ)) ((j.val + 1 : ℝ) / 2 ^ k)

def puncturedCell (k : ℕ) (W : Finset ℝ) (j : Fin (2 ^ k)) : Set ℝ :=
  dyadicCell k j \ (W : Set ℝ)

variable (k : ℕ) (W : Finset ℝ)

theorem puncturedCell_subset (j : Fin (2 ^ k)) : puncturedCell k W j ⊆ Ioc (0 : ℝ) 1 := by
  intro x hx
  have hr : (j.val + 1 : ℝ) / 2 ^ k ≤ 1 := (div_le_one (by positivity)).mpr
    (by exact_mod_cast j.isLt)
  exact ⟨lt_of_le_of_lt (by positivity) hx.1.1, hx.1.2.trans hr⟩

theorem puncturedCell_disjointElemUnion (j : Fin (2 ^ k)) :
    ∃ r, U23.DisjointElemUnion r (puncturedCell k W j) :=
  sdiff_finset_disjointElemUnion (U23.ElemSet.Ioc _ _).one W

theorem puncturedCell_measurable (j : Fin (2 ^ k)) : MeasurableSet (puncturedCell k W j) :=
  (puncturedCell_disjointElemUnion k W j).choose_spec.measurable

theorem puncturedCell_disjoint : Pairwise (fun i j => Disjoint (puncturedCell k W i)
    (puncturedCell k W j)) := by
  have ordered {i j : Fin (2 ^ k)} (hij : i < j) :
      Disjoint (puncturedCell k W i) (puncturedCell k W j) := by
    have hle : (i.val + 1 : ℝ) / 2 ^ k ≤ j.val / (2 ^ k : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast (show i.val + 1 ≤ j.val from hij))
        (by positivity)
    exact Set.disjoint_left.mpr fun _ hi hj => (not_lt.mpr (hi.1.2.trans hle)) hj.1.1
  intro i j hij
  exact (lt_or_gt_of_ne hij).elim ordered fun h => (ordered h).symm

theorem iUnion_puncturedCell : (⋃ j, puncturedCell k W j) = Ioc (0 : ℝ) 1 \ (W : Set ℝ) := by
  refine Subset.antisymm (iUnion_subset fun j _ hx => ⟨puncturedCell_subset k W j hx, hx.2⟩) ?_
  intro x hx
  have hp : 0 < (2 : ℝ) ^ k := by positivity
  have hx0 := mul_pos hx.1.1 hp
  have hl : 0 < ⌈x * 2 ^ k⌉₊ := Nat.lt_ceil.mpr (by simpa using hx0)
  have hr : ⌈x * 2 ^ k⌉₊ ≤ 2 ^ k := Nat.ceil_le.mpr (by
    push_cast
    exact mul_le_of_le_one_left hp.le hx.1.2)
  let j : Fin (2 ^ k) := ⟨⌈x * 2 ^ k⌉₊ - 1, by omega⟩
  have hj : j.val + 1 = ⌈x * 2 ^ k⌉₊ := by dsimp [j]; omega
  refine mem_iUnion.mpr ⟨j, ⟨(div_lt_iff₀ hp).mpr (Nat.lt_ceil.mp (by omega)),
    (le_div_iff₀ hp).mpr ?_⟩, hx.2⟩
  rw [← Nat.cast_succ, Nat.succ_eq_add_one, hj]
  exact Nat.le_ceil _

def posExceptions : Finset ℝ := W.filter (fun a => 0 < a)

def layerTestCount : ℕ := (posExceptions W).card + 2 ^ k * (1 + 4 ^ k)

theorem layerTestCount_le (hW : 0 ∈ W) :
    layerTestCount k W ≤ W.card - 1 + 2 ^ k * (1 + 4 ^ k) := by
  have hsub : posExceptions W ⊆ W.erase 0 := by
    intro a ha
    obtain ⟨haW, hp⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_erase.mpr ⟨hp.ne', haW⟩
  rw [← Finset.card_erase_of_mem hW]
  exact Nat.add_le_add_right (Finset.card_le_card hsub) _

end Grid

open U23

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
variable (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
variable (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ)

structure LayerExact : Prop where
  exception : ∀ a ∈ W, 0 < a → posMass F X p u cols v {a} = negMass F X p u cols v {a}
  mass : ∀ j, posMass F X p u cols v (puncturedCell k W j) =
    negMass F X p u cols v (puncturedCell k W j)
  slice : ∀ j, ∀ s : Fin (4 ^ k),
    posQuantileInt F X p u cols (puncturedCell k W j)
      (s.val / (4 ^ k : ℝ)) ((s.val + 1 : ℝ) / 4 ^ k) v =
    negQuantileInt F X p u cols (puncturedCell k W j)
      (s.val / (4 ^ k : ℝ)) ((s.val + 1 : ℝ) / 4 ^ k) v

structure CellBounds (I : Set ℝ) : Prop where
  openTail : ∀ x : ℝ, |upperTailPos F X p u cols v I x - upperTailNeg F X p u cols v I x| ≤
    2 * posMass F X p u cols v I / (4 ^ k : ℝ)
  closedTail : ∀ x : ℝ, |posMass F X p u cols v (I ∩ Ici x) - negMass F X p u cols v (I ∩ Ici x)| ≤
    2 * posMass F X p u cols v I / (4 ^ k : ℝ)
  reparam : ∀ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) → ∀ t : ℝ,
    |posMass F X p u cols v {x ∈ I | t < φ x} - negMass F X p u cols v {x ∈ I | t < φ x}| ≤
      2 * posMass F X p u cols v I / (4 ^ k : ℝ)
  moment : posQuantileInt F X p u cols I 0 1 v = negQuantileInt F X p u cols I 0 1 v

private abbrev TestIndex := ↥(posExceptions W) ⊕ (Fin (2 ^ k) × Option (Fin (4 ^ k)))

private def testEquiv : TestIndex k W ≃ Fin (layerTestCount k W) :=
  Fintype.equivFinOfCardEq (by simp [TestIndex, layerTestCount, Nat.add_comm 1])

private def indexedTest : TestIndex k W → (ℝ → ℝ) → ℝ
  | .inl a => fun w => massDiff F X p u cols w {a.val}
  | .inr (j, none) => fun w => massDiff F X p u cols w (puncturedCell k W j)
  | .inr (j, some s) => quantileDiff F X p u cols (puncturedCell k W j)
      (s.val / (4 ^ k : ℝ)) ((s.val + 1 : ℝ) / 4 ^ k)

def layerTest (i : Fin (layerTestCount k W)) : (ℝ → ℝ) → ℝ :=
  indexedTest F X p u cols k W ((testEquiv k W).symm i)

theorem layerExact_iff : LayerExact F X p u cols k W v ↔
    ∀ i, layerTest F X p u cols k W i v = 0 := by
  unfold layerTest
  rw [← (testEquiv k W).symm.surjective.forall (p := fun idx =>
    indexedTest F X p u cols k W idx v = 0)]
  constructor
  · intro h
    rintro (a | ⟨j, _ | s⟩)
    · obtain ⟨ha, hp⟩ := Finset.mem_filter.mp a.property
      exact sub_eq_zero.mpr (h.exception _ ha hp)
    · exact sub_eq_zero.mpr (h.mass j)
    · exact sub_eq_zero.mpr (h.slice j s)
  · intro hz
    refine ⟨fun a ha hp => ?_, fun j => sub_eq_zero.mp (hz (.inr (j, none))),
      fun j s => sub_eq_zero.mp (hz (.inr (j, some s)))⟩
    exact sub_eq_zero.mp (hz (.inl ⟨a, Finset.mem_filter.mpr ⟨ha, hp⟩⟩))

variable {F X p u cols k W v} {J₀ U : M} {flag : Scale F p U}
  {Alg : NonUnitalStarSubalgebra ℂ M} {ξ : ℝ → ℝ} {q : ℕ}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)

include h in
theorem singleton_mass_iff (hv : U11.SignFun v) (a : ℝ) :
    let e := U11.half F p u cols v
    let Y := comp e (X 2)
    posMass F X p u cols v {a} = negMass F X p u cols v {a} ↔
      F.tr (F.fcCorner e Y (chi {a})) = F.tr (F.fcCorner e Y (chi {-a})) := by
  have pre : Neg.neg ⁻¹' {a} = ({-a} : Set ℝ) := Set.ext fun _ => neg_eq_iff_eq_neg
  simp only [negMass, posMass, pre, U16.cornerIntervalMass, U05.half_trace F (h.atSign hv).tr,
    mul_right_inj' (by norm_num : (2 : ℝ) ≠ 0)]

include hX h

theorem layerTest_valid (k : ℕ) (W : Finset ℝ) (i : Fin (layerTestCount k W)) :
    let test := layerTest F X p u cols k W i
    NullInvariant test ∧ SignOdd test ∧ SignContinuous test := by
  have massTest {S : Set ℝ} {r : ℕ} (hs : DisjointElemUnion r S) :
      let test := fun w => massDiff F X p u cols w S
      NullInvariant test ∧ SignOdd test ∧ SignContinuous test :=
    ⟨fun _ _ hv hw he => massDiff_ae_eq h hv hw he S,
      fun _ hv => massDiff_neg hX h hv hs.measurable, massDiff_continuous hX h hs⟩
  unfold layerTest
  generalize (testEquiv k W).symm i = idx
  rcases idx with a | ⟨j, _ | s⟩
  · exact massTest (ElemSet.singleton a.val).one
  · exact massTest (puncturedCell_disjointElemUnion k W j).choose_spec
  · have hs := (puncturedCell_disjointElemUnion k W j).choose_spec
    have hi := puncturedCell_subset k W j
    have hl : 0 ≤ s.val / (4 ^ k : ℝ) := by positivity
    have hab : s.val / (4 ^ k : ℝ) ≤ (s.val + 1 : ℝ) / 4 ^ k :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hr : (s.val + 1 : ℝ) / 4 ^ k ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast s.isLt)
    exact ⟨quantileDiff_nullInvariant h _ _ _, quantileDiff_odd hX h hi hs.measurable _ _,
      quantileDiff_continuous hX h hi hs hl hab hr⟩

theorem exists_layerExact (hξ : U11.SignFun ξ) (hq : layerTestCount k W ≤ q) :
    ∃ z ∈ coordSphere q, LayerExact F X p u cols k W (sphereSign ξ z) := by
  have valid := layerTest_valid hX h k W
  obtain ⟨z, hz, zero⟩ := balance_odd_tests hq hξ (layerTest F X p u cols k W)
    (fun i => (valid i).1) (fun i => (valid i).2.1) (fun i => (valid i).2.2)
  exact ⟨z, hz, (layerExact_iff ..).mpr zero⟩

theorem cellBounds (hv : U11.SignFun v) (hex : LayerExact F X p u cols k W v)
    (j : Fin (2 ^ k)) : CellBounds F X p u cols k v (puncturedCell k W j) := by
  let I := puncturedCell k W j
  have hi := puncturedCell_subset k W j
  have hmeas := puncturedCell_measurable k W j
  let ν₁ := posSpecMeasure F X p u cols v I
  let ν₂ := negSpecMeasure F X p u cols v I
  haveI : IsFiniteMeasure ν₁ := posSpecMeasure_finite hX h hv I
  haveI : IsFiniteMeasure ν₂ := negSpecMeasure_finite hX h hv I
  have h₁ := posSpecMeasure_support F X p u cols v hi
  have h₂ := negSpecMeasure_support F X p u cols v hi
  have hpos := totalMass_posSpecMeasure hX h hv hi hmeas
  have hneg := totalMass_negSpecMeasure hX h hv hi hmeas
  have he : totalMass ν₁ = totalMass ν₂ := hpos.trans ((hex.mass j).trans hneg.symm)
  have hs : EqualSlices ν₁ ν₂ (4 ^ k) := by
    intro s
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact hex.slice j s
  have hm : 0 < (4 : ℕ) ^ k := by positivity
  have transfer {S : Set ℝ} (hS : MeasurableSet S)
      (bound : |ν₁.real S - ν₂.real S| ≤ 2 * totalMass ν₁ / ((4 ^ k : ℕ) : ℝ)) :
      |posMass F X p u cols v (I ∩ S) - negMass F X p u cols v (I ∩ S)| ≤
        2 * posMass F X p u cols v I / (4 ^ k : ℝ) := by
    rw [← posSpecMeasure_real hX h hv hi hmeas hS, ← negSpecMeasure_real hX h hv hi hmeas hS,
      ← hpos]
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using bound
  refine ⟨fun x => transfer measurableSet_Ioi (real_Ioi_diff_le hm he hs h₁ h₂ x),
    fun x => transfer measurableSet_Ici (real_Ici_diff_le hm he hs h₁ h₂ x),
    ?_, firstMoment_eq hm hs⟩
  intro φ hφ t
  have hc : MeasurableSet {x ∈ Icc 0 1 | t < φ x} := by
    rcases upper_cut hφ t with hz | ⟨a, _, ho | hc⟩
    · rw [hz]; exact MeasurableSet.empty
    · rw [ho]; exact measurableSet_Ioc
    · rw [hc]; exact measurableSet_Icc
  have eq : I ∩ {x ∈ Icc 0 1 | t < φ x} = {x ∈ I | t < φ x} :=
    Set.ext fun _ => ⟨fun hx => ⟨hx.1, hx.2.2⟩,
      fun hx => ⟨hx.1, Ioc_subset_Icc_self (hi hx.1), hx.2⟩⟩
  simpa only [eq] using transfer hc (reparam_tail_diff_le hm he hs hφ t)

theorem layer_mass_sum_le (hv : U11.SignFun v) (hex : LayerExact F X p u cols k W v) :
    2 * ∑ j, posMass F X p u cols v (puncturedCell k W j) ≤ 1 := by
  let e := U11.half F p u cols v
  let Y := comp e (X 2)
  have hp : Projection e := (h.atSign hv).proj
  have hc : InCorner e Y := (U05.corner_iff hp).mpr ⟨X 2, rfl⟩
  have hy : star Y = Y := by rw [show Y = e * X 2 * e from rfl, star_mul, star_mul,
    hp.sa, (hX 2).1, mul_assoc]
  let μ := F.borel.μ Y
  haveI : IsProbabilityMeasure μ := F.borel.prob hy
  have cut {S : Set ℝ} (hm : MeasurableSet S) (hz : (0 : ℝ) ∉ S) :
      μ.real S = F.tr (F.fcCorner e Y (chi S)) := by
    have valid : ValidBorel Y (chi S) := by
      refine ⟨Measurable.ite hm measurable_const measurable_const, 1, fun _ _ => ?_⟩
      unfold chi
      split <;> simp
    exact (F.spectral_mass hy hm).symm.trans (congrArg F.tr
      (F.fc_corner_zero hp hc hy valid (by simp [chi, hz])))
  have mass {S : Set ℝ} (hm : MeasurableSet S) (hz : (0 : ℝ) ∉ S) :
      posMass F X p u cols v S = 2 * μ.real S := by
    rw [cut hm hz]
    exact U05.half_trace F (h.atSign hv).tr _
  let P := puncturedCell k W
  let N := fun j => Neg.neg ⁻¹' P j
  have mp : ∀ j, MeasurableSet (P j) := puncturedCell_measurable k W
  have mn : ∀ j, MeasurableSet (N j) := fun j => (mp j).preimage measurable_neg
  have pos {x : ℝ} : x ∈ ⋃ j, P j → 0 < x := by
    intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact (puncturedCell_subset k W j hj).1
  have neg {x : ℝ} : x ∈ ⋃ j, N j → x < 0 := by
    intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact neg_pos.mp (pos (mem_iUnion.mpr ⟨j, hj⟩))
  have sep : Disjoint (⋃ j, P j) (⋃ j, N j) :=
    Set.disjoint_left.mpr fun _ hx hy => lt_asymm (pos hx) (neg hy)
  have dp : Pairwise (fun i j => Disjoint (P i) (P j)) := puncturedCell_disjoint k W
  have dn : Pairwise (fun i j => Disjoint (N i) (N j)) :=
    fun _ _ hij => (dp hij).preimage Neg.neg
  have zp : (0 : ℝ) ∉ ⋃ j, P j := fun hx => lt_irrefl _ (pos hx)
  have zn : (0 : ℝ) ∉ ⋃ j, N j := fun hx => lt_irrefl _ (neg hx)
  let S := (⋃ j, P j) ∪ (⋃ j, N j)
  have hm : MeasurableSet S := (MeasurableSet.iUnion mp).union (MeasurableSet.iUnion mn)
  have hz : (0 : ℝ) ∉ S := fun hx => hx.elim zp zn
  have bound : μ.real S ≤ 1 / 2 := by
    rw [cut hm hz]
    exact (F.piece_trace (U05.spectral_piece F hp hc hy hm) hp).trans (h.atSign hv).tr.le
  have eq (j) : posMass F X p u cols v (P j) = μ.real (P j) + μ.real (N j) := by
    have ep := mass (mp j) (fun hx => zp (mem_iUnion.mpr ⟨j, hx⟩))
    have en := mass (mn j) (fun hx => zn (mem_iUnion.mpr ⟨j, hx⟩))
    have same : posMass F X p u cols v (P j) = posMass F X p u cols v (N j) := hex.mass j
    linarith only [ep, en, same]
  unfold S at bound
  rw [measureReal_union sep (MeasurableSet.iUnion mn), measureReal_iUnion_fintype dp mp,
    measureReal_iUnion_fintype dn mn] at bound
  change 2 * ∑ j, posMass F X p u cols v (P j) ≤ 1
  simp_rw [eq, Finset.sum_add_distrib]
  linarith only [bound]

theorem layerExact_consequences (hv : U11.SignFun v) (hex : LayerExact F X p u cols k W v) :
    (∀ j, CellBounds F X p u cols k v (puncturedCell k W j)) ∧
    2 * ∑ j, posMass F X p u cols v (puncturedCell k W j) ≤ 1 ∧
    ∑ j, posMass F X p u cols v (puncturedCell k W j) ≤ 1 / 2 := by
  have bound := layer_mass_sum_le hX h hv hex
  exact ⟨cellBounds hX h hv hex, bound, by linarith only [bound]⟩

theorem result (k : ℕ) (hW : 0 ∈ W) :
    (∀ (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂],
      ∀ m : ℕ, 0 < m → totalMass ν₁ = totalMass ν₂ → EqualSlices ν₁ ν₂ m →
      let B := 2 * totalMass ν₁ / m
      (∀ x ∈ Icc (0 : ℝ) 1, |upperTail ν₁ x - upperTail ν₂ x| ≤ B) ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |ν₁.real (Icc x 1) - ν₂.real (Icc x 1)| ≤ B) ∧
      (ν₁ (Icc 0 1)ᶜ = 0 → ν₂ (Icc 0 1)ᶜ = 0 → ∀ x : ℝ,
        |ν₁.real (Ioi x) - ν₂.real (Ioi x)| ≤ B ∧ |ν₁.real (Ici x) - ν₂.real (Ici x)| ≤ B) ∧
      (∀ φ : ℝ → ℝ, StrictMonoOn φ (Icc 0 1) → ∀ t : ℝ,
        |ν₁.real {x ∈ Icc 0 1 | t < φ x} - ν₂.real {x ∈ Icc 0 1 | t < φ x}| ≤ B) ∧
      quantileInt ν₁ 0 1 = quantileInt ν₂ 0 1 ∧
      (∫ x in Icc (0 : ℝ) 1, x ∂ν₁) = ∫ x in Icc (0 : ℝ) 1, x ∂ν₂) ∧
    layerTestCount k W ≤ W.card - 1 + 2 ^ k * (1 + 4 ^ k) ∧
    (∀ q : ℕ, layerTestCount k W ≤ q → ∀ ξ, U11.SignFun ξ →
      ∃ z ∈ coordSphere q, let w := sphereSign ξ z
        U11.SignFun w ∧ LayerExact F X p u cols k W w ∧
        (∀ j, CellBounds F X p u cols k w (puncturedCell k W j)) ∧
        2 * ∑ j, posMass F X p u cols w (puncturedCell k W j) ≤ 1 ∧
        ∑ j, posMass F X p u cols w (puncturedCell k W j) ≤ 1 / 2) := by
  refine ⟨?_, layerTestCount_le k W hW, ?_⟩
  · intro ν₁ ν₂ _ _ m hm he hs
    exact ⟨upperTail_diff_le hm he hs, closedTail_diff_le hm he hs,
      fun h₁ h₂ x => ⟨real_Ioi_diff_le hm he hs h₁ h₂ x, real_Ici_diff_le hm he hs h₁ h₂ x⟩,
      fun _ hφ => reparam_tail_diff_le hm he hs hφ, firstMoment_eq hm hs, integral_eq hm hs⟩
  · intro q hq ξ hξ
    obtain ⟨z, hz, hex⟩ := exists_layerExact hX h hξ hq
    have hv := sphereSign_sign hξ z
    exact ⟨z, hz, hv, hex, layerExact_consequences hX h hv hex⟩

end

end Compression.Work.U25
