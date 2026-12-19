import Approved

open Compression Compression.Book Compression.Library Finset
namespace Compression.Work.U13

set_option autoImplicit false

section Single

variable {M : Type*} [Ring M] [StarRing M] {m : ℕ}

def SingleZeroPartition (p Y : M) (E : Fin m → M) : Prop :=
  Partition p E ∧ ∀ i, comp (E i) Y = 0

theorem shift_zero_ok {p Y u : M} {E : Fin m → M} (hE : SingleZeroPartition p Y E)
    {i j : Fin m} (hne : i ≠ j) (hu : Piece u (E i)) (hY : star Y = Y)
    (hz : E j * Y * u = 0) : SingleZeroPartition p Y (shift E i j u) := by
  have subZero {v : M} (hv : Piece v (E i)) : comp v Y = 0 := by
    rw [← comp_in hv.right hv.left, hE.2 i, comp, mul_zero, zero_mul]
  refine ⟨hE.1.shift_ok hne hu, ?_⟩
  intro k
  by_cases hi : k = i
  · subst k
    simpa only [shift, if_true] using subZero (hu.compl (hE.1.proj i))
  by_cases hj : k = j
  · subst k
    have rev : u * Y * E j = 0 := by
      simpa only [star_mul, hu.proj.sa, hY, (hE.1.proj j).sa, star_zero, mul_assoc] using
        congrArg star hz
    have jj : E j * Y * E j = 0 := hE.2 j
    have uu : u * Y * u = 0 := subZero hu
    simp only [shift, if_neg hi, if_true, comp, add_mul, mul_add, jj, uu, hz, rev, add_zero]
  simpa only [shift, if_neg hi, if_neg hj] using hE.2 k

private theorem high_low {f t : Fin m → ℝ} (hs : ∑ k, f k = ∑ k, t k)
    (hne : ¬ ∀ k, f k = t k) : (∃ i, t i < f i) ∧ (∃ j, f j < t j) := by
  obtain ⟨k, hk⟩ := not_forall.mp hne
  constructor
  · by_contra! h
    exact (sum_lt_sum (fun i _ => h i) ⟨k, mem_univ _, lt_of_le_of_ne (h k) hk⟩).ne hs
  · by_contra! h
    exact (sum_lt_sum (fun i _ => h i) ⟨k, mem_univ _, lt_of_le_of_ne (h k) (Ne.symm hk)⟩).ne hs.symm

end Single

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {m : ℕ} {p Y : M} {E : Fin m → M}

theorem balance_single (hY : star Y = Y) {t : Fin m → ℝ} (hsum : ∑ k, t k = F.tr p)
    (hE : SingleZeroPartition p Y E)
    (compat : ∀ i j, F.tr (E i) ≠ t i → F.tr (E j) ≠ t j → t i = t j) :
    ∃ B, SingleZeroPartition p Y B ∧ (∀ k, F.tr (B k) = t k) ∧
      ∀ k, F.tr (E k) = t k → B k = E k := by
  let off := fun D : Fin m → M => univ.filter (fun k => F.tr (D k) ≠ t k)
  suffices work : ∀ n : ℕ, ∀ D : Fin m → M, SingleZeroPartition p Y D →
      (∀ i j, F.tr (D i) ≠ t i → F.tr (D j) ≠ t j → t i = t j) →
      (off D).card ≤ n → ∃ B, SingleZeroPartition p Y B ∧ (∀ k, F.tr (B k) = t k) ∧
        ∀ k, F.tr (D k) = t k → B k = D k from
    work _ E hE compat le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro D hD hcompat hcard
    by_cases done : ∀ k, F.tr (D k) = t k
    · exact ⟨D, hD, done, fun _ _ => rfl⟩
    have total : ∑ k, F.tr (D k) = ∑ k, t k := by rw [← map_sum, hD.1.tot, hsum]
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := high_low total done
    have hne : i ≠ j := fun eq => by subst j; exact (not_lt_of_gt hi) hj
    have same := hcompat i j hi.ne' hj.ne
    let amount := min (F.tr (D i) - t i) (t j - F.tr (D j))
    have pos : 0 < amount := lt_min (sub_pos.mpr hi) (sub_pos.mpr hj)
    have bound : amount ≤ F.tr (D i) - F.tr (D j) :=
      (min_le_left _ _).trans (sub_le_sub_left (hj.le.trans_eq same.symm) _)
    obtain ⟨u, hu, mass, hz⟩ := F.kernelSlice (hD.1.proj i) (hD.1.proj j) Y amount pos.le bound
    let moved := shift D i j u
    have hmoved : SingleZeroPartition p Y moved := shift_zero_ok hD hne hu hY hz
    have keep (k : Fin m) (hk : F.tr (D k) = t k) : moved k = D k := by
      have ki : k ≠ i := fun eq => by subst k; exact hi.ne' hk
      have kj : k ≠ j := fun eq => by subst k; exact hj.ne hk
      simp only [moved, shift, if_neg ki, if_neg kj]
    have prior (k : Fin m) (hk : F.tr (moved k) ≠ t k) : F.tr (D k) ≠ t k :=
      fun he => hk (by rw [keep k he, he])
    have sub : off moved ⊆ off D := fun k hk =>
      mem_filter.mpr ⟨mem_univ _, prior k (mem_filter.mp hk).2⟩
    have progress : ∃ k, F.tr (D k) ≠ t k ∧ F.tr (moved k) = t k := by
      rcases le_total (F.tr (D i) - t i) (t j - F.tr (D j)) with hle | hle
      · refine ⟨i, hi.ne', ?_⟩
        simp only [moved, shift, if_true, map_sub, mass, amount, min_eq_left hle, sub_sub_cancel]
      · refine ⟨j, hj.ne, ?_⟩
        simp only [moved, shift, if_neg hne.symm, if_true, map_add, mass, amount, min_eq_right hle]
        rw [add_comm, sub_add_cancel]
    obtain ⟨k, hk, hit⟩ := progress
    have lt : (off moved).card < n := by
      apply lt_of_lt_of_le _ hcard
      apply card_lt_card
      exact (ssubset_iff_of_subset sub).mpr ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩,
        fun h => (mem_filter.mp h).2 hit⟩
    obtain ⟨B, hB, trB, fixed⟩ := ih _ lt moved hmoved
      (fun a b ha hb => hcompat a b (prior a ha) (prior b hb)) le_rfl
    exact ⟨B, hB, trB, fun l hl => (fixed l (by rw [keep l hl, hl])).trans (keep l hl)⟩

theorem equalize_single (hm : 0 < m) (_hp : Projection p) (hY : star Y = Y)
    (hE : SingleZeroPartition p Y E) :
    ∃ B, SingleZeroPartition p Y B ∧ (∀ i, F.tr (B i) = F.tr p / (m : ℝ)) ∧
      ∀ i, F.tr (E i) = F.tr p / (m : ℝ) → B i = E i := by
  have total : ∑ _ : Fin m, F.tr p / (m : ℝ) = F.tr p := by
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hm.ne')]
  exact balance_single F hY total hE (fun _ _ _ _ => rfl)

theorem equalize_single_corner (hm : 0 < m) (hp : Projection p) (hne : p ≠ 0)
    (hY : star Y = Y) (hE : SingleZeroPartition p Y E) :
    ∃ B, SingleZeroPartition p Y B ∧ (∀ i, F.cornerTr p (B i) = 1 / (m : ℝ)) ∧
      ∀ i, F.cornerTr p (E i) = 1 / (m : ℝ) → B i = E i := by
  have normalize (v : M) : F.cornerTr p v = 1 / (m : ℝ) ↔ F.tr v = F.tr p / (m : ℝ) := by
    rw [F.cornerTr_apply, div_eq_iff (F.proj_pos hp hne).ne', div_mul_eq_mul_div, one_mul]
  obtain ⟨B, hB, trB, fixed⟩ := equalize_single F hm hp hY hE
  exact ⟨B, hB, fun i => (normalize _).mpr (trB i), fun i hi => fixed i ((normalize _).mp hi)⟩

section Three

variable {X A : Fin 3 → M} {q w : M}

theorem side_balance (hY : star (comp p (X 2)) = comp p (X 2))
    {t : Fin 3 → ℝ} (hsum : ∑ k, t k = F.tr p) (hA : Side X p A)
    (compat : ∀ i j, F.tr (A i) ≠ t i → F.tr (A j) ≠ t j → t i = t j) :
    ∃ B, Side X p B ∧ (∀ k, F.tr (B k) = t k) ∧ ∀ k, F.tr (A k) = t k → B k = A k :=
  Side.balance F.kernelSlice hY hsum hA compat

theorem side_keep_third_II1 (hX : SymInput F.tr X) (H : Chart X p q w)
    (hA : Side X p A) (ht : F.tr (A 2) = 1 / 10) :
    ∃ B, Side X p B ∧ SideMass5 F.tr B ∧ B 2 = A 2 :=
  Side.keep_third F.traceFacts F.kernelSlice hX H hA ht

theorem chartSix_of_unbalanced_II1 (hX : SymInput F.tr X) (H : Chart X p q w)
    (hA : Side X p A) : ChartSix F.tr X :=
  chartSix_of_unbalanced F.traceFacts F.kernelSlice hX H hA

end Three

theorem result :
    (∀ {m : ℕ} {p Y : M} {E : Fin m → M}, 0 < m → Projection p → star Y = Y →
      SingleZeroPartition p Y E → ∃ B, SingleZeroPartition p Y B ∧
        (∀ i, F.tr (B i) = F.tr p / (m : ℝ)) ∧ ∀ i, F.tr (E i) = F.tr p / (m : ℝ) → B i = E i) ∧
    (∀ {m : ℕ} {p Y : M} {E : Fin m → M}, 0 < m → Projection p → p ≠ 0 → star Y = Y →
      SingleZeroPartition p Y E → ∃ B, SingleZeroPartition p Y B ∧
        (∀ i, F.cornerTr p (B i) = 1 / (m : ℝ)) ∧
        ∀ i, F.cornerTr p (E i) = 1 / (m : ℝ) → B i = E i) ∧
    (∀ {m : ℕ} {p Y : M} {E : Fin m → M} {t : Fin m → ℝ}, star Y = Y →
      ∑ k, t k = F.tr p → SingleZeroPartition p Y E →
      (∀ i j, F.tr (E i) ≠ t i → F.tr (E j) ≠ t j → t i = t j) →
      ∃ B, SingleZeroPartition p Y B ∧ (∀ k, F.tr (B k) = t k) ∧
        ∀ k, F.tr (E k) = t k → B k = E k) ∧
    (∀ {p : M} {X A : Fin 3 → M} {t : Fin 3 → ℝ}, star (comp p (X 2)) = comp p (X 2) →
      ∑ k, t k = F.tr p → Side X p A →
      (∀ i j, F.tr (A i) ≠ t i → F.tr (A j) ≠ t j → t i = t j) →
      ∃ B, Side X p B ∧ (∀ k, F.tr (B k) = t k) ∧ ∀ k, F.tr (A k) = t k → B k = A k) ∧
    (∀ {p q w : M} {X A : Fin 3 → M}, SymInput F.tr X → Chart X p q w → Side X p A →
      F.tr (A 2) = 1 / 10 → ∃ B, Side X p B ∧ SideMass5 F.tr B ∧ B 2 = A 2) ∧
    (∀ {p q w : M} {X A : Fin 3 → M}, SymInput F.tr X → Chart X p q w → Side X p A →
      ChartSix F.tr X) :=
  ⟨fun hm hp hY hE => equalize_single F hm hp hY hE,
    fun hm hp hne hY hE => equalize_single_corner F hm hp hne hY hE,
    fun hY hs hE => balance_single F hY hs hE,
    fun hY hs hA => side_balance F hY hs hA,
    fun hX H hA => side_keep_third_II1 F hX H hA,
    fun hX H hA => chartSix_of_unbalanced_II1 F hX H hA⟩

end Compression.Work.U13
