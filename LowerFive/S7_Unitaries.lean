import LowerFive.S7_Reduced

/-! Arbitrary reduced words in finitely many independent Haar unitaries. -/
noncomputable section
namespace Compression.LowerFive.S7

open MeasureTheory Matrix Filter Topology
open scoped Matrix.L2OpNorm ComplexConjugate

variable {d n : ℕ}

def powerBlock (x : samples d n) (a : Fin d × ℤ) := (x a.1) ^ a.2

def evalUnitaries (x : Fin d → unitaryGroup (Fin n) ℂ) (w : List (Fin d × ℤ)) :
    Matrix (Fin n) (Fin n) ℂ := ↑(word (powerBlock x) w)

@[simp] lemma evalUnitaries_nil (x : samples d n) : evalUnitaries x [] = 1 := rfl

lemma evalUnitaries_cons (x : samples d n) (a : Fin d × ℤ) (w : List (Fin d × ℤ)) :
    evalUnitaries x (a :: w) = ((x a.1 : M n) ^ a.2) * evalUnitaries x w := by
  rw [← val_zpow]
  rfl

lemma powerBlock_cont (a : Fin d × ℤ) :
    Continuous (fun x : samples d n => powerBlock x a) :=
  (continuous_apply a.1).zpow a.2

lemma powerBlock_covariant :
    Covariant true Prod.fst (powerBlock (d := d) (n := n)) := by
  intro i v x a
  simp only [powerBlock, move_true]
  split_ifs
  · exact (map_zpow (MulAut.conj v) (x a.1) a.2).symm
  · rfl

lemma powerBlock_vanish (a : Fin d × ℤ) (ha : a.2 ≠ 0) :
    Vanish (fun j => law d (j + 1)) (fun _ x => powerBlock x a) := by
  refine (show Tendsto (fun j => ∫ u, ‖τ (u ^ a.2)‖ ^ 2 ∂μU (j + 1)) atTop (𝓝 0)
    from haar_int_power a.2 ha).congr' (.of_forall fun j => ?_)
  have hm := marginal (n := j + 1) a.1
  have hc : Continuous (fun u : U (j + 1) => ‖τ (u ^ a.2)‖ ^ 2) :=
    (ctr (continuous_id.zpow _)).norm.pow _
  exact hm.map_eq ▸ (integral_map hm.measurable.aemeasurable hc.aestronglyMeasurable)

lemma powerBlock_merge (a b : Fin d × ℤ) (h : b.1 = a.1) :
    (∀ j (x : samples d (j + 1)), powerBlock x b * powerBlock x a = 1) ∨
    ∃ z : Fin d × ℤ, z.2 ≠ 0 ∧ z.1 = a.1 ∧ ∀ j (x : samples d (j + 1)),
      powerBlock x b * powerBlock x a = powerBlock x z := by
  by_cases hk : b.2 + a.2 = 0
  · left
    intro j x
    simp only [powerBlock, h, ← _root_.zpow_add, hk, zpow_zero]
  · right
    refine ⟨(a.1, b.2 + a.2), hk, rfl, fun j x => ?_⟩
    simp only [powerBlock, h, _root_.zpow_add]

theorem haarUnitaries_word_trace_tendsto {d : ℕ}
    (w : List (Fin d × ℤ)) (hne : w ≠ [])
    (hpow : ∀ p ∈ w, p.2 ≠ 0)
    (hred : w.Chain' (fun p q => p.1 ≠ q.1)) :
    Tendsto (fun n : ℕ =>
      ∫ x : Fin d → unitaryGroup (Fin (n + 1)) ℂ,
        ‖trN (n + 1) (evalUnitaries x w)‖ ^ 2 ∂(Measure.pi fun _ => μU (n + 1)))
      atTop (𝓝 0) :=
  reduced_induction (F := fun _ => powerBlock) (tendsto_add_atTop_nat 1)
    (fun _ => powerBlock_cont) (fun _ => powerBlock_covariant)
    (fun p => p.2 ≠ 0) powerBlock_vanish (fun a b _ _ => powerBlock_merge a b)
    w hne hpow hred

end Compression.LowerFive.S7
