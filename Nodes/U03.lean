import Approved
import Nodes.U01

/-! U03　四原子下界（上册第 10 页） -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U03

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

/-- 每次切出一片，在余投影中继续切分，最后一片直接取余投影。 -/
private theorem cut_quarters (n : ℕ) {p : M} (hp : Projection p)
    (ht : F.tr p = (n + 1 : ℝ) / 4) :
    ∃ Q : Fin (n + 1) → M, Partition p Q ∧ ∀ j, F.tr (Q j) = 1 / 4 := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _ => p, ⟨fun _ => hp, ?_, Fin.sum_univ_one _⟩, ?_⟩
    · exact fun i j hij => (hij (Subsingleton.elim (α := Fin 1) i j)).elim
    · intro _
      simpa using ht
  | succ n ih =>
    rw [Nat.cast_succ] at ht
    obtain ⟨a, ha, ta⟩ := F.cuts hp (1 / 4) (by norm_num)
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨B, hB, tB⟩ := ih (ha.compl hp).proj (by rw [map_sub, ht, ta]; ring)
    have cross (j : Fin (n + 1)) : a * B j = 0 := by
      have h : a * (p - a) = 0 := by rw [mul_sub, ha.right, ha.proj.sq, sub_self]
      rw [← hB.left j, ← mul_assoc, h, zero_mul]
    refine ⟨Fin.cons a B, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro j
      cases j using Fin.cases
      · exact ha.proj
      · exact hB.proj _
    · intro i j
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact fun h => (h rfl).elim
      · exact fun _ => cross _
      · exact fun _ => rev_prod ha.proj (hB.proj _) (cross _)
      · exact fun h => hB.sep _ _ (fun e => h (congrArg Fin.succ e))
    · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hB.tot]
      abel
    · intro j
      cases j using Fin.cases
      · exact ta
      · exact tB _

/-- 单位的四个等迹正交片。 -/
theorem four_atoms :
    ∃ Q : Fin 4 → M, Partition (1 : M) Q ∧ ∀ j, F.tr (Q j) = 1 / 4 :=
  cut_quarters F 3 ⟨one_mul _, star_one _⟩ (by rw [F.traceFacts.one]; norm_num)

/-- 第一片与其余三片分别相加，第一片在总和中多计两次。 -/
theorem pair_sums {Q : Fin 4 → M} (hQ : Partition (1 : M) Q)
    (tQ : ∀ j, F.tr (Q j) = 1 / 4) :
    let P : Fin 3 → M := fun i => Q 0 + Q i.succ
    HalfInput F.tr P ∧ P 0 + P 1 + P 2 = 1 + (2 : ℝ) • Q 0 := by
  constructor
  · intro i
    refine ⟨U01.merge_proj_II1 F (hQ.proj 0) (hQ.proj i.succ)
      (hQ.sep _ _ (Fin.succ_ne_zero i).symm), ?_⟩
    rw [map_add, tQ, tQ]
    norm_num
  · change Q 0 + Q 1 + (Q 0 + Q 2) + (Q 0 + Q 3) = 1 + (2 : ℝ) • Q 0
    rw [← hQ.tot, Fin.sum_univ_four, two_smul ℝ]
    abel

/-- 同一组三个半迹投影限制每一块的迹，也限制任意共同半压缩分解的块数。 -/
theorem result :
    ∃ P : Fin 3 → M, HalfInput F.tr P ∧
      (∀ e : M, Projection e → (∀ i, comp e (P i) = (1 / 2 : ℝ) • e) →
        F.tr e ≤ 1 / 4) ∧
      (∀ (n : ℕ) (E : Fin n → M), Partition (1 : M) E →
        (∀ j i, comp (E j) (P i) = (1 / 2 : ℝ) • E j) → 4 ≤ n) := by
  obtain ⟨Q, hQ, tQ⟩ := four_atoms F
  let P : Fin 3 → M := fun i => Q 0 + Q i.succ
  obtain ⟨hP, hs⟩ := pair_sums F hQ tQ
  have bound (e : M) (he : Projection e)
      (hc : ∀ i, comp e (P i) = (1 / 2 : ℝ) • e) : F.tr e ≤ 1 / 4 :=
    tetrahedron_bound F.traceFacts he (hQ.proj 0) (tQ 0) hs (hc 0) (hc 1) (hc 2)
  refine ⟨P, hP, bound, ?_⟩
  intro n E hE hc
  apply blocks_at_least_four (fun j => F.tr (E j))
  · rw [← map_sum, hE.tot, F.traceFacts.one]
  · exact fun j => bound _ (hE.proj j) (hc j)

/-- 少于四块时，等迹分块的全称命题也不成立。 -/
theorem not_target {n : ℕ} (hn : n < 4) : ¬ Target F.tr n := by
  intro h
  obtain ⟨P, hP, _, lower⟩ := result F
  obtain ⟨E, hE, _, hc⟩ := h P hP
  exact (Nat.not_le_of_lt hn) (lower n E hE hc)

end Compression.Work.U03
