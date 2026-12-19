import Compression
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/- The algebraic interface. Here tr means the real part of the normalized trace.
   No existence theorem for partitions in a II₁ factor is assumed in this file. -/
namespace Compression.Book
noncomputable section
open Finset

variable {M : Type*} [Ring M] [StarRing M] [Algebra ℝ M] [StarModule ℝ M]

def center (P : Fin 3 → M) (i : Fin 3) : M := (2 : ℝ) • P i - 1

def HalfInput (tr : M →ₗ[ℝ] ℝ) (P : Fin 3 → M) : Prop :=
  ∀ i, Projection (P i) ∧ tr (P i) = 1/2

def SymInput (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) : Prop :=
  ∀ i, star (X i) = X i ∧ X i * X i = 1 ∧ tr (X i) = 0

structure Partition (p : M) {n : ℕ} (E : Fin n → M) : Prop where
  proj : ∀ j, Projection (E j)
  sep : ∀ j k, j ≠ k → E j * E k = 0
  tot : ∑ j, E j = p

def ZeroOn (X : Fin 3 → M) (e : M) : Prop := ∀ i, comp e (X i) = 0

structure Row (X : Fin 3 → M) (p : M) {n : ℕ} (E : Fin n → M) : Prop
    extends Partition p E where
  kill : ∀ j, ZeroOn X (E j)

def EqualZero (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) (n : ℕ) : Prop :=
  ∃ E : Fin n → M, Row X 1 E ∧ ∀ j, tr (E j) = 1 / (n : ℝ)

def EqualBlocks (tr : M →ₗ[ℝ] ℝ) (P : Fin 3 → M) (n : ℕ) : Prop :=
  ∃ E : Fin n → M, Partition 1 E ∧ (∀ j, tr (E j) = 1 / (n : ℝ)) ∧
    ∀ j i, comp (E j) (P i) = (1/2 : ℝ) • E j

def Target (tr : M →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
  ∀ P : Fin 3 → M, HalfInput tr P → EqualBlocks tr P n

variable {tr : M →ₗ[ℝ] ℝ} {P X : Fin 3 → M} {p q e f : M}

theorem center_sym (T : TraceFacts tr) (h : HalfInput tr P) :
    SymInput tr (center P) := by
  intro i
  obtain ⟨⟨hs, ha⟩, ht⟩ := h i
  unfold center
  refine ⟨?_, ?_, ?_⟩
  · simp only [star_sub, star_smul, star_trivial, ha, star_one]
  · rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hs, one_mul, mul_one]
    module
  · rw [map_sub, map_smul, smul_eq_mul, ht, T.one]
    norm_num

omit [StarModule ℝ M] in
theorem centered_zero_iff (he : Projection e) (i : Fin 3) :
    comp e (center P i) = 0 ↔ comp e (P i) = (1/2 : ℝ) • e := by
  rw [center, comp_sub, comp_smul, comp_id he, sub_eq_zero]
  constructor
  · intro h
    calc
      _ = (1/2 : ℝ) • ((2 : ℝ) • comp e (P i)) := by norm_num [smul_smul]
      _ = _ := by rw [h]
  · intro h
    rw [h]
    norm_num [smul_smul]

omit [StarModule ℝ M] in
theorem from_zero {n : ℕ} (h : EqualZero tr (center P) n) : EqualBlocks tr P n := by
  obtain ⟨E, hE, ht⟩ := h
  exact ⟨E, hE.toPartition, ht, fun j i => (centered_zero_iff (hE.proj j) i).mp (hE.kill j i)⟩

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem rev_prod {a b : M} (ha : Projection a) (hb : Projection b) (h : a*b = 0) :
    b*a = 0 := by
  simpa only [star_mul, ha.sa, hb.sa, star_zero] using congrArg star h

omit [StarRing M] [Algebra ℝ M] [StarModule ℝ M] in
theorem zero_sub {a : M} (h : ZeroOn X e) (ha : a * e = a) (hb : e * a = a) :
    ZeroOn X a := by
  intro i
  calc
    comp a (X i) = a * comp e (X i) * a := by
      unfold comp
      rw [← mul_assoc a, ← mul_assoc a, ha, mul_assoc _ e, hb]
    _ = 0 := by rw [h i, mul_zero, zero_mul]

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem merge_proj (he : Projection e) (hf : Projection f) (ho : e * f = 0) :
    Projection (e+f) := by
  constructor
  · rw [add_mul, mul_add, mul_add, he.sq, hf.sq, ho, rev_prod he hf ho, add_zero, zero_add]
  · rw [star_add, he.sa, hf.sa]

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem merge_iff (he : Projection e) (hf : Projection f)
    (ho : e*f = 0) (hX : ∀ i, star (X i) = X i)
    (ze : ZeroOn X e) (zf : ZeroOn X f) :
    ZeroOn X (e+f) ↔ ∀ i, f * X i * e = 0 := by
  constructor
  · intro h i
    have hfe := rev_prod he hf ho
    have hs : f*(e+f)=f := by rw [mul_add,hfe,hf.sq,zero_add]
    have ht : (e+f)*e=e := by rw [add_mul,hfe,he.sq,add_zero]
    calc
      f*X i*e = f * comp (e+f) (X i) * e := by
        unfold comp
        rw [← mul_assoc f, ← mul_assoc f, hs, mul_assoc _ (e+f), ht]
      _ = 0 := by rw [h i, mul_zero, zero_mul]
  · intro h i
    have h' : e * X i * f = 0 := by
      simpa only [star_mul, he.sa, hf.sa, hX i, star_zero, mul_assoc] using congrArg star (h i)
    have h1 : e * X i * e = 0 := ze i
    have h2 : f * X i * f = 0 := zf i
    unfold comp
    rw [add_mul, add_mul, mul_add, mul_add, h1, h2, h i, h', add_zero, add_zero]

variable {m n : ℕ} {L : Fin m → M} {R : Fin n → M}

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem Partition.right (h : Partition p L) (i : Fin m) : L i * p = L i := by
  rw [← h.tot, Finset.mul_sum, Finset.sum_eq_single i]
  · exact (h.proj i).sq
  · exact fun j _ hj => h.sep i j (Ne.symm hj)
  · exact fun hn => False.elim (hn (Finset.mem_univ i))

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem Partition.left (h : Partition p L) (i : Fin m) : p * L i = L i := by
  rw [← h.tot, Finset.sum_mul, Finset.sum_eq_single i]
  · exact (h.proj i).sq
  · exact fun j _ hj => h.sep j i hj
  · exact fun hn => False.elim (hn (Finset.mem_univ i))

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem Row.join (a : Row X p L) (b : Row X q R) (hpq : p+q = 1) :
    Row X 1 (Fin.append L R) := by
  have cross (i : Fin m) (j : Fin n) : L i * R j = 0 := by
    have h : L i * q = 0 := by
      have hs := congrArg (fun t => L i * t) hpq
      change L i * (p+q) = L i * 1 at hs
      rw [mul_add, a.right, mul_one] at hs
      exact add_left_cancel (hs.trans (add_zero (L i)).symm)
    rw [← b.left j, ← mul_assoc, h, zero_mul]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    induction i using Fin.addCases
    · simpa only [Fin.append_left] using a.proj _
    · simpa only [Fin.append_right] using b.proj _
  · intro i j
    induction i using Fin.addCases <;> induction j using Fin.addCases
    · intro h
      rw [Fin.append_left, Fin.append_left]
      exact a.sep _ _ (fun eq => h (congrArg _ eq))
    · intro _
      rw [Fin.append_left, Fin.append_right]
      exact cross _ _
    · intro _
      rw [Fin.append_right, Fin.append_left]
      exact rev_prod (a.proj _) (b.proj _) (cross _ _)
    · intro h
      rw [Fin.append_right, Fin.append_right]
      exact b.sep _ _ (fun eq => h (congrArg _ eq))
  · rw [Fin.sum_univ_add]
    simpa only [Fin.append_left, Fin.append_right, a.tot, b.tot] using hpq
  · intro i
    induction i using Fin.addCases
    · simpa only [Fin.append_left] using a.kill _
    · simpa only [Fin.append_right] using b.kill _

omit [StarModule ℝ M] in
theorem six_of_rows {A B : Fin 3 → M} (a : Row X p A) (b : Row X q B)
    (hpq : p+q=1) (ta : ∀ i, tr (A i) = 1/6) (tb : ∀ i, tr (B i) = 1/6) :
    EqualZero tr X 6 := by
  refine ⟨Fin.append A B, a.join b hpq, ?_⟩
  change ∀ i : Fin (3+3), tr (Fin.append A B i) = (1:ℝ) / ((↑(3+3 : ℕ)):ℝ)
  intro i
  induction i using Fin.addCases
  · rw [Fin.append_left, ta]; norm_num
  · rw [Fin.append_right, tb]; norm_num


/-- From the order (L₁,L₂,d,R₁,R₂,d') retain exactly the ordinary entries. -/
def pick : Fin 4 → Fin 6 := ![0, 1, 3, 4]

private theorem pick_ne (i : Fin 4) : pick i ≠ 2 ∧ pick i ≠ 5 := by
  revert i
  decide

private theorem pick_inj : Function.Injective pick := by
  intro i j h
  exact (by decide : ∀ a b : Fin 4, pick a = pick b → a = b) i j h

def merged (E : Fin 6 → M) : Fin 5 → M :=
  Fin.snoc (fun i : Fin 4 => E (pick i)) (E 2 + E 5)

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem merge_last {E : Fin 6 → M} (a : Row X 1 E) (hX : ∀ i, star (X i) = X i)
    (cross : ∀ i, E 5 * X i * E 2 = 0) : Row X 1 (merged E) := by
  have hm := merge_proj (a.proj 2) (a.proj 5) (a.sep 2 5 (by decide))
  have hz := (merge_iff (a.proj 2) (a.proj 5) (a.sep 2 5 (by decide))
    hX (a.kill 2) (a.kill 5)).mpr cross
  have orth (i : Fin 4) : E (pick i) * (E 2 + E 5) = 0 := by
    rw [mul_add, a.sep _ _ (pick_ne i).1, a.sep _ _ (pick_ne i).2, add_zero]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro i
    induction i using Fin.lastCases
    · exact hm
    · rename_i i
      simpa only [merged,Fin.snoc_castSucc] using a.proj (pick i)
  · intro i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · intro h; exact False.elim (h rfl)
    · intro _
      simp only [merged, Fin.snoc_last, Fin.snoc_castSucc]
      exact rev_prod (a.proj _) hm (orth _)
    · intro _
      simp only [merged, Fin.snoc_last, Fin.snoc_castSucc]
      exact orth _
    · intro h
      simp only [merged, Fin.snoc_castSucc]
      exact a.sep _ _ (fun he => h (congrArg Fin.castSucc (pick_inj he)))
  · have t := a.tot
    rw [Fin.sum_univ_six] at t
    rw [Fin.sum_univ_five]
    change E 0 + E 1 + E 3 + E 4 + (E 2 + E 5) = 1
    rw [← t]
    abel
  · intro i
    induction i using Fin.lastCases
    · exact hz
    · rename_i i
      simpa only [merged,Fin.snoc_castSucc] using a.kill (pick i)

/-- All six entries here are physical projections in M and are measured by tr. -/
def FiveMass (tr : M →ₗ[ℝ] ℝ) (A : Fin 3 → M) : Prop :=
  tr (A 0) = 1/5 ∧ tr (A 1) = 1/5 ∧ tr (A 2) = 1/10

omit [StarModule ℝ M] in
theorem five_of_rows {A B : Fin 3 → M} (a : Row X p A) (b : Row X q B)
    (hpq : p+q = 1) (ta : FiveMass tr A) (tb : FiveMass tr B)
    (hX : ∀ i, star (X i) = X i) (cross : ∀ i, B 2 * X i * A 2 = 0) :
    EqualZero tr X 5 := by
  let E : Fin 6 → M := Fin.append A B
  have h : Row X 1 E := a.join b hpq
  refine ⟨merged E, merge_last h hX cross, ?_⟩
  intro i
  fin_cases i
  · change tr (A 0) = _
    norm_num [ta.1]
  · change tr (A 1) = _
    norm_num [ta.2.1]
  · change tr (B 0) = _
    norm_num [tb.1]
  · change tr (B 1) = _
    norm_num [tb.2.1]
  · change tr (A 2 + B 2) = _
    rw [map_add,ta.2.2,tb.2.2]
    norm_num

/-- These two propositions isolate precisely the construction still needed. -/
def ReadySix (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) : Prop :=
  ∃ (p q : M) (A B : Fin 3 → M), Row X p A ∧ Row X q B ∧ p+q=1 ∧
    (∀ i, tr (A i)=1/6) ∧ (∀ i, tr (B i)=1/6)

def ReadyFive (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) : Prop :=
  ∃ (p q : M) (A B : Fin 3 → M), Row X p A ∧ Row X q B ∧ p+q=1 ∧
    FiveMass tr A ∧ FiveMass tr B ∧ (∀ i, B 2 * X i * A 2 = 0)

theorem six_reduction (T : TraceFacts tr)
    (build : ∀ X, SymInput tr X → ReadySix tr X) : Target tr 6 := by
  intro P h
  obtain ⟨_, _, _, _, a, b, hab, ta, tb⟩ := build (center P) (center_sym T h)
  exact from_zero (six_of_rows a b hab ta tb)

theorem five_reduction (T : TraceFacts tr)
    (build : ∀ X, SymInput tr X → ReadyFive tr X) : Target tr 5 := by
  intro P h
  have hX := center_sym T h
  obtain ⟨_, _, _, _, a, b, hab, ta, tb, hc⟩ := build (center P) hX
  exact from_zero (five_of_rows a b hab ta tb (fun i => (hX i).1) hc)

#print axioms merge_iff
#print axioms six_reduction
#print axioms five_reduction

end
end Compression.Book
