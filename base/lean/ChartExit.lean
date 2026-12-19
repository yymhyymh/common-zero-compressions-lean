import BookInterface

/- Algebraic readout in the common left corner. No order on M is needed here. -/
namespace Compression.Book
noncomputable section

variable {M : Type*} [Ring M] [StarRing M]

def move (w a : M) := star w * a * w
def crossOp (w p : M) (X : Fin 3 → M) (i : Fin 3) := w * X i * p

/-- Minimal identities used to read the final partitions.
    The construction of w and its analytic properties are separate tasks. -/
structure Chart (X : Fin 3 → M) (p q w : M) : Prop where
  lp : Projection p
  rp : Projection q
  full : p + q = 1
  dst : w * star w = p
  src : star w * w = q
  rangeW : p * w = w
  domainW : w * q = w
  leftAB : ∀ i : Fin 3, i ≠ 2 → comp p (X i) = 0
  rightAB : ∀ i : Fin 3, i ≠ 2 → comp q (X i) = 0
  mirror : w * X 2 * star w = -comp p (X 2)

structure Side (X : Fin 3 → M) (p : M) (A : Fin 3 → M) : Prop
    extends Partition p A where
  killY : ∀ i, comp (A i) (comp p (X 2)) = 0

variable {X : Fin 3 → M} {p q w : M} {A B : Fin 3 → M}

omit [StarRing M] in
theorem comp_in {a x : M} (h : a*p = a) (k : p*a = a) :
    comp a (comp p x) = comp a x := by
  unfold comp
  rw [← mul_assoc a, ← mul_assoc a, h, mul_assoc _ p, k]

theorem Side.asLeft (a : Side X p A) (H : Chart X p q w) : Row X p A := by
  refine ⟨a.toPartition, ?_⟩
  intro j i
  rw [← comp_in (a.right j) (a.left j)]
  by_cases hi : i = 2
  · exact hi.symm ▸ a.killY j
  · rw [H.leftAB _ hi]
    simp [comp]

theorem Chart.transport (H : Chart X p q w) (b : Partition p B) :
    Partition q (fun j => move w (B j)) := by
  have mult (i j : Fin 3) : move w (B i) * move w (B j) =
      move w (B i * B j) := by
    calc
      _ = star w * (B i * (w * star w) * B j) * w := by simp only [move, mul_assoc]
      _ = _ := by rw [H.dst, b.right]; rfl
  constructor
  · intro i
    constructor
    · rw [mult, (b.proj i).sq]
    · simp [move, star_mul, (b.proj i).sa, mul_assoc]
  · intro i j h
    rw [mult, b.sep i j h]
    simp [move]
  · unfold move
    rw [← Finset.sum_mul, ← Finset.mul_sum, b.tot, mul_assoc, H.rangeW, H.src]

theorem Side.asRight (b : Side X p B) (H : Chart X p q w) :
    Row X q (fun j => move w (B j)) := by
  have h := H.transport b.toPartition
  refine ⟨h, ?_⟩
  intro j i
  by_cases hi : i = 2
  · subst i
    calc
      _ = star w * (B j * (w * X 2 * star w) * B j) * w :=
        by simp only [comp, move, mul_assoc]
      _ = 0 := by
        have h0 : B j * comp p (X 2) * B j = 0 := b.killY j
        rw [H.mirror, mul_neg, neg_mul, h0, neg_zero, mul_zero, zero_mul]
  · rw [← comp_in (h.right j) (h.left j), H.rightAB _ hi]
    simp [comp]

theorem Side.cross (a : Side X p A) (i : Fin 3)
    (h : B 2 * crossOp w p X i * A 2 = 0) :
    move w (B 2) * X i * A 2 = 0 := by
  calc
    _ = star w * (B 2 * crossOp w p X i * A 2) := by
      simp only [crossOp,move,mul_assoc,a.left]
    _ = 0 := by rw [h,mul_zero]

variable [Algebra ℝ M] {tr : M →ₗ[ℝ] ℝ}

theorem Chart.trace_move (H : Chart X p q w) (T : TraceFacts tr)
    (b : Partition p B) (i : Fin 3) : tr (move w (B i)) = tr (B i) := by
  unfold move
  rw [T.cyclic (star w * B i) w, ← mul_assoc, H.dst, b.left]

def SideMass5 (tr : M →ₗ[ℝ] ℝ) (A : Fin 3 → M) : Prop :=
  2 * tr (A 0) = 2/5 ∧ 2 * tr (A 1) = 2/5 ∧ 2 * tr (A 2) = 1/5

def ChartSix (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) : Prop :=
  ∃ (p q w : M) (A : Fin 3 → M), Chart X p q w ∧ Side X p A ∧
    (∀ j, 2 * tr (A j) = 1/3)

def ChartFive (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) : Prop :=
  ∃ (p q w : M) (A B : Fin 3 → M), Chart X p q w ∧ Side X p A ∧ Side X p B ∧
    SideMass5 tr A ∧ SideMass5 tr B ∧ (∀ i, B 2 * crossOp w p X i * A 2 = 0)

theorem six_of_chart (T : TraceFacts tr) (z : ChartSix tr X) :
    ReadySix tr X := by
  obtain ⟨p,q,w,A,H,a,t⟩ := z
  refine ⟨p,q,A,fun j => move w (A j),a.asLeft H,a.asRight H,H.full,?_,?_⟩
  · intro i; linarith [t i]
  · intro i; rw [H.trace_move T a.toPartition]; linarith [t i]

theorem five_of_chart (T : TraceFacts tr) (z : ChartFive tr X) :
    ReadyFive tr X := by
  obtain ⟨p,q,w,A,B,H,a,b,ta,tb,c⟩ := z
  refine ⟨p,q,A,fun j => move w (B j),a.asLeft H,b.asRight H,H.full,?_,?_,?_⟩
  · rcases ta with ⟨h₀,h₁,h₂⟩
    unfold FiveMass
    exact ⟨by linarith, by linarith, by linarith⟩
  · rcases tb with ⟨h₀,h₁,h₂⟩
    unfold FiveMass
    simp only [H.trace_move T b.toPartition]
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact fun i => a.cross i (c i)

variable [StarModule ℝ M]

theorem target_six_of_chart (T : TraceFacts tr)
    (build : ∀ X, SymInput tr X → ChartSix tr X) : Target tr 6 :=
  six_reduction T (fun X h => six_of_chart T (build X h))

theorem target_five_of_chart (T : TraceFacts tr)
    (build : ∀ X, SymInput tr X → ChartFive tr X) : Target tr 5 :=
  five_reduction T (fun X h => five_of_chart T (build X h))

#print axioms target_six_of_chart
#print axioms target_five_of_chart
end
end Compression.Book
