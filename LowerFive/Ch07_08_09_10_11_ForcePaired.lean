import LowerFive.S3_RowPrice
import LowerFive.S3_Moments

/-!
# Ordinary four-flags are equitracial and paired

The two marker bounds use the same finite differential relations. In the kernel
estimate we remove dimensions on the first leg. In the rectangle estimate we
remove dimensions on both legs. The common moments are counted just once per
column with three active entries. Section 49 uses the four-coordinate lower
bound separately to exclude a column with no active entries.
-/

noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical

def lossRules (W : CommonPieceWitness F e) (P : Fin 4 → M)
    (U : Fin 3 → M) (f : Fin 3 → Fin 4 → M) :=
  Finset.univ.biUnion fun a =>
    kernelRules W P a (U a) (f a) ∪ (sliceRules W P a ∪ momentRules W P a)

theorem price_with_loss (T : TensorOpData F) (hP : Row W.X 1 P) (hc : Coarse W P)
    {U V K : Fin 3 → M} {f : Fin 3 → Fin 4 → M}
    (hu : ∀ a, ActiveOn W P a (U a))
    (hh : ∀ a, Columns W P a (U a) (V a) (K a) (f a))
    (i b k : Fin 3) (mode : Bool) :
    MarkerPrice T W P U (lossRules W P U f)
      (totalLoss W P i b k mode (∑ a, F.tr (K a))) := by
  intro n hn B d v w pd check cm h0 pw hw pv fix
  have per (a) : Checks B d (kernelRules W P a (U a) (f a) ∪
      (sliceRules W P a ∪ momentRules W P a)) := fun r hr =>
    check _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hr⟩)
  have ck (a) : Checks B d (kernelRules W P a (U a) (f a)) :=
    fun r hr => per a r (Finset.mem_union_left _ hr)
  have cs (a) : Checks B d (sliceRules W P a) :=
    fun r hr => per a r (Finset.mem_union_right _ (Finset.mem_union_left _ hr))
  have ct (a) : Checks B d (momentRules W P a) :=
    fun r hr => per a r (Finset.mem_union_right _ (Finset.mem_union_right _ hr))
  let I (a) := mark B W.E (d W.E) w (v a)
  let J (a) := dualMark B W.E (d W.E) w (v a)
  have bx (a) := marks_box B (a:=a) cm hw (fix a _ (Finset.mem_insert_self _ _))
  have pn (a) := mark_pin B (p:=W.E) (pd W.E) pw (pv a)
  have he (a) : adjust B d (v a) W.E=I a+J a := marks_sum B cm w (v a)
  have rows (a) := pay_row B hP hc (hu a) (hh a) (fix a) (ck a) (cs a) h0
    (extra_piece (hu a) i b k) (pn a).1 (bx a).1 (pn a).2 (bx a).2 (he a) mode
  have shared := pay_moments B W P (I:=I) (J:=J) (fun a => (pn a).1) (fun a => (pn a).2)
    (fun a => (bx a).1) (fun a => (bx a).2)
  apply ((pay_sum rows).and shared).mono (le_of_eq (cost_balance hh i b k mode))
  intro y hy
  exact recover_marks B hP hc hu hh i b k (I:=I) (J:=J) (fun a => (bx a).2)
    (fun a => moment_zero B cm (v a) w hw a)
    (fun a c j => (common_moment B (j:=j) cm (ct a) (fix a) hw).trans
      (common_moment B cm (ct c) (fix c) hw).symm)
    (fun a => extra_kill B hP (ct a) (fix a) (box_fix B (qHalf W a).1 W.projE (bx a).1).2
      (he a)) hy.1 hy.2

/-- The losses in (9.3) and (10.2) hold for the very same choice of columns.
The two estimates are alternatives, so we take the larger of the two. -/
theorem column_bounds
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e)
    (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P)
    {U V K : Fin 3 → M} {f : Fin 3 → Fin 4 → M}
    (hu : ∀ a, ActiveOn W P a (U a))
    (hh : ∀ a, Columns W P a (U a) (V a) (K a) (f a))
    (a b j : Fin 3) :
    let lam := ∑ c,F.tr (K c)
    0 ≤ lam ∧ ∃ loss : ℝ,
      (∀ δ : ℝ, 0 < δ → 3/2-e-e^2 ≤ ceilingDim W P loss + δ) ∧
      budget W P-e*lam+bonus W P a b j+(theta/16-20*e)*lam ≤ loss ∧
      budget W P-e*lam+bonus W P a b j+1.12*Z W P ≤ loss := by
  intro lam
  have hc := coarse_of_row F T hMF e W P hP hBase
  refine ⟨Finset.sum_nonneg (fun c _ => F.traceFacts.nonneg (hh c).core),?_⟩
  have bound (mode : Bool) := master_ceiling F T hMF e W P hP hBase U
    (fun c => (hu c).cut) (price_with_loss T hP hc hu hh a b j mode)
  rcases le_total (totalLoss W P a b j true lam) (totalLoss W P a b j false lam) with h|h
  · exact ⟨_,bound false,h,le_rfl⟩
  · exact ⟨_,bound true,le_rfl,h⟩

/-- Equation (10.3) for any realization of the active columns. -/
theorem master_103_of_row
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e)
    (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P)
    {U V K : Fin 3 → M} {f : Fin 3 → Fin 4 → M}
    (hu : ∀ a, ActiveOn W P a (U a))
    (hh : ∀ a, Columns W P a (U a) (V a) (K a) (f a))
    (a b j : Fin 3) :
    budget W P + bonus W P a b j + 0.00000006*(∑ c,F.tr (K c)) + 0.09*Z W P + v F P
      ≤ 8*e^2 := by
  obtain ⟨nn,loss,ceiling,k,z⟩ := column_bounds F T hMF e W P hP hBase hu hh a b j
  exact master_103 hP (coarse_of_row F T hMF e W P hP hBase) (master_of_ceiling hP ceiling)
    (convex_cost W P nn k z)

/-- The equality case includes the actual column kernels and both
compressions in the unique column with two small entries. -/
theorem tier8_of_row
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e)
    (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P)
    (hNoFlag : NoFlagDerivLowerBound F T e W)
    {U V K : Fin 3 → M} {f : Fin 3 → Fin 4 → M}
    (hu : ∀ a, ActiveOn W P a (U a))
    (hh : ∀ a, Columns W P a (U a) (V a) (K a) (f a)) :
    tier W P=8 ∧ v F P=0 ∧ Z W P=0 ∧ (∑ a,F.tr (K a))=0 ∧
    (∀ a b j, bonus W P a b j=0) ∧ (∀ a, c W P a=0) ∧ (∀ l,F.tr (P l)=1/4) ∧
    (∃! j, twin W P j) ∧
    ∀ a b j, a≠b → small W P a j → small W P b j → Tj W P a j=0 ∧ Tj W P b j=0 := by
  have hc := coarse_of_row F T hMF e W P hP hBase
  have ts := tiers hP hc (no_tier7 F T hMF e W P hP hNoFlag hc)
  have ht : 8 ≤ tier W P := by rcases ts with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have eq (a b j : Fin 3) : tier W P=8 ∧ v F P=0 ∧ Z W P=0 ∧ (∑ c,F.tr (K c))=0 ∧
      bonus W P a b j=0 ∧ (∀ a, c W P a=0) ∧ (∀ l, F.tr (P l)=1/4) := by
    obtain ⟨nn,loss,ceiling,k,z⟩ := column_bounds F T hMF e W P hP hBase hu hh a b j
    exact tier8_equalities hP hc (master_of_ceiling hP ceiling)
      (convex_cost W P nn k z) (bonus_nn W P a b j) nn ht
  obtain ⟨h8,hv,hz,hl,_,hc',he⟩ := eq 0 0 0
  have zero (a b j) := (eq a b j).2.2.2.2.1
  refine ⟨h8,hv,hz,hl,zero,hc',he,?_,fun a b j ab ha hb =>
    ⟨bonus_zero ab ha hb (zero a b j),bonus_zero ab.symm hb ha (zero b a j)⟩⟩
  exact (ts.resolve_left (fun h => by have := h.1; omega)).2

theorem marker_bounds
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e)
    (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P)
    (hc : Coarse W P) (a b j : Fin 3) :
    ∃ loss lam : ℝ, 0 ≤ lam ∧
      (∀ δ : ℝ, 0 < δ → 3/2-e-e^2 ≤ ceilingDim W P loss + δ) ∧
      budget W P-e*lam+bonus W P a b j+(theta/16-20*e)*lam ≤ loss ∧
      budget W P-e*lam+bonus W P a b j+1.12*Z W P ≤ loss := by
  choose U hu using active_cut hP hc
  choose V K f hh using fun c => build_columns W P c (hu c)
  obtain ⟨nn,loss,t⟩ := column_bounds F T hMF e W P hP hBase hu hh a b j
  exact ⟨loss,_,nn,t⟩

/-- Chapters 7–11 with the independent obstruction of Chapter 49. -/
theorem force_paired_of_row
    {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e)
    (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P)
    (hNoFlag : NoFlagDerivLowerBound F T e W) :
    PairedFlag4 F W.X P :=
  paired_of_marker_bounds F T hMF e W P hP hNoFlag
    (master_ceiling F T hMF e W P hP hBase (G W P) (central_G hP) (price_zero T W P (G W P)))
    (marker_bounds F T hMF e W P hP hBase)

end Compression.LowerFive.Ch07_11
