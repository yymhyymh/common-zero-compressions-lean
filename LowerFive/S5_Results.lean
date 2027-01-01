import LowerFive.S5_Tables

/-! Projected bounds for the registered Chapter 05 and Chapter 17 tables.
The ambient variable order is arbitrary after the initial generators.
S is the set of observed coordinates in the *joint* Jacobian. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5

variable {W : CommonPieceWitness F e} {P : Fin 4 → M}
  {N : ℕ} {hN : 0 < N}

section Triple

variable {G : FreeTriple F} {x : Fin (3+r) → M} {ps : List (StarPoly (3+r))}
  {S : Finset (Fin (2*(3+r)))} {I : Indices (3+r)}

theorem triple_no_flag
    (hbase : MicrostatesKerLowerBound F T G.X₀ (3/2))
    (hx : x ∘ Fin.castAdd r = G.X₀) (ht : ∀ p ∈ ps, eval x p = 0)
    (o : OriginalRows W x I) (hreg : Registered W x I ps) (hs : I.Visible S)
    (haux : ∀ j, Forced F x ps (Known I S) j)
    (MF : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(3+r) ≤ N) :
    (3/2:ℝ) - e - 2*e^2 ≤ matrixProjKerDim MF hm hk (jac T x ps) S := by
  have low := micro_apply hbase hx ht MF hm hk
  have he := Amp.projected_bound MF hm hk (jac T x ps) S (triple_cost o hreg hs haux)
  linarith only [low,he]

theorem triple_flag
    (hbase : MicrostatesKerLowerBound F T G.X₀ (3/2))
    (hx : x ∘ Fin.castAdd r = G.X₀) (ht : ∀ p ∈ ps, eval x p = 0)
    (o : OriginalRows W x I) (hreg : Registered W x I ps) (hs : I.Visible S)
    (haux : ∀ j, Forced F x ps (Known I S) j)
    (hP : Row W.X 1 P) {s c : Finset (Fin (3+r))}
    (hsep : SplitAt x ps s c I.E) (hfix : ∀ i, Fin.castAdd r i ∉ s)
    (j : Fin 4 → Fin (3+r)) (hj : ∀ l, j l ∈ s) (hj' : x ∘ j = P)
    (_hvis : ∀ l, dx (j l) ∈ S ∧ dxs (j l) ∈ S)
    (MF : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(3+r) ≤ N) :
    (3/2:ℝ) - e - e^2 ≤ matrixProjKerDim MF hm hk (jac T x ps) S := by
  have hden : PolyDense F (x ∘ Fin.castAdd r) := hx.symm ▸ freeTriple_dense G
  have low := orbit_jump hbase W hP hx hsep ht hfix o.evalE j hj hj'
    (Fin.castAdd r) hfix hden MF hm hk
  have he := Amp.projected_bound MF hm hk (jac T x ps) S (triple_cost o hreg hs haux)
  linarith only [low,he]

end Triple

section FreeGroup

variable {gen : Fin 2 → M} {x : Fin (2+r) → M} {ps : List (StarPoly (2+r))}
  {S : Finset (Fin (2*(2+r)))} {I : Indices (2+r)}

theorem free_group_no_flag
    (hbase : MicrostatesKerLowerBound F T gen 2)
    (hx : x ∘ Fin.castAdd r = gen) (ht : ∀ p ∈ ps, eval x p = 0)
    (o : OriginalRows W x I) (hreg : Registered W x I ps) (hs : I.Visible S)
    (a : HaarRows F x I ps (Fin.castAdd r 0) (Fin.castAdd r 1))
    (haux : ∀ j, Forced F x ps (KnownUV I S (Fin.castAdd r 0) (Fin.castAdd r 1)) j)
    (MF : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(2+r) ≤ N) :
    (3/2:ℝ) - e - 2*e^2 ≤ matrixProjKerDim MF hm hk (jac T x ps) S := by
  have low := micro_apply hbase hx ht MF hm hk
  have he := Amp.projected_bound MF hm hk (jac T x ps) S (free_group_cost o hreg hs a haux)
  linarith only [low,he]

theorem free_group_flag
    (hbase : MicrostatesKerLowerBound F T gen 2)
    (hx : x ∘ Fin.castAdd r = gen) (ht : ∀ p ∈ ps, eval x p = 0)
    (o : OriginalRows W x I) (hreg : Registered W x I ps) (hs : I.Visible S)
    (a : HaarRows F x I ps (Fin.castAdd r 0) (Fin.castAdd r 1))
    (haux : ∀ j, Forced F x ps (KnownUV I S (Fin.castAdd r 0) (Fin.castAdd r 1)) j)
    (hP : Row W.X 1 P) {s c : Finset (Fin (2+r))}
    (hsep : SplitAt x ps s c I.E) (hfix : ∀ i, Fin.castAdd r i ∉ s)
    (j : Fin 4 → Fin (2+r)) (hj : ∀ l, j l ∈ s) (hj' : x ∘ j = P)
    (_hvis : ∀ l, dx (j l) ∈ S ∧ dxs (j l) ∈ S)
    {k : ℕ} (f : Fin k → Fin (2+r)) (hf : ∀ l, f l ∉ s) (hd : PolyDense F (x ∘ f) ∨ Moves F (x ∘ f))
    (MF : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(2+r) ≤ N) :
    (3/2:ℝ) - e - e^2 ≤ matrixProjKerDim MF hm hk (jac T x ps) S := by
  have low := orbit_jump_via hbase W hP hx hsep ht hfix o.evalE j hj hj' f hf hd MF hm hk
  have he := Amp.projected_bound MF hm hk (jac T x ps) S (free_group_cost o hreg hs a haux)
  linarith only [low,he]

end FreeGroup
end S5
end Compression.LowerFive

