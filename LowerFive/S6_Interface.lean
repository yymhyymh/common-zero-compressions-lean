import LowerFive.Spec

/-! Shared microstate interface for Chapters 5, 6 and 17. -/
noncomputable section
namespace Compression.LowerFive
open Compression Compression.Book Compression.Library
universe u

/-- The base variables occupy the initial coordinates. Additional true equations,
including any generator relations or their adjoints, are allowed. -/
def MicrostatesKerLowerBound {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (T : TensorOpData F) {m : ℕ}
    (gen : Fin m → M) (baseDim : ℝ) : Prop :=
  ∀ (r : ℕ) (aux : Fin r → M) (eqs : List (StarPoly (m + r))),
    let x := Fin.append gen aux
    (∀ p ∈ eqs, StarPoly.eval x p = 0) →
    ∀ (N : ℕ) (hN : 0 < N) (MF : MatrixFactorData T.FA N hN)
      (hm : eqs.length ≤ N) (hk : 2 * (m + r) ≤ N),
      baseDim ≤ StarPoly.matrixKerDim MF hm hk (fun i => StarPoly.dEval T x (eqs.get i))

end Compression.LowerFive
