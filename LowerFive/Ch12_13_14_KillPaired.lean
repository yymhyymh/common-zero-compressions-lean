import LowerFive.S4_Corner
import LowerFive.S4_Band

/-! Elimination of a paired four-flag. All three choices of the remaining
row use the common zero slice belonging to the paired indices.

* `paired_pullback` performs the exchange and exact cancellation of Chapter 12.
* `Pullback.expansion_corner`, `Pullback.continuous_density` and `Pullback.window_angle`
  give the two-window estimates of Chapter 13.
* `Pullback.finite_opposite` controls both resolvents by reduced-word recursion.
  `Pullback.Raw.resolvent_band` gives the termwise geometric bound.
  `Pullback.orthogonal_integral` applies the one-dimensional Poisson estimate
  to the spectral cutoff of the pulled-back symmetry. -/

namespace Compression.LowerFive.Ch12_14
open Compression.Library
universe u

theorem no_paired_flag4
    {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (e : ℝ) (W : CommonPieceWitness F e)
    (P : Fin 4 → M) : ¬ PairedFlag4 F W.X P := by
  intro paired
  obtain ⟨T⟩ := paired_pullback W paired
  exact T.cutoff_contradiction T.cut_positive T.no_atoms T.orthogonal_integral

end Compression.LowerFive.Ch12_14
