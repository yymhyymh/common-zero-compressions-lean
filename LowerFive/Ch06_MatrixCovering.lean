import LowerFive.S6_HSTaylor
import LowerFive.S6_Entropy
import LowerFive.S6_HSBalls
import LowerFive.S6_SymmetryWords
import LowerFive.S6_FreeWords

/-!
# The unrotated matrix covering bounds (§6 and §17.1)

* The comparison uses operator-norm charts and a change of metric of
  cost at most exp(100 n²) per coordinate. Thus a quadratic Taylor
  bound in operator norm suffices at every fixed refinement ratio.
  Theorem `hs_upper_entropy` also gives the scales r ↦ r^(5/4).
  The direct Hilbert–Schmidt estimates are `system_split`,
  `low_rank_net`, `hs_unitaries`, `hs_reflections` and `hs_half_cover`.
* The doubled symbol acts on pairs of displacements. Counting the pairs
  gives the complex kernel dimension in the real covering estimate.
* The Haar identities are proved by differentiating translations of
  continuous functions on the compact group. The two scalar limits are
  consequences of the same induction on reduced words.

The additional corner contribution is separate from this result.
-/

noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library
set_option autoImplicit false
universe u

/-- Three free trace-zero symmetries contribute 3/2 before corner rotation. -/
theorem freeTriple_microstatesKerLowerBound
    {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M}
    (G : FreeTriple F) (T : TensorOpData F) :
    MicrostatesKerLowerBound F T G.X₀ (3 / 2) :=
  reflection_transfer reflection_haar_limit G T

/-- Two distinct free generators contribute 2, even when the auxiliary
tuple involves other generators of the countable free group. -/
theorem freeGroup_microstatesKerLowerBound
    {ι : Type u} [Countable ι] (D : GroupVNAData (FreeGroup ι))
    (T : TensorOpData D.F) {a b : ι} (hab : a ≠ b) :
    MicrostatesKerLowerBound D.F T
      ![(D.lam (FreeGroup.of a) : D.M), (D.lam (FreeGroup.of b) : D.M)] 2 :=
  unitary_transfer (unitary_haar_limit ι) D T hab


end Compression.LowerFive.Ch06
