import Approved

/- Verified handoff example for L02. The proof invokes the old two-map
induction and discharges its kernel-slicing hypothesis via the library.
It does not require a witness for RawSix or Paired. -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.Example
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

theorem result {c d : M} (hc : Projection c) (hd : Projection d) (heq : F.tr c = F.tr d)
    (S₁ S₂ : M) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hlt : x + y < F.tr d) :
    ∃ P Q, Piece P c ∧ Piece Q d ∧ F.tr P = x ∧ F.tr Q = y ∧
      Q * S₁ * P = 0 ∧ Q * S₂ * P = 0 :=
  two_maps F.kernelSlice hc hd heq S₁ S₂ hx hy hlt

end Compression.Work.Example
