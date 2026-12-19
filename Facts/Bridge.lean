import Facts.Tools

/-! Standard inputs discharge the underlying comparison and cutting obligations.
The two existence constructions are deliberately left as explicit arguments. -/
noncomputable section
namespace Compression.Library.II1
open Compression.Book
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

/-- Use the two-map induction with actual operator-algebraic inputs. -/
theorem two_rectangles {c d : M} (hc : Projection c) (hd : Projection d)
    (eq : F.tr c = F.tr d) (a b : M) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+y < F.tr d) :
    ∃ P Q, Piece P c ∧ Piece Q d ∧ F.tr P = x ∧ F.tr Q = y ∧
      Q*a*P = 0 ∧ Q*b*P = 0 :=
  two_maps F.kernelSlice hc hd eq a b hx hy h

/-- U50: the remaining hypothesis is a construction, not an imported axiom. -/
theorem six_of_construction (build : ∀ X, SymInput F.tr X → RawSix X) : Target F.tr 6 :=
  six_from_raw F.traceFacts F.cuts F.rectPolar build

/-- L45: both the generic and exceptional branches must produce Paired. -/
theorem five_of_construction (build : ∀ X, SymInput F.tr X → Paired F.tr X) : Target F.tr 5 :=
  five_from_paired F.traceFacts F.cuts F.rectPolar build

end Compression.Library.II1
end
