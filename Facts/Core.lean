import SmallPair
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
This module fixes the input model. Its definitions and theorems do not add
axioms. A trace is complex linear. Only its real part goes to the older
algebraic interfaces. Normality is formulated on increasing projection families.
-/
noncomputable section
namespace Compression.Library
open Compression.Book

universe u v

/-- Projection supremum in the order encoded by Piece. -/
structure ProjSup {M : Type u} [Ring M] [StarRing M] (S : Set M) (p : M) : Prop where
  proj : Projection p
  upper : ∀ x ∈ S, Piece x p
  least : ∀ q, Projection q → (∀ x ∈ S, Piece x q) → Piece p q

/-- A complex W*-algebra with trivial centre, no minimal nonzero projections
and a faithful normal normalized trace. No separability hypothesis. -/
structure II1 (M : Type u) [CStarAlgebra M] [WStarAlgebra M] where
  tau : M →ₗ[ℂ] ℂ
  one : tau 1 = 1
  cyclic : ∀ x y, tau (x*y) = tau (y*x)
  star_eq : ∀ x, tau (star x) = star (tau x)
  positive : ∀ x, 0 ≤ (tau (star x*x)).re
  faithful : ∀ x, (tau (star x*x)).re = 0 → x = 0
  normal : ∀ (S : Set M) (p : M), S.Nonempty →
    (∀ a ∈ S, ∀ b ∈ S, ∃ c ∈ S, Piece a c ∧ Piece b c) →
    ProjSup S p → IsLUB ((fun x => (tau x).re) '' S) (tau p).re
  factor : ∀ z : M, (∀ x, z*x=x*z) → ∃ c : ℂ, z = c • (1 : M)
  diffuse : ∀ p : M, Projection p → p ≠ 0 → ∃ q, Piece q p ∧ q ≠ 0 ∧ q ≠ p

variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

/-- Work in a corner without changing the carrier type. -/
def InCorner (p x : M) : Prop := p*x = x ∧ x*p = x
def Pos (x : M) : Prop := ∃ a : M, x = star a * a
def NormalElt (x : M) : Prop := x * star x = star x * x

/-- A partial isometry with initial projection p and final projection q. -/
structure EquivBy (p q v : M) : Prop where
  initial : star v * v = p
  final : v * star v = q
  onSrc : v * p = v
  onDst : q * v = v

/-- Least left support. -/
structure Left (x p : M) : Prop where
  proj : Projection p
  fix : p*x = x
  least : ∀ q, Projection q → q*x=x → Piece p q

/-- Least right support. -/
structure Right (x p : M) : Prop where
  proj : Projection p
  fix : x*p = x
  least : ∀ q, Projection q → x*q=x → Piece p q

omit [WStarAlgebra M] in
theorem left_unique {x p q : M} (h : Left x p) (k : Left x q) : p=q :=
  (h.least q k.proj k.fix).right.symm.trans (k.least p h.proj h.fix).left

omit [WStarAlgebra M] in
theorem right_unique {x p q : M} (h : Right x p) (k : Right x q) : p=q :=
  (h.least q k.proj k.fix).right.symm.trans (k.least p h.proj h.fix).left

namespace II1
variable (F : II1 M)

def tr : M →ₗ[ℝ] ℝ := Complex.reLm.comp (F.tau.restrictScalars ℝ)
theorem tr_eq_re (x : M) : F.tr x = (F.tau x).re := rfl

/-- A corner's normalized real trace has mathematical meaning for nonzero p. -/
def cornerTr (p : M) : M →ₗ[ℝ] ℝ := (F.tr p)⁻¹ • F.tr
theorem cornerTr_apply (p x : M) : F.cornerTr p x = F.tr x / F.tr p := by
  change (F.tr p)⁻¹ * F.tr x = _
  rw [div_eq_mul_inv, mul_comm]

theorem traceFacts : TraceFacts F.tr where
  one := by rw [tr_eq_re, F.one]; rfl
  cyclic := by intro a b; rw [tr_eq_re, tr_eq_re, F.cyclic]
  nonneg := by
    intro e he
    have hh := F.positive e
    rw [he.sa, he.sq] at hh
    exact hh

theorem proj_zero {e : M} (he : Projection e) (hz : F.tr e = 0) : e = 0 := by
  apply F.faithful
  rw [he.sa, he.sq]
  exact hz

theorem proj_pos {e : M} (he : Projection e) (hne : e ≠ 0) : 0 < F.tr e :=
  lt_of_le_of_ne (F.traceFacts.nonneg he) (fun h => hne (F.proj_zero he h.symm))

theorem piece_trace {p q : M} (h : Piece p q) (hq : Projection q) : F.tr p ≤ F.tr q := by
  have h0 := F.traceFacts.nonneg (h.compl hq).proj
  rw [map_sub] at h0
  exact sub_nonneg.mp h0

theorem piece_eq {p q : M} (h : Piece p q) (hq : Projection q)
    (htr : F.tr p = F.tr q) : p = q := by
  have e := F.proj_zero (h.compl hq).proj (by rw [map_sub,htr,sub_self])
  exact (sub_eq_zero.mp e).symm

theorem trace_equiv {p q v : M} (e : EquivBy p q v) : F.tr p = F.tr q := by
  rw [← e.initial, ← e.final, F.traceFacts.cyclic]

end II1
end Compression.Library
end
