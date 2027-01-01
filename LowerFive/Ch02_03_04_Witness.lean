import LowerFive.S2_Commutant
import LowerFive.S2_Exterior

/-! Concrete projections and symmetries of the common-piece construction. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


theorem concrete_proximity (F : II1 M) (FT : FreeTriple F)
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    let X := reflections FT e he_pos he_le
    let Q := inputs FT e he_pos he_le
    let q := rows FT e he_pos he_le
    let E := topE FT e he_pos he_le
    let f := topF FT e he_pos he_le
    let w := 1-E
    let L := E+f
    let T := pairT w f (q 0) (q 1)
    let Q₀ := fun i => (1/2 : ℝ) • (1+FT.X₀ i)
    X 0 = FT.X₀ 0 ∧
    ‖X 1 - FT.X₀ 1‖ < 4 * Real.pi * e ∧
    F.n2 (X 2 - FT.X₀ 2) = 2 * Real.sqrt e ∧
    F.rk (X 2 - FT.X₀ 2) = 2 * e ∧
    Q 0 = Q₀ 0 ∧
    L * Q₀ 1 = Q₀ 1 * L ∧
    Q₀ 1 * T = T * Q₀ 1 ∧
    (∀ t : ℝ, comp (1-L) (F.spectral T {t}) = 0) ∧
    Piece (q 2) (Q₀ 2) := by
  have ha := rowA_spec FT e he_pos he_le
  have hb := rowB_spec FT e he_pos he_le
  have hc := (rowC_spec FT e he_pos he_le).2.2.2.2
  have hl := topL_spec FT e he_pos he_le
  exact ⟨ha.2.2.2,hb.2.2.2.2,hc.2.2.2.1,hc.2.2.2.2,ha.2.2.1,hl.2.2.2.2.2.1,
    (realT_commute FT e he_pos he_le).symm,realT_atomless FT e he_pos he_le,hc.1⟩

theorem concrete_free (F : II1 M) (FT : FreeTriple F)
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    let E := topE FT e he_pos he_le
    let f := topF FT e he_pos he_le
    let w := 1-E
    let q := rows FT e he_pos he_le
    Projection E ∧ F.tr E = e ∧ Piece f w ∧ F.tr f = e ∧
    (∀ i, Piece (q i) w ∧ F.tr (q i) = 1/2-e) ∧
    SymInput F.tr (reflections FT e he_pos he_le) ∧
    FreeInCorner F w (projectionSpaces w q) ∧
    ∀ i j : Fin 3, i ≠ j →
      ∃ p : M, Piece p w ∧ F.tr p = e ∧ q i*p=0 ∧ q j*p=0 ∧
        ∀ u : M, Piece u w → q i*u=0 → q j*u=0 → Piece u p := by
  have h := topE_spec FT e he_pos he_le
  have hl := topL_spec FT e he_pos he_le
  exact ⟨h.1.proj,h.2.1,hl.2.1,hl.2.2.1,rows_spec FT e he_pos he_le,
    reflections_sym FT e he_pos he_le,rows_free FT e he_pos he_le,
    rows_pair_f FT e he_pos he_le⟩

#node_audit concrete_proximity
#node_audit concrete_free

/-- The witness built from the specified free triple. -/
def buildWitness (F : II1 M) (FT : FreeTriple F) (e : ℝ)
    (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) : CommonPieceWitness F e where
  he_pos := he_pos
  he_le := he_le
  E := topE FT e he_pos he_le
  f := topF FT e he_pos he_le
  w := cornerW FT e he_pos he_le
  q := rows FT e he_pos he_le
  Q := inputs FT e he_pos he_le
  X := reflections FT e he_pos he_le
  projE := (topE_spec FT e he_pos he_le).1.proj
  projf := (topL_spec FT e he_pos he_le).2.1.proj
  projq i := (rows_spec FT e he_pos he_le i).1.proj
  trE := (topE_spec FT e he_pos he_le).2.1
  trf := (topL_spec FT e he_pos he_le).2.2.1
  w_def := rfl
  f_in_w := (topL_spec FT e he_pos he_le).2.1
  orth_Eq := rows_orth FT e he_pos he_le
  trq i := (rows_spec FT e he_pos he_le i).2
  Q_def _ := rfl
  X_def _ := rfl
  hX := reflections_sym FT e he_pos he_le
  free_q := rows_free FT e he_pos he_le
  pair_f := rows_pair_f FT e he_pos he_le
  pair_commutant_in_subalg := rows_pair_commutant FT e he_pos he_le
  antidiag_perp_zero := rows_antidiag_perp_zero FT e he_pos he_le

/-- The quantitative estimates and the original-projection relations
needed for the first two rows in Chapter 05. -/
theorem witness_proximity (F : II1 M) (FT : FreeTriple F) (e : ℝ)
    (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12) :
    let W := buildWitness F FT e he_pos he_le
    let L := W.E + W.f
    let z₀ := 1-L
    let T := comp z₀ (pairReal W.w (W.q 0) (W.q 1))
    let Q₀ := fun i => (1/2 : ℝ) • (1+FT.X₀ i)
    W.X 0 = FT.X₀ 0 ∧
    ‖W.X 1 - FT.X₀ 1‖ < 4 * Real.pi * e ∧
    F.n2 (W.X 2 - FT.X₀ 2) = 2 * Real.sqrt e ∧
    F.rk (W.X 2 - FT.X₀ 2) = 2 * e ∧
    W.Q 0 = Q₀ 0 ∧
    L * Q₀ 1 = Q₀ 1 * L ∧
    Q₀ 1 * T = T * Q₀ 1 ∧
    (∀ t : ℝ, comp z₀ (F.spectral T {t}) = 0) ∧
    Piece (W.q 2) (Q₀ 2) := by
  have h := concrete_proximity F FT e he_pos he_le
  dsimp only [pairT] at h
  rw [sub_sub (1:M) (topE FT e he_pos he_le) (topF FT e he_pos he_le)] at h
  exact h

#node_audit buildWitness
#node_audit witness_proximity

end Compression.LowerFive.Ch02_03_04
