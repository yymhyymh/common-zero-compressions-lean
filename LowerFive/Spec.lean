import Approved

/-!
# LowerFive.Spec — Shared Zenodo v2 Interfaces (Zero Axioms, Zero Sorry)

Pure definitions and structures connecting the parallel formalization modules for
the sharp 5-block lower bound (`C₃(P) = C₃^{eq}(P) = 5` and
`C₃(L(𝔽ₙ)) = C₃^{eq}(L(𝔽ₙ)) = 5`, `2 ≤ n ≤ ∞`), aligned directly with Zenodo v1's
`Compression.Book` and `Compression.Library.II1`.
-/

noncomputable section

namespace Compression.LowerFive

open Compression Compression.Book Compression.Library

universe u

section Targets

variable {M : Type u} [Ring M] [StarRing M] [Algebra ℝ M] [StarModule ℝ M]

/-- An ordinary (not necessarily equal-trace, zero blocks allowed) `n`-block
simultaneous half-compression partition for three half-trace projections. -/
def OrdinaryBlocks (P : Fin 3 → M) (n : ℕ) : Prop :=
  ∃ E : Fin n → M, Partition (1 : M) E ∧ ∀ j i, comp (E j) (P i) = (1 / 2 : ℝ) • E j

/-- An ordinary (unequal-trace, zero blocks allowed) `n`-block simultaneous
zero-compression partition for three centered symmetries. -/
def OrdinaryZero (X : Fin 3 → M) (n : ℕ) : Prop :=
  ∃ E : Fin n → M, Row X 1 E

/-- Universal ordinary `n`-block target (arbitrary traces, zero blocks allowed). -/
def OrdinaryTarget (tr : M →ₗ[ℝ] ℝ) (n : ℕ) : Prop :=
  ∀ P : Fin 3 → M, HalfInput tr P → OrdinaryBlocks P n

omit [StarModule ℝ M] in
theorem ordinaryZero_iff_ordinaryBlocks (P : Fin 3 → M) (n : ℕ) :
    OrdinaryZero (center P) n ↔ OrdinaryBlocks P n := by
  constructor
  · rintro ⟨E, hE⟩
    exact ⟨E, hE.toPartition, fun j i => (centered_zero_iff (hE.proj j) i).mp (hE.kill j i)⟩
  · rintro ⟨E, hE, hc⟩
    exact ⟨E, ⟨hE, fun j i => (centered_zero_iff (hE.proj j) i).mpr (hc j i)⟩⟩

omit [StarModule ℝ M] in
theorem equalBlocks_imp_ordinaryBlocks {tr : M →ₗ[ℝ] ℝ} {P : Fin 3 → M} {n : ℕ}
    (h : EqualBlocks tr P n) : OrdinaryBlocks P n := by
  obtain ⟨E, hE, _, hc⟩ := h
  exact ⟨E, hE, hc⟩

omit [StarModule ℝ M] in
theorem target_imp_ordinaryTarget {tr : M →ₗ[ℝ] ℝ} {n : ℕ}
    (h : Target tr n) : OrdinaryTarget tr n :=
  fun P hP => equalBlocks_imp_ordinaryBlocks (h P hP)

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem ordinaryZero_mono {X : Fin 3 → M} {m n : ℕ} (hmn : m ≤ n)
    (h : OrdinaryZero X m) : OrdinaryZero X n := by
  obtain ⟨E, hE⟩ := h
  let F : Fin n → M := fun j => if hj : j.val < m then E ⟨j.val, hj⟩ else 0
  refine ⟨F, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro j
    dsimp only [F]
    split_ifs with hj
    · exact hE.proj ⟨j.val, hj⟩
    · exact ⟨zero_mul _, star_zero _⟩
  · intro j k hjk
    dsimp only [F]
    split_ifs with hj hk
    · exact hE.sep ⟨j.val, hj⟩ ⟨k.val, hk⟩ (fun eq => hjk (Fin.ext (congrArg (fun x : Fin m => x.val) eq)))
    · exact mul_zero _
    · exact zero_mul _
    · exact mul_zero _
  · have hsum : (∑ j : Fin n, F j) = ∑ j : Fin m, E j := by
      let emb : Fin m ↪ Fin n :=
        ⟨fun i => ⟨i.val, lt_of_lt_of_le i.isLt hmn⟩,
         fun _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h)⟩
      symm
      calc
        ∑ i : Fin m, E i = ∑ i : Fin m, F (emb i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [F, emb, i.isLt]
        _ = ∑ j ∈ Finset.univ.map emb, F j := (Finset.sum_map Finset.univ emb F).symm
        _ = ∑ j : Fin n, F j := by
          refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
          dsimp only [F]
          split_ifs with hlt
          · exfalso
            exact hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          · rfl
    exact hsum.trans hE.tot
  · intro j i
    dsimp only [F]
    split_ifs with hj
    · exact hE.kill ⟨j.val, hj⟩ i
    · simp [comp]

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem no_ordinaryZero_four_imp_ge_five {X : Fin 3 → M}
    (h4 : ¬ OrdinaryZero X 4) : ∀ (n : ℕ) (E : Fin n → M), Row X 1 E → 5 ≤ n := by
  intro n E hE
  by_contra hlt
  have hle : n ≤ 4 := by omega
  exact h4 (ordinaryZero_mono hle ⟨E, hE⟩)

end Targets

section Foundations

/-- Textbook interface for the tensor product `M ⊗̄ Mᵒᵖ` of a complex `II₁` factor
(Anantharaman–Popa §5.1, Props. 5.1.2–5.1.3, and §13.1). Registered as `V01` in `FactsV2.TensorOp`. -/
structure TensorOpData {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) where
  A : Type u
  [cstar : CStarAlgebra A]
  [wstar : WStarAlgebra A]
  FA : II1 A
  L : M →⋆ₐ[ℂ] A
  R : Mᵐᵒᵖ →⋆ₐ[ℂ] A
  comm : ∀ (x y : M), L x * R (MulOpposite.op y) = R (MulOpposite.op y) * L x
  prod_tau : ∀ (x y : M), FA.tau (L x * R (MulOpposite.op y)) = F.tau x * F.tau y
  norm_L : ∀ x : M, ‖L x‖ = ‖x‖
  norm_R : ∀ y : M, ‖R (MulOpposite.op y)‖ = ‖y‖

attribute [instance] TensorOpData.cstar TensorOpData.wstar

/-- Textbook interface for matrix amplification `M_N(M)` of a complex `II₁` factor
for `N ≥ 1` (Anantharaman–Popa §4.2 and §5.1, Example 5.1.1(b), Prop. 5.1.3).
Registered as `V02` in `FactsV2.MatrixFactor`. -/
structure MatrixFactorData {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (N : ℕ) (hN : 0 < N) where
  MN : Type u
  [cstar : CStarAlgebra MN]
  [wstar : WStarAlgebra MN]
  FN : II1 MN
  ι : M →⋆ₐ[ℂ] MN
  e : Fin N → Fin N → MN
  mul_e : ∀ i j k l, e i j * e k l = if j = k then e i l else 0
  star_e : ∀ i j, star (e i j) = e j i
  sum_e : ∑ i : Fin N, e i i = 1
  comm_e : ∀ i j x, e i j * ι x = ι x * e i j
  tau_entry : ∀ i j x,
    FN.tau (e i j * ι x) = if i = j then (N : ℂ)⁻¹ * F.tau x else 0
  decomp : ∀ X : MN, ∃ a : Fin N → Fin N → M, X = ∑ i, ∑ j, e i j * ι (a i j)

attribute [instance] MatrixFactorData.cstar MatrixFactorData.wstar

/-- The conjugacy condition of Anantharaman–Popa, Proposition 1.3.9, with
nontriviality to ensure infinite dimension as required by Definition 1.3.14. -/
def IsICC (Γ : Type u) [Group Γ] : Prop :=
  Nontrivial Γ ∧ ∀ g : Γ, g ≠ 1 → Set.Infinite {x : Γ | ∃ h : Γ, x = h * g * h⁻¹}

/-- Textbook interface for the group von Neumann algebra `L(Γ)` of a countable i.c.c. group
(Murray–von Neumann 1943, Anantharaman–Popa §1.3). Registered as `V03` in `FactsV2.GroupVNA`. -/
structure GroupVNAData (Γ : Type u) [Group Γ] where
  M : Type u
  [cstar : CStarAlgebra M]
  [wstar : WStarAlgebra M]
  F : II1 M
  lam : Γ →* unitary M
  tau_lam_one : F.tau (lam 1 : M) = 1
  tau_lam_ne : ∀ g : Γ, g ≠ 1 → F.tau (lam g : M) = 0
  dense : ∀ (x : M) (ε : ℝ), 0 < ε →
    ∃ (s : Finset Γ) (c : Γ → ℂ), F.n2 (x - ∑ g ∈ s, c g • (lam g : M)) < ε

attribute [instance] GroupVNAData.cstar GroupVNAData.wstar

end Foundations

section Freeness

variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

/-- Three freely independent trace-zero symmetries generating `M` (as in `L(ℤ₂*ℤ₂*ℤ₂)`). -/
structure FreeTriple (F : II1 M) where
  X₀ : Fin 3 → M
  hX₀ : SymInput F.tr X₀
  free_words : ∀ l : List (Fin 3), l ≠ [] → l.Chain' (· ≠ ·) →
    F.tau (l.map X₀).prod = 0
  dense : ∀ (x : M) (ε : ℝ), 0 < ε →
    ∃ (s : Finset (List (Fin 3))) (c : List (Fin 3) → ℂ),
      F.n2 (x - ∑ l ∈ s, c l • (l.map X₀).prod) < ε

/-- Scalar freeness of a family of subsets inside a nonzero corner `w M w`
under the normalized corner trace `τ_w(x) = τ(x) / τ(w)`. -/
def FreeInCorner (F : II1 M) (w : M) {ι : Type*} (S : ι → Set M) : Prop :=
  ∀ (k : ℕ) (idx : Fin k → ι) (a : Fin k → M),
    0 < k →
    (∀ i : Fin k, (h : i.val + 1 < k) → idx i ≠ idx ⟨i.val + 1, h⟩) →
    (∀ i : Fin k, a i ∈ S (idx i) ∧ InCorner w (a i) ∧ F.tau (a i) = 0) →
    F.tau ((List.ofFn a).prod) = 0

/-- `L²`-closure of a subset of `M`. -/
def InL2Closure (F : II1 M) (S : Set M) (x : M) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ S, F.n2 (x - y) < ε

/-- `L²`-orthogonality to a subset of `M`. -/
def L2OrthogonalTo (F : II1 M) (S : Set M) (x : M) : Prop :=
  ∀ y ∈ S, F.tau (star y * x) = 0

/-- The witness input `X_e` of CrossWing W5 Chapters 02–04 and 12–15:
three trace-zero symmetries sharing a common positive spectral piece `E` of trace `e`,
with rescaled corner-free projections `q₀, q₁, q₂` and coarse-bimodule spectral consequences. -/
structure CommonPieceWitness (F : II1 M) (e : ℝ) where
  he_pos : 0 < e
  he_le : e ≤ (10 : ℝ)⁻¹ ^ 12
  E : M
  f : M
  w : M
  q : Fin 3 → M
  Q : Fin 3 → M
  X : Fin 3 → M
  projE : Projection E
  projf : Projection f
  projq : ∀ a, Projection (q a)
  trE : F.tr E = e
  trf : F.tr f = e
  w_def : w = 1 - E
  f_in_w : Piece f w
  orth_Eq : ∀ a, E * q a = 0
  trq : ∀ a, F.tr (q a) = 1 / 2 - e
  Q_def : ∀ a, Q a = E + q a
  X_def : ∀ a, X a = (2 : ℝ) • Q a - 1
  hX : SymInput F.tr X
  /-- Corner-freeness of the three unital `*-subalgebras` `ℂw + ℂq_a` in `w M w`. -/
  free_q : FreeInCorner F w (fun a : Fin 3 =>
    {y : M | ∃ c₁ c₂ : ℂ, y = c₁ • w + c₂ • q a})
  /-- Pairwise common zero slice `f_{ij} = ker_w(q_i + q_j)` of trace `e` for every distinct pair. -/
  pair_f : ∀ i j : Fin 3, i ≠ j →
    ∃ f_ij : M, Piece f_ij w ∧ F.tr f_ij = e ∧
      q i * f_ij = 0 ∧ q j * f_ij = 0 ∧
      (∀ u : M, Piece u w → q i * u = 0 → q j * u = 0 → Piece u f_ij)
  /-- Commutant characterization on `w - f_{ij}` (Ch 03.3 + Ch 04.2–04.3 + Ch 12):
  any element in `(w - f_{ij}) M (w - f_{ij})` commuting with `(2 q_i - w)(2 q_j - w)`
  lies in the `L²`-closure of the unital `*-algebra` generated by `w, q_i, q_j`. -/
  pair_commutant_in_subalg : ∀ (i j : Fin 3), i ≠ j → ∀ (f_ij : M),
    Piece f_ij w → F.tr f_ij = e → q i * f_ij = 0 → q j * f_ij = 0 →
    ∀ y : M, InCorner (w - f_ij) y →
      let u := (2 : ℝ) • q i - w
      let v := (2 : ℝ) • q j - w
      y * (u * v) = (u * v) * y →
      InL2Closure F (StarAlgebra.adjoin ℂ ({w, q i, q j} : Set M) : Set M) y
  /-- Coarse bimodule anti-diagonal vanishing (Ch 04.2–04.3 + Ch 14.2):
  for any self-adjoint `H` in the `L²`-closure of `N = W*(w, q₀, q₁, q₂)` supported in `g ≤ w`
  with no atoms on an open set `I`, any `y ∈ g M g` orthogonal to `N` with `H y = -y H`
  satisfies `1_I(H) y = 0`. -/
  antidiag_perp_zero : ∀ (g H y : M) (I : Set ℝ),
    Piece g w → InCorner g H → star H = H →
    InL2Closure F (StarAlgebra.adjoin ℂ ({w, q 0, q 1, q 2} : Set M) : Set M) H →
    IsOpen I → (∀ t ∈ I, F.tr (F.spectral H {t}) = 0) →
    InCorner g y →
    L2OrthogonalTo F (StarAlgebra.adjoin ℂ ({w, q 0, q 1, q 2} : Set M) : Set M) y →
    H * y = -y * H →
    F.spectral H I * y = 0

/-- A paired equal-trace 4-flag: 4 orthogonal projections of trace `1/4`
killing all 3 symmetries, with a pair-sum `D_k = 2(P_0 + P_{k+1}) - 1`
anticommuting with two distinct inputs `X_i, X_j`. -/
structure PairedFlag4 (F : II1 M) (X : Fin 3 → M) (P : Fin 4 → M) : Prop where
  row : Row X 1 P
  equi : ∀ l : Fin 4, F.tr (P l) = 1 / 4
  paired : ∃ (i j : Fin 3) (k : Fin 3), i ≠ j ∧
    let D : M := (2 : ℝ) • (P 0 + P k.succ) - 1
    X i * D * X i = -D ∧ X j * D * X j = -D

end Freeness

section Derivations

/-- Noncommutative `*-polynomials` in `n` variables (`var i` = `x_i`, `varStar i` = `x_i*`). -/
inductive StarPoly (n : ℕ) : Type
  | const (c : ℂ) : StarPoly n
  | var (i : Fin n) : StarPoly n
  | varStar (i : Fin n) : StarPoly n
  | add (p q : StarPoly n) : StarPoly n
  | neg (p : StarPoly n) : StarPoly n
  | mul (p q : StarPoly n) : StarPoly n

namespace StarPoly

variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {n : ℕ}

/-- Evaluate a `StarPoly` at a tuple `vars : Fin n → M`. -/
def eval (vars : Fin n → M) : StarPoly n → M
  | const c => c • (1 : M)
  | var i => vars i
  | varStar i => star (vars i)
  | add p q => eval vars p + eval vars q
  | neg p => -(eval vars p)
  | mul p q => eval vars p * eval vars q

/-- Formal Leibniz derivative in `T.A = M ⊗̄ Mᵒᵖ` with respect to the `2n` independent
coordinates `dx_0, dx_0^#, ..., dx_{n-1}, dx_{n-1}^#`. -/
def dEval {F : II1 M} (T : TensorOpData F) (vars : Fin n → M) :
    StarPoly n → Fin (2 * n) → T.A
  | const _, _ => 0
  | var i, k => if k.val = 2 * i.val then 1 else 0
  | varStar i, k => if k.val = 2 * i.val + 1 then 1 else 0
  | add p q, k => dEval T vars p k + dEval T vars q k
  | neg p, k => -(dEval T vars p k)
  | mul p q, k =>
      T.R (MulOpposite.op (eval vars q)) * dEval T vars p k +
      T.L (eval vars p) * dEval T vars q k

/-- Encode an `m × k` matrix `D` over `A` into `MatrixFactorData FA N hN` (`N ≥ max m k`). -/
def encodeMatrix {A : Type u} [CStarAlgebra A] [WStarAlgebra A] {FA : II1 A}
    {N m k : ℕ} {hN : 0 < N} (MF : MatrixFactorData FA N hN)
    (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) : MF.MN :=
  ∑ i : Fin m, ∑ j : Fin k,
    MF.e ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ * MF.ι (D i j)

/-- Domain projection `∑_{j < k} e_{jj}` inside `M_N(A)`. -/
def domProj {A : Type u} [CStarAlgebra A] [WStarAlgebra A] {FA : II1 A}
    {N k : ℕ} {hN : 0 < N} (MF : MatrixFactorData FA N hN) (hk : k ≤ N) : MF.MN :=
  ∑ j : Fin k, MF.e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Coordinate subset projection `∑_{j ∈ S} e_{jj}` inside `M_N(A)`. -/
def coordProj {A : Type u} [CStarAlgebra A] [WStarAlgebra A] {FA : II1 A}
    {N k : ℕ} {hN : 0 < N} (MF : MatrixFactorData FA N hN) (hk : k ≤ N)
    (S : Finset (Fin k)) : MF.MN :=
  ∑ j ∈ S, MF.e ⟨j.val, lt_of_lt_of_le j.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

/-- Exact sum-trace dimension of the kernel of `D : Fin m → Fin k → A` inside `A^k`. -/
def matrixKerDim {A : Type u} [CStarAlgebra A] [WStarAlgebra A] {FA : II1 A}
    {N m k : ℕ} {hN : 0 < N} (MF : MatrixFactorData FA N hN)
    (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) : ℝ :=
  (k : ℝ) - (N : ℝ) * MF.FN.rk (encodeMatrix MF hm hk D)

/-- Closed-image sum-trace dimension of the projection of `ker D` onto coordinates `S ⊆ Fin k`,
using the exact kernel projection `ker_D = P_dom - rs(M_D * P_dom)` in `M_N(A)`. -/
def matrixProjKerDim {A : Type u} [CStarAlgebra A] [WStarAlgebra A] {FA : II1 A}
    {N m k : ℕ} {hN : 0 < N} (MF : MatrixFactorData FA N hN)
    (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) : ℝ :=
  let MD := encodeMatrix MF hm hk D
  let Pdom := domProj MF hk
  let K := Pdom - MF.FN.rs (MD * Pdom)
  (N : ℝ) * MF.FN.rk (coordProj MF hk S * K)

end StarPoly

/-- The finite-equation projected derivation-kernel lower bound interface connecting
Ch 05–06 / Ch 17 to Ch 07–11: for any 4-flag `P` of `W.X`, every finite tuple of
auxiliary witnesses in `M` and every finite true `*-polynomial` system extending
the 8 base variables `(E, Q₀, Q₁, Q₂, P₀, P₁, P₂, P₃)` has projected kernel dimension
at least `3/2 - e - e²` on the 16 coordinates of those 8 base variables. -/
def BaseDerivLowerBound {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (T : TensorOpData F) (e : ℝ) (W : CommonPieceWitness F e)
    (P : Fin 4 → M) : Prop :=
  ∀ (r : ℕ) (aux : Fin r → M) (eqs : List (StarPoly (8 + r))),
    let vars : Fin (8 + r) → M := fun idx =>
      if h0 : idx.val = 0 then W.E
      else if h1 : idx.val < 4 then W.Q ⟨idx.val - 1, by omega⟩
      else if h2 : idx.val < 8 then P ⟨idx.val - 4, by omega⟩
      else aux ⟨idx.val - 8, by omega⟩
    (∀ p ∈ eqs, StarPoly.eval vars p = 0) →
    ∀ (N : ℕ) (hN : 0 < N) (MF : MatrixFactorData T.FA N hN)
      (hm : eqs.length ≤ N) (hk : 2 * (8 + r) ≤ N),
      let D : Fin eqs.length → Fin (2 * (8 + r)) → T.A :=
        fun i k => StarPoly.dEval T vars (eqs.get i) k
      let baseCoords : Finset (Fin (2 * (8 + r))) :=
        Finset.univ.filter (fun k => k.val < 16)
      (3 / 2 : ℝ) - e - e ^ 2 ≤ StarPoly.matrixProjKerDim MF hm hk D baseCoords

/-- The no-flag projected derivation-kernel lower bound interface connecting Ch 05.3 / Ch 17.2
to Ch 49 (independent elimination of Tier 7): projecting onto the 4 witness projections
`(E, Q₀, Q₁, Q₂)` plus arbitrary auxiliary witnesses (such as `D_j` and `H_a`) gives
projected kernel dimension at least `3/2 - e - 2e²`. -/
def NoFlagDerivLowerBound {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
    (F : II1 M) (T : TensorOpData F) (e : ℝ) (W : CommonPieceWitness F e) : Prop :=
  ∀ (r : ℕ) (aux : Fin r → M) (eqs : List (StarPoly (4 + r))),
    let vars : Fin (4 + r) → M := fun idx =>
      if h0 : idx.val = 0 then W.E
      else if h1 : idx.val < 4 then W.Q ⟨idx.val - 1, by omega⟩
      else aux ⟨idx.val - 4, by omega⟩
    (∀ p ∈ eqs, StarPoly.eval vars p = 0) →
    ∀ (N : ℕ) (hN : 0 < N) (MF : MatrixFactorData T.FA N hN)
      (hm : eqs.length ≤ N) (hk : 2 * (4 + r) ≤ N),
      let D : Fin eqs.length → Fin (2 * (4 + r)) → T.A :=
        fun i k => StarPoly.dEval T vars (eqs.get i) k
      let baseCoords : Finset (Fin (2 * (4 + r))) :=
        Finset.univ.filter (fun k => k.val < 8)
      (3 / 2 : ℝ) - e - 2 * e ^ 2 ≤ StarPoly.matrixProjKerDim MF hm hk D baseCoords

end Derivations

end Compression.LowerFive
