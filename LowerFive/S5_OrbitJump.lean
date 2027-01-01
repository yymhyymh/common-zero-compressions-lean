import LowerFive.S6_Interface
import Nodes.U36
import Nodes.U29

/-! Chapter 05.2. The flag, the polynomial approximants and the polar correction.
All traces, including those on a proper corner, use the ambient normalization. -/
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

def PolyDense (F : II1 M) (gen : Fin m → M) : Prop :=
  ∀ (x : M) (ε : ℝ), 0 < ε → ∃ p : StarPoly m, F.n2 (x - eval gen p) < ε

theorem listPoly (gen : Fin m → M) (l : List (Fin m)) :
    ∃ p : StarPoly m, eval gen p = (l.map gen).prod := by
  induction l with
  | nil => exact ⟨.const 1, by simp [eval]⟩
  | cons i l ih =>
    obtain ⟨p, hp⟩ := ih
    exact ⟨.mul (.var i) p, by simp [eval, hp]⟩

theorem sumPoly {ι : Type*} (gen : Fin m → M) (s : Finset ι) (a : ι → M)
    (ha : ∀ i, ∃ p : StarPoly m, eval gen p = a i) :
    ∃ p : StarPoly m, eval gen p = ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨.const 0, by simp [eval]⟩
  | @insert i s hi ih =>
    obtain ⟨p, hp⟩ := ha i
    obtain ⟨q, hq⟩ := ih
    exact ⟨.add p q, by simp [eval, hp, hq, hi]⟩

theorem freeTriple_dense (G : FreeTriple F) : PolyDense F G.X₀ := by
  intro x ε hε
  obtain ⟨s, c, hc⟩ := G.dense x ε hε
  obtain ⟨p, hp⟩ := sumPoly G.X₀ s (fun l => c l • (l.map G.X₀).prod) (by
    intro l
    obtain ⟨q,hq⟩ := listPoly G.X₀ l
    exact ⟨.mul (.const (c l)) q, by simp [eval, hq, smul_mul_assoc]⟩)
  exact ⟨p, hp.symm ▸ hc⟩

variable (W : CommonPieceWitness F e) {P : Fin 4 → M}

theorem proj_w : Projection W.w := by
  rw [W.w_def]
  exact (Piece.compl (show Piece W.E 1 from ⟨W.projE, mul_one _, one_mul _⟩)
    ⟨one_mul _, star_one _⟩).proj

theorem proj_Q (a : Fin 3) : Projection (W.Q a) := by
  rw [W.Q_def]
  exact merge_proj W.projE (W.projq a) (W.orth_Eq a)

theorem piece_E (a : Fin 3) : Piece W.E (W.Q a) := by
  rw [W.Q_def]
  exact ⟨W.projE, by rw [mul_add, W.projE.sq, W.orth_Eq, add_zero],
    by rw [add_mul, W.projE.sq, rev_prod W.projE (W.projq a) (W.orth_Eq a), add_zero]⟩

theorem half_compression (h : Row W.X 1 P) (a : Fin 3) (l : Fin 4) :
    P l * W.Q a * P l = (1/2 : ℝ) • P l := by
  apply (centered_zero_iff (P := W.Q) (h.proj l) a).mp
  rw [center, ← W.X_def]
  exact h.kill l a

section Order
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

theorem pieceLe {p q : M} (hp : Piece p q) (hq : Projection q) : p ≤ q := by
  have hd := (hp.compl hq).proj
  exact sub_nonneg.mp (by simpa only [hd.sa, hd.sq] using star_mul_self_nonneg (q-p))

theorem pep_le (h : Row W.X 1 P) (l : Fin 4) :
    P l * W.E * P l ≤ (1/2 : ℝ) • P l := by
  rw [← half_compression W h 0 l]
  exact IsSelfAdjoint.conjugate_le_conjugate (pieceLe (piece_E W 0) (proj_Q W 0)) (h.proj l).sa

theorem epe_le (h : Row W.X 1 P) (l : Fin 4) :
    W.E * P l * W.E ≤ (1/2 : ℝ) • W.E := by
  let Q := W.Q 0
  let B := Q * P l * Q
  have hq : Projection Q := proj_Q W 0
  have he : Piece W.E Q := piece_E W 0
  have sqB : B * B = (1/2 : ℝ) • B := by
    calc
      B * B = Q * (P l * (Q * Q) * P l) * Q := by simp only [B, mul_assoc]
      _ = _ := by rw [hq.sq, show P l * Q * P l = _ from half_compression W h 0 l,
                        mul_smul_comm, smul_mul_assoc]
  have hB : Piece ((2 : ℝ) • B) Q := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [smul_mul_assoc, mul_smul_comm, sqB]
      module
    · simp only [B, star_smul, star_trivial, star_mul, hq.sa, (h.proj l).sa, mul_assoc]
    · simp only [B, smul_mul_assoc, mul_assoc, hq.sq]
    · simp only [B, mul_smul_comm, ← mul_assoc, hq.sq]
  have hc := conjugate_le_conjugate (pieceLe hB hq) W.E
  rw [W.projE.sa, mul_smul_comm, smul_mul_assoc,
    show W.E * B * W.E = W.E * P l * W.E by
      unfold B
      rw [← mul_assoc, ← mul_assoc, he.right, mul_assoc, he.left],
    he.right, W.projE.sq] at hc
  simpa only [smul_smul, show (1/2 : ℝ) * 2 = 1 by norm_num, one_smul] using
    smul_le_smul_of_nonneg_left hc (show (0 : ℝ) ≤ 1/2 by norm_num)

theorem flag_gap (h : Row W.X 1 P) :
    (1/2 : ℝ) • W.E ≤ ∑ l, W.E * P l * W.w * P l * W.E := by
  have hl (l : Fin 4) : (1/2 : ℝ) • (W.E * P l * W.E) ≤
      W.E * P l * W.w * P l * W.E := by
    have hc := conjugate_le_conjugate (pep_le W h l) W.E
    rw [W.projE.sa, mul_smul_comm, smul_mul_assoc] at hc
    rw [W.w_def, mul_sub, mul_one, sub_mul, sub_mul, mul_assoc W.E (P l) (P l),
      (h.proj l).sq, le_sub_iff_add_le]
    simp only [← mul_assoc] at hc
    exact (add_le_add le_rfl hc).trans_eq (by module)
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun l _ => hl l)
  rwa [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, h.tot, mul_one, W.projE.sq] at hs

end Order


def cross (E : M) (P H : Fin 4 → M) : M :=
  ∑ l, E * P l * (1 - E) * H l * E

theorem cross_corner {E : M} (h : Projection E) (P H : Fin 4 → M) :
    InCorner E (cross E P H) := by
  unfold cross
  constructor
  · simp only [Finset.mul_sum, ← mul_assoc, h.sq]
  · simp only [Finset.sum_mul, mul_assoc, h.sq]

theorem approx_cross (P : Fin 4 → M) (h : Row W.X 1 P) {gen : Fin m → M}
    (hd : PolyDense F gen) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Fin 4 → StarPoly m,
      F.n2 ((∑ l, W.E * P l * W.w * P l * W.E) -
        cross W.E P (fun l => eval gen (H l))) ≤ ε := by
  choose H hH using fun l => hd (W.w * P l * W.E) (ε / 4) (by positivity)
  refine ⟨H, ?_⟩
  let err (l : Fin 4) := W.w * P l * W.E - eval gen (H l)
  let d (l : Fin 4) := W.E * P l * W.w * err l * W.E
  have refactor (l : Fin 4) : W.E * P l * W.w * P l * W.E -
      W.E * P l * (1 - W.E) * eval gen (H l) * W.E = d l := by
    unfold d err
    rw [← W.w_def, mul_sub, sub_mul, ← mul_assoc, ← mul_assoc, mul_assoc _ W.w W.w,
      (proj_w W).sq, mul_assoc _ W.E W.E, W.projE.sq]
  have hb (l : Fin 4) : F.n2 (d l) ≤ ε / 4 := by
    have bound {x y : M} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ 1 :=
      (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)
    have he := U35.proj_norm W.projE
    have ha := bound (bound he (U35.proj_norm (h.proj l))) (U35.proj_norm (proj_w W))
    have he' : 0 ≤ F.n2 (err l) := Real.sqrt_nonneg _
    calc
      _ ≤ _ := U08.n2_mul_two_sided F (W.E * P l * W.w) (err l) W.E
      _ ≤ 1 * (ε / 4) * 1 := mul_le_mul
        (mul_le_mul ha (hH l).le he' zero_le_one) he (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have boundSum (s : Finset (Fin 4)) : F.n2 (∑ l ∈ s, d l) ≤ ∑ _l ∈ s, ε / 4 := by
    induction s using Finset.induction_on with
    | empty => simp [II1.n2, II1.n2sq]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      have g := U29.n2_le_sub_add F (d i + ∑ l ∈ s, d l) (∑ l ∈ s, d l)
      rw [add_sub_cancel_right] at g
      exact g.trans (add_le_add (hb i) ih)
  unfold cross
  rw [← Finset.sum_sub_distrib]
  simp only [refactor]
  exact (boundSum Finset.univ).trans_eq (by simp; ring)

section Order
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

theorem trMono {x y : M} (h : x ≤ y) : F.tr x ≤ F.tr y := by
  have t := F.n2sq_nonneg (CFC.sqrt (y-x))
  have hs : IsSelfAdjoint (CFC.sqrt (y-x)) := .of_nonneg CFC.sqrt_nonneg
  rw [II1.n2sq, hs, CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h), map_sub] at t
  exact sub_nonneg.mp t

/-- The estimate applies even to a subprojection of the actual kernel. -/
theorem small_kernel {E G K k : M} {ε : ℝ} (hk : Piece k E) (hz : K * k = 0)
    (hg : (1/2 : ℝ) • E ≤ G) (ha : F.n2 (G - K) ≤ ε) :
    F.tr k ≤ 4 * ε ^ 2 := by
  have h := trMono (F := F) (conjugate_le_conjugate hg k)
  rw [hk.proj.sa, mul_smul_comm, smul_mul_assoc, hk.right, hk.proj.sq, map_smul,
    smul_eq_mul, F.traceFacts.cyclic (k*G), ← mul_assoc, hk.proj.sq] at h
  have he : (1/2 : ℝ) * F.tr k ≤ ‖F.tau (star k * (G - K))‖ := by
    apply le_trans _ (Complex.re_le_norm _)
    rw [← F.tr_eq_re, hk.proj.sa, F.traceFacts.cyclic, sub_mul, hz, sub_zero,
      F.traceFacts.cyclic]
    exact h
  have hn := F.traceFacts.nonneg hk.proj
  have hc := F.traceCS k (G - K)
  rw [show F.n2sq k = F.tr k by rw [II1.n2sq, hk.proj.sa, hk.proj.sq],
    ← F.n2_sq] at hc
  have ha' := pow_le_pow_left₀ (show 0 ≤ F.n2 (G - K) from Real.sqrt_nonneg _) ha 2
  have ht := (pow_le_pow_left₀ (by positivity) he 2).trans
    (hc.trans (mul_le_mul_of_nonneg_left ha' hn))
  rcases hn.eq_or_lt with h0|h0
  · rw [← h0]; positivity
  · apply le_of_mul_le_mul_left _ h0
    nlinarith only [ht]

end Order

theorem polynomial_kernel (h : Row W.X 1 P) {gen : Fin m → M}
    (hd : PolyDense F gen) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Fin 4 → StarPoly m, let K := cross W.E P (fun l => eval gen (H l))
      InCorner W.E K ∧ F.tr (W.E - F.rs K) ≤ 4 * ε ^ 2 := by
  obtain ⟨H,hH⟩ := approx_cross W P h hd hε
  let K := cross W.E P (fun l => eval gen (H l))
  have hc : InCorner W.E K := cross_corner W.projE _ _
  have hr := (F.rs_spec K).least W.E W.projE hc.2
  exact ⟨H,hc,small_kernel (hr.compl W.projE)
    (by rw [mul_sub,hc.2,(F.rs_spec K).fix,sub_self]) (flag_gap W h) hH⟩

/-- Complete the polar part in the corner and take its adjoint. -/
theorem polar_unitary (F : II1 M) {E K : M} (hE : Projection E) (hK : InCorner E K) :
    ∃ U, EquivBy E E U ∧ U * K = F.modulus K ∧
      Library.Pos (U * K) ∧ F.rs (U * K) = F.rs K := by
  obtain ⟨q,hq,hl,hc,hf⟩ := U36.complete_polar F hE hE hK.2 hK.1 le_rfl
  have ht := F.piece_eq hl hE (F.trace_equiv hq).symm
  rw [ht] at hq
  have hu : EquivBy E E (star q) := by
    refine ⟨by rw [star_star,hq.final], by rw [star_star,hq.initial], ?_, ?_⟩
    · simpa only [star_mul,hE.sa] using congrArg star hq.onDst
    · simpa only [star_mul,hE.sa] using congrArg star hq.onSrc
  have hh : star q * K = F.modulus K := by
    calc
      _ = star q * (q * F.modulus K) := congrArg (star q * ·) hf
      _ = _ := by rw [← mul_assoc, hq.initial, hc.1]
  refine ⟨star q, hu, hh, hh.symm ▸ (show Library.Pos (F.modulus K) from (F.pol K).pos), ?_⟩
  rw [hh, ← F.ls_star, show star (F.modulus K) = F.modulus K from (F.pol K).sa]
  exact left_unique (F.ls_spec _) (F.pol K).absSupport

def turn (E U : M) := U + (1 - E)

theorem turn_unitary {E U : M} (hE : Projection E) (hu : EquivBy E E U) :
    star (turn E U) * turn E U = 1 ∧ turn E U * star (turn E U) = 1 := by
  have s₁ : star U * E = star U := by
    simpa only [star_mul, hE.sa] using congrArg star hu.onDst
  have s₂ : E * star U = star U := by
    simpa only [star_mul, hE.sa] using congrArg star hu.onSrc
  simp only [turn, star_add, star_sub, star_one, hE.sa, add_mul, mul_add,
    sub_mul, mul_sub, mul_one, one_mul, hE.sq, hu.onDst, hu.onSrc, hu.initial,
    hu.final, s₁, s₂, sub_self, add_zero, sub_zero, zero_add, add_sub_cancel, add_sub_cancel_left, and_self]

theorem turn_Q {U : M} (hu : EquivBy W.E W.E U) (a : Fin 3) :
    turn W.E U * W.Q a = W.Q a * turn W.E U := by
  have h := piece_E W a
  have l : U * W.Q a = U := by rw [← hu.onSrc, mul_assoc, h.right]
  have r : W.Q a * U = U := by rw [← hu.onDst, ← mul_assoc, h.left]
  rw [turn, add_mul, mul_add, l, r, sub_mul, mul_sub, h.left, h.right, one_mul, mul_one]

theorem cross_turn {E U : M} (hE : Projection E) (hu : EquivBy E E U)
    (P H : Fin 4 → M) :
    cross E (fun l => turn E U * P l * star (turn E U)) H = U * cross E P H := by
  have ha : E * turn E U = U := by
    rw [turn, mul_add, hu.onDst, mul_sub, mul_one, hE.sq, sub_self, add_zero]
  have hs : star U * E = star U := by
    simpa only [star_mul, hE.sa] using congrArg star hu.onDst
  have hb : star (turn E U) * (1-E) = 1-E := by
    rw [turn, star_add, star_sub, star_one, hE.sa, add_mul, mul_sub, mul_one, hs,
      sub_self, zero_add, mul_sub, mul_one, sub_mul, one_mul, hE.sq, sub_self, sub_zero]
  unfold cross
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [← mul_assoc, ha, hu.onSrc]
  rw [mul_assoc (U * P l), hb]

end S5
end Compression.LowerFive

