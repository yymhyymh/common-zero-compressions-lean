import LowerFive.S4_Compression
import Nodes.U08

/-! Closure under multiplication with separate approximation in the two factors.
The spectral cutoff used for the final contradiction is an ambient Borel projection. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work

variable {A B : StarSubalgebra ℂ M} {x y : M}

theorem trace_cs (F : II1 M) (x y : M) :
    ‖F.tau (star x*y)‖ ≤ F.n2 x * F.n2 y := by
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (F.n2sq_nonneg x), II1.n2]
    using Real.sqrt_le_sqrt (F.traceCS x y)

theorem n2_add (F : II1 M) (x y : M) : F.n2 (x+y) ≤ F.n2 x + F.n2 y := by
  have b (a b : M) : F.tr (star a*b) ≤ F.n2 a * F.n2 b :=
    (Complex.re_le_norm _).trans (trace_cs F a b)
  have h : F.n2 (x+y)^2 = F.n2 x^2 + F.tr (star x*y) +
      (F.tr (star y*x) + F.n2 y^2) := by
    simp only [F.n2_sq, II1.n2sq, star_add, add_mul, mul_add, map_add]
    ring
  have nx : 0 ≤ F.n2 x := Real.sqrt_nonneg _
  have ny : 0 ≤ F.n2 y := Real.sqrt_nonneg _
  nlinarith [b x y, b y x]

def ClosedIn (F : II1 M) (A : StarSubalgebra ℂ M) (x : M) : Prop :=
  InL2Closure F (A : Set M) x

namespace ClosedIn
theorem mem (hx : x ∈ A) : ClosedIn F A x :=
  fun _ h => ⟨x,hx,by simpa only [sub_self, (U08.n2_eq_zero_iff F 0).mpr rfl] using h⟩

theorem mono (hx : ClosedIn F A x) (ha : A ≤ B) : ClosedIn F B x := by
  intro ε h
  obtain ⟨z,hz,he⟩ := hx ε h
  exact ⟨z,ha hz,he⟩

theorem sub (hx : ClosedIn F A x) (hy : ClosedIn F A y) : ClosedIn F A (x-y) := by
  intro ε h
  obtain ⟨a,ha,h1⟩ := hx _ (half_pos h)
  obtain ⟨b,hb,h2⟩ := hy _ (half_pos h)
  refine ⟨a-b,A.sub_mem ha hb,?_⟩
  have eq : F.n2 (-(y-b)) = F.n2 (y-b) := by
    simp only [II1.n2, II1.n2sq, star_neg, neg_mul, mul_neg, neg_neg]
  rw [show x-y-(a-b) = (x-a) + -(y-b) by abel]
  apply (n2_add F _ _).trans_lt
  rw [eq]
  linarith

theorem add (hx : ClosedIn F A x) (hy : ClosedIn F A y) : ClosedIn F A (x+y) := by
  simpa using hx.sub ((mem A.zero_mem).sub hy)

theorem approx (hx : ClosedIn F A x) (C : ℝ) (hC : 0 ≤ C)
    {ε : ℝ} (h : 0 < ε) : ∃ a ∈ A, F.n2 (x-a) * C < ε := by
  obtain ⟨a,ha,h1⟩ := hx (ε / (C+1)) (by positivity)
  refine ⟨a,ha,?_⟩
  have hn : 0 ≤ F.n2 (x-a) := Real.sqrt_nonneg _
  linarith [(lt_div_iff₀ (by positivity : 0 < C+1)).mp h1]

theorem mul (hx : ClosedIn F A x) (hy : ClosedIn F A y) : ClosedIn F A (x*y) := by
  intro ε h
  obtain ⟨a,ha,h1⟩ := hx.approx ‖y‖ (norm_nonneg _) (half_pos h)
  obtain ⟨b,hb,h2⟩ := hy.approx ‖a‖ (norm_nonneg _) (half_pos h)
  refine ⟨a*b,A.mul_mem ha hb,?_⟩
  rw [show x*y-a*b = (x-a)*y + a*(y-b) by rw [sub_mul,mul_sub]; abel]
  apply (n2_add F _ _).trans_lt
  rw [mul_comm] at h2
  linarith only [h1, h2, U08.n2_mul_right F (x-a) y, U08.n2_mul_left F a (y-b)]

theorem smul (hx : ClosedIn F A x) (z : ℂ) : ClosedIn F A (z • x) := by
  rw [Algebra.smul_def]
  exact (mem (A.algebraMap_mem z)).mul hx

theorem real (hx : ClosedIn F A x) (z : ℝ) : ClosedIn F A (z • x) := by
  simpa only [Complex.coe_smul] using hx.smul (z : ℂ)

theorem adj (hx : ClosedIn F A x) : ClosedIn F A (star x) := by
  intro ε h
  obtain ⟨a,ha,he⟩ := hx ε h
  exact ⟨star a,star_mem (show a ∈ A from ha),by rwa [← star_sub,U08.n2_star]⟩
end ClosedIn

def allAlg (W : CommonPieceWitness F e) :=
  StarAlgebra.adjoin ℂ ({W.w, W.q 0, W.q 1, W.q 2} : Set M)

theorem pair_sub (W : CommonPieceWitness F e) (i j : Fin 3) :
    pairAlg W i j ≤ allAlg W := by
  apply StarAlgebra.gc.monotone_l
  have q (l : Fin 3) : W.q l ∈ ({W.w, W.q 0, W.q 1, W.q 2} : Set M) := by
    fin_cases l <;> simp
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl
  · simp
  · exact q _
  · exact q _

namespace Pullback
variable {W : CommonPieceWitness F e} (T : Pullback W)

theorem closed_f : ClosedIn F (pairAlg W T.i T.j) T.f := by
  have hw : W.w ∈ pairAlg W T.i T.j := StarAlgebra.subset_adjoin _ _ (by simp)
  have h : ClosedIn F (pairAlg W T.i T.j) (W.w - T.f) := T.rest
  simpa using (ClosedIn.mem hw).sub h

theorem closed_r : ClosedIn F (pairAlg W T.i T.j) T.r := T.pos

theorem closed_H : ClosedIn F (allAlg W) T.H := by
  have hq : W.q T.l ∈ allAlg W := by
    apply StarAlgebra.subset_adjoin
    generalize T.l = l
    fin_cases l <;> simp
  have sub := pair_sub W T.i T.j
  have hr := T.closed_r.mono sub
  have ha := hr.add ((T.closed_f.mono sub).real c)
  exact (((ha.mul (ClosedIn.mem hq)).mul ha).real 2).sub hr

end Pullback

def window := Set.Ioo (1/2 - 1/2048 : ℝ) (1/2 + 1/2048)
theorem window_open : IsOpen window := isOpen_Ioo
theorem window_away : (0 : ℝ) ∉ window := by norm_num [window]

theorem valid_chi (x : M) {I : Set ℝ} (h : MeasurableSet I) : ValidBorel x (chi I) := by
  classical
  refine ⟨Measurable.ite h measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

namespace Pullback
variable {W : CommonPieceWitness F e} (T : Pullback W)
def cut := F.spectral T.H window
def v := T.cut * T.J

theorem cut_proj : Projection T.cut :=
  F.spectral_proj T.selfadj window_open.measurableSet

theorem cut_piece : Piece T.cut T.g := by
  have h : T.cut = T.g * T.cut * T.g :=
    F.fc_corner_zero T.piece.proj T.inc T.selfadj (valid_chi _ window_open.measurableSet)
      (by simp only [chi, if_neg window_away])
  refine ⟨T.cut_proj,?_,?_⟩
  · exact (congrArg (· * T.g) h).trans (by rw [mul_assoc _ T.g T.g,T.piece.proj.sq,← h])
  · exact (congrArg (T.g * ·) h).trans (by rw [← mul_assoc,← mul_assoc,T.piece.proj.sq,← h])

theorem v_corner : InCorner T.g T.v :=
  ⟨by unfold v; rw [← mul_assoc, T.cut_piece.left],
   by unfold v; rw [mul_assoc,g,T.inJ.2]⟩

theorem v_anti : T.H * T.v = -T.v * T.H := by
  have hc : T.cut * T.H = T.H * T.cut :=
    F.fc_commute T.selfadj rfl (valid_chi _ window_open.measurableSet)
  have h : T.J * T.H = -T.H * T.J := T.anti
  unfold v
  rw [← mul_assoc, ← hc, mul_assoc, neg_mul, mul_assoc, h, neg_mul, mul_neg, neg_neg]

theorem v_mass : F.n2sq T.v = F.tr T.cut := by
  unfold II1.n2sq v
  rw [star_mul,T.cut_proj.sa, T.saJ, F.traceFacts.cyclic, ← mul_assoc,
    mul_assoc T.cut T.J T.J, show T.J*T.J = T.g from T.sqJ, T.cut_piece.right,T.cut_proj.sq]

/-- Applying the given perpendicular vanishing property directly to the cutoff. -/
theorem cutoff_contradiction
    (positive : 0 < F.tr T.cut)
    (diffuse : ∀ t ∈ window, F.tr (F.spectral T.H {t}) = 0)
    (orthogonal : L2OrthogonalTo F (allAlg W : Set M) T.v) : False := by
  have h : T.cut * T.v = 0 := W.antidiag_perp_zero T.g T.H T.v window T.piece T.inc
    T.selfadj T.closed_H window_open diffuse T.v_corner orthogonal T.v_anti
  have hv : T.v = 0 := by simpa only [v, ← mul_assoc, T.cut_proj.sq] using h
  rw [← T.v_mass, hv, (U08.n2sq_eq_zero_iff F _).mpr rfl] at positive
  exact (lt_irrefl _) positive

end Pullback
end Compression.LowerFive.Ch12_14
