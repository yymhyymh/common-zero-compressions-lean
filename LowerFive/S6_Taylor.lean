import LowerFive.S6_Hilbert
import LowerFive.S6_Rectangle

/-! The rank-one net permits refinement in the maximum operator norm.
Thus every displacement in a refinement has a quadratic remainder. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm

abbrev Tuple (m n : ℕ) := Fin m → Mat n

def linearPart (x v : Tuple m n) : StarPoly m → Mat n
  | .const _ => 0
  | .var i => v i
  | .varStar i => star (v i)
  | .add p q => linearPart x v p + linearPart x v q
  | .neg p => -linearPart x v p
  | .mul p q => linearPart x v p * eval x q + eval x p * linearPart x v q

def changeAt (x y : Tuple m n) (p : StarPoly m) := eval y p - eval x p
def remainder (x y : Tuple m n) (p : StarPoly m) := changeAt x y p - linearPart x (y-x) p

theorem rema_mul (x y : Tuple m n) (p q : StarPoly m) :
    remainder x y (.mul p q) =
      remainder x y p * eval x q + eval x p * remainder x y q + changeAt x y p * changeAt x y q := by
  simp only [remainder,changeAt,linearPart,eval,mul_sub,sub_mul,mul_add,add_mul]
  abel

def Controlled (R : ℝ) (p : StarPoly m) (c : ℝ) :=
  0 ≤ c ∧ ∀ {n : ℕ} (x y : Tuple m n) (r : ℝ), 0 ≤ r → ‖x‖ ≤ R → ‖y‖ ≤ R → ‖y-x‖ ≤ r →
    ‖eval x p‖ ≤ c ∧ ‖changeAt x y p‖ ≤ c*r ∧ ‖remainder x y p‖ ≤ c*r^2

theorem controlled_var {R : ℝ} (hR : 1 ≤ R) (i : Fin m) :
    Controlled R (.var i) R ∧ Controlled R (.varStar i) R := by
  constructor <;> refine ⟨by linarith,?_⟩ <;> intro n x y r hr hx _ hv <;>
    have hf : ‖y i - x i‖ ≤ R*r := ((norm_le_pi_norm (y-x) i).trans hv).trans
      (le_mul_of_one_le_left hr hR) <;>
    have hb := (norm_le_pi_norm x i).trans hx <;>
    simp only [eval,changeAt,remainder,linearPart,Pi.sub_apply,← star_sub,norm_star,
      sub_self,norm_zero] <;> exact ⟨hb,hf,mul_nonneg (zero_le_one.trans hR) (sq_nonneg _)⟩

theorem controlled (p : StarPoly m) {R : ℝ} (hR : 1 ≤ R) : ∃ c, Controlled R p c := by
  induction p with
  | const z =>
    refine ⟨‖z‖,norm_nonneg _,?_⟩
    intro n x y r hr _ _ _
    have ho : ‖(1:Mat n)‖ ≤ 1 := by
      have h := CStarRing.norm_star_mul_self (x := (1:Mat n))
      rw [star_one,one_mul] at h
      nlinarith
    simp only [remainder,changeAt,eval,linearPart,sub_self,sub_zero,norm_zero]
    exact ⟨(norm_smul_le z _).trans (mul_le_of_le_one_right (norm_nonneg z) ho),
      by positivity,by positivity⟩
  | var i => exact ⟨R,(controlled_var hR i).1⟩
  | varStar i => exact ⟨R,(controlled_var hR i).2⟩
  | neg p ih =>
    obtain ⟨c,hc,h⟩ := ih
    refine ⟨c,hc,?_⟩
    intro n x y r hr hx hy hv
    have he : changeAt x y (.neg p) = -changeAt x y p := by
      simp only [changeAt,eval]; abel
    have hf : remainder x y (.neg p) = -remainder x y p := by
      rw [remainder,he,linearPart,remainder]; abel
    rw [eval,he,hf,norm_neg,norm_neg,norm_neg]
    exact h x y r hr hx hy hv
  | add p q ih jh =>
    obtain ⟨a,ha,hp⟩ := ih
    obtain ⟨b,hb,hq⟩ := jh
    refine ⟨a+b,by positivity,?_⟩
    intro n x y r hr hx hy hv
    obtain ⟨a₁,a₂,a₃⟩ := hp x y r hr hx hy hv
    obtain ⟨b₁,b₂,b₃⟩ := hq x y r hr hx hy hv
    have he : changeAt x y (.add p q) = changeAt x y p + changeAt x y q := by
      simp only [changeAt,eval]; abel
    have hf : remainder x y (.add p q) = remainder x y p + remainder x y q := by
      rw [remainder,he,linearPart,remainder,remainder]; abel
    rw [eval,he,hf,add_mul,add_mul]
    exact ⟨(norm_add_le _ _).trans (add_le_add a₁ b₁),(norm_add_le _ _).trans (add_le_add a₂ b₂),
      (norm_add_le _ _).trans (add_le_add a₃ b₃)⟩
  | mul p q ih jh =>
    obtain ⟨a,ha,hp⟩ := ih
    obtain ⟨b,hb,hq⟩ := jh
    refine ⟨3*a*b,by positivity,?_⟩
    intro n x y r hr hx hy hv
    obtain ⟨a₁,a₂,a₃⟩ := hp x y r hr hx hy hv
    obtain ⟨b₁,b₂,b₃⟩ := hq x y r hr hx hy hv
    have b₄ := (hq y y 0 le_rfl hy hy (by simp)).1
    have he : changeAt x y (.mul p q) =
        changeAt x y p * eval y q + eval x p * changeAt x y q := by
      simp only [changeAt,eval,mul_sub,sub_mul]; abel
    rw [eval,he,rema_mul]
    refine ⟨(norm_mul_le _ _).trans ((mul_le_mul a₁ b₁ (norm_nonneg _) ha).trans
      (by nlinarith)),?_,?_⟩
    · refine (norm_add_le _ _).trans ((add_le_add ((norm_mul_le _ _).trans
        (mul_le_mul a₂ b₄ (norm_nonneg _) (by positivity))) ((norm_mul_le _ _).trans
        (mul_le_mul a₁ b₂ (norm_nonneg _) ha))).trans ?_)
      linarith [show 0 ≤ a*b*r by positivity]
    · refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add ((norm_mul_le _ _).trans (mul_le_mul a₃ b₁ (norm_nonneg _) (by positivity)))
          ((norm_mul_le _ _).trans (mul_le_mul a₁ b₃ (norm_nonneg _) ha))))
        ((norm_mul_le _ _).trans (mul_le_mul a₂ b₂ (norm_nonneg _) (by positivity)))).trans_eq ?_)
      ring

theorem taylor (ps : List (StarPoly m)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n} (x y : Tuple m n) (r : ℝ), 0 ≤ r → ‖x‖ ≤ R → ‖y‖ ≤ R →
      ‖y-x‖ ≤ r → ∀ i, ‖remainder x y (ps.get i)‖ ≤ C*r^2 := by
  choose c hc using fun i => controlled (ps.get i) hR
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 b,lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  intro n x y r hr hx hy hv i
  exact ((hc i).2 x y r hr hx hy hv).2.2.trans (mul_le_mul_of_nonneg_right
    ((hb (Set.mem_range_self i)).trans (le_max_right _ _)) (sq_nonneg _))

end Compression.LowerFive.Ch06
