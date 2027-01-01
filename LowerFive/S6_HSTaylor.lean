import LowerFive.S6_ChangeRank

/-! The mixed Taylor bound uses one Hilbert–Schmidt factor and one
operator norm factor. Truncation gives the r√r scale and a rank O(rn)
exception whose norm is bounded independently of the matrix size. -/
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

theorem flat_zero (n : ℕ) : flat (0: Mat n) = 0 := rfl
theorem flat_neg (A : Mat n) : flat (-A) = -flat A := rfl

def Mixed (p : StarPoly m) (R c : ℝ) :=
  0 ≤ c ∧ ∀ {n : ℕ} (x y : Tuple m n) (t h : ℝ), 0 ≤ t → 0 ≤ h →
    ‖x‖ ≤ R → ‖y‖ ≤ R → ‖y-x‖ ≤ t → (∀ i, ‖flat (y i - x i)‖ ≤ h) →
    ‖flat (changeAt x y p)‖ ≤ c*h ∧ ‖flat (remainder x y p)‖ ≤ c*(t*h)

theorem mixed_taylor (p : StarPoly m) {R : ℝ} (hR : 1 ≤ R) : ∃ c, Mixed p R c := by
  induction p with
  | const a =>
    refine ⟨0,le_rfl,?_⟩
    intro n x y t h _ _ _ _ _ _
    simp [remainder,changeAt,eval,linearPart,flat_zero]
  | var i =>
    refine ⟨1,zero_le_one,?_⟩
    intro n x y t h ht hh _ _ _ hv
    simpa [remainder,changeAt,eval,linearPart,flat_zero,mul_nonneg ht hh] using hv i
  | varStar i =>
    refine ⟨1,zero_le_one,?_⟩
    intro n x y t h ht hh _ _ _ hv
    simpa [remainder,changeAt,eval,linearPart,← star_sub,flat_star,flat_zero,mul_nonneg ht hh]
      using hv i
  | neg p ih =>
    obtain ⟨a,ha,hp⟩ := ih
    refine ⟨a,ha,?_⟩
    intro n x y t h ht hh hx hy ho hv
    have he : changeAt x y (.neg p) = -changeAt x y p := by
      simp only [changeAt,eval]; abel
    have hf : remainder x y (.neg p) = -remainder x y p := by
      rw [remainder,he,linearPart,remainder]; abel
    simp only [he,hf,flat_neg,norm_neg]
    exact hp x y t h ht hh hx hy ho hv
  | add p q ih jh =>
    obtain ⟨a,ha,hp⟩ := ih
    obtain ⟨b,hb,hq⟩ := jh
    refine ⟨a+b,add_nonneg ha hb,?_⟩
    intro n x y t h ht hh hx hy ho hv
    obtain ⟨u,v⟩ := hp x y t h ht hh hx hy ho hv
    obtain ⟨w,z⟩ := hq x y t h ht hh hx hy ho hv
    have he : changeAt x y (.add p q) = changeAt x y p + changeAt x y q := by
      simp only [changeAt,eval]; abel
    have hf : remainder x y (.add p q) = remainder x y p + remainder x y q := by
      rw [remainder,he,linearPart,remainder,remainder]; abel
    simp only [he,hf,flat_add,add_mul]
    exact ⟨(norm_add_le _ _).trans (add_le_add u w),(norm_add_le _ _).trans (add_le_add v z)⟩
  | mul p q ih jh =>
    obtain ⟨a,ha,hp⟩ := ih
    obtain ⟨b,hb,hq⟩ := jh
    obtain ⟨c,hc,cp⟩ := controlled p hR
    obtain ⟨d,hd,cq⟩ := controlled q hR
    refine ⟨a*d+c*b+c*b,by positivity,?_⟩
    intro n x y t h ht hh hx hy ho hv
    obtain ⟨u,v⟩ := hp x y t h ht hh hx hy ho hv
    obtain ⟨w,z⟩ := hq x y t h ht hh hx hy ho hv
    obtain ⟨u',v',_⟩ := cp x y t ht hx hy ho
    have w' := (cq x y t ht hx hy ho).1
    have z' := (cq y y 0 le_rfl hy hy (by simp)).1
    have he : changeAt x y (.mul p q) =
        changeAt x y p * eval y q + eval x p * changeAt x y q := by
      simp only [changeAt,eval,mul_sub,sub_mul]; abel
    simp only [he,rema_mul,flat_add]
    constructor
    · refine (norm_add_le _ _).trans ((add_le_add
        ((flat_mul_right _ _).trans (mul_le_mul u z' (norm_nonneg _) (by positivity)))
        ((flat_mul_left _ _).trans (mul_le_mul u' w (norm_nonneg _) hc))).trans ?_)
      linarith only [show 0 ≤ c*b*h by positivity]
    · refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
        (add_le_add ((flat_mul_right _ _).trans (mul_le_mul v w' (norm_nonneg _) (by positivity)))
          ((flat_mul_left _ _).trans (mul_le_mul u' z (norm_nonneg _) hc))))
        ((flat_mul_left _ _).trans (mul_le_mul v' w (norm_nonneg _) (by positivity)))).trans_eq ?_)
      ring

theorem taylor_split (p : StarPoly m) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (x y : Tuple m n) {r : ℝ}, 0 < r → r ≤ 1 →
      ‖x‖ ≤ R → ‖y‖ ≤ R → (∀ i, ‖flat (y i - x i)‖ ≤ r * Real.sqrt n) →
      ∃ J : Mat n, (J.rank:ℝ) ≤ C*r*n ∧ ‖J‖ ≤ C ∧
        ‖flat (remainder x y p - J)‖ ≤ C*(Real.sqrt r * (r * Real.sqrt n)) := by
  have hR' : 1 ≤ R+1 := by linarith
  obtain ⟨a,ha,h₁⟩ := remainder_rank p
  obtain ⟨b,hb,h₂⟩ := mixed_taylor p hR'
  obtain ⟨c,hc,h₃⟩ := controlled p hR'
  let C := 1 + a + b + c*(2*(R+1))^2 + c*1^2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro n x y r hr hr' hx hy hv
  choose B ho hh hk _ using fun i => spectral_truncation (y i-x i) hr (hv i)
  let z := x+B
  have hz : z-x = B := add_sub_cancel_left _ _
  have he (i) : y i-z i = (y i-x i)-B i := by simp only [z,Pi.add_apply]; abel
  have hB : ‖z-x‖ ≤ Real.sqrt r := by
    rw [hz,pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    exact ho
  have ht : Real.sqrt r ≤ 1 := by simpa using Real.sqrt_le_sqrt hr'
  have hcap : ‖z‖ ≤ R+1 := (norm_add_le x B).trans (add_le_add hx (by rw [← hz]; exact hB.trans ht))
  have hx' : ‖x‖ ≤ R+1 := by linarith
  have hy' : ‖y‖ ≤ R+1 := by linarith
  have hyy : ‖y-x‖ ≤ 2*(R+1) := (norm_sub_le _ _).trans (by linarith)
  refine ⟨remainder x y p - remainder x z p,?_,?_,?_⟩
  · have hh' := h₁ x y z (r*n) (fun i => by rw [he]; exact hk i)
    rw [mul_assoc C]
    apply hh'.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold C
    linarith [show 0 ≤ c*(2*(R+1))^2 by positivity]
  · apply (norm_sub_le _ _).trans
    apply (add_le_add (h₃ x y _ (by linarith : 0 ≤ 2*(R+1)) hx' hy' hyy).2.2
      (h₃ x z _ zero_le_one hx' hcap (hB.trans ht)).2.2).trans
    unfold C
    linarith
  · rw [sub_sub_cancel]
    apply (h₂ x z _ (r*Real.sqrt n) (Real.sqrt_nonneg _) (by positivity) hx' hcap hB
      (fun i => by rw [← Pi.sub_apply,hz]; exact hh i)).2.trans
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold C
    linarith [show 0 ≤ c*(2*(R+1))^2 by positivity]


/-- Uniform constants over a finite system, with no restriction on the
number of equations, including an empty list. -/
theorem system_split (ps : List (StarPoly m)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (x y : Tuple m n) {r : ℝ}, 0 < r → r ≤ 1 →
      ‖x‖ ≤ R → ‖y‖ ≤ R → (∀ i, ‖flat (y i - x i)‖ ≤ r * Real.sqrt n) →
      ∀ i, ∃ J : Mat n, (J.rank:ℝ) ≤ C*r*n ∧ ‖J‖ ≤ C ∧
        ‖flat (remainder x y (ps.get i) - J)‖ ≤ C*(Real.sqrt r * (r * Real.sqrt n)) := by
  choose c _ hc using fun i => taylor_split (ps.get i) hR
  obtain ⟨b,hb⟩ := (Set.finite_range c).bddAbove
  refine ⟨max 1 b,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro n x y r hr hr' hx hy hv i
  obtain ⟨J,hk,hj,he⟩ := hc i x y hr hr' hx hy hv
  have hi : c i ≤ max 1 b := (hb (Set.mem_range_self i)).trans (le_max_right _ _)
  exact ⟨J,hk.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi hr.le)
    (Nat.cast_nonneg _)),hj.trans hi,he.trans (mul_le_mul_of_nonneg_right hi (by positivity))⟩

end Compression.LowerFive.Ch06
