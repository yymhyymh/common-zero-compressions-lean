import LowerFive.S5_Pencil
import LowerFive.S5_GroupWords
import LowerFive.S5_Haar

/-! Conjugation by words in two generators. The finite group-ring calculation
extends to the whole ambient algebra by the trace Cauchy-Schwarz inequality. -/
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


theorem tau_pair (F : II1 M) (x y : M) :
    ‖F.tau (x*y)‖ ≤ F.n2 x * F.n2 y := by
  have hs : F.n2sq (star x) = F.n2sq x := by
    rw [II1.n2sq,star_star,F.traceFacts.cyclic]; rfl
  have h := F.traceCS (star x) y
  rw [star_star,hs,← F.n2_sq,← F.n2_sq,← mul_pow] at h
  have hn (z : M) : 0 ≤ F.n2 z := Real.sqrt_nonneg _
  exact le_of_sq_le_sq h (mul_nonneg (hn x) (hn y))

theorem tau_n2 (F : II1 M) (x : M) : ‖F.tau x‖ ≤ F.n2 x := by
  have h := tau_pair F x 1
  have h₁ : F.n2 1 = 1 := by simp [II1.n2,II1.n2sq,F.traceFacts.one]
  rwa [mul_one,h₁,mul_one] at h

def covariance (F : II1 M) (x u y : M) :=
  F.tau (x * (u*y*star u)) - F.tau x * F.tau y

theorem covariance_bound (F : II1 M) (x y : M) {u : M} (hu : star u*u = 1) :
    ‖covariance F x u y‖ ≤ 2 * F.n2 x * F.n2 y := by
  have he : F.n2 (u*y*star u) = F.n2 y := by
    simp only [II1.n2,II1.n2sq,star_mul,star_star]
    congr 1
    simp only [← mul_assoc]
    rw [mul_assoc _ (star u) u,hu,mul_one,F.traceFacts.cyclic _ (star u),
      ← mul_assoc,← mul_assoc,hu,one_mul]
  have h := tau_pair F x (u*y*star u)
  rw [he] at h
  have h' : ‖F.tau x * F.tau y‖ ≤ F.n2 x * F.n2 y := by
    rw [norm_mul]
    exact mul_le_mul (tau_n2 F x) (tau_n2 F y) (norm_nonneg _) (Real.sqrt_nonneg _)
  exact (norm_sub_le _ _).trans ((add_le_add h h').trans_eq (by ring))

theorem covariance_approx (F : II1 M) (x y a b : M) {u : M} (hu : star u*u = 1)
    (he : covariance F a u b = 0) :
    ‖covariance F x u y‖ ≤
      2 * F.n2 (x-a) * F.n2 y + 2 * F.n2 a * F.n2 (y-b) := by
  have h : covariance F x u y = covariance F (x-a) u y + covariance F a u (y-b) := by
    unfold covariance at *
    simp only [mul_sub,sub_mul,map_sub]
    linear_combination he
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (covariance_bound F _ _ hu) (covariance_bound F _ _ hu))

variable {Γ : Type u} [Group Γ] {ι : Type u}

def lam (D : GroupVNAData Γ) (x : Γ) : D.M := D.lam x

theorem lam_mul (D : GroupVNAData Γ) (x y : Γ) :
    lam D (x*y) = lam D x * lam D y := by simp [lam]

theorem lam_inv (D : GroupVNAData Γ) (x : Γ) :
    lam D x⁻¹ = star (lam D x) := by unfold lam; rw [map_inv]; rfl

theorem lam_unit (D : GroupVNAData Γ) (x : Γ) :
    star (lam D x) * lam D x = 1 ∧ lam D x * star (lam D x) = 1 := (D.lam x).property

theorem lam_norm (D : GroupVNAData Γ) (x : Γ) : ‖lam D x‖ ≤ 1 := by
  have h : ‖lam D x‖ * ‖lam D x‖ ≤ 1 := by
    rw [← CStarRing.norm_star_mul_self,(lam_unit D x).1]
    exact U35.proj_norm ⟨one_mul _,star_one _⟩
  nlinarith

theorem lam_cov (D : GroupVNAData Γ) (x y w : Γ) (h : y ≠ 1 → twist w y ≠ x⁻¹) :
    D.F.tau (lam D x * (lam D w * lam D y * star (lam D w))) =
      D.F.tau (lam D x) * D.F.tau (lam D y) := by
  by_cases hy : y = 1
  · subst y
    have he : lam D 1 = 1 := by simp [lam]
    rw [he,mul_one,(lam_unit D w).2,mul_one,D.F.one,mul_one]
  · have hh : x * twist w y ≠ 1 := fun he => h hy (eq_inv_of_mul_eq_one_right he)
    have hz : D.F.tau (lam D y) = 0 := D.tau_lam_ne y hy
    rw [← lam_inv,← lam_mul,← lam_mul,← lam_mul,hz,mul_zero]
    exact D.tau_lam_ne _ hh


variable (D : GroupVNAData Γ) {g : ι → Γ} {a b : ι}

theorem lam_pow (x : Γ) (k : ℕ) : lam D (x^k) = lam D x ^ k := by
  induction k with
  | zero => simp [lam]
  | succ k ih => rw [pow_succ,pow_succ,lam_mul,ih]

theorem finite_cov (hg : FreeBasis g) (hab : a ≠ b)
    (s t : Finset Γ) (c d : Γ → ℂ) :
    ∃ i j : ℕ, covariance D.F (∑ x ∈ s, c x • lam D x)
      (lam D (g a ^ i * g b ^ j)) (∑ y ∈ t, d y • lam D y) = 0 := by
  classical
  obtain ⟨i,j,h⟩ := escape hg hab (s.image Inv.inv) t
  refine ⟨i,j,sub_eq_zero.mpr ?_⟩
  simp only [Finset.mul_sum,Finset.sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_smul,
    smul_eq_mul]
  refine Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => ?_
  rw [lam_cov D _ _ _ (h _ (Finset.mem_image.mpr ⟨_,hv,rfl⟩) _ hu)]
  ring

theorem mixing (hg : FreeBasis g) (hab : a ≠ b) (x y : D.M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ i j : ℕ, ‖covariance D.F x (lam D (g a ^ i * g b ^ j)) y‖ ≤ ε := by
  have hn (p : D.M) : 0 ≤ D.F.n2 p := Real.sqrt_nonneg _
  obtain ⟨s,c,hs⟩ := D.dense x (ε/(4 * (D.F.n2 y + 1))) (by have := hn y; positivity)
  let r := ∑ z ∈ s, c z • lam D z
  obtain ⟨t,d,ht⟩ := D.dense y (ε/(4 * (D.F.n2 r + 1))) (by have := hn r; positivity)
  let p := ∑ z ∈ t, d z • lam D z
  obtain ⟨i,j,h⟩ := finite_cov D hg hab s t c d
  refine ⟨i,j,(covariance_approx D.F x y r p (lam_unit D _).1 h).trans ?_⟩
  have hs' : D.F.n2 (x-r) * (4 * (D.F.n2 y + 1)) < ε :=
    (lt_div_iff₀ (by have := hn y; positivity)).mp hs
  have ht' : D.F.n2 (y-p) * (4 * (D.F.n2 r + 1)) < ε :=
    (lt_div_iff₀ (by have := hn r; positivity)).mp ht
  linarith only [hs',ht',hn (x-r),hn (y-p)]

def pairGen (g : ι → Γ) (a b : ι) : Fin 2 → D.M := ![lam D (g a),lam D (g b)]

theorem poly_pow {n : ℕ} (x : Fin n → M) (i : Fin n) (k : ℕ) :
    ∃ p : StarPoly n, eval x p = (x i)^k := by
  induction k with
  | zero => exact ⟨.const 1,by simp [eval]⟩
  | succ k ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨.mul p (.var i),by simp [eval,hp,pow_succ]⟩

theorem near_mixed (F : II1 M) (x u : M) {q : M} (hq : Projection q)
    (h : ‖covariance F (star x*x) u q‖ ≤ F.n2sq x * F.tr q / 2) :
    F.n2sq x * F.tr q / 2 ≤ F.n2sq (x*u*q) := by
  have hq' : (F.tau q).im = 0 := by
    have he := congrArg Complex.im (F.star_eq q)
    rw [hq.sa,Complex.star_def,Complex.conj_im] at he
    linarith
  have ht := (Complex.re_le_norm (-covariance F (star x*x) u q)).trans ((norm_neg _).le.trans h)
  rw [Complex.neg_re,covariance,Complex.sub_re,Complex.mul_re,hq',mul_zero,sub_zero,
    ← F.tr_eq_re,← F.tr_eq_re,← F.tr_eq_re] at ht
  have he : F.n2sq (x*u*q) = F.tr (star x*x*(u*q*star u)) := by
    rw [II1.n2sq,star_mul,star_mul,hq.sa]
    simp only [← mul_assoc]
    rw [F.traceFacts.cyclic _ q,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,hq.sq,
      mul_assoc _ x u,mul_assoc (q * star u),F.traceFacts.cyclic (q * star u)]
    simp only [mul_assoc]
  rw [he]
  change _ ≤ F.tr (star x * x * (u * q * star u))
  unfold II1.n2sq at *
  linarith only [ht]

theorem pair_moves (hg : FreeBasis g) (hab : a ≠ b) :
    Moves D.F (pairGen D g a b) := by
  intro x q hq hx hq'
  obtain ⟨i,j,h⟩ := mixing D hg hab (star x*x) q
    (show 0 < D.F.n2sq x * D.F.tr q / 2 by positivity)
  obtain ⟨p,hp⟩ := poly_pow (pairGen D g a b) 0 i
  obtain ⟨r,hr⟩ := poly_pow (pairGen D g a b) 1 j
  refine ⟨.mul p r,?_⟩
  have he : eval (pairGen D g a b) (.mul p r) = lam D (g a ^ i * g b ^ j) := by
    rw [eval,hp,hr,lam_mul,lam_pow,lam_pow]
    rfl
  rw [he]
  exact ⟨lam_norm D _,near_mixed D.F _ _ hq h⟩

end S5
end Compression.LowerFive

