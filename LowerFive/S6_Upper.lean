import LowerFive.S6_Local

/-! Fixed-ratio refinement. The ratio is chosen first, the number of steps
second, and only a finite residual tolerance is then needed. -/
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
open Module

def budget (m : ℕ) (R r : ℝ) := (m:ℝ)*2*Real.log (1+2*R/r)

theorem tuple_rank (m n : ℕ) :
    ((finrank ℝ (Tuple m n)):ℝ) = (m:ℝ)*2*n^2 := by
  unfold Tuple Mat
  rw [finrank_pi_fintype]
  simp only [finrank_matrix,crk,Fintype.card_fin,Finset.sum_const,Finset.card_univ,
    smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable {ps : List (StarPoly m)} {R a d ρ r C t l : ℝ}

theorem local_exp (hn : 0 < n) (hc : TaylorCap ps C R) (hc' : 0 < C)
    (ha : 0 < a) (hρ : 0 < ρ) (hr : ρ ≤ r) (ht : 0 < t) (hl : 0 ≤ l)
    (he : r = t*Real.exp l)
    (hscale : 2*(ps.length+1:ℝ)*(C+2)*r^2 ≤ a*(t/8))
    {x : Tuple m n} (hx : Good ps R a d ρ x) (A : Finset (Tuple m n))
    (hA : ∀ y ∈ A, Good ps R a d ρ y ∧ ‖y-x‖ ≤ r) (hsep : Separated t A) :
    (A.card:ℝ) ≤ Real.exp ((cost m d+d*l)*n^2) := by
  let k := (low (system x ps) a).card
  let b := 1+16*(4*m+2:ℝ)
  have hb : 1 ≤ b := by unfold b; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hpos := zero_lt_one.trans_le hb
  have hle : (k:ℝ) ≤ d*n^2 := hx.2.1
  have h₁ : 1+16*(4*m+2:ℝ)*r/t ≤ Real.exp (Real.log b + l) := by
    rw [Real.exp_add, Real.exp_log hpos, he, ← mul_assoc,mul_right_comm,
      mul_div_cancel_right₀ _ ht.ne']
    unfold b
    linarith [Real.one_le_exp hl]
  apply le_of_sq_le_sq _ (Real.exp_pos _).le
  have hr' := hρ.trans_le hr
  apply (local_pack hn hc hc' ha hρ hr ht hscale hx A hA hsep).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h₁ _) (sq_nonneg _)).trans
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,
    ← Real.exp_nat_mul,Real.exp_le_exp]
  change ((↑(2*k):ℝ) * (Real.log b+l) + _) ≤ _
  push_cast
  have hlog := add_nonneg (Real.log_nonneg hb) hl
  unfold cost
  unfold b at *
  linarith only [mul_le_mul_of_nonneg_right hle hlog]

def Covered (S : Set (Tuple m n)) (t b : ℝ) : Prop :=
  ∃ A : Finset (Tuple m n), (∀ x ∈ A, x ∈ S) ∧ Net t S A ∧
    (A.card:ℝ) ≤ Real.exp (b*n^2)

theorem initial_cover (ps : List (StarPoly m)) (n : ℕ) (a d ρ : ℝ) (hR : 1 ≤ R)
    (hr : 0 < r) :
    Covered {x : Tuple m n | Good ps R a d ρ x} r (budget m R r) := by
  have hr' : 0 ≤ R := zero_le_one.trans hR
  have hh : (1+2*R/r)^finrank ℝ (Tuple m n) = Real.exp (budget m R r * n^2) := by
    unfold budget
    rw [← Real.exp_log (by positivity : 0 < 1+2*R/r), ← Real.exp_nat_mul, tuple_rank,Real.log_exp]
    congr 1
    ring
  obtain ⟨A,hA,_,hnet,hb⟩ := maximal_net
    (S := {x : Tuple m n | Good ps R a d ρ x}) (b := (1+2*R/r)^finrank ℝ (Tuple m n))
    hr (by
      intro A hA hs
      rw [show 1+2*R/r = (R+r/2)/(r/2) by field_simp; ring]
      apply volume_bound (half_pos hr) hr' (fun x hx => (hA x hx).1)
      rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)])
  exact ⟨A,hA,hnet,hb.trans_eq hh⟩

theorem refine_cover (hn : 0 < n) (hc : TaylorCap ps C R) (hc' : 0 < C)
    (ha : 0 < a) (hρ : 0 < ρ) (hr : ρ ≤ r) (ht : 0 < t) (hl : 0 ≤ l)
    (he : r = t*Real.exp l)
    (hscale : 2*(ps.length+1:ℝ)*(C+2)*r^2 ≤ a*(t/8))
    {b : ℝ} (h : Covered {x : Tuple m n | Good ps R a d ρ x} r b) :
    Covered {x : Tuple m n | Good ps R a d ρ x} t (b+(cost m d+d*l)) := by
  classical
  obtain ⟨A,hA,hnet,hb⟩ := h
  let S := fun x => {y : Tuple m n | Good ps R a d ρ y ∧ ‖y-x‖ ≤ r}
  have loc (x : Tuple m n) (hx : x ∈ A) := maximal_net (S := S x) ht
    (local_exp hn hc hc' ha hρ hr ht hl he hscale (hA x hx))
  choose! B hB _ hnet' hb' using loc
  refine ⟨A.biUnion B,?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,hx,hy⟩ := Finset.mem_biUnion.mp hy
    exact (hB x hx y hy).1
  · intro y hy
    obtain ⟨x,hx,he⟩ := hnet _ hy
    obtain ⟨z,hz,hz'⟩ := hnet' x hx y ⟨hy,he⟩
    exact ⟨z,Finset.mem_biUnion.mpr ⟨x,hx,hz⟩,hz'⟩
  · rw [add_mul,Real.exp_add]
    refine (Nat.cast_le.mpr (Finset.card_biUnion_le (s := A) (t := B))).trans ?_
    rw [Nat.cast_sum]
    apply (Finset.sum_le_sum hb').trans
    rw [Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hb (Real.exp_pos _).le

theorem upper_cover (ps : List (StarPoly m)) (hR : 1 ≤ R) (ha : 0 < a) (hl : 0 < l) :
    ∃ r : ℝ, 0 < r ∧ ∀ (k n : ℕ), 0 < n →
      let t := r / Real.exp (k*l)
      Covered {x : Tuple m n | Good ps R a d t x} t
        (budget m R r + k * (cost m d + d*l)) := by
  obtain ⟨C,hC,hc⟩ := taylor ps hR
  let b := 2*(ps.length+1:ℝ)*(C+2)
  let r := (a/8/Real.exp l)/b
  have hbp : 0 < b := by unfold b; positivity
  have hr : 0 < r := by unfold r; positivity
  let t := fun k : ℕ => r/Real.exp (k*l)
  have ht (k) : 0 < t k := by unfold t; positivity
  have he (k : ℕ) : t k = t (k+1) * Real.exp l := by
    unfold t
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,Real.exp_add]
    field_simp
    ring
  have hm (k : ℕ) : t (k+1) ≤ t k := by
    rw [he k]
    exact le_mul_of_one_le_right (ht _).le (Real.one_le_exp hl.le)
  have hsmall (k : ℕ) : b * (t k)^2 ≤ a * (t (k+1)/8) := by
    have hs : t k ≤ r :=
      div_le_self hr.le (Real.one_le_exp (mul_nonneg (Nat.cast_nonneg _) hl.le))
    have hu : b * t k ≤ a/8/Real.exp l := by
      exact (mul_le_mul_of_nonneg_left hs hbp.le).trans_eq (mul_div_cancel₀ _ hbp.ne')
    rw [sq,← mul_assoc]
    refine (mul_le_mul_of_nonneg_right hu (ht k).le).trans_eq ?_
    rw [he k]; field_simp; ring
  refine ⟨r,hr,?_⟩
  intro k n hn
  have step (j : ℕ) (hj : t k ≤ t j) :
      Covered {x : Tuple m n | Good ps R a d (t k) x} (t j)
        (budget m R r + j * (cost m d + d*l)) := by
    induction j with
    | zero =>
      simp only [t,Nat.cast_zero,zero_mul,Real.exp_zero,div_one,add_zero]
      exact initial_cover ps n _ _ _ hR hr
    | succ j ih =>
      rw [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      exact refine_cover hn hc hC ha (ht k) (hj.trans (hm j)) (ht _) hl.le
        (he j) (hsmall j) (ih (hj.trans (hm j)))
  exact step k le_rfl

end Compression.LowerFive.Ch06
