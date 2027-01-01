import LowerFive.S5_GroupCase

/-! Centralizers of individual generators. Only pure powers have
nonzero Fourier coefficients in a centered element commuting with
the generator. The proof applies to infinite free bases too. -/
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


variable {Γ : Type u} [Group Γ] {ι : Type u} {g : ι → Γ} {a b : ι}

def Pure (g : ι → Γ) (a : ι) (x : Γ) : Prop :=
  ∃ l, l ≠ [] ∧ List.Chain' follows l ∧ (∀ t ∈ l, t.1 = a) ∧ readWord g l = x

theorem pure_of_power (hg : FreeBasis g) {x : Γ} (hx : x ≠ 1)
    {k : ℕ} (hk : 0 < k) (h : Commute (g a ^ k) x) : Pure g a x := by
  obtain ⟨l,⟨hl,rfl⟩,hu⟩ := hg x
  refine ⟨l,fun he => hx (by rw [he]; rfl),hl,?_,rfl⟩
  clear hx hu
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := first_letter hg hl hk h
    have ht : Commute (g a ^ k) (letter g p) := by
      unfold letter
      rw [← hp]
      split
      · exact (Commute.refl _).pow_left _
      · exact ((Commute.refl _).pow_left _).inv_right
    change g a ^ k * (letter g p * readWord g l) = (letter g p * readWord g l) * g a ^ k at h
    rw [← mul_assoc,ht.eq,mul_assoc,mul_assoc] at h
    have hh := ih hl.tail (mul_left_cancel h)
    exact List.forall_mem_cons.mpr ⟨hp.symm,hh⟩

theorem twist_avoid (hg : FreeBasis g) {y : Γ} (hy : y ≠ 1) (h : ¬ Pure g a y)
    (s : Finset Γ) : ∃ k : ℕ, ∀ z ∈ s, z * twist (g a ^ k) y ≠ 1 := by
  classical
  have hi := twist_pow_inj (a := g a) (x := y)
    (fun _ hk hc => h (pure_of_power hg hy hk hc))
  have hinf := Set.infinite_range_of_injective hi
  have hn : ¬ Set.range (fun k : ℕ => twist (g a ^ k) y) ⊆ (s.image Inv.inv : Set Γ) :=
    fun hs => hinf ((s.image Inv.inv).finite_toSet.subset hs)
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := Set.not_subset.mp hn
  refine ⟨k,fun z hz he => hk ?_⟩
  exact Finset.mem_image.mpr ⟨z,hz,(eq_inv_of_mul_eq_one_right he).symm⟩

theorem trace_twist (D : GroupVNAData Γ) (x : D.M) (z y : Γ)
    (h : Commute x (lam D z)) :
    D.F.tau (x * lam D (twist z y)) = D.F.tau (x * lam D y) := by
  rw [twist,lam_mul,lam_inv,lam_mul,← mul_assoc,← mul_assoc,h.eq,
    D.F.cyclic _ (star (lam D z)),← mul_assoc,← mul_assoc,(lam_unit D z).1,one_mul]

theorem lam_n2 (D : GroupVNAData Γ) (z : Γ) : D.F.n2 (lam D z) = 1 := by
  rw [II1.n2,II1.n2sq,(lam_unit D z).1,D.F.traceFacts.one,Real.sqrt_one]

theorem off_powers (D : GroupVNAData Γ) (hg : FreeBasis g)
    (x : D.M) (hx : D.F.tau x = 0) (hc : Commute x (lam D (g a)))
    (y : Γ) (hy : ¬ Pure g a y) : D.F.tau (x * lam D y) = 0 := by
  classical
  by_cases he : y = 1
  · rw [he,show lam D 1 = 1 by simp [lam],mul_one,hx]
  by_contra ht
  obtain ⟨s,c,hs⟩ := D.dense x _ (norm_pos_iff.mpr ht)
  obtain ⟨k,hk⟩ := twist_avoid hg he hy s
  let z := twist (g a ^ k) y
  let u := ∑ t ∈ s, c t • lam D t
  have hu : D.F.tau (u * lam D z) = 0 := by
    unfold u
    rw [Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro t ht
    have hz : D.F.tau (lam D (t*z)) = 0 := D.tau_lam_ne _ (hk t ht)
    rw [smul_mul_assoc,← lam_mul,map_smul,hz,smul_zero]
  have h' := tau_pair D.F (x-u) (lam D z)
  have h₁ : Commute x (lam D (g a ^ k)) := by rw [lam_pow]; exact hc.pow_right k
  rw [lam_n2,mul_one,sub_mul,map_sub,hu,sub_zero] at h'
  unfold z at h'
  rw [trace_twist D _ _ _ h₁] at h'
  exact (not_lt_of_ge h') hs

theorem pythagoras (F : II1 M) {x y : M} (h : F.tau (star x*y) = 0) :
    F.n2 (x) ≤ F.n2 (x - y) := by
  have h' := F.star_eq (star x*y)
  rw [star_mul,star_star,h,star_zero] at h'
  have ha : F.tr (star x*y) = 0 := by rw [F.tr_eq_re,h]; rfl
  have hb : F.tr (star y*x) = 0 := by rw [F.tr_eq_re,h']; rfl
  apply Real.sqrt_le_sqrt
  unfold II1.n2sq
  rw [star_sub,sub_mul,mul_sub,mul_sub,map_sub,map_sub,map_sub,ha,hb]
  linarith only [show 0 ≤ F.tr (star y*y) from F.n2sq_nonneg _]

theorem lam_orth (D : GroupVNAData Γ) {x y : Γ} (h : x ≠ y) :
    D.F.tau (star (lam D x)*lam D y) = 0 := by
  rw [← lam_inv,← lam_mul]
  exact D.tau_lam_ne _ (by simpa [inv_mul_eq_one] using h)

theorem approx_pure (D : GroupVNAData Γ) (hg : FreeBasis g)
    (x : D.M) (hsa : star x = x) (hx : D.F.tau x = 0) (hc : Commute x (lam D (g a)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset Γ) (c : Γ → ℂ), (∀ y ∈ s, Pure g a y) ∧
      D.F.n2 (x - ∑ y ∈ s, c y • lam D y) < ε := by
  classical
  obtain ⟨s,c,hs⟩ := D.dense x ε hε
  let t := s.filter (Pure g a)
  let r := s.filter (fun y => ¬ Pure g a y)
  let z := ∑ y ∈ t, c y • lam D y
  let w := ∑ y ∈ r, c y • lam D y
  have he : z + w = ∑ y ∈ s, c y • lam D y := Finset.sum_filter_add_sum_filter_not ..
  have h₁ : D.F.tau (star x * w) = 0 := by
    rw [hsa]
    unfold w
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [mul_smul_comm,map_smul,off_powers D hg x hx hc i (Finset.mem_filter.mp hi).2,smul_zero]
  have h₂ : D.F.tau (star z * w) = 0 := by
    unfold z w
    rw [star_sum,Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mul_sum,map_sum]
    apply Finset.sum_eq_zero
    intro j hj
    have hn : i ≠ j := fun he => (Finset.mem_filter.mp hj).2 (he ▸ (Finset.mem_filter.mp hi).2)
    rw [star_smul,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,lam_orth D hn,smul_zero,smul_zero]
  have hd := pythagoras D.F (x := x-z) (y := w)
    (by rw [star_sub,sub_mul,map_sub,h₁,h₂,sub_self])
  rw [sub_sub,he] at hd
  exact ⟨t,c,fun _ h => (Finset.mem_filter.mp h).2,hd.trans_lt hs⟩

end S5
end Compression.LowerFive

