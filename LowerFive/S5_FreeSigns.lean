import LowerFive.S5_Centralizer

/-! Alternating products of centered self-adjoint functions of two
different generators. The sign functions need no continuity hypothesis. -/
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

def CenteredAt (D : GroupVNAData Γ) (z : Γ) (x : D.M) :=
  star x = x ∧ D.F.tau x = 0 ∧ Commute x (lam D z)

theorem test_centered (D : GroupVNAData Γ) (hg : FreeBasis g)
    {x : D.M} (hx : CenteredAt D (g a) x) (l r : D.M)
    (h : ∀ y, Pure g a y → D.F.tau (l * lam D y * r) = 0) :
    D.F.tau (l * x * r) = 0 := by
  by_contra hh
  have hp : 0 < D.F.n2 (r*l) + 1 := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  obtain ⟨s,c,hs,he⟩ := approx_pure D hg x hx.1 hx.2.1 hx.2.2
    (div_pos (norm_pos_iff.mpr hh) hp)
  let z := ∑ y ∈ s, c y • lam D y
  have hz : D.F.tau (l * z * r) = 0 := by
    unfold z
    rw [Finset.mul_sum,Finset.sum_mul,map_sum]
    apply Finset.sum_eq_zero
    intro i hi
    rw [mul_smul_comm,smul_mul_assoc,map_smul,h i (hs i hi),smul_zero]
  have hcs := tau_pair D.F (x-z) (r*l)
  rw [← mul_assoc,D.F.cyclic _ l,← mul_assoc,mul_sub,sub_mul,map_sub,hz,sub_zero] at hcs
  exact not_le_of_gt ((lt_div_iff₀ hp).mp he) (by
    rw [mul_add,mul_one]
    exact hcs.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

theorem pure_append {x : Γ} (hx : Pure g a x) (hab : a ≠ b) {l : List (ι × Bool)}
    (hl : List.Chain' follows l) (he : ∀ p ∈ l.getLast?, p.1 ≠ a) :
    ∃ w, w ≠ [] ∧ List.Chain' follows w ∧ (∀ p ∈ w.getLast?, p.1 ≠ b) ∧
      readWord g w = readWord g l * x := by
  obtain ⟨u,hu,hr,ha,rfl⟩ := hx
  refine ⟨l++u,by simp [hu],hl.append hr ?_,?_,by simp [readWord]⟩
  · intro p hp q hq heq
    exact (he p hp (heq.trans (ha q (List.mem_of_mem_head? hq)))).elim
  · rw [List.getLast?_append_of_ne_nil _ hu]
    intro p hp hpb
    exact hab ((ha p (List.mem_of_mem_getLast? hp)).symm.trans hpb)

theorem alternating_prefix (D : GroupVNAData Γ) (hg : FreeBasis g) (hab : a ≠ b)
    {x y : D.M} (hx : CenteredAt D (g a) x) (hy : CenteredAt D (g b) y)
    (k : ℕ) (l : List (ι × Bool)) (hl : List.Chain' follows l)
    (he : ∀ p ∈ l.getLast?, p.1 ≠ a) (hne : l ≠ [] ∨ 0 < k) :
    D.F.tau (lam D (readWord g l) * (x*y)^k) = 0 := by
  induction k generalizing l with
  | zero =>
    rw [pow_zero,mul_one]
    apply D.tau_lam_ne
    intro hh
    exact (hne.resolve_right (lt_irrefl _)) ((hg 1).unique ⟨hl,hh⟩
      (show List.Chain' follows ([] : List (ι × Bool)) ∧ _ from ⟨by simp,rfl⟩))
  | succ k ih =>
    rw [pow_succ',mul_assoc x,← mul_assoc]
    apply test_centered D hg hx
    intro u hu
    obtain ⟨w,_,hw,hw',hval⟩ := pure_append hu hab hl he
    rw [← lam_mul,← hval,← mul_assoc]
    apply test_centered D hg hy
    intro v hv
    obtain ⟨z,hz,hz',hz'',hval'⟩ := pure_append hv hab.symm hw hw'
    rw [← lam_mul,← hval']
    exact ih z hz' hz'' (.inl hz)

theorem alternating_zero (D : GroupVNAData Γ) (hg : FreeBasis g) (hab : a ≠ b)
    {x y : D.M} (hx : CenteredAt D (g a) x) (hy : CenteredAt D (g b) y)
    (k : ℕ) (hk : 0 < k) : D.F.tau ((x*y)^k) = 0 := by
  have h := alternating_prefix D hg hab hx hy k [] (by simp) (by simp) (.inr hk)
  rwa [show readWord g [] = 1 from rfl,show lam D 1 = 1 by simp [lam],one_mul] at h

theorem centered_sign (D : GroupVNAData Γ) {z : Γ} {q : D.M}
    (hq : Projection q) (ht : D.F.tr q = 1/2) (hc : q * lam D z = lam D z * q) :
    CenteredAt D z (sym q) := by
  have hs : star (sym q) = sym q := by simp [sym,hq.sa]
  refine ⟨hs,?_,?_⟩
  · apply Complex.ext
    · rw [← D.F.tr_eq_re,sym,map_sub,map_add,D.F.traceFacts.one,ht,Complex.zero_re]
      norm_num
    · have h := congrArg Complex.im (D.F.star_eq (sym q))
      rw [hs,Complex.star_def,Complex.conj_im] at h
      rw [Complex.zero_im]
      linarith
  · change sym q * lam D z = lam D z * sym q
    simp only [sym,sub_mul,mul_sub,add_mul,mul_add,mul_one,one_mul,hc]

theorem rows_from_basis (D : GroupVNAData Γ) {W : CommonPieceWitness D.F e} {B C : D.M}
    (hg : FreeBasis g) (hab : a ≠ b) (o : Rows W B C) (ht : D.F.tr B = 1/2)
    (h₁ : W.Q 0 * lam D (g a) = lam D (g a) * W.Q 0)
    (h₂ : B * lam D (g b) = lam D (g b) * B)
    (h₃ : sym C = lam D (g a)^2 *
      (lam D (g b)^2 * sym (W.Q 0) * star (lam D (g b)^2)) * star (lam D (g a)^2)) :
    GroupRows W B C (pairGen D g a b) := by
  have ht' : D.F.tr (W.Q 0) = 1/2 := by rw [W.Q_def,map_add,W.trE,W.trq]; ring
  exact pair_rows D hg o h₁ h₂ h₃ (alternating_zero D hg hab.symm
    (centered_sign D o.projB ht h₂) (centered_sign D (proj_Q W 0) ht' h₁))

end S5
end Compression.LowerFive

