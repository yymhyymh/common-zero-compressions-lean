import LowerFive.S5_GroupMixing
import LowerFive.S5_Residual

/-! The Chapter 17 application works for an arbitrary free basis. Only the
two indicated generators occur in the initial tuple of the finite system. -/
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


variable {Γ : Type u} [Group Γ] {ι : Type u}

theorem basis_haar (D : GroupVNAData Γ) {g : ι → Γ} (hg : FreeBasis g) (a : ι) :
    Haar D.F (lam D (g a)) := by
  refine ⟨(lam_unit D _).1,(lam_unit D _).2,?_⟩
  intro k hk
  rw [← lam_pow]
  apply D.tau_lam_ne
  intro h
  have ht : List.replicate k (a,true) = [] := by
    apply (hg 1).unique
    · refine ⟨List.chain'_replicate_of_rel _ (fun _ => rfl),?_⟩
      simpa [readWord,letter] using h
    · exact ⟨by simp,rfl⟩
  have hh := congrArg List.length ht
  simp only [List.length_replicate,List.length_nil] at hh
  exact hk.ne' hh

theorem sym_unit {p : M} (hp : Projection p) :
    star (sym p) * sym p = 1 ∧ sym p * star (sym p) = 1 := by
  simp only [sym,star_sub,star_add,hp.sa,star_one,sub_mul,add_mul,mul_sub,mul_add,hp.sq,
    one_mul,mul_one]
  constructor <;> abel

theorem haar_conjugate {u x : M} (hx : Haar F x) (hl : star u*u = 1) (hr : u*star u = 1) :
    Haar F (u*x*star u) := by
  have hprod (a b : M) : (u*a*star u)*(u*b*star u) = u*(a*b)*star u := by
    simp only [← mul_assoc]
    rw [mul_assoc _ (star u) u,hl,mul_one]
  have hs : star (u*x*star u) = u*star x*star u := by simp only [star_mul,star_star,mul_assoc]
  refine ⟨by rw [hs,hprod,hx.1,mul_one,hr],by rw [hs,hprod,hx.2.1,mul_one,hr],?_⟩
  have hpow (k : ℕ) : (u*x*star u)^k = u*x^k*star u := by
    induction k with
    | zero => simpa using hr.symm
    | succ n ih => rw [pow_succ,ih,hprod,pow_succ]
  intro k hk
  rw [hpow,F.cyclic _ (star u),← mul_assoc,hl,one_mul,hx.2.2 k hk]

theorem sign_product {A B V : M} (ha : Projection A) (hb : Projection B)
    (hv : Haar F V) (h : B * V = V * B)
    (hm : ∀ k : ℕ, 0 < k → F.tau ((sym B * sym A)^k) = 0) :
    Haar F (sym B * (V^2 * sym A * star (V^2))) := by
  have hu : Haar F (sym B * sym A) := by
    refine ⟨?_,?_,hm⟩
    · rw [star_mul,← mul_assoc,mul_assoc _ (star (sym B)),(sym_unit hb).1,mul_one,(sym_unit ha).1]
    · rw [star_mul,← mul_assoc,mul_assoc (sym B),(sym_unit ha).2,mul_one,(sym_unit hb).2]
  have hcomm : sym B * V^2 = V^2 * sym B := by
    have hh : Commute B V := h
    simp only [sym,sub_mul,mul_sub,add_mul,mul_add,mul_one,one_mul,(hh.pow_right 2).eq]
  rw [← mul_assoc,← mul_assoc,hcomm,mul_assoc (V^2)]
  exact haar_conjugate hu (unitary_sq hv.1)
    (by rw [sq,star_mul,mul_assoc,← mul_assoc V (star V),hv.2.1,one_mul,hv.2.1])

section FreeGroup

variable (D : GroupVNAData Γ) {g : ι → Γ} {a b : ι}
  {W : CommonPieceWitness D.F e} {B C : D.M}

theorem pair_rows (hg : FreeBasis g) (o : Rows W B C)
    (h₁ : W.Q 0 * lam D (g a) = lam D (g a) * W.Q 0)
    (h₂ : B * lam D (g b) = lam D (g b) * B)
    (h₃ : sym C = lam D (g a)^2 *
      (lam D (g b)^2 * sym (W.Q 0) * star (lam D (g b)^2)) * star (lam D (g a)^2))
    (hm : ∀ k : ℕ, 0 < k → D.F.tau ((sym B * sym (W.Q 0))^k) = 0) :
    GroupRows W B C (pairGen D g a b) :=
  ⟨basis_haar D hg a,basis_haar D hg b,h₁,h₂,h₃,
    sign_product (proj_Q W 0) o.projB (basis_haar D hg b) h₂ hm⟩

theorem pair_bounds {T : TensorOpData D.F} {P : Fin 4 → D.M}
    (hg : FreeBasis g) (hab : a ≠ b) (o : Rows W B C) (h : GroupRows W B C (pairGen D g a b))
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound D.F T (pairGen D g a b) 2)
    (hP : Row W.X 1 P) :
    CertifiedNoFlag D.F T e W ∧ CertifiedBase D.F T e W P :=
  ⟨group_no_flag_bound o h hamp hbase,
    group_base_bound o h hamp hbase (Or.inr (pair_moves D hg hab)) hP⟩

end FreeGroup
end S5
end Compression.LowerFive

