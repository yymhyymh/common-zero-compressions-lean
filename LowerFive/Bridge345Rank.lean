import ApprovedV2
import LowerFive.S3_MasterBound
import LowerFive.S5_Witnesses

/-! The five observed projections of Chapter 49. The added self-adjointness
relation makes the adjoint slot of the fifth projection visible at no extra cost. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Bridge345
open Ch07_11 StarPoly
open scoped Classical
universe u
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N}

open Ch07_11.Table

def table10 := sa (4 : Fin 8) :: table

def core10 {w : Fin 8 → M} (h : Good W w) : S5.Core W w (S5.coords 8 10) where
  i := 0
  j := emb
  eVal := h.E
  qVal := h.Q
  eSeen := by decide
  qSeen := by decide

theorem certified10 {w : Fin 8 → M} (h : Good W w)
    (hker : ∀ a, w (ker a) = W.Q a - F.rs (W.Q a * eval w Table.cut * W.Q a)) :
    S5.Certified F w (S5.coords 8 10) := by
  apply S5.built_certified
  let seen (j : Fin 8) := S5.dx j ∈ S5.coords 8 10 ∧ S5.dxs j ∈ S5.coords 8 10
  have H (a : Fin 3) : S5.Built F w seen (ker a) := by
    refine .kernel (s := seen) (p := gen (emb a)) (d := .mul (gen (emb a)) Table.cut)
      (core10 h |>.qSeen a) ⟨(core10 h).qSeen a,⟨?_,?_⟩,trivial⟩
      (fun _ hs => .given hs) ?_ ?_
    · change seen 4; unfold seen; decide
    · change seen 4; unfold seen; decide
    · rw [gen,eval,h.Q]; exact (qHalf W _).1
    · rw [gen,eval,eval,eval,h.Q]; exact hker a
  intro j
  rcases (show ∀ j : Fin 8, seen j ∨ ∃ a, j = ker a by decide) j with hj|⟨a,rfl⟩
  · exact .given hj
  · exact H a

theorem bound10 (B : MatrixFactorData T.FA N hn) {w : Fin 8 → M} (h : Good W w)
    (hm : table10.length ≤ N) (hk : 2*8 ≤ N) :
    matrixProjKerDim B hm hk (S5.jac T w table10) (S5.coords 8 10) ≤
    5/4 - 2*(F.tr (w 4)-1/2)^2 +
    ∑ a, penalty (F.rk (comp (W.Q a) (eval w Table.cut))) := by
  let X := kernelMat B w table10 hm hk
  let d := rowAt B hk X
  have hp := pay_tangent B h.p (rowPin B hk X (ix 4))
  have hd : star (eval w cut) = eval w cut ∧ eval w cut * eval w cut=1 := by
    rw [eval_cut]
    exact Ch07_11.reflection h.p
  have hc := pay_sum (fun a : Fin 3 => null_cost B (qHalf W a).1 (qHalf W a).2 hd.1 hd.2
    (h.sub a) (h.kill a) (h.tr a) (rowPin B hk X (ix (emb a))))
  let s := Finset.univ.filter (fun k : Fin (2*8) => k.val < 10)
  change cost B (coordProj B hk s * X) ≤ _
  apply Pay.bound
  apply (hp.and hc).mono
  · rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,penalty]
    push_cast
    exact le_of_eq (by ring)
  intro y hpay
  let z (k) := d k * y
  have sol₁ : ∀ p ∈ table10, jet B w z p = 0 := jet_kernel B w table10 hm hk y
  have sol : ∀ p ∈ table, jet B w z p = 0 := fun p hp => sol₁ p (List.mem_cons_of_mem _ hp)
  have hz : z (ix 4)=0 := hpay.1 (jet_idem B (sol _ (by simp [table])))
  have ha (a) : z (ix (emb a))=0 := by
    have t := jet_idem B (i := emb a) (sol _ (entry_mem a (by simp [entries])))
    rw [h.Q] at t
    obtain ⟨l,r⟩ := hpay.2 a t
    exact r (h.nulls B sol hz a l)
  apply coord_zero B hk s X y
  intro j hj
  have h10 := (Finset.mem_filter.mp hj).2
  by_cases h8 : j.val < 8
  · exact h.fixed B sol ha j h8
  have hc : j = ix (4 : Fin 8) ∨ j = ix' (4 : Fin 8) := by
    simp only [ix,ix',Fin.ext_iff,show (4 : Fin 8).val = 4 from rfl]
    omega
  rcases hc with rfl|rfl
  · exact hz
  · exact (jet_sa B (i := 4) (sol₁ _ (List.mem_cons_self ..))).trans hz

/-- Only this instance of the short lower bound is used by Chapter 49. -/
def Short10 (T : TensorOpData F) (W : CommonPieceWitness F e) : Prop :=
  ∀ {w : Fin 8 → M}, S5.Core W w (S5.coords 8 10) →
    S5.TrueOn w table10 → S5.Certified F w (S5.coords 8 10) →
    S5.Projected T w table10 (S5.coords 8 10) (3/2-e-2*e^2)

theorem rank_obstruction (hamp : S5.Amplifications T) (low : Short10 T W)
    {p : M} (hp : Projection p) :
    let d := (2:ℝ) • p - 1
    let r := fun a => F.rk (comp (W.Q a) d)
    1/4 + 2*(F.tr p-1/2)^2-e-2*e^2 ≤ ∑ a, r a*(1-r a) := by
  intro d r
  let H (a) := StarPoly.cut F (W.Q a) (W.Q a*d)
  let w : Fin 8 → M := S5.vars4 W (Fin.cons p H)
  have wp : w 4 = p := rfl
  have wh (a) : w (ker a) = H a := by fin_cases a <;> rfl
  have wd : eval w Table.cut = d := by rw [eval_cut,wp]
  have good : Good W w := by
    refine ⟨rfl,fun a => by fin_cases a <;> rfl,wp.symm ▸ hp,?_,?_,?_⟩
    · intro a; rw [wh]; exact (cut_spec F (qHalf W a).1 _).1
    · intro a; rw [wh,wd]; exact (cut_spec F (qHalf W a).1 _).2.1
    · intro a; rw [wh,wd,tr_cut,(qHalf W a).2]; rfl
  have ht : S5.TrueOn w table10 := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|ht
    · exact eval_sa good.p
    · exact good.true_table _ ht
  have hc := certified10 good (by intro a; rw [wh,wd]; rfl)
  let n := table10.length + 2*8
  have hn : 0 < n := Nat.add_pos_right _ (by decide)
  obtain ⟨B⟩ := hamp n hn
  have hm : table10.length ≤ n := Nat.le_add_right _ _
  have hk : 2*8 ≤ n := Nat.le_add_left _ _
  have h := (low (core10 good) ht hc n hn B hm hk).trans (bound10 B good hm hk)
  rw [wd,wp] at h
  change 3/2-e-2*e^2 ≤ 5/4 - 2*(F.tr p-1/2)^2 + ∑ a, r a*(1-r a) at h
  linarith

theorem not_all_small (hamp : S5.Amplifications T) (low : Short10 T W)
    {p : M} (hp : Projection p) :
    ¬∀ a, F.rk (comp (W.Q a) ((2:ℝ) • p-1)) < 0.09 := by
  intro h
  have lo := rank_obstruction hamp low hp
  let r := fun a => F.rk (comp (W.Q a) ((2:ℝ) • p-1))
  have hi : (∑ a, r a*(1-r a)) ≤ ∑ _ : Fin 3, (0.09:ℝ)*(1-0.09) := by
    apply Finset.sum_le_sum
    intro a _
    have ha : r a < 0.09 := h a
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ 1-0.09-r a by linarith)]
  have hh := le_trans lo hi
  norm_num at hh
  have he := W.he_le
  norm_num at he
  nlinarith [W.he_pos,sq_nonneg (F.tr p-1/2),mul_self_le_mul_self W.he_pos.le he]

theorem no_tier7 (hamp : S5.Amplifications T) (low : Short10 T W)
    (hP : Row W.X 1 P) (hc : Coarse W P) (j : Fin 3) : ¬∀ a, small W P a j := by
  intro h
  apply not_all_small hamp low (pairProj hP.toPartition j)
  intro a
  exact (small_rank hP hc (h a)).trans (by norm_num)

end Compression.LowerFive.Bridge345
