import LowerFive.S5_ObservedJump

/-! A weaker absolute estimate valid even for unrestricted mixed systems.
It counts the common inner directions without any microstate input. -/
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


variable {W : CommonPieceWitness F e} {P : Fin 4 → M}
  {X Y : M} {z : T.A} {B C : M}

theorem tied_add (hx : Tied T X z) (hy : Tied T Y z) : Tied T (X+Y) z := by
  unfold Tied at *
  rw [map_add,right_add,add_mul,add_mul,hx,hy]

theorem tied_scale (c : ℝ) (hx : Tied T X z) : Tied T (c • X) z := by
  unfold Tied at *
  rw [← Complex.coe_smul, map_smul,right_smul,smul_mul_assoc,smul_mul_assoc,hx]

theorem common_tied (o : Rows W B C) (he : Tied T W.E z) (hq : ∀ a, Tied T (W.Q a) z) :
    diagPair T W.E W.f * z = z := by
  have hw : Tied T W.w z := by rw [W.w_def]; exact tied_sub (by simp [Tied]) he
  have ht (i) : Tied T (W.q i) z := by
    have hh := tied_sub (hq i) he
    rwa [W.Q_def,add_sub_cancel_left] at hh
  have hp (j) : Piece (W.q j) W.w := by
    rw [W.w_def]
    exact ⟨W.projq j,by rw [mul_sub,mul_one,rev_prod W.projE (W.projq j) (W.orth_Eq j),sub_zero],
      by rw [sub_mul,one_mul,W.orth_Eq,sub_zero]⟩
  obtain ⟨f,hf,hf',_,_,hmax⟩ := W.pair_f 0 1 (by decide)
  have heq := F.piece_eq (hmax _ W.f_in_w o.q₀f o.q₁f) hf.proj (W.trf.trans hf'.symm)
  have hsup := pair_support F (proj_w W) (hp 0) (hp 1) W.f_in_w o.q₀f o.q₁f (heq.symm ▸ hmax)
  have hs : star (W.q 0 + W.q 1) = W.q 0 + W.q 1 := by
    rw [star_add,(W.projq 0).sa,(W.projq 1).sa]
  have hF := tied_sub hw (tied_support hs (tied_add (ht 0) (ht 1)))
  rw [hsup,sub_sub_cancel] at hF
  have hL := tied_add he hF
  have hz := tied_sub (show Tied T 1 z by simp [Tied]) hL
  have ha (i) := tied_sub (tied_scale 2 (ht i)) hw
  have ho : Tied T (observable W) z := by
    simp only [observable,star_mul,star_sub,star_smul,star_trivial,(W.projq _).sa,(proj_w W).sa]
    exact tied_mul (tied_mul hz (tied_scale _ (tied_add (tied_mul (ha 0) (ha 1))
      (tied_mul (ha 1) (ha 0))))) hz
  have h := (B_supported (proj_L W) (observable_spec W).1 (observable_spec W).2
    o.diffuse hL ho).1
  have hrect (p : M) (h : Projection p) (hh : Tied T p z) :
      rect T p p * z = T.L p * z := by
    rw [rect,mul_assoc,← hh,← mul_assoc,(projL T h).sq]
  rw [diagPair,add_mul,hrect _ W.projE he,hrect _ W.projf hF,← add_mul,← map_add,h]

theorem common_inner (o : Rows W B C)
    {n : ℕ} {x : Fin n → M} {S : Finset (Fin (2*n))} (D : Core W x S)
    {ps : List (StarPoly n)} (ht : TrueOn x ps) :
    Projected T x ps S (1-2*e^2) := by
  intro N hN MF hm hk
  let d := diagPair T W.E W.f
  have hd : Projection d := by
    have hef := W.f_in_w.left
    rw [W.w_def,sub_mul,one_mul,sub_eq_self] at hef
    apply merge_proj (rect_proj T W.projE W.projE) (rect_proj T W.projf W.projf)
    rw [rect_mul,hef,rect,map_zero,zero_mul]
  let p := 1-d
  have hp : T.FA.tr p = 1-2*e^2 := by
    unfold p d
    rw [map_sub,T.FA.traceFacts.one,diagPair,map_add,rect_trace T W.projE W.projE,
      rect_trace T W.projf W.projf,W.trE,W.trf]
    ring
  have hv : Sol T x ps (innerV T x p) := by
    intro q hq
    rw [inner_deriv,ht _ hq,bracket,right_zero,map_zero,sub_self,zero_mul]
  have hi (a : T.A) (ha : p*a=a) (hz : ∀ l ∈ S, innerV T x p l*a = 0) : a = 0 := by
    have h (j : Fin n) (hj : dx j ∈ S) : Tied T (x j) a := by
      have hh := hz _ hj
      rw [innerV,entry_dx,bracket,mul_assoc,ha,sub_mul,sub_eq_zero] at hh
      exact hh.symm
    have he := h D.i D.eSeen.1
    rw [D.eVal] at he
    have hq (j) : Tied T (W.Q j) a := by rw [← D.qVal]; exact h _ (D.qSeen j).1
    have hf := common_tied o he hq
    rw [← ha,show p = 1-diagPair T W.E W.f from rfl,sub_mul,one_mul,hf,sub_self]
  have low := Amp.observed_jump MF hm hk _ (Finset.empty_subset S) _ (sol_iff.mpr hv)
    (by simp) (compl_proj hd) hi
  have hn : 0 ≤ matrixProjKerDim MF hm hk (jac T x ps) ∅ :=
    mul_nonneg (Nat.cast_nonneg _) (MF.FN.rk_nonneg _)
  rw [← hp]
  exact le_trans (le_add_of_nonneg_left hn) low

theorem unrestricted_no_flag (o : Rows W B C) (aux : Fin r → M) (ps : List (StarPoly (4+r)))
    (ht : TrueOn (vars4 W aux) ps) :
    Projected T (vars4 W aux) ps (coords (4+r) 8) (1-2*e^2) :=
  common_inner o (core4 W aux) ht

theorem unrestricted_base (o : Rows W B C) (hP : Row W.X 1 P)
    (aux : Fin r → M) (ps : List (StarPoly (8+r))) (ht : TrueOn (vars8 W P aux) ps) :
    Projected T (vars8 W P aux) ps (coords (8+r) 16) (1-e^2) := by
  let D := core8 W P aux
  let D' : Core W (vars8 W P aux) (coords (8+r) 8) :=
    ⟨D.i,D.j,D.eVal,D.qVal,by simp [D,core8,coords,dx,dxs],by
      intro a
      simp only [D,core8,coords,Finset.mem_filter,Finset.mem_univ,true_and,dx,dxs]
      omega⟩
  intro N hN MF hm hk
  have low := common_inner o D' ht N hN MF hm hk
  have hi := vars8_gain hP aux ht MF hm hk
  rw [show 1-e^2 = 1-2*e^2+e^2 by ring]
  exact (add_le_add low le_rfl).trans hi

end S5
end Compression.LowerFive

