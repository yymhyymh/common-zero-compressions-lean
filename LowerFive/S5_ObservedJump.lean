import LowerFive.S5_Elimination

/-! The relative jump on observed coordinates. Here the no-flag
projection can treat the entire flag as auxiliary. Every other
auxiliary is moved by the same inner variation as the flag. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 260000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5


variable {A : Type u} [CStarAlgebra A] [WStarAlgebra A]
  {G : II1 A} {N k : ℕ} {hN : 0 < N}

namespace Amp
variable (B : MatrixFactorData G N hN)

theorem col_cell (hk : k ≤ N) (v : Fin k → A) (i j : Fin N) (a : A) :
    col B hk v i * cell B i j a = col B hk (fun l => v l*a) j := by
  simp [col,Finset.sum_mul,cell_mul]

theorem col_rank_bound (hk : k ≤ N) (v : Fin k → A) (i : Fin N) {p : A}
    (hp : Projection p) (h : ∀ a, p*a = a → (∀ l, v l * a = 0) → a = 0) :
    G.tr p ≤ (N:ℝ) * B.FN.rk (col B hk v i) := by
  have hc : Projection (cell B i i p) := by
    refine ⟨by rw [cell_mul,if_pos rfl,hp.sq], ?_⟩
    rw [cell,star_mul,B.star_e,← map_star,hp.sa,B.comm_e]
  have hi : B.FN.rk (col B hk v i * cell B i i p) = B.FN.tr (cell B i i p) := by
    apply injective_rank B.FN hc
    intro Y hy hz
    have hY : B.e i i * Y = Y := by rw [← hy,← mul_assoc,cell,← mul_assoc,B.mul_e,if_pos rfl]
    apply test_cols B
    intro j
    obtain ⟨a,ha⟩ := extract B Y i j
    rw [hY] at ha
    have hp' : p*a = a := by
      apply sub_eq_zero.mp
      apply cell_inj B i j
      have he := cell_mul B i i i j p a
      rw [if_pos rfl,← ha,← mul_assoc,hy] at he
      rw [cell,map_sub,mul_sub,sub_eq_zero]
      exact he.symm.trans ha
    have hh : (fun l => v l * a) = 0 := by
      rw [← col_eq_zero B hk _ j,← col_cell B hk v i,← ha,← mul_assoc,hz,zero_mul]
    rw [ha,h a hp' (fun l => congrFun hh l)]
    simp [cell]
  have hm := B.FN.rk_mul_left (col B hk v i) (cell B i i p)
  rw [hi,← B.FN.rk_proj hc] at hm
  have ht := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) N)
  rwa [cell_rank,G.rk_proj hp] at ht

theorem observed_jump (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    {S R : Finset (Fin k)} (hsub : S ⊆ R) (v : Fin k → A) (hv : act D v = 0)
    (hz : ∀ l ∈ S, v l = 0) {p : A} (hp : Projection p)
    (h : ∀ a, p*a = a → (∀ l ∈ R, v l * a = 0) → a = 0) :
    matrixProjKerDim B hm hk D S + G.tr p ≤ matrixProjKerDim B hm hk D R := by
  let i : Fin N := ⟨0,hN⟩
  let K := ker B hm hk D
  let H := coordProj B hk R * K
  have hfix : coordProj B hk S * coordProj B hk R = coordProj B hk S := by
    have he (j) (hj : j ∈ S) :
        B.e (idx hk j) (idx hk j) * coordProj B hk R = B.e (idx hk j) (idx hk j) := by
      change _ * (∑ l ∈ R, B.e (idx hk l) (idx hk l)) = _
      simp [Finset.mul_sum,B.mul_e,idx_eq,hsub hj]
    change (∑ j ∈ S, B.e (idx hk j) (idx hk j)) * _ = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl he
  have he : coordProj B hk S * col B hk (mask R v) i = 0 := by
    rw [← coord_col,← mul_assoc,hfix,coord_col]
    have hm' : mask S v = 0 := by
      funext j
      by_cases hj : j ∈ S <;> simp [mask,hj,hz]
    rw [hm',col_zero]
  have ht := rank_split B.FN (B.FN.ls_spec H).proj
    (image_fixes B hm hk D R v hv i) (B.FN.ls_spec H).fix he
  have heq : coordProj B hk S * H = coordProj B hk S * K := by
    unfold H
    rw [← mul_assoc,hfix]
  rw [heq,add_comm] at ht
  have hu := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_add] at hu
  have hh := col_rank_bound B hk (mask R v) i hp (fun a ha hx =>
    h a ha (fun l hl => by simpa only [mask,if_pos hl] using hx l))
  rw [matrixProjKerDim,matrixProjKerDim,mat_dom]
  exact (add_le_add le_rfl hh).trans hu

end Amp

variable {W : CommonPieceWitness F e} {P : Fin 4 → M}

theorem corner_fixed {p : M} (h : Piece W.E p) {z : T.A}
    (he : rect T W.E W.E * z = z) : bracket T z p = 0 := by
  obtain ⟨hl,hr⟩ := rect_fix T W.projE W.projE he
  have hL : T.L p * z = z := by rw [← hl,← mul_assoc,← map_mul,h.left]
  have hR : right T p * z = z := by rw [← hr,← mul_assoc,← right_mul,h.right]
  rw [bracket,sub_mul,hL,hR,sub_self]

theorem corner_faithful (hP : Row W.X 1 P) {z : T.A} (he : rect T W.E W.E * z = z)
    (h : ∀ l, bracket T z (P l) = 0) : z = 0 := by
  have hl := (rect_fix T W.projE W.projE he).1
  have hQ : T.L (W.Q 0) * z = z := by rw [← hl,← mul_assoc,← map_mul,(piece_E W 0).left]
  have hf (l) : T.L (P l) * z = 0 := by
    have ht := h l
    rw [bracket,sub_mul,sub_eq_zero] at ht
    have hh : T.L (W.Q 0) * (T.L (P l)*z) = T.L (P l)*z := by
      rw [← ht,← mul_assoc,commute,mul_assoc,hQ]
    have hu : T.L (P l * W.Q 0 * P l) * z = T.L (P l)*z := by
      rw [map_mul,map_mul,mul_assoc,mul_assoc,hh,← mul_assoc,(projL T (hP.proj l)).sq]
    have hp : (2:ℝ) • (P l * W.Q 0 * P l) = P l := by
      rw [half_compression W hP 0 l,smul_smul]
      norm_num
    have hb : P l * W.Q 0 * P l + P l * W.Q 0 * P l = P l := by rwa [two_smul] at hp
    have ha := congrArg (fun x => T.L x * z) hb
    dsimp only at ha
    rw [map_add,add_mul,hu,add_eq_left] at ha
    exact ha
  have hh : (∑ l, T.L (P l)*z) = 0 := Finset.sum_eq_zero fun l _ => hf l
  rwa [← Finset.sum_mul,← map_sum,hP.tot,map_one,one_mul] at hh




theorem inner_jump {x : Fin n → M} {ps : List (StarPoly n)} {S R : Finset (Fin (2*n))}
    (ht : TrueOn x ps) (hsub : S ⊆ R) (hP : Row W.X 1 P)
    (hfix : ∀ i ∈ S, Piece W.E (entry x i))
    (hvis : ∀ l, ∃ j ∈ R, entry x j = P l)
    (B : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*n ≤ N) :
    matrixProjKerDim B hm hk (jac T x ps) S + e^2 ≤
      matrixProjKerDim B hm hk (jac T x ps) R := by
  let p := rect T W.E W.E
  have hp : Projection p := rect_proj T W.projE W.projE
  have hv : Sol T x ps (innerV T x p) := by
    intro q hq
    rw [inner_deriv,ht _ hq,bracket,right_zero,map_zero,sub_self,zero_mul]
  have hr : T.FA.tr p = e^2 := by
    unfold p
    rw [rect_trace T W.projE W.projE,W.trE,sq]
  rw [← hr]
  apply Amp.observed_jump B hm hk _ hsub _ (sol_iff.mpr hv) _ hp
  · intro a ha hz
    apply corner_faithful hP ha
    intro l
    obtain ⟨j,hj,he⟩ := hvis l
    have hh := hz j hj
    rwa [innerV,he,bracket,mul_assoc,ha] at hh
  · intro i hi
    exact corner_fixed (hfix i hi) hp.sq

def StartsWith (W : CommonPieceWitness F e) (x : Fin n → M) :=
  ∀ j : Fin n, ∀ h : j.val < 4, x j =
    if j.val = 0 then W.E else W.Q ⟨j.val-1,by clear hN; omega⟩

theorem starts8 (W : CommonPieceWitness F e) (P : Fin 4 → M) (aux : Fin r → M) :
    StartsWith W (vars8 W P aux) := by
  intro j hj
  by_cases h₀ : j.val = 0 <;> simp [vars8,hj,h₀]

theorem no_flag_at (h : NoFlagDerivLowerBound F T e W)
    {x : Fin n → M} (hn : 4 ≤ n) (hx : StartsWith W x)
    {ps : List (StarPoly n)} (ht : TrueOn x ps) :
    Projected T x ps (coords n 8) (3/2-e-2*e^2) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hn
  let aux (i : Fin r) := x (Fin.natAdd 4 i)
  have he : vars4 W aux = x := by
    funext j
    by_cases hj : j.val < 4
    · rw [hx j hj]
      by_cases h₀ : j.val = 0 <;> simp [vars4,hj,h₀]
    · rw [vars4,dif_neg (show j.val ≠ 0 by omega),dif_neg hj]
      apply congrArg x
      apply Fin.ext
      simp
      omega
  rw [← he] at ht ⊢
  intro N hN MF hm hk
  have low := h r aux ps ht N hN MF hm hk
  unfold jac coords
  exact low

theorem vars8_gain (hP : Row W.X 1 P) (aux : Fin r → M)
    {ps : List (StarPoly (8+r))} (ht : TrueOn (vars8 W P aux) ps)
    (B : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(8+r) ≤ N) :
    matrixProjKerDim B hm hk (jac T (vars8 W P aux) ps) (coords (8+r) 8) + e^2 ≤
      matrixProjKerDim B hm hk (jac T (vars8 W P aux) ps) (coords (8+r) 16) := by
  apply inner_jump ht _ hP
  · intro k hk'
    have hj : (base k).val < 4 := by
      simp only [coords,Finset.mem_filter] at hk'
      simp only [base]
      omega
    rw [entry,starts8 W P aux _ hj]
    by_cases h₀ : (base k).val = 0
    · simp only [if_pos h₀,W.projE.sa,ite_self]
      exact ⟨W.projE,W.projE.sq,W.projE.sq⟩
    · simp only [if_neg h₀,(proj_Q W _).sa,ite_self]
      exact piece_E W _
  · intro l
    let j := (flag8 W P aux hP).j l
    refine ⟨dx j,((flag8 W P aux hP).seen l).1,?_⟩
    rw [entry_dx]
    simp [j,flag8,vars8,show ¬ l.val+4 < 4 by omega,show l.val+4 < 8 by omega]
  · intro k hk'
    simp only [coords,Finset.mem_filter,Finset.mem_univ,true_and] at *
    omega

/-- A direct implication between the two unmodified interfaces in Spec.
No hypothesis on the witnesses or additional amplification is needed. -/
theorem base_of_no_flag (h : NoFlagDerivLowerBound F T e W) (hP : Row W.X 1 P) :
    BaseDerivLowerBound F T e W P := by
  intro r aux ps vars ht N hN MF hm hk D baseCoords
  have hn := no_flag_at h (by omega : 4 ≤ 8+r) (starts8 W P aux) (ps := ps) ht N hN MF hm hk
  have hi := vars8_gain hP aux (ps := ps) ht MF hm hk
  have hnum : (3/2:ℝ) - e - e^2 = 3/2 - e - 2*e^2 + e^2 := by ring
  have low := hnum.le.trans ((add_le_add hn le_rfl).trans hi)
  unfold jac coords at low
  exact low

end S5
end Compression.LowerFive

