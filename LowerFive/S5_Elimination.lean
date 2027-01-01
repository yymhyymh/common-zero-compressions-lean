import LowerFive.S5_Residual

/-! Elimination of arbitrary auxiliary columns. The part of the derivative
orthogonal to the auxiliary range is the exact obstruction to projection. -/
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


variable {A : Type u} [CStarAlgebra A] [WStarAlgebra A]
  {G : II1 A} {N k : ℕ} {hN : 0 < N}

namespace Amp
variable (B : MatrixFactorData G N hN)

def hidden (hk : k ≤ N) (S : Finset (Fin k)) := domProj B hk - coordProj B hk S

theorem coord_sub (hk : k ≤ N) (S : Finset (Fin k)) :
    Piece (coordProj B hk S) (domProj B hk) := by
  have hh : domProj B hk * coordProj B hk S = coordProj B hk S := by
    change _ * (∑ i ∈ S, B.e (idx hk i) (idx hk i)) = _
    simp only [Finset.mul_sum,dom_e]
    rfl
  have hh' := congrArg star hh
  rw [star_mul,(coord_proj B hk S).sa,(dom_proj B hk).sa] at hh'
  exact ⟨coord_proj B hk S,hh',hh⟩

theorem hidden_sub (hk : k ≤ N) (S : Finset (Fin k)) :
    Piece (hidden B hk S) (domProj B hk) :=
  (coord_sub B hk S).compl (dom_proj B hk)

theorem coord_vertical (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) :
    coordProj B hk S * verticalProj B hm hk D S = 0 := by
  let P := coordProj B hk S
  let K := ker B hm hk D
  have hh := (B.FN.rs_spec (P*K)).fix
  change P * (K - B.FN.rs (P*K)) = 0
  rw [mul_sub]
  have hs : K * B.FN.rs (P*K) = B.FN.rs (P*K) := (horiz_piece B hm hk D S).left
  rw [mul_assoc,hs] at hh
  exact sub_eq_zero.mpr hh.symm

def residual (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) :=
  let X := encodeMatrix B hm hk D
  (1 - B.FN.ls (X * hidden B hk S)) * X

theorem residual_hidden (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) :
    residual B hm hk D S * hidden B hk S = 0 := by
  unfold residual
  dsimp only
  rw [mul_assoc,sub_mul,one_mul,(B.FN.ls_spec _).fix,sub_self]

theorem residual_coord (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) :
    residual B hm hk D S * coordProj B hk S = residual B hm hk D S := by
  have hd : residual B hm hk D S * domProj B hk = residual B hm hk D S := by
    unfold residual
    dsimp only
    rw [mul_assoc,mat_dom]
  have hh := residual_hidden B hm hk D S
  rw [hidden,mul_sub,hd,sub_eq_zero] at hh
  exact hh.symm

theorem residual_lower (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) :
    (S.card:ℝ) - N * B.FN.rk (residual B hm hk D S) ≤ matrixProjKerDim B hm hk D S := by
  let X := encodeMatrix B hm hk D
  let Q := B.FN.ls (X * hidden B hk S)
  have hu : B.FN.rk X ≤ B.FN.rk (residual B hm hk D S) + B.FN.rk (X * hidden B hk S) := by
    have he : residual B hm hk D S + Q*X = X := by
      change (1-Q)*X + Q*X = X
      rw [sub_mul,one_mul,sub_add_cancel]
    exact (congrArg B.FN.rk he).symm.le.trans ((B.FN.rk_add _ _).trans
      (add_le_add le_rfl ((B.FN.rk_mul_left _ _).trans_eq (B.FN.rk_proj (B.FN.ls_spec _).proj))))
  have hp := vertical_piece B hm hk D S
  have hv := (ker_fix B hm hk D).mp hp.left
  have hh := rank_split B.FN (a := verticalProj B hm hk D S) (b := hidden B hk S)
    (y := X) (hidden_sub B hk S).proj
    (by rw [hidden,sub_mul,hv.1,coord_vertical,sub_zero]) (hidden_sub B hk S).proj.sq hv.2
  rw [B.FN.rk_proj hp.proj,hidden,map_sub] at hh
  have h₁ := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_add,mul_sub (N:ℝ),dom_trace,coord_trace] at h₁
  have h₂ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_add] at h₂
  have h₃ := dimension_decomposition B hm hk D S
  unfold matrixKerDim verticalDim at h₃
  unfold hidden at h₂
  unfold X at h₁ h₂
  linarith only [h₁,h₂,h₃]

theorem residual_upper (hm : m ≤ N) (hn : n ≤ N) (hk : k ≤ N)
    (D : Fin m → Fin k → A) (C : Fin n → Fin k → A) (S : Finset (Fin k))
    (h : residual B hm hk D S * ker B hn hk C = 0) :
    matrixProjKerDim B hn hk C S ≤ (S.card:ℝ) - N * B.FN.rk (residual B hm hk D S) := by
  let P := coordProj B hk S
  have hp := coord_proj B hk S
  have hh := rank_split B.FN (a := P * ker B hn hk C) (b := P)
    (y := residual B hm hk D S) hp (by unfold P; rw [← mul_assoc,hp.sq]) hp.sq
    (by unfold P; rw [← mul_assoc,residual_coord,h])
  unfold P at hh
  rw [residual_coord] at hh
  have ht := mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) N)
  rw [mul_add,coord_trace] at ht
  rw [matrixProjKerDim,mat_dom]
  exact le_sub_iff_add_le.mpr ht

theorem projection_formula (hm : m ≤ N) (hk : k ≤ N)
    (D : Fin m → Fin k → A) (S : Finset (Fin k)) :
    matrixProjKerDim B hm hk D S = (S.card:ℝ) - N * B.FN.rk (residual B hm hk D S) := by
  apply le_antisymm _ (residual_lower B hm hk D S)
  apply residual_upper
  have hh := ((ker_fix B hm hk D).mp (ker_piece B hm hk D).proj.sq).2
  unfold residual
  dsimp only
  rw [mul_assoc,hh,mul_zero]

end Amp



/-- Linear combinations of rows that cancel every hidden coordinate must
vanish on solutions of the reference list. This condition only tests
equations, with no trace or dimension bound. -/
def Eliminates (D : Fin m → Fin k → A) (C : Fin n → Fin k → A)
    (S : Finset (Fin k)) : Prop :=
  ∀ a : Fin m → A, (∀ v, Amp.mask S v = 0 → Amp.dot a (act D v) = 0) →
    ∀ v, act C v = 0 → Amp.dot a (act D v) = 0

theorem eliminates_of_solvable (D : Fin m → Fin k → A) (C : Fin n → Fin k → A)
    (S : Finset (Fin k))
    (h : ∀ v, act C v = 0 → ∃ w, Amp.mask S w = 0 ∧ act D w = act D v) :
    Eliminates D C S := by
  intro a ha v hv
  obtain ⟨w,hw,he⟩ := h v hv
  rw [← he]
  exact ha _ hw

theorem eliminates_surjective (D : Fin m → Fin k → A) (C : Fin n → Fin k → A)
    (S : Finset (Fin k)) (h : ∀ u, ∃ w, Amp.mask S w = 0 ∧ act D w = u) :
    Eliminates D C S := eliminates_of_solvable D C S (fun v _ => h (act D v))

namespace Amp
variable (B : MatrixFactorData G N hN)

theorem dom_mat (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) :
    domProj B hm * encodeMatrix B hm hk D = encodeMatrix B hm hk D := by
  change _ * (∑ i, ∑ j, B.e (idx hm i) (idx hk j) * B.ι (D i j)) = _
  simp only [Finset.mul_sum,← mul_assoc,dom_e]
  rfl

theorem residual_matrix (hm : m ≤ N) (hk : k ≤ N)
    (D : Fin m → Fin k → A) (S : Finset (Fin k)) :
    ∃ L : Fin m → Fin m → A,
      ∀ v j, residual B hm hk D S * col B hk v j = col B hm (act L (act D v)) j := by
  let X := encodeMatrix B hm hk D
  let Q := B.FN.ls (X * hidden B hk S)
  have hp : Piece Q (domProj B hm) := (B.FN.ls_spec _).least _ (dom_proj B hm)
    (by unfold X; rw [← mul_assoc,dom_mat])
  obtain ⟨L,hL⟩ := mat_data B hm (hp.compl (dom_proj B hm))
  refine ⟨L,?_⟩
  intro v j
  have he : residual B hm hk D S = encodeMatrix B hm hm L * X := by
    rw [← hL,sub_mul]
    change (1-Q)*X = _
    rw [sub_mul,one_mul,show domProj B hm * X = X from dom_mat B hm hk D]
  rw [he,mul_assoc]
  unfold X
  rw [mat_col,mat_col]

theorem elimination_le (hm : m ≤ N) (hn : n ≤ N) (hk : k ≤ N)
    {D : Fin m → Fin k → A} {C : Fin n → Fin k → A} {S : Finset (Fin k)}
    (h : Eliminates D C S) :
    matrixProjKerDim B hn hk C S ≤ matrixProjKerDim B hm hk D S := by
  apply le_trans _ (residual_lower B hm hk D S)
  apply residual_upper
  obtain ⟨L,hL⟩ := residual_matrix B hm hk D S
  have hz (v : Fin k → A) (hv : mask S v = 0) : act L (act D v) = 0 := by
    let j : Fin N := ⟨0,hN⟩
    rw [← col_eq_zero B hm _ j,← hL,← residual_coord B hm hk D S,
      mul_assoc,coord_col,hv,col_zero,mul_zero]
  apply ker_test B hn hk C
  intro v hv j
  rw [hL,col_eq_zero]
  exact funext fun i => h (L i) (fun w hw => congrFun (hz w hw) i) v hv

theorem projection_transfer {N' : ℕ} {hN' : 0 < N'} (B' : MatrixFactorData G N' hN')
    (hm : m ≤ N) (hk : k ≤ N) (hm' : m ≤ N') (hk' : k ≤ N')
    (D : Fin m → Fin k → A) (S : Finset (Fin k)) :
    matrixProjKerDim B hm hk D S ≤ matrixProjKerDim B' hm' hk' D S := by
  apply compare_projected B B' hm hk hm' hk' hk D D S S (mask S)
  · intro i
    by_cases hi : i ∈ S
    · simp only [mask,if_pos hi]
      exact form_coord _
    · simp only [mask,if_neg hi]
      exact ⟨0,by simp [dot]⟩
  · exact fun v hv => ⟨v,hv,rfl⟩
  · exact fun _ _ h => h

end Amp

theorem reduced_bound {x y : Fin n → M} {ps qs : List (StarPoly n)}
    {S : Finset (Fin (2*n))} {b : ℝ} (hamp : Amplifications T)
    (hc : Projected T x qs S b) (h : Eliminates (jac T y ps) (jac T x qs) S) :
    Projected T y ps S b := by
  intro N hN MF hm hk
  let l := ps.length + qs.length + 2*n + 1
  have hl : 0 < l := Nat.succ_pos _
  obtain ⟨B⟩ := hamp l hl
  have hm' : ps.length ≤ l := by unfold l; omega
  have hn' : qs.length ≤ l := by unfold l; omega
  have hk' : 2*n ≤ l := by unfold l; omega
  exact (hc l hl B hn' hk').trans ((Amp.elimination_le B hm' hn' hk' h).trans
    (Amp.projection_transfer B MF hm' hk' hm hk _ _))

end S5
end Compression.LowerFive

