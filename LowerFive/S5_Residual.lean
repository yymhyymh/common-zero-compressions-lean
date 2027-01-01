import LowerFive.S5_Targets

/-! Keep track of the unobserved fibre when the witnesses are unrestricted.
The two terms in the decomposition use the same matrix factor. -/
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

def verticalProj (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) :=
  ker B hm hk D - horizontal B hm hk D S

def verticalDim (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) :=
  (N:ℝ) * B.FN.tr (verticalProj B hm hk D S)

theorem vertical_piece (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) :
    Piece (verticalProj B hm hk D S) (ker B hm hk D) :=
  (horiz_piece B hm hk D S).compl (ker_piece B hm hk D).proj

theorem vertical_nonneg (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) : 0 ≤ verticalDim B hm hk D S :=
  mul_nonneg (Nat.cast_nonneg _) (B.FN.traceFacts.nonneg (vertical_piece B hm hk D S).proj)

theorem vertical_iff (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) (v : Fin k → A) (j : Fin N) :
    verticalProj B hm hk D S * col B hk v j = col B hk v j ↔ Vertical D S v := by
  have he : coordProj B hk S * verticalProj B hm hk D S = 0 := by
    let P := coordProj B hk S
    let K := ker B hm hk D
    have hh := (B.FN.rs_spec (P*K)).fix
    change P * (K - B.FN.rs (P*K)) = 0
    rw [mul_sub]
    have hs : K * B.FN.rs (P*K) = B.FN.rs (P*K) := (horiz_piece B hm hk D S).left
    rw [mul_assoc,hs] at hh
    exact sub_eq_zero.mpr hh.symm
  constructor
  · intro hv
    refine ⟨(ker_col B hm hk D v j).mp (by rw [← hv,← mul_assoc,(vertical_piece B hm hk D S).left]),?_⟩
    intro i hi
    have hz : coordProj B hk S * col B hk v j = 0 := by rw [← hv,← mul_assoc,he,zero_mul]
    apply cell_inj B (idx hk i) j
    rw [← coord_eval B hk S v j i hi,hz,mul_zero]
  · rintro ⟨hd,hs⟩
    have hm' : mask S v = 0 := by
      funext i
      by_cases h : i ∈ S <;> simp [mask,h,hs]
    have hz : coordProj B hk S * ker B hm hk D * col B hk v j = 0 := by
      rw [mul_assoc,(ker_col B hm hk D v j).mpr hd,coord_col,hm',col_zero]
    rw [verticalProj,horizontal,sub_mul,(ker_col B hm hk D v j).mpr hd,rs_kill B.FN hz,sub_zero]

theorem dimension_decomposition (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (S : Finset (Fin k)) :
    matrixKerDim B hm hk D = matrixProjKerDim B hm hk D S + verticalDim B hm hk D S := by
  rw [verticalDim,verticalProj,map_sub,mul_sub,ker_trace,horiz_trace,add_sub_cancel]

theorem coord_proj (hk : k ≤ N) (S : Finset (Fin k)) :
    Projection (coordProj B hk S) := by
  have h (i : Fin k) (hi : i ∈ S) :
      B.e (idx hk i) (idx hk i) * coordProj B hk S = B.e (idx hk i) (idx hk i) := by
    change _ * (∑ j ∈ S, B.e (idx hk j) (idx hk j)) = _
    simp [Finset.mul_sum,B.mul_e,idx_eq,hi]
  constructor
  · change (∑ i ∈ S, B.e (idx hk i) (idx hk i)) * coordProj B hk S = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl h
  · simp only [coordProj,star_sum,B.star_e]

theorem coord_trace (hk : k ≤ N) (S : Finset (Fin k)) :
    (N:ℝ) * B.FN.tr (coordProj B hk S) = S.card := by
  have he (i : Fin N) : B.FN.tr (B.e i i) = (N:ℝ)⁻¹ := by
    have h := B.tau_entry i i 1
    rw [map_one,mul_one,if_pos rfl,G.one,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_inv] at h
    rw [B.FN.tr_eq_re,h,Complex.ofReal_re]
  simp only [coordProj,map_sum,he,Finset.sum_const,nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

/-- In an empty list every unobserved complex coordinate contributes one
to the vertical trace. A non-self-adjoint witness has two such coordinates. -/
theorem empty_system (hm : 0 ≤ N) (hk : k ≤ N) (D : Fin 0 → Fin k → A)
    (S : Finset (Fin k)) :
    matrixKerDim B hm hk D = k ∧ matrixProjKerDim B hm hk D S = S.card ∧
      verticalDim B hm hk D S = (k:ℝ) - S.card := by
  have h0 : encodeMatrix B hm hk D = 0 := by simp [encodeMatrix]
  have hz : B.FN.rk 0 = 0 := (U08.rk_eq_zero_iff _ _).mpr rfl
  have hr : B.FN.rs 0 = 0 := B.FN.proj_zero (B.FN.rs_spec _).proj
    ((B.FN.rk_right _).symm.trans hz)
  have ha : matrixKerDim B hm hk D = k := by rw [matrixKerDim,h0,hz,mul_zero,sub_zero]
  have hb : matrixProjKerDim B hm hk D S = S.card := by
    have hh : domProj B hk * coordProj B hk S = coordProj B hk S := by
      change _ * (∑ i ∈ S, B.e (idx hk i) (idx hk i)) = _
      simp only [Finset.mul_sum,dom_e]
      rfl
    have hh' := congrArg star hh
    rw [star_mul,(coord_proj B hk S).sa,(dom_proj B hk).sa] at hh'
    rw [matrixProjKerDim,mat_dom,h0,hr,sub_zero,hh',B.FN.rk_proj (coord_proj B hk S),coord_trace]
  refine ⟨ha,hb,?_⟩
  rw [← ha,dimension_decomposition B hm hk D S,hb,add_sub_cancel_left]

end Amp

variable {W : CommonPieceWitness F e} {P : Fin 4 → M} {B C : M}
  {y : Fin n → M} {R : Finset (Fin (2*n))} {ps : List (StarPoly n)}

def allCore (D : Core W y R) : Core W y Finset.univ :=
  ⟨D.i,D.j,D.eVal,D.qVal,by simp,by simp⟩

theorem allFlag {D : Core W y R} (p : FlagIn D) : Nonempty (FlagIn (allCore D)) :=
  ⟨⟨p.j,p.row,p.neE,p.neQ,by simp⟩⟩

theorem projected_all (MF : MatrixFactorData T.FA N hN)
    (hm : ps.length ≤ N) (hk : 2*n ≤ N) :
    matrixProjKerDim MF hm hk (jac T y ps) Finset.univ =
      matrixKerDim MF hm hk (jac T y ps) := by
  have he : coordProj MF hk Finset.univ = domProj MF hk := rfl
  rw [matrixProjKerDim, he,Amp.mat_dom]
  change (N:ℝ) * MF.FN.rk (domProj MF hk * Amp.ker MF hm hk (jac T y ps)) = _
  rw [(Amp.ker_piece MF hm hk _).left,MF.FN.rk_proj (Amp.ker_piece MF hm hk _).proj,Amp.ker_trace]

theorem triple_unrestricted_joint {G : FreeTriple F} (D : Core W y R)
    (o : Rows W B C) (h : Linked G W B C) (hamp : Amplifications T)
    (hbase : MicrostatesKerLowerBound F T G.X₀ (3/2))
    (ht : TrueOn y ps) {bonus : ℝ} (hb : Allow D bonus)
    (MF : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*n ≤ N) :
    3/2 - e - 2*e^2 + bonus ≤ matrixKerDim MF hm hk (jac T y ps) := by
  have ha : Allow (allCore D) bonus := by
    rcases hb with h0|⟨h0,⟨p⟩⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h0,allFlag p⟩
  rw [← projected_all]
  exact triple_short (allCore D) o h hamp hbase ht
    (certified_full F y (fun _ => Finset.mem_univ _)) ha N hN MF hm hk

theorem group_unrestricted_joint {g : Fin 2 → M} (D : Core W y R)
    (o : Rows W B C) (a : GroupRows W B C g) (hamp : Amplifications T)
    (hbase : MicrostatesKerLowerBound F T g 2)
    (ht : TrueOn y ps) {bonus : ℝ}
    (hb : bonus = 0 ∨ bonus = e^2 ∧ Nonempty (FlagIn D) ∧ (PolyDense F g ∨ Moves F g))
    (MF : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*n ≤ N) :
    3/2 - e - 2*e^2 + bonus ≤ matrixKerDim MF hm hk (jac T y ps) := by
  have ha : bonus = 0 ∨ bonus = e^2 ∧ Nonempty (FlagIn (allCore D)) ∧ (PolyDense F g ∨ Moves F g) := by
    rcases hb with h0|⟨h0,⟨p⟩,hd⟩
    · exact Or.inl h0
    · exact Or.inr ⟨h0,allFlag p,hd⟩
  rw [← projected_all]
  exact group_short (allCore D) o a hamp hbase ht
    (certified_full F y (fun _ => Finset.mem_univ _)) ha N hN MF hm hk

end S5
end Compression.LowerFive

