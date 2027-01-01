import LowerFive.S5_Projection
import LowerFive.S5_JointBound

/-! Restrict a joint kernel to an arbitrary shorter list, even if the two
amplifications have unrelated carriers and different sizes. -/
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
  {G : II1 A} {N k l N' : ℕ} {hN : 0 < N} {hN' : 0 < N'}

namespace Amp
variable (B : MatrixFactorData G N hN)

theorem col_inj (hk : k ≤ N) (j : Fin N) {u v : Fin k → A}
    (h : col B hk u j = col B hk v j) : u = v := by
  apply sub_eq_zero.mp
  rw [← col_eq_zero B hk _ j]
  have he : col B hk (u-v) j = col B hk u j - col B hk v j := by
    simp only [col,cell,Pi.sub_apply,map_sub,mul_sub,Finset.sum_sub_distrib]
  rw [he,h,sub_self]

theorem matrix_ext (hk : k ≤ N) {X Y : B.MN}
    (hx : X * domProj B hk = X) (hy : Y * domProj B hk = Y)
    (h : ∀ v j, X * col B hk v j = Y * col B hk v j) : X = Y := by
  apply sub_eq_zero.mp
  apply test_cols B
  intro j
  obtain ⟨v,hv⟩ := select_col B hk (dom_proj B hk).sq j
  rw [sub_mul,sub_eq_zero]
  calc
    _ = X * (domProj B hk * B.e j j) := by rw [← mul_assoc,hx]
    _ = Y * (domProj B hk * B.e j j) := by rw [hv,h]
    _ = _ := by rw [← mul_assoc,hy]

theorem mat_data (hk : k ≤ N) {P : B.MN} (hp : Piece P (domProj B hk)) :
    ∃ C : Fin k → Fin k → A, P = encodeMatrix B hk hk C := by
  choose c hc using extract B P
  refine ⟨fun i j => c (idx hk i) (idx hk j), ?_⟩
  calc
    P = domProj B hk * P * domProj B hk := by rw [hp.left,hp.right]
    _ = _ := by
      change (∑ i : Fin k, B.e (idx hk i) (idx hk i)) * P *
        (∑ j : Fin k, B.e (idx hk j) (idx hk j)) = _
      rw [Finset.sum_mul,Finset.sum_mul]
      simp only [Finset.mul_sum,hc]
      rfl

theorem mat_trace (hk : k ≤ N) (C : Fin k → Fin k → A) :
    (N:ℝ) * B.FN.tr (encodeMatrix B hk hk C) = ∑ i, G.tr (C i i) := by
  have h (i j : Fin k) :
      (N:ℝ) * B.FN.tr (cell B (idx hk i) (idx hk j) (C i j)) =
      if i = j then G.tr (C i j) else 0 := by
    simp only [cell,B.FN.tr_eq_re,B.tau_entry,idx_eq]
    split
    · have hn : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
      rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.re_ofReal_mul,← mul_assoc,
        mul_inv_cancel₀ hn,one_mul]
      rfl
    · simp
  change (N:ℝ) * B.FN.tr (∑ i, ∑ j, cell B (idx hk i) (idx hk j) (C i j)) = _
  simp only [map_sum,Finset.mul_sum,h]
  simp

theorem mat_star (hk : k ≤ N) (C : Fin k → Fin k → A) :
    star (encodeMatrix B hk hk C) = encodeMatrix B hk hk (fun i j => star (C j i)) := by
  unfold encodeMatrix
  simp only [star_sum,star_mul,← map_star,B.star_e,← B.comm_e]
  rw [Finset.sum_comm]

theorem transfer_proj (B' : MatrixFactorData G N' hN') (hk : k ≤ N) (hk' : k ≤ N')
    (C : Fin k → Fin k → A) (hp : Projection (encodeMatrix B hk hk C)) :
    Projection (encodeMatrix B' hk' hk' C) := by
  let Y := encodeMatrix B' hk' hk' C
  have hy : Y * domProj B' hk' = Y := mat_dom B' _ _ C
  have ext (v : Fin k → A) : act C (act C v) = act C v := by
    apply col_inj B hk ⟨0,hN⟩
    rw [← mat_col,← mat_col,← mul_assoc,hp.sq]
  have starC (v : Fin k → A) : act (fun i j => star (C j i)) v = act C v := by
    apply col_inj B hk ⟨0,hN⟩
    rw [← mat_col,← mat_col,← mat_star,hp.sa]
  constructor
  · apply matrix_ext B' hk' _ hy
    · intro v j
      rw [mul_assoc,mat_col,mat_col,ext]
    · rw [mul_assoc,mat_dom]
  · rw [mat_star]
    apply matrix_ext B' hk' (mat_dom B' _ _ _) hy
    intro v j
    rw [mat_col,mat_col,starC]

def mask (S : Finset (Fin k)) (v : Fin k → A) (i : Fin k) :=
  if i ∈ S then v i else 0

theorem coord_col (hk : k ≤ N) (S : Finset (Fin k)) (v : Fin k → A) (j : Fin N) :
    coordProj B hk S * col B hk v j = col B hk (mask S v) j := by
  have hh (i : Fin k) : B.e (idx hk i) (idx hk i) = cell B (idx hk i) (idx hk i) 1 := by
    simp [cell]
  change (∑ i ∈ S, B.e (idx hk i) (idx hk i)) * _ = _
  simp only [Finset.sum_mul,hh,cell_col,one_mul]
  simp [col,mask,cell,apply_ite B.ι,mul_ite,← Finset.sum_filter]

def imageProj (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) :=
  B.FN.ls (coordProj B hk S * ker B hm hk D)

theorem image_piece (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) :
    Piece (imageProj B hm hk D S) (domProj B hk) := by
  apply (B.FN.ls_spec _).least _ (dom_proj B hk)
  rw [← mul_assoc]
  have hd : domProj B hk * coordProj B hk S = coordProj B hk S := by
    change _ * (∑ i ∈ S, B.e (idx hk i) (idx hk i)) = _
    simp only [Finset.mul_sum,dom_e]
    rfl
  rw [hd]

theorem image_fixes (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k))
    (v : Fin k → A) (hv : act D v = 0) (j : Fin N) :
    imageProj B hm hk D S * col B hk (mask S v) j = col B hk (mask S v) j := by
  have hh := (B.FN.ls_spec (coordProj B hk S * ker B hm hk D)).fix
  have he := congrArg (· * col B hk v j) hh
  dsimp only at he
  rwa [mul_assoc,mul_assoc,(ker_col B hm hk D v j).mpr hv,coord_col] at he

def horizontal (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) :=
  B.FN.rs (coordProj B hk S * ker B hm hk D)

theorem horiz_piece (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) :
    Piece (horizontal B hm hk D S) (ker B hm hk D) := by
  have hp := (ker_piece B hm hk D).proj
  exact (B.FN.rs_spec _).least _ hp (by rw [mul_assoc,hp.sq])

theorem horiz_trace (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (S : Finset (Fin k)) :
    (N:ℝ) * B.FN.tr (horizontal B hm hk D S) = matrixProjKerDim B hm hk D S := by
  rw [horizontal,← B.FN.rk_right,matrixProjKerDim,mat_dom]
  rfl


/-- Projection comparison for an arbitrary scalar-coordinate restriction. The
source amplification has room for both tuples. The target needs room only for
its own rows and columns. -/
theorem compare_projected (B' : MatrixFactorData G N' hN')
    (hm : m ≤ N) (hk : k ≤ N) (hn : n ≤ N') (hl : l ≤ N') (hlN : l ≤ N)
    (D : Fin m → Fin k → A) (C : Fin n → Fin l → A)
    (S : Finset (Fin k)) (R : Finset (Fin l))
    (f : (Fin k → A) → Fin l → A)
    (hrow : ∀ i, RowForm (fun v => f v i))
    (hmap : ∀ v, act D v = 0 → ∃ w, act C w = 0 ∧ f v = mask R w)
    (hinj : ∀ v, act D v = 0 → f v = 0 → mask S v = 0) :
    matrixProjKerDim B hm hk D S ≤ matrixProjKerDim B' hn hl C R := by
  obtain ⟨H,hH⟩ := forms_matrix hrow
  obtain ⟨P,hP⟩ := mat_data B' hl (image_piece B' hn hl C R)
  have hproj := (image_piece B' hn hl C R).proj
  rw [hP] at hproj
  have hQ := transfer_proj B' B hl hlN P hproj
  let Q := encodeMatrix B hlN hlN P
  let Y := encodeMatrix B hlN hk H
  let K := ker B hm hk D
  let Z := horizontal B hm hk D S
  have hz : Piece Z K := horiz_piece B hm hk D S
  have hp : Piece Z (domProj B hk) := hz.trans (ker_piece B hm hk D)
  have hsol (v : Fin k → A) (j : Fin N) (hv : Z * col B hk v j = col B hk v j) :
      act D v = 0 :=
    (ker_col B hm hk D v j).mp (by rw [← hv,← mul_assoc,hz.left])
  have hY (v : Fin k → A) (j : Fin N) : Y * col B hk v j = col B hlN (f v) j := by
    unfold Y
    rw [mat_col,hH]
  have hy : Q * (Y * Z) = Y * Z := by
    apply sub_eq_zero.mp
    apply test_cols B
    intro j
    obtain ⟨v,hv⟩ := select_col B hk hp.left j
    obtain ⟨w,hw,he⟩ := hmap v (hsol v j (by rw [← hv,← mul_assoc,hz.proj.sq]))
    have hf := image_fixes B' hn hl C R w hw ⟨0,hN'⟩
    rw [hP,mat_col] at hf
    have hi := col_inj B' hl _ hf
    unfold Q
    rw [sub_mul,mul_assoc,mul_assoc,hv,hY,he,mat_col,hi,sub_self]
  have hi : B.FN.rk (Y*Z) = B.FN.tr Z := by
    apply injective_rank B.FN hz.proj
    intro X hx h0
    apply test_cols B
    intro j
    have hdx : domProj B hk * X = X := by rw [← hx,← mul_assoc,hp.left]
    obtain ⟨v,hv⟩ := select_col B hk hdx j
    have hfix : Z * col B hk v j = col B hk v j := by rw [← hv,← mul_assoc,hx]
    have hd := hsol v j hfix
    have hf : f v = 0 := by rw [← col_eq_zero B hlN _ j,← hY,← hv,← mul_assoc,h0,zero_mul]
    have hz' : coordProj B hk S * K * col B hk v j = 0 := by
      unfold K
      rw [mul_assoc,(ker_col B hm hk D v j).mpr hd,coord_col,hinj v hd hf,col_zero]
    have he : Z * col B hk v j = 0 := rs_kill B.FN hz'
    rw [hv,← hfix,he]
  have hb := B.FN.rk_mul_left Q (Y*Z)
  rw [hy,hi,B.FN.rk_proj hQ] at hb
  have ht := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α := ℝ) N)
  unfold Z at ht
  rw [horiz_trace,mat_trace,← mat_trace B' hl,← hP] at ht
  rw [← horiz_trace B' hn hl C R,horizontal,← B'.FN.rk_right]
  exact ht

end Amp


/-- Pullback of the two independent slots of each variable. -/
def slots (f : Fin l → Fin k) (i : Fin (2*l)) : Fin (2*k) :=
  if i.val % 2 = 0 then dx (f (base i)) else dxs (f (base i))

@[simp] theorem slots_dx (f : Fin l → Fin k) (i : Fin l) : slots f (dx i) = dx (f i) := by
  simp [slots,show (dx i).val % 2 = 0 by unfold dx; dsimp; omega]

@[simp] theorem slots_dxs (f : Fin l → Fin k) (i : Fin l) : slots f (dxs i) = dxs (f i) := by
  simp [slots,show (dxs i).val % 2 ≠ 0 by unfold dxs; dsimp; omega]

theorem deriv_rename (f : Fin l → Fin k) (p : StarPoly l) (x : Fin k → M)
    (v : Fin (2*k) → T.A) :
    deriv T x v (rename f p) = deriv T (x ∘ f) (v ∘ slots f) p := by
  induction p <;> simp [rename,eval_rename, *]

theorem restrict_projected {x : Fin k → M} {y : Fin l → M}
    {ps : List (StarPoly k)} {qs : List (StarPoly l)}
    (B : MatrixFactorData T.FA N hN) (B' : MatrixFactorData T.FA N' hN')
    (hm : ps.length ≤ N) (hk : 2*k ≤ N) (hn : qs.length ≤ N') (hl : 2*l ≤ N')
    (hlN : 2*l ≤ N) (f : Fin l → Fin k) (hy : x ∘ f = y)
    (hps : ∀ q ∈ qs, rename f q ∈ ps)
    (S : Finset (Fin (2*k))) (R : Finset (Fin (2*l)))
    (hsub : S ⊆ R.image (slots f)) :
    matrixProjKerDim B hm hk (jac T x ps) S ≤
      matrixProjKerDim B' hn hl (jac T y qs) R := by
  apply Amp.compare_projected B B' hm hk hn hl hlN _ _ S R (fun v => Amp.mask R (v ∘ slots f))
  · intro i
    by_cases hi : i ∈ R
    · simp only [Amp.mask,if_pos hi,Function.comp_apply]
      exact form_coord _
    · simp only [Amp.mask,if_neg hi]
      exact ⟨0,by simp [Amp.dot]⟩
  · intro v hv
    refine ⟨v ∘ slots f, sol_iff.mpr ?_,rfl⟩
    intro q hq
    rw [← hy,← deriv_rename]
    exact sol_iff.mp hv _ (hps q hq)
  · intro v _ hz
    funext i
    by_cases hi : i ∈ S
    · obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp (hsub hi)
      simpa only [Amp.mask,if_pos ha,if_pos hi,Function.comp_apply,Pi.zero_apply] using congrFun hz a
    · simp [Amp.mask,hi]

end S5
end Compression.LowerFive

