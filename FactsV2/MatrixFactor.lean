import LowerFive.Spec

/-! V02. Matrix amplification (Anantharaman–Popa §4.2 and §5.1, Example 5.1.1(b), Prop. 5.1.3).
All dimensions below use the sum of the diagonal traces. -/
noncomputable section
namespace Compression.LowerFive
open Book Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

axiom FactsV2.matrixFactorExists (F : II1 M) (N : ℕ) (hN : 0 < N) :
  Nonempty (MatrixFactorData F N hN)

namespace StarPoly
variable {F : II1 M} {N m k r : ℕ} {hN : 0 < N} (MF : MatrixFactorData F N hN)
  (hm : m ≤ N) (hk : k ≤ N) (hr : r ≤ N)

def mmul (D : Fin m → Fin k → M) (B : Fin k → Fin r → M) (i : Fin m) (j : Fin r) :=
  ∑ a, D i a * B a j

def adj (D : Fin m → Fin k → M) (i : Fin k) (j : Fin m) := star (D j i)

def cell (i j : Fin N) (x : M) : MF.MN := MF.e i j * MF.ι x

theorem cell_mul (i j a b : Fin N) (x y : M) :
    cell MF i j x * cell MF a b y = if j = a then cell MF i b (x * y) else 0 := by
  unfold cell
  rw [← mul_assoc, mul_assoc _ (MF.ι x), ← MF.comm_e, ← mul_assoc, MF.mul_e]
  split <;> simp [map_mul, mul_assoc]

theorem tr_entry (i : Fin N) (x : M) :
    MF.FN.tr (MF.e i i * MF.ι x) = 1 / (N : ℝ) * F.tr x := by
  rw [II1.tr_eq_re, MF.tau_entry, if_pos rfl, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero, one_div]
  rfl

theorem tr_e (i : Fin N) : MF.FN.tr (MF.e i i) = 1 / (N : ℝ) := by
  simpa only [map_one, mul_one, F.traceFacts.one] using tr_entry MF i 1

theorem encodeMatrix_add (D B : Fin m → Fin k → M) :
    encodeMatrix MF hm hk (D + B) = encodeMatrix MF hm hk D + encodeMatrix MF hm hk B := by
  simp [encodeMatrix, mul_add, Finset.sum_add_distrib]

@[simp] theorem encodeMatrix_zero :
    encodeMatrix MF hm hk (0 : Fin m → Fin k → M) = 0 := by simp [encodeMatrix]

theorem encodeMatrix_sub (D B : Fin m → Fin k → M) :
    encodeMatrix MF hm hk (D - B) = encodeMatrix MF hm hk D - encodeMatrix MF hm hk B := by
  simp [encodeMatrix, mul_sub, Finset.sum_sub_distrib]

theorem encodeMatrix_star (D : Fin m → Fin k → M) :
    star (encodeMatrix MF hm hk D) = encodeMatrix MF hk hm (adj D) := by
  simp only [encodeMatrix, star_sum, star_mul, MF.star_e, ← map_star, ← MF.comm_e, adj]
  exact Finset.sum_comm

theorem encode_eq (D : Fin m → Fin k → M) :
    encodeMatrix MF hm hk D = ∑ i, ∑ j, cell MF (i.castLE hm) (j.castLE hk) (D i j) := rfl

theorem encodeMatrix_mul (D : Fin m → Fin k → M) (B : Fin k → Fin r → M) :
    encodeMatrix MF hm hk D * encodeMatrix MF hk hr B = encodeMatrix MF hm hr (mmul D B) := by
  rw [encode_eq, encode_eq, encode_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  have eq : ∀ j a : Fin k, j.castLE hk = a.castLE hk ↔ a = j :=
    fun _ _ => (Fin.castLE_injective hk).eq_iff.trans eq_comm
  simp only [Finset.mul_sum, cell_mul, eq, ← Finset.ite_sum_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  rw [Finset.sum_comm]
  simp only [mmul, cell, map_sum, Finset.mul_sum]

theorem diag_mul (S U : Finset (Fin k)) :
    coordProj MF hk S * coordProj MF hk U = coordProj MF hk (S ∩ U) := by
  change (∑ i ∈ S, MF.e (i.castLE hk) (i.castLE hk)) *
    (∑ j ∈ U, MF.e (j.castLE hk) (j.castLE hk)) = _
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, MF.mul_e, (Fin.castLE_injective hk).eq_iff, Finset.sum_ite_eq]
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter]
  rfl

theorem coordProj_proj (S : Finset (Fin k)) : Projection (coordProj MF hk S) := by
  constructor
  · rw [diag_mul, Finset.inter_self]
  · simp [coordProj, star_sum, MF.star_e]

theorem domProj_proj : Projection (domProj MF hk) := coordProj_proj MF hk Finset.univ

theorem coordProj_piece_domProj (S : Finset (Fin k)) :
    Piece (coordProj MF hk S) (domProj MF hk) := by
  change Piece _ (coordProj MF hk Finset.univ)
  exact ⟨coordProj_proj MF hk S, by rw [diag_mul, Finset.inter_univ],
    by rw [diag_mul, Finset.univ_inter]⟩

theorem tr_domProj : (N : ℝ) * MF.FN.tr (domProj MF hk) = k := by
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [domProj, map_sum, tr_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem tr_encode (D : Fin k → Fin k → M) :
    (N : ℝ) * MF.FN.tr (encodeMatrix MF hk hk D) = ∑ i, F.tr (D i i) := by
  rw [encode_eq]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [cell, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [tr_entry]
    field_simp
  · intro j _ hj
    rw [II1.tr_eq_re, MF.tau_entry, if_neg (fun h => hj (Fin.castLE_injective hk h.symm))]
    simp
  · simp

theorem encodeMatrix_dom (D : Fin m → Fin k → M) :
    encodeMatrix MF hm hk D * domProj MF hk = encodeMatrix MF hm hk D := by
  rw [encode_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ * (∑ a : Fin k, MF.e (a.castLE hk) (a.castLE hk)) = _
  rw [Finset.mul_sum, Finset.sum_eq_single j]
  · rw [cell, mul_assoc, ← MF.comm_e, ← mul_assoc, MF.mul_e, if_pos rfl]
  · intro a _ ha
    rw [cell, mul_assoc, ← MF.comm_e, ← mul_assoc, MF.mul_e,
      if_neg (fun e => ha (Fin.castLE_injective hk e.symm)), zero_mul]
  · simp

theorem dom_encodeMatrix (D : Fin m → Fin k → M) :
    domProj MF hm * encodeMatrix MF hm hk D = encodeMatrix MF hm hk D := by
  apply star_injective
  rw [star_mul, (domProj_proj MF hm).sa, encodeMatrix_star, encodeMatrix_dom]

theorem matrixKerDim_add_rk (D : Fin m → Fin k → M) :
    matrixKerDim MF hm hk D + (N : ℝ) * MF.FN.rk (encodeMatrix MF hm hk D) = k :=
  sub_add_cancel _ _

/-- The largest right kernel projection in a prescribed domain. -/
def cut (G : II1 M) (p x : M) := p - G.rs (x * p)

theorem cut_spec (G : II1 M) {p : M} (hp : Projection p) (x : M) :
    Piece (cut G p x) p ∧ x * cut G p x = 0 ∧
    ∀ u, Piece u p → x * u = 0 → Piece u (cut G p x) := by
  have h := G.rs_spec (x * p)
  have hsub := h.least p hp (by rw [mul_assoc, hp.sq])
  refine ⟨hsub.compl hp, ?_, ?_⟩
  · unfold cut
    rw [mul_sub, sub_eq_zero]
    exact h.fix.symm.trans (by rw [mul_assoc, hsub.left])
  · intro u hu hz
    have hr := (h.least _ (hu.compl hp).proj (by
      rw [mul_assoc, mul_sub, hp.sq, hu.left, mul_sub, hz, sub_zero])).right
    rw [mul_sub, hsub.right] at hr
    have hu' := sub_eq_self.mp hr
    have hu'' := congrArg star hu'
    rw [star_mul, hsub.proj.sa, hu.proj.sa, star_zero] at hu''
    exact ⟨hu.proj, by rw [cut, mul_sub, hu.right, hu'', sub_zero],
      by rw [cut, sub_mul, hu.left, hu', sub_zero]⟩

theorem tr_cut (G : II1 M) (p x : M) : G.tr (cut G p x) = G.tr p - G.rk (x * p) := by
  rw [cut, map_sub, G.rk_right]

def kerProj (D : Fin m → Fin k → M) := cut MF.FN (domProj MF hk) (encodeMatrix MF hm hk D)

def vertProj (D : Fin m → Fin k → M) (S : Finset (Fin k)) :=
  cut MF.FN (kerProj MF hm hk D) (coordProj MF hk S)

theorem kerProj_spec (D : Fin m → Fin k → M) :
    Piece (kerProj MF hm hk D) (domProj MF hk) ∧
    encodeMatrix MF hm hk D * kerProj MF hm hk D = 0 ∧
    ∀ u, Piece u (domProj MF hk) → encodeMatrix MF hm hk D * u = 0 →
      Piece u (kerProj MF hm hk D) :=
  cut_spec MF.FN (domProj_proj MF hk) _

theorem vertProj_spec (D : Fin m → Fin k → M) (S : Finset (Fin k)) :
    Piece (vertProj MF hm hk D S) (kerProj MF hm hk D) ∧
    coordProj MF hk S * vertProj MF hm hk D S = 0 ∧
    ∀ u, Piece u (kerProj MF hm hk D) → coordProj MF hk S * u = 0 →
      Piece u (vertProj MF hm hk D S) :=
  cut_spec MF.FN (kerProj_spec MF hm hk D).1.proj _

theorem tr_kerProj (D : Fin m → Fin k → M) :
    (N : ℝ) * MF.FN.tr (kerProj MF hm hk D) = matrixKerDim MF hm hk D := by
  rw [kerProj, tr_cut, encodeMatrix_dom, mul_sub, tr_domProj, matrixKerDim]

theorem matrixProjKerDim_add_vert (D : Fin m → Fin k → M) (S : Finset (Fin k)) :
    matrixProjKerDim MF hm hk D S + (N : ℝ) * MF.FN.rk (vertProj MF hm hk D S) =
      matrixKerDim MF hm hk D := by
  rw [MF.FN.rk_proj (vertProj_spec MF hm hk D S).1.proj, vertProj, tr_cut,
    mul_sub, tr_kerProj]
  exact add_sub_cancel _ _

theorem encode_eq_zero {D : Fin m → Fin k → M} (h : encodeMatrix MF hm hk D = 0) : D = 0 := by
  have hs := tr_encode MF hk (mmul (adj D) D)
  rw [← encodeMatrix_mul MF hk hm hk, h, mul_zero, map_zero, mul_zero] at hs
  simp only [mmul, adj, map_sum] at hs
  have hp : ∀ i j, 0 ≤ F.tr (star (D j i) * D j i) := fun i j => F.positive _
  have hcol := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => Finset.sum_nonneg (fun j _ => hp i j))).mp hs.symm
  funext j i
  exact F.faithful _ ((Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hp i a)).mp
    (hcol i (Finset.mem_univ _)) j (Finset.mem_univ _))

theorem encode_injective : Function.Injective (encodeMatrix MF hm hk) := by
  intro D B h
  apply sub_eq_zero.mp
  apply encode_eq_zero MF hm hk
  rw [encodeMatrix_sub, h, sub_self]

def inclMat (hk : k ≤ N) (j : Fin k) (i : Fin N) : M := if j.castLE hk = i then 1 else 0

theorem incl_encode :
    encodeMatrix MF hk le_rfl (inclMat hk) = domProj MF hk := by
  rw [encode_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single (j.castLE hk)]
  · simp [cell, inclMat]
    rfl
  · intro i _ hi
    simp [cell, inclMat, Ne.symm hi]
  · simp

theorem decodeMatrix (x : MF.MN) (hl : domProj MF hm * x = x)
    (hr' : x * domProj MF hk = x) :
    ∃ D : Fin m → Fin k → M, encodeMatrix MF hm hk D = x := by
  obtain ⟨A,ha⟩ := MF.decomp x
  change x = encodeMatrix MF le_rfl le_rfl A at ha
  refine ⟨mmul (mmul (inclMat hm) A) (adj (inclMat hk)), ?_⟩
  rw [← encodeMatrix_mul MF hm le_rfl hk, ← encodeMatrix_mul MF hm le_rfl le_rfl,
    ← encodeMatrix_star, incl_encode, incl_encode, (domProj_proj MF hk).sa, ← ha, hl, hr']

def mask (S : Finset (Fin k)) (i j : Fin k) : M := if i ∈ S ∧ i = j then 1 else 0

theorem encode_mask (S : Finset (Fin k)) :
    encodeMatrix MF hk hk (mask S) = coordProj MF hk S := by
  rw [encode_eq]
  change _ = ∑ i ∈ S, MF.e (i.castLE hk) (i.castLE hk)
  conv_rhs => rw [← Finset.filter_mem_eq_inter (s := Finset.univ) (t := S) |>.trans
    (Finset.univ_inter S), Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · by_cases hi : i ∈ S <;> simp [cell, mask, hi]
  · intro j _ hj
    simp [cell, mask, Ne.symm hj]
  · simp

/-- A common kernel of the rows of D and a coordinate mask. -/
def joint (D : Fin m → Fin k → M) (S : Finset (Fin k)) (u : MF.MN) :=
  Piece u (domProj MF hk) ∧ encodeMatrix MF hm hk D * u = 0 ∧ coordProj MF hk S * u = 0

theorem vert_joint (D : Fin m → Fin k → M) (S : Finset (Fin k)) :
    joint MF hm hk D S (vertProj MF hm hk D S) ∧
    ∀ u, joint MF hm hk D S u → Piece u (vertProj MF hm hk D S) := by
  obtain ⟨hp,hz,hu⟩ := kerProj_spec MF hm hk D
  obtain ⟨hq,hy,hv⟩ := vertProj_spec MF hm hk D S
  refine ⟨⟨hq.trans hp, ?_, hy⟩, fun u h => hv _ (hu _ h.1 h.2.1) h.2.2⟩
  calc
    _ = encodeMatrix MF hm hk D * (kerProj MF hm hk D * vertProj MF hm hk D S) :=
        by rw [hq.left]
    _ = 0 := by rw [← mul_assoc, hz, zero_mul]

theorem joint_iff (D : Fin m → Fin k → M) (S : Finset (Fin k)) (B : Fin k → Fin k → M) :
    joint MF hm hk D S (encodeMatrix MF hk hk B) ↔
      mmul B B = B ∧ adj B = B ∧ mmul D B = 0 ∧ mmul (mask S) B = 0 := by
  have hi := encode_injective MF hk hk
  constructor
  · rintro ⟨h, a,b⟩
    exact ⟨hi (by rw [← encodeMatrix_mul MF hk hk hk, h.proj.sq]),
      hi (by rw [← encodeMatrix_star, h.proj.sa]),
      encode_eq_zero MF hm hk (by rw [← encodeMatrix_mul MF hm hk hk, a]),
      encode_eq_zero MF hk hk (by rw [← encodeMatrix_mul MF hk hk hk, encode_mask, b])⟩
  · rintro ⟨h,h',a,b⟩
    refine ⟨⟨⟨?_, ?_⟩, encodeMatrix_dom _ _ _ _, dom_encodeMatrix _ _ _ _⟩, ?_, ?_⟩
    · rw [encodeMatrix_mul, h]
    · rw [encodeMatrix_star, h']
    · rw [encodeMatrix_mul, a, encodeMatrix_zero]
    · rw [← encode_mask, encodeMatrix_mul, b, encodeMatrix_zero]

variable {N' : ℕ} {hN' : 0 < N'} (MF' : MatrixFactorData F N' hN')
   (hm' : m ≤ N') (hk' : k ≤ N')

theorem vert_tr_le (D : Fin m → Fin k → M) (S : Finset (Fin k)) :
    (N : ℝ) * MF.FN.tr (vertProj MF hm hk D S) ≤
    (N' : ℝ) * MF'.FN.tr (vertProj MF' hm' hk' D S) := by
  have h := (vert_joint MF hm hk D S).1
  obtain ⟨B,hB⟩ := decodeMatrix MF hk hk _ h.1.left h.1.right
  rw [← hB] at h ⊢
  have ht := (joint_iff MF' hm' hk' D S B).mpr ((joint_iff MF hm hk D S B).mp h)
  rw [tr_encode, ← tr_encode MF' hk' B]
  exact mul_le_mul_of_nonneg_left
    (MF'.FN.piece_trace ((vert_joint MF' hm' hk' D S).2 _ ht)
      (vertProj_spec MF' hm' hk' D S).1.proj) (Nat.cast_nonneg _)

theorem vert_independent (D : Fin m → Fin k → M) (S : Finset (Fin k)) :
    (N : ℝ) * MF.FN.rk (vertProj MF hm hk D S) =
    (N' : ℝ) * MF'.FN.rk (vertProj MF' hm' hk' D S) := by
  rw [MF.FN.rk_proj (vertProj_spec MF hm hk D S).1.proj,
    MF'.FN.rk_proj (vertProj_spec MF' hm' hk' D S).1.proj]
  exact le_antisymm (vert_tr_le MF hm hk MF' hm' hk' D S) (vert_tr_le MF' hm' hk' MF hm hk D S)

theorem matrixKerDim_independent (D : Fin m → Fin k → M) :
    matrixKerDim MF hm hk D = matrixKerDim MF' hm' hk' D := by
  have h := vert_independent MF hm hk MF' hm' hk' D ∅
  have e := matrixProjKerDim_add_vert MF hm hk D ∅
  have e' := matrixProjKerDim_add_vert MF' hm' hk' D ∅
  have z := MF.FN.rk_proj (p := 0) ⟨zero_mul _, star_zero _⟩
  have z' := MF'.FN.rk_proj (p := 0) ⟨zero_mul _, star_zero _⟩
  rw [← e, ← e', h]
  simp [matrixProjKerDim, coordProj, z, z']

theorem matrixProjKerDim_independent (D : Fin m → Fin k → M) (S : Finset (Fin k)) :
    matrixProjKerDim MF hm hk D S = matrixProjKerDim MF' hm' hk' D S := by
  have h := matrixProjKerDim_add_vert MF hm hk D S
  rw [vert_independent MF hm hk MF' hm' hk', matrixKerDim_independent MF hm hk MF' hm' hk'] at h
  exact add_right_cancel (h.trans (matrixProjKerDim_add_vert MF' hm' hk' D S).symm)

end StarPoly
end Compression.LowerFive
