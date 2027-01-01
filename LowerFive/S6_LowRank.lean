import LowerFive.S6_Hilbert

/-! Low-rank operator nets. Using orthonormal coordinates on the image
absorbs the singular values into the second factor. At rank k the two
rectangular factors have total real dimension 4nk. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm
open Module

abbrev Rect (m n : ℕ) := Vec n →L[ℂ] Vec m

theorem rect_dim (m n : ℕ) : finrank ℝ (Rect m n) = 2*m*n := by
  let e : Rect m n ≃ₗ[ℝ] (Vec n →ₗ[ℂ] Vec m) :=
    LinearEquiv.ofBijective (ContinuousLinearMap.coeLM ℝ)
      ⟨fun _ _ h => ContinuousLinearMap.ext fun x =>
        congrArg (fun f : Vec n →ₗ[ℂ] Vec m => f x) h,
       fun f => ⟨f.toContinuousLinearMap,rfl⟩⟩
  rw [e.finrank_eq,finrank_linearMap]
  unfold Vec
  rw [erk,finrank_euclideanSpace,Fintype.card_fin,Fintype.card_fin]
  ring

theorem rank_factors (A : Mat n) :
    ∃ (B : Rect n A.rank) (D : Rect A.rank n),
      ‖B‖ ≤ 1 ∧ ‖D‖ ≤ ‖A‖ ∧ applyMat A = B.comp D := by
  let f := Matrix.toEuclideanLin A
  have h : A.rank = finrank ℂ (LinearMap.range f) := by
    unfold f
    rw [Matrix.toEuclideanLin_eq_toLin]
    exact Matrix.rank_eq_finrank_range_toLin _ _ _
  rw [h]
  let V := LinearMap.range f
  let e := (stdOrthonormalBasis ℂ V).repr
  let B := V.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let D := e.toContinuousLinearEquiv.toContinuousLinearMap.comp
    f.rangeRestrict.toContinuousLinearMap
  refine ⟨B,D,?_,?_,?_⟩
  · apply B.opNorm_le_bound zero_le_one
    intro x
    change ‖e.symm x‖ ≤ _
    rw [e.symm.norm_map,one_mul]
  · apply D.opNorm_le_bound (norm_nonneg _)
    intro x
    change ‖e (f.rangeRestrict x)‖ ≤ _
    rw [e.norm_map]
    exact (applyMat A).le_opNorm x
  · apply ContinuousLinearMap.ext
    intro x
    change f x = (e.symm (e (f.rangeRestrict x))).val
    rw [e.symm_apply_apply]
    rfl

def composeMat (B : Rect n k) (D : Rect k n) : Mat n :=
  Matrix.toEuclideanLin.symm (B.comp D).toLinearMap

theorem compose_dist (A : Mat n) (B : Rect n k) (D : Rect k n) :
    ‖A - composeMat B D‖ = ‖applyMat A - B.comp D‖ := by
  change ‖(Matrix.toEuclideanLin (A - composeMat B D)).toContinuousLinearMap‖ = _
  rw [map_sub,composeMat,LinearEquiv.apply_symm_apply]
  rfl

theorem rect_finite (m n : ℕ) : FiniteDimensional ℝ (Rect m n) := by
  let e : Rect m n →ₗ[ℂ] (Vec n →ₗ[ℂ] Vec m) := ContinuousLinearMap.coeLM ℂ
  have h : Function.Injective e := fun _ _ he => ContinuousLinearMap.ext fun x =>
    congrArg (fun f : Vec n →ₗ[ℂ] Vec m => f x) he
  letI : FiniteDimensional ℂ (Rect m n) := FiniteDimensional.of_injective e h
  exact FiniteDimensional.trans ℝ ℂ _

theorem rank_stratum (n k : ℕ) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    ∃ A : Finset (Mat n), Net t {x : Mat n | x.rank = k ∧ ‖x‖ ≤ R} A ∧
      (A.card:ℝ) ≤ (1+4*R/t)^(4*n*k) := by
  classical
  letI := rect_finite n k
  letI := rect_finite k n
  obtain ⟨U,hU,hu,huc⟩ := ball_net (Rect n k) zero_le_one
    (show (0:ℝ) < t/(2*R) by positivity)
  obtain ⟨V,_,hv,hvc⟩ := ball_net (Rect k n) hR.le (half_pos ht)
  refine ⟨(U ×ˢ V).image (fun u => composeMat u.1 u.2),?_,?_⟩
  · intro x hx
    obtain ⟨hk,hx⟩ := hx
    subst k
    obtain ⟨B,D,hb,hd,he⟩ := rank_factors x
    obtain ⟨b,hb',hb''⟩ := hu B hb
    obtain ⟨d,hd',hd''⟩ := hv D (hd.trans hx)
    refine ⟨_,Finset.mem_image.mpr ⟨(b,d),Finset.mem_product.mpr ⟨hb',hd'⟩,rfl⟩,?_⟩
    rw [compose_dist,he,← sub_add_sub_cancel (B.comp D) (b.comp D) (b.comp d),
      ← ContinuousLinearMap.sub_comp,← ContinuousLinearMap.comp_sub]
    apply (norm_add_le _ _).trans
    refine (add_le_add ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hb'' (hd.trans hx) (norm_nonneg _) (by positivity)))
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hU b hb') hd'' (norm_nonneg _) zero_le_one))).trans ?_
    apply le_of_eq
    field_simp
    ring
  · apply (Nat.cast_le.mpr Finset.card_image_le).trans
    rw [Finset.card_product,Nat.cast_mul]
    rw [rect_dim,show 1+2*1/(t/(2*R)) = 1+4*R/t by field_simp; ring] at huc
    rw [rect_dim,show 1+2*R/(t/2) = 1+4*R/t by field_simp; ring] at hvc
    apply (mul_le_mul huc hvc (Nat.cast_nonneg _) (by positivity)).trans_eq
    rw [← pow_add]
    congr 1
    ring

theorem low_rank_net (n k : ℕ) {R t : ℝ} (hR : 0 < R) (ht : 0 < t) :
    ∃ A : Finset (Mat n), Net t {x : Mat n | x.rank ≤ k ∧ ‖x‖ ≤ R} A ∧
      (A.card:ℝ) ≤ (k+1:ℝ) * (1+4*R/t)^(4*n*k) := by
  classical
  choose A hnet hcard using fun l => rank_stratum n l hR ht
  refine ⟨(Finset.range (k+1)).biUnion A,?_,?_⟩
  · intro x hx
    obtain ⟨y,hy,hy'⟩ := hnet x.rank x ⟨rfl,hx.2⟩
    exact ⟨y,Finset.mem_biUnion.mpr ⟨x.rank,Finset.mem_range.mpr
      (Nat.lt_succ_of_le hx.1),hy⟩,hy'⟩
  · apply (Nat.cast_le.mpr (Finset.card_biUnion_le (s := Finset.range (k+1)) (t := A))).trans
    rw [Nat.cast_sum]
    have hh (l) (hl : l ∈ Finset.range (k+1)) : ((A l).card:ℝ) ≤ (1+4*R/t)^(4*n*k) :=
      (hcard l).trans (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity))
        (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Finset.mem_range.mp hl))))
    apply (Finset.sum_le_sum hh).trans
    simp


end Compression.LowerFive.Ch06
