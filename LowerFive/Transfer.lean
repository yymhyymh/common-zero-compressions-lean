import LowerFive.SpectralClosure

/-! Transfer across a coarse complement. For the anti-diagonal statement
the localized vector itself belongs to the smaller algebra, so the proof
does not need a bounded conditional expectation. -/
noncomputable section
namespace Compression.LowerFive
open Library Book Semicircle Diagonal SpectralClosure
open scoped InnerProductSpace
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M}
  {T : TensorOpData F} {κ : Type v} {B : Set M} {g S U y : M} {I : Set ℝ}

/-- Orthogonal projection onto the extra bimodule. -/
local instance completePerp (F : II1 M) (B : Set M) : CompleteSpace (perp F B) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

def extra (F : II1 M) (B : Set M) := (perp F B).orthogonalProjection

theorem extra_zero_iff (F : II1 M) (B : Set M) (x : M) :
    extra F B (ι F x) = 0 ↔ Cl F B x := by
  rw [extra, Submodule.orthogonalProjection_eq_zero_iff,perp,Submodule.orthogonal_orthogonal_eq_closure]
  rfl

theorem extra_map (A : L2 F →L[ℂ] L2 F) (h : ∀ ξ : perp F B, A ξ ∈ perp F B)
    (hB : ∀ b ∈ B, A (ι F b) ∈ closedSpan F B) (ξ : L2 F) :
    (extra F B (A ξ)).val = A (extra F B ξ) := by
  have he := (perp F B).sub_orthogonalProjection_mem_orthogonal ξ
  have ht : (perp F B)ᗮ = closedSpan F B := Submodule.orthogonal_orthogonal_eq_closure _
  have ha : closedSpan F B ≤ (closedSpan F B).comap A.toLinearMap := by
    apply Submodule.topologicalClosure_minimal
    · apply Submodule.span_le.mpr
      rintro _ ⟨a,ha,rfl⟩
      exact hB a ha
    exact (Submodule.isClosed_topologicalClosure _).preimage A.continuous
  rw [ht] at he
  have hz : extra F B (A (ξ - (extra F B ξ).val)) = 0 :=
    Submodule.orthogonalProjection_eq_zero_iff.mpr (ht.symm ▸ ha he)
  let v : perp F B := ⟨_,h (extra F B ξ)⟩
  rw [map_sub,map_sub,sub_eq_zero] at hz
  rw [hz]
  exact congrArg Subtype.val (Submodule.orthogonalProjection_mem_subspace_eq_self v)


/-- Test for eigenvectors only in the smaller algebra. The kernel projection
of the positive square detects any bounded eigenvector in the ambient factor. -/
theorem atomless_of_internal (F : II1 M) (hb : MultiplicativeSet B)
    (hc : ∀ z, Cl F B z → z ∈ B) (hg : Projection g) (hgb : g ∈ B)
    (hu : InCorner g U) (hs : U ∈ B) (ht : star U ∈ B)
    (ha : ∀ lam : ℂ, ∀ x ∈ B, g*x = x → U*x = lam • x → x = 0) :
    AtomlessIn g U := by
  intro lam z hz he
  let r := U - lam • g
  let d := star r * r
  have hd : star d = d := by simp [d]
  have hb1 : Cl F B r := by
    rw [show r = U - lam • g from rfl,sub_eq_add_neg]
    exact (member hs).add ((member hgb).smul _).neg
  have hb2 : Cl F B (star r) := by
    rw [show r = U - lam • g from rfl,star_sub,star_smul,hg.sa,sub_eq_add_neg]
    exact (member ht).add ((member hgb).smul _).neg
  let p := F.spectral d {0}
  have hp : p ∈ B := hc _ (spectral_cl hb hd (cl_mul hb hb2 hb1) (measurableSet_singleton 0))
  have hdp : d * p = 0 := by
    simpa only [Complex.ofReal_zero,zero_smul] using spectral_point F hd 0
  have hrp : r * p = 0 := by
    apply F.faithful
    rw [star_mul,mul_assoc,← mul_assoc (star r),hdp,mul_zero,map_zero]
    rfl
  have he' : r * g = r := by unfold r; rw [sub_mul,hu.2,smul_mul_assoc,hg.sq]
  have hz' : g*p = 0 := by
    apply ha lam _ (hb.2 _ hgb _ hp) (by rw [← mul_assoc,hg.sq])
    have h : r * (g*p) = 0 := by rw [← mul_assoc,he',hrp]
    rwa [show r = U - lam • g from rfl,sub_mul,smul_mul_assoc,← mul_assoc g g,
      hg.sq,sub_eq_zero] at h
  have hdz : d*z = z * 0 := by
    unfold d
    rw [mul_assoc,show r*z = 0 by unfold r; rw [sub_mul,smul_mul_assoc,hz,he,sub_self],
      mul_zero,mul_zero]
  have hpz : p*z = z := by
    have hv := vi d (measurableSet_singleton (0 : ℝ))
    have e : p*z = z * F.fc 0 (chi {0}) :=
      F.borel.intertwine hd (star_zero _) hdz hv (vi _ (measurableSet_singleton 0))
    simpa [F.fc_zero hv.1,chi] using e
  calc
    z = g*(p*z) := by rw [hpz,hz]
    _ = 0 := by rw [← mul_assoc,hz',zero_mul]

variable (E : CoarseEmbedding T B (perp F B) κ) (hb : MultiplicativeSet B)
include E hb

theorem extra_left {a : M} (ha : a ∈ B) (ξ : L2 F) :
    (extra F B (L_op F a ξ)).val = L_op F a (extra F B ξ) := by
  apply extra_map _ (E.left a ha)
  intro b h
  rw [L_op_ι]
  exact member (hb.2 _ ha _ h)

theorem extra_right {a : M} (ha : a ∈ B) (ξ : L2 F) :
    (extra F B (R_op F a ξ)).val = R_op F a (extra F B ξ) := by
  apply extra_map _ (E.right a ha)
  intro b h
  rw [R_op_ι]
  exact member (hb.2 _ h _ ha)

theorem coarse_localize (hc : ∀ z, Cl F B z → z ∈ B)
    (hS : star S = S) (hs : S ∈ B) {J : M} (hJ : star J = J) (hj : J ∈ B)
    (hI : MeasurableSet I) (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0)
    (h : S*y = y*J) : F.spectral S I * y ∈ B := by
  have hp := hc _ (spectral_cl hb hS (member hs) hI)
  have he : L_op F S (extra F B (ι F y)) = R_op F J (extra F B (ι F y)) := by
    rw [← extra_left E hb hs,← extra_right E hb hj,L_op_ι,R_op_ι,h]
  apply hc
  rw [← extra_zero_iff]
  apply Subtype.ext
  rw [← L_op_ι,extra_left E hb hp]
  exact coarse_window_zero E hS hJ hI ha hs hj hp _ he

omit E hb [WStarAlgebra M] in
theorem unitary_commute_star
    (h1 : U * star U = g) (h2 : star U * U = g)
    (hy : InCorner g y) (he : y*U = U*y) : star U*y = y*star U := by
  calc
    star U * y = star U * (y*g) := by rw [hy.2]
    _ = star U * (y * (U * star U)) := by rw [h1]
    _ = y * star U := by
      rw [← mul_assoc y,he,← mul_assoc,← mul_assoc,h2,hy.1]

theorem unitary_commutant (hc : ∀ z, Cl F B z → z ∈ B) (hg : Projection g)
    (hgb : g ∈ B) (hu : InCorner g U) (h1 : U * star U = g) (h2 : star U * U = g)
    (hs : U ∈ B) (ht : star U ∈ B) (ha : AtomlessIn g U)
    (hy : InCorner g y) (he : y*U = U*y) : y ∈ B := by
  let S := U + star U
  have hS : star S = S := by rw [show S = U + star U from rfl,star_add,star_star,add_comm]
  have hsb : S ∈ B := hc _ ((member hs).add (member ht))
  have hξ : L_op F g (extra F B (ι F y)) = extra F B (ι F y) := by
    rw [← extra_left E hb hgb,L_op_ι,hy.1]
  have hh : L_op F S (extra F B (ι F y)) = R_op F S (extra F B (ι F y)) := by
    rw [← extra_left E hb hsb,← extra_right E hb hsb,L_op_ι,R_op_ι]
    unfold S
    rw [add_mul,mul_add,unitary_commute_star h1 h2 hy he,he]
  exact hc _ ((extra_zero_iff _ _ _).mp (coarse_corner_zero E hg hS
    (unitary_corner_real hg hu) (real_no_atom F hg hu h1 ha) hsb hgb _ hh hξ))

/-- The smaller algebra supplies the pair theorem for bounded elements
in it. The same conclusion then holds in the ambient corner. -/
theorem pair_commutant_transfer (hc : ∀ z, Cl F B z → z ∈ B) (hg : Projection g)
    (hgb : g ∈ B) (hu : InCorner g U) (h1 : U * star U = g) (h2 : star U * U = g)
    (hs : U ∈ B) (ht : star U ∈ B) (ha : AtomlessIn g U)
    (C : Set M)
    (base : ∀ z ∈ B, InCorner g z → z * U = U * z → InL2Closure F C z)
    (hy : InCorner g y) (he : y * U = U * y) : InL2Closure F C y :=
  base y (unitary_commutant E hb hc hg hgb hu h1 h2 hs ht ha hy he) hy he

theorem antidiag_transfer (hc : ∀ z, Cl F B z → z ∈ B) (C : StarSubalgebra ℂ M)
    (hCB : (C : Set M) ⊆ B) (hS : star S = S) (hs : InL2Closure F (C : Set M) S)
    (hI : IsOpen I) (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0)
    (hg : InCorner g S)
    (base : ∀ z ∈ B, InCorner g z → L2OrthogonalTo F (C : Set M) z →
      S*z = -z*S → F.spectral S I * z = 0)
    (hy : InCorner g y) (ho : L2OrthogonalTo F (C : Set M) y)
    (he : S*y = -y*S) : F.spectral S I * y = 0 := by
  let p := F.spectral S I
  have hh := (cl_iff_inL2Closure F C S).mpr hs
  have hsub (x : M) (hx : Cl F (C : Set M) x) : x ∈ B :=
    hc _ (hx.bind fun _ h => member (hCB h))
  have hp : Projection p := F.spectral_proj hS hI.measurableSet
  have hpc : Cl F (C : Set M) p := spectral_cl (star_multiplicative C) hS hh hI.measurableSet
  have hz : p*y ∈ B := coarse_localize E hb hc hS (hsub _ hh)
    (show star (-S) = -S by rw [star_neg,hS]) (hsub _ hh.neg) hI.measurableSet ha
    (by rw [he,neg_mul,mul_neg])
  have hpg : p*g = g*p :=
    F.fc_commute hS (hg.2.trans hg.1.symm) (vi _ hI.measurableSet)
  have hps : p*S = S*p := F.fc_commute hS rfl (vi _ hI.measurableSet)
  have hz1 : InCorner g (p*y) :=
    ⟨by rw [← mul_assoc,← hpg,mul_assoc,hy.1],by rw [mul_assoc,hy.2]⟩
  have hz2 : L2OrthogonalTo F (C : Set M) (p*y) := by
    intro x hx
    have ht : Cl F (C : Set M) (p*x) := cl_mul (star_multiplicative C) hpc (member hx)
    have horth := mem_perp ho
    have hmem : ι F (p*x) ∈ (perp F (C : Set M))ᗮ := by
      rw [perp,Submodule.orthogonal_orthogonal_eq_closure]
      exact ht
    have hev := (Submodule.mem_orthogonal' _ _).mp hmem _ horth
    rwa [inner_ι,star_mul,hp.sa,mul_assoc] at hev
  have hz3 : S*(p*y) = -(p*y)*S := by
    rw [← mul_assoc, ← hps, mul_assoc,he,← mul_assoc, mul_neg]
  have he' := base _ hz hz1 hz2 hz3
  change p * (p*y) = 0 at he'
  rwa [← mul_assoc,hp.sq] at he'

theorem coarse_antidiag_in_algebra (hc : ∀ z, Cl F B z → z ∈ B)
    (hS : star S = S) (hs : S ∈ B) (hI : IsOpen I)
    (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0) (ho : L2OrthogonalTo F B y)
    (he : S*y = -y*S) : F.spectral S I * y = 0 :=
  coarse_antidiag_zero E hS hI ha hs (hc _ (member hs).neg)
    (hc _ (spectral_cl hb hS (member hs) hI.measurableSet)) ho he

end Compression.LowerFive
