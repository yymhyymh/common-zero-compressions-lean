import LowerFive.GNS
import Mathlib.Tactic.Group

/-! Finite stabilizers give a coarse embedding. The multiplicity space
is indexed by double cosets and each fibre is counted exactly once. -/
noncomputable section
namespace Compression.LowerFive.DoubleCoset
open Library MulOpposite
open scoped InnerProductSpace
universe u
variable {Γ : Type u} [Group Γ] (H : Subgroup Γ)

abbrev Outside := {x : Γ // x ∉ H}

def mv (l r : H) (x : Outside H) : Outside H :=
  ⟨l.val * x.val * r.val, fun h => x.property (by
    have hm := H.mul_mem (H.mul_mem (H.inv_mem l.property) h) (H.inv_mem r.property)
    simpa [mul_assoc] using hm)⟩

theorem mv_comp (a b c d : H) (x : Outside H) :
    mv H a b (mv H c d x) = mv H (a*c) (d*b) x := by
  apply Subtype.ext
  simp [mv,mul_assoc]

def cosetRel : Setoid (Outside H) where
  r x y := ∃ a b : H, mv H a b x = y
  iseqv := by
    constructor
    · exact fun x => ⟨1,1,Subtype.ext (by simp [mv])⟩
    · rintro x _ ⟨a,b,rfl⟩
      exact ⟨a⁻¹,b⁻¹,by rw [mv_comp]; apply Subtype.ext; simp [mv]⟩
    · rintro x _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
      exact ⟨c*a,b*d,(mv_comp H c d a b x).symm⟩

abbrev Cosets := Quotient (cosetRel H)
def coset (x : Outside H) : Cosets H := Quotient.mk _ x

theorem coset_mv (l r : H) (x : Outside H) : coset H (mv H l r x) = coset H x :=
  (Quotient.sound (s := cosetRel H) (show (cosetRel H).r x (mv H l r x) from ⟨l,r,rfl⟩)).symm

abbrev Fiber (x : Outside H) := {p : H × H // mv H p.1 p.2 (coset H x).out = x}

instance inhabitedFiber (x : Outside H) : Nonempty (Fiber H x) := by
  have he := Quotient.out_eq (coset H x)
  obtain ⟨a,b,h⟩ := Quotient.exact he
  exact ⟨⟨(a,b),h⟩⟩

def Small : Prop := ∀ x : Outside H, {y : Γ | y ∈ H ∧ x.val⁻¹ * y * x.val ∈ H}.Finite

theorem finiteFiber (hs : Small H) (x : Outside H) : Finite (Fiber H x) := by
  let y := (coset H x).out
  let p := Classical.choice (inhabitedFiber H x)
  let S := {a : Γ | a ∈ H ∧ y.val⁻¹ * a * y.val ∈ H}
  have hr (q : Fiber H x) : (p.val.1.val)⁻¹ * q.val.1.val ∈ S := by
    refine ⟨H.mul_mem (H.inv_mem p.val.1.property) q.val.1.property, ?_⟩
    have h : q.val.1.val * y.val * q.val.2.val = p.val.1.val * y.val * p.val.2.val :=
      congrArg Subtype.val (q.property.trans p.property.symm)
    have eq : y.val⁻¹ * (p.val.1.val⁻¹ * q.val.1.val) * y.val =
        p.val.2.val * q.val.2.val⁻¹ := by
      have he := congrArg (fun w => y.val⁻¹ * p.val.1.val⁻¹ * w * q.val.2.val⁻¹) h
      dsimp only at he
      group at he ⊢
      exact he
    rw [eq]
    exact H.mul_mem p.val.2.property (H.inv_mem q.val.2.property)
  letI : Finite S := Set.finite_coe_iff.mpr (hs y)
  apply Finite.of_injective (fun q : Fiber H x => (⟨_,hr q⟩ : S))
  intro q q' h
  have hl : q.val.1.val = q'.val.1.val := mul_left_cancel (congrArg Subtype.val h)
  have he : q.val.1.val * y.val * q.val.2.val = q'.val.1.val * y.val * q'.val.2.val :=
    congrArg Subtype.val (q.property.trans q'.property.symm)
  rw [hl] at he
  exact Subtype.ext (Prod.ext (Subtype.ext hl) (Subtype.ext (mul_left_cancel he)))

def transport (a b : H) (x : Outside H) : Fiber H x ≃ Fiber H (mv H a b x) where
  toFun p := ⟨(a*p.val.1, p.val.2*b), by
    rw [coset_mv,← mv_comp,p.property]⟩
  invFun q := ⟨(a⁻¹*q.val.1,q.val.2*b⁻¹), by
    have h := q.property
    simp only [coset_mv] at h
    rw [← mv_comp,h,mv_comp]
    apply Subtype.ext
    simp [mv]⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv q := by apply Subtype.ext; simp

variable (V : GroupVNAData Γ) (T : TensorOpData V.F)

def delta (g : Γ) := ι V.F (V.rep g)

theorem delta_inner [DecidableEq Γ] (x y : Γ) :
    ⟪delta V x, delta V y⟫_ℂ = if x = y then 1 else 0 := by
  rw [delta,delta,inner_ι,← V.rep_inv,← map_mul]
  split
  · subst y; rw [inv_mul_cancel]; exact V.tau_lam_one
  · exact V.tau_lam_ne _ (by rwa [Ne, inv_mul_eq_one])

theorem delta_on : Orthonormal ℂ (delta V) := by
  classical
  exact orthonormal_iff_ite.mpr (delta_inner V)

/-- Bounded elements of the closed subgroup span. -/
def algebra : Set V.M :=
  {a | ι V.F a ∈ (Submodule.span ℂ (Set.range (fun h : H => delta V h.val))).topologicalClosure}

theorem mem_algebra (a : H) : V.rep a.val ∈ algebra H V :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_range_self a))

abbrev Target := lp (fun _ : Cosets H => ↥(coarseSpace T (algebra H V))) 2

def pair (p : H × H) : ↥(coarseSpace T (algebra H V)) :=
  ⟨ι T.FA (T.L (V.rep p.1.val) * T.R (op (V.rep p.2.val))),
   Submodule.le_topologicalClosure _ (Submodule.subset_span
     ⟨_,mem_algebra H V p.1,_,mem_algebra H V p.2,rfl⟩)⟩

def basisVec (x : Outside H) (p : Fiber H x) : Target H V T := by
  classical
  exact lp.single 2 (coset H x) (pair H V T p.val)

theorem pair_inner [DecidableEq (H × H)] (p q : H × H) :
    ⟪pair H V T p, pair H V T q⟫_ℂ = if p = q then 1 else 0 := by
  classical
  change ⟪ι T.FA _, ι T.FA _⟫_ℂ = _
  rw [coarse_inner]
  change ⟪delta V _, delta V _⟫_ℂ * ⟪delta V _, delta V _⟫_ℂ = _
  rw [delta_inner,delta_inner]
  by_cases h1 : p.1.val = q.1.val
  · by_cases h2 : p.2.val = q.2.val
    · have he := Prod.ext (Subtype.ext h1) (Subtype.ext h2)
      simp [he]
    have he : p ≠ q := fun e => h2 (by rw [e])
    simp [he,h2]
  have he : p ≠ q := fun e => h1 (by rw [e])
  simp [he,h1]

theorem basis_on (x : Outside H) : Orthonormal ℂ (basisVec H V T x) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  rw [basisVec,basisVec,lp.inner_single_left,lp.single_apply,Pi.single_eq_same,pair_inner]
  simp only [Subtype.val_inj]

theorem basis_cross {x y : Outside H} (hne : x ≠ y) (p : Fiber H x) (q : Fiber H y) :
    ⟪basisVec H V T x p, basisVec H V T y q⟫_ℂ = 0 := by
  classical
  rw [basisVec,basisVec,lp.inner_single_left,lp.single_apply]
  by_cases h : coset H x = coset H y
  · have he : p.val ≠ q.val := by
      intro e
      apply hne
      exact p.property.symm.trans (by rw [e,h,q.property])
    have ha : ∀ z : ↥(coarseSpace T (algebra H V)),
        (@Pi.single (Cosets H) (fun _ => ↥(coarseSpace T (algebra H V))) _ _ (coset H y) z)
        (coset H x) = z := by intro z; rw [h,Pi.single_eq_same]
    rw [ha,pair_inner,if_neg he]
  rw [Pi.single_eq_of_ne h,inner_zero_right]

variable (hs : Small H)

def normSum (x : Outside H) [Fintype (Fiber H x)] : Target H V T :=
  ((Real.sqrt (Fintype.card (Fiber H x)) : ℂ)⁻¹) • ∑ p, basisVec H V T x p

def imageVec (hs : Small H) (x : Outside H) : Target H V T := by
  letI := finiteFiber H hs x
  letI := Fintype.ofFinite (Fiber H x)
  exact normSum H V T x

theorem imageVec_eq (x : Outside H) [Fintype (Fiber H x)] :
    imageVec H V T hs x = normSum H V T x := by
  unfold imageVec
  congr 1
  exact Subsingleton.elim _ _

theorem image_on : Orthonormal ℂ (imageVec H V T hs) := by
  classical
  apply orthonormal_iff_ite.mpr
  intro x y
  split
  · subst y
    letI := finiteFiber H hs x
    letI := Fintype.ofFinite (Fiber H x)
    have hp : 0 < (Fintype.card (Fiber H x) : ℝ) := by exact_mod_cast Fintype.card_pos
    have he := orthonormal_iff_ite.mp (basis_on H V T x)
    rw [imageVec_eq, normSum, inner_smul_left,inner_smul_right,sum_inner]
    simp only [inner_sum,he,Finset.sum_ite_eq,Finset.mem_univ,if_true,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,map_inv,Complex.conj_ofReal]
    rw [map_inv₀,Complex.conj_ofReal,← mul_assoc, ← mul_inv, ← sq, ← Complex.ofReal_pow, Real.sq_sqrt hp.le,
      Complex.ofReal_natCast, inv_mul_cancel₀ (by exact_mod_cast hp.ne')]
  · rename_i h
    letI := finiteFiber H hs x
    letI := finiteFiber H hs y
    letI := Fintype.ofFinite (Fiber H x)
    letI := Fintype.ofFinite (Fiber H y)
    rw [imageVec_eq, imageVec_eq, normSum,normSum,inner_smul_left,inner_smul_right,sum_inner]
    simp only [inner_sum,basis_cross H V T h,Finset.sum_const_zero,mul_zero]

def atCoset (j : Cosets H) : Target H V T →L[ℂ] L2 T.FA :=
  LinearMap.mkContinuous
    { toFun := fun ξ => (ξ j).val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (by
        intro ξ
        rw [one_mul]
        exact lp.norm_apply_le_norm (by norm_num : (2:ENNReal) ≠ 0) ξ j)

theorem coord_vec (x : Outside H) (p : Fiber H x) (j : Cosets H) [Decidable (j = coset H x)] :
    atCoset H V T j (basisVec H V T x p) =
      if j = coset H x then (pair H V T p.val).val else 0 := by
  classical
  change ((basisVec H V T x p) j).val = _
  rw [basisVec,lp.single_apply]
  split
  · subst j; rw [Pi.single_eq_same]
  · rename_i hn; rw [Pi.single_eq_of_ne hn]; rfl

set_option maxHeartbeats 800000 in
theorem image_mv (a b : H) (x : Outside H) (j : Cosets H) :
    atCoset H V T j (imageVec H V T hs (mv H a b x)) =
      L_op T.FA (T.L (V.rep a.val) * T.R (op (V.rep b.val)))
        (atCoset H V T j (imageVec H V T hs x)) := by
  classical
  letI := finiteFiber H hs x
  letI := finiteFiber H hs (mv H a b x)
  letI := Fintype.ofFinite (Fiber H x)
  letI := Fintype.ofFinite (Fiber H (mv H a b x))
  let e := transport H a b x
  rw [imageVec_eq H V T hs (mv H a b x),imageVec_eq H V T hs x,normSum,normSum]
  rw [← Fintype.card_congr e,
    map_smul,map_smul,map_smul,map_sum,map_sum,map_sum,← Equiv.sum_comp e]
  congr 1
  apply Finset.sum_congr rfl
  intro p _
  rw [coord_vec,coord_vec]
  by_cases h : j = coset H x
  · rw [if_pos (h.trans (coset_mv H a b x).symm),if_pos h]
    change ι T.FA (T.L (V.rep (a.val * p.val.1.val)) * T.R (op (V.rep (p.val.2.val*b.val)))) =
      L_op T.FA _ (ι T.FA _)
    rw [L_op_ι,map_mul V.rep,map_mul V.rep,map_mul T.L,T.R_mul]
    simp only [mul_assoc]
    rw [← mul_assoc (T.R _),← T.comm,mul_assoc]
  · rw [if_neg (fun h' => h (h'.trans (coset_mv H a b x))),if_neg h,map_zero]

abbrev K := perp V.F (algebra H V)

theorem delta_out_mem (x : Outside H) : delta V x.val ∈ K H V := by
  classical
  apply mem_perp
  intro a ha
  have he : ⟪ι V.F a, delta V x.val⟫_ℂ = 0 := by
    let S := Submodule.span ℂ (Set.range (fun h : H => delta V h.val))
    have hm : ι V.F a ∈ closure (S : Set (L2 V.F)) := ha
    refine closure_minimal (s := (S : Set (L2 V.F)))
      (t := {w | ⟪w, delta V x.val⟫_ℂ = 0}) ?_
      (isClosed_eq (by fun_prop) continuous_const) hm
    intro w hw
    refine Submodule.span_induction (p := fun z _ => ⟪z, delta V x.val⟫_ℂ = 0)
      ?_ (inner_zero_left _) ?_ ?_ hw
    · rintro _ ⟨h,rfl⟩
      rw [delta_inner,if_neg (show h.val ≠ x.val from fun e => x.property (e ▸ h.property))]
    · intro z v _ _ h g
      rw [inner_add_left,h,g,add_zero]
    · intro c z _ h
      rw [inner_smul_left,h,mul_zero]
  rw [delta, inner_ι] at he
  exact he

def outsideVec (x : Outside H) : K H V := ⟨delta V x.val,delta_out_mem H V x⟩

theorem outside_on : Orthonormal ℂ (outsideVec H V) := by
  classical
  rw [orthonormal_iff_ite]
  intro x y
  change ⟪delta V x.val,delta V y.val⟫_ℂ = _
  rw [delta_inner]
  simp only [Subtype.val_inj]

theorem delta_total (ξ : L2 V.F) (h : ∀ g, ⟪delta V g, ξ⟫_ℂ = 0) : ξ = 0 := by
  have he : ∀ v : L2 V.F, ⟪v,ξ⟫_ℂ = 0 := by
    intro v
    refine (dense_ι V.F).induction_on v (isClosed_eq (by fun_prop) continuous_const) ?_
    intro a
    let S := {w : L2 V.F | ⟪w,ξ⟫_ℂ = 0}
    have hs : IsClosed S := isClosed_eq (by fun_prop) continuous_const
    change ι V.F a ∈ S
    rw [← hs.closure_eq,Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨s,c,hc⟩ := V.dense a ε hε
    refine ⟨ι V.F (∑ g ∈ s, c g • V.rep g),?_,?_⟩
    · change ⟪ι V.F _,ξ⟫_ℂ = 0
      unfold delta at h
      simp only [map_sum,map_smul,sum_inner,inner_smul_left,h,mul_zero,
        Finset.sum_const_zero]
    · rw [dist_eq_norm, ← map_sub,norm_ι]
      exact hc
  exact inner_self_eq_zero.mp (he ξ)

theorem out_span : (Submodule.span ℂ (Set.range (outsideVec H V)))ᗮ = ⊥ := by
  apply eq_bot_iff.mpr
  intro ξ hξ
  change ξ = 0
  apply Subtype.ext
  apply delta_total V
  intro g
  by_cases hg : g ∈ H
  · exact (Submodule.mem_orthogonal _ _).mp ξ.property (delta V g)
      (Submodule.subset_span ⟨V.rep g,mem_algebra H V ⟨g,hg⟩,rfl⟩)
  · exact (Submodule.mem_orthogonal _ _).mp hξ (outsideVec H V ⟨g,hg⟩)
      (Submodule.subset_span (Set.mem_range_self _))

instance completeK : CompleteSpace (K H V) :=
  (Submodule.isClosed_orthogonal _).completeSpace_coe

instance completeCoarse : CompleteSpace ↥(coarseSpace T (algebra H V)) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

def outsideBasis : HilbertBasis (Outside H) ℂ (K H V) :=
  HilbertBasis.mkOfOrthogonalEqBot (outside_on H V) (out_span H V)

def embed (hs : Small H) : K H V →ₗᵢ[ℂ] Target H V T :=
  ((image_on H V T hs).orthogonalFamily.linearIsometry).comp
    (outsideBasis H V).repr.toLinearIsometry

theorem on_single {ι E : Type*} [DecidableEq ι] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] {v : ι → E} (hv : Orthonormal ℂ v) (i : ι) :
    hv.orthogonalFamily.linearIsometry (lp.single 2 i 1) = v i := by
  rw [_root_.OrthogonalFamily.linearIsometry_apply_single,
    LinearIsometry.toSpanSingleton_apply,one_smul]

theorem embed_delta (x : Outside H) :
    embed H V T hs (outsideVec H V x) = imageVec H V T hs x := by
  classical
  have h : ⇑(outsideBasis H V) = outsideVec H V :=
    HilbertBasis.coe_mkOfOrthogonalEqBot _ _
  change (image_on H V T hs).orthogonalFamily.linearIsometry
    ((outsideBasis H V).repr (outsideVec H V x)) = _
  rw [← h,HilbertBasis.repr_self]
  exact on_single (image_on H V T hs) x

end Compression.LowerFive.DoubleCoset
