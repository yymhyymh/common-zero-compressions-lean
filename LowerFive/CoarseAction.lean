import LowerFive.TensorLegs
import LowerFive.DoubleCoset

/-! Extension of the double coset isometry to both actions of the
bounded part of the closed subgroup span. -/
noncomputable section
namespace Compression.LowerFive.DoubleCoset
open Library MulOpposite
open scoped InnerProductSpace
universe u
variable {Γ : Type u} [Group Γ] (H : Subgroup Γ)
variable (V : GroupVNAData Γ) (T : TensorOpData V.F) (hs : Small H)
set_option synthInstance.maxHeartbeats 80000
set_option maxHeartbeats 600000

theorem coord_bounded (j : Cosets H) (x : Outside H) :
    ∃ b, ι T.FA b = atCoset H V T j (imageVec H V T hs x) := by
  classical
  letI := finiteFiber H hs x
  letI := Fintype.ofFinite (Fiber H x)
  change atCoset H V T j _ ∈ LinearMap.range (ι T.FA)
  rw [imageVec_eq,normSum,map_smul,map_sum]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro p _
  rw [coord_vec]
  split
  · exact ⟨_, rfl⟩
  · exact Submodule.zero_mem _

section Span
variable {E D Y : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup D] [NormedSpace ℂ D]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

theorem graph_span {ι : Type*} (v : ι → E) (K : Submodule ℂ D)
    (hK : IsClosed (K : Set D)) (e : D →L[ℂ] Y)
    (A : E →L[ℂ] D) (B : E →L[ℂ] Y)
    (h : ∀ i, A (v i) ∈ K ∧ e (A (v i)) = B (v i)) {ξ : E}
    (hξ : ξ ∈ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    A ξ ∈ K ∧ e (A ξ) = B ξ := by
  let U : Submodule ℂ E :=
    { carrier := {x | A x ∈ K ∧ e (A x) = B x}
      zero_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_setOf_eq,map_add,hx.2,hy.2]
        exact ⟨K.add_mem hx.1 hy.1,trivial⟩
      smul_mem' := by
        intro c x hx
        simp only [Set.mem_setOf_eq,map_smul,hx.2]
        exact ⟨K.smul_mem c hx.1,trivial⟩ }
  have hu : IsClosed (U : Set E) :=
    (hK.preimage A.continuous).inter (isClosed_eq (e.continuous.comp A.continuous) B.continuous)
  exact (Submodule.span ℂ (Set.range v)).topologicalClosure_minimal
    (Submodule.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact h i)) hu hξ

end Span

def compCoord (hs : Small H) (j : Cosets H) : L2 V.F →L[ℂ] L2 T.FA :=
  (atCoset H V T j).comp ((embed H V T hs).toContinuousLinearMap.comp
    (K H V).orthogonalProjection)

theorem compCoord_mem (j : Cosets H) (ξ : K H V) :
    compCoord H V T hs j ξ = atCoset H V T j (embed H V T hs ξ) := by
  rw [compCoord,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,
    Submodule.orthogonalProjection_mem_subspace_eq_self]
  rfl

theorem compCoord_delta (j : Cosets H) (x : Outside H) :
    compCoord H V T hs j (delta V x.val) = atCoset H V T j (imageVec H V T hs x) := by
  rw [← embed_delta H V T hs x]
  exact compCoord_mem H V T hs j (outsideVec H V x)

theorem action_unit (l r : H) (x : Outside H) (j : Cosets H) :
    ι V.F (V.rep l.val * V.rep x.val * V.rep r.val) ∈ K H V ∧
    compCoord H V T hs j (ι V.F (V.rep l.val * V.rep x.val * V.rep r.val)) =
      L_op T.FA (T.L (V.rep l.val) * T.R (op (V.rep r.val)))
        (atCoset H V T j (imageVec H V T hs x)) := by
  rw [← map_mul,← map_mul]
  exact ⟨delta_out_mem H V (mv H l r x),
    (compCoord_delta H V T hs j (mv H l r x)).trans (image_mv H V T hs l r x j)⟩

theorem left_delta (a : V.M) (ha : a ∈ algebra H V) (x : Outside H) (j : Cosets H) :
    L_op V.F a (delta V x.val) ∈ K H V ∧
    compCoord H V T hs j (L_op V.F a (delta V x.val)) =
      L_op T.FA (T.L a) (atCoset H V T j (imageVec H V T hs x)) := by
  obtain ⟨e,he⟩ := T.tensor_left
  obtain ⟨b,hb⟩ := coord_bounded H V T hs j x
  have ht (l : H) :
      R_op V.F (V.rep x.val) (delta V l.val) ∈ K H V ∧
      compCoord H V T hs j (R_op V.F (V.rep x.val) (delta V l.val)) =
        (R_op T.FA b).comp e (delta V l.val) := by
    rw [delta, R_op_ι,ContinuousLinearMap.comp_apply, he, R_op_ι,← L_op_ι T.FA,hb]
    simpa only [Subgroup.coe_one,map_one,mul_one,op_one] using action_unit H V T hs l 1 x j
  have hm := graph_span _ (K H V) (Submodule.isClosed_orthogonal _)
    (compCoord H V T hs j) (R_op V.F (V.rep x.val)) ((R_op T.FA b).comp e) ht
    (ξ := ι V.F a) ha
  rw [R_op_ι,ContinuousLinearMap.comp_apply,he,R_op_ι,← L_op_ι T.FA,hb] at hm
  rw [delta,L_op_ι]
  exact hm

theorem right_delta (a : V.M) (ha : a ∈ algebra H V) (x : Outside H) (j : Cosets H) :
    R_op V.F a (delta V x.val) ∈ K H V ∧
    compCoord H V T hs j (R_op V.F a (delta V x.val)) =
      L_op T.FA (T.R (op a)) (atCoset H V T j (imageVec H V T hs x)) := by
  obtain ⟨e,he⟩ := T.tensor_right
  obtain ⟨b,hb⟩ := coord_bounded H V T hs j x
  have ht (r : H) :
      L_op V.F (V.rep x.val) (delta V r.val) ∈ K H V ∧
      compCoord H V T hs j (L_op V.F (V.rep x.val) (delta V r.val)) =
        (R_op T.FA b).comp e (delta V r.val) := by
    rw [delta, L_op_ι,ContinuousLinearMap.comp_apply, he, R_op_ι,← L_op_ι T.FA,hb]
    simpa only [Subgroup.coe_one,map_one,one_mul] using action_unit H V T hs 1 r x j
  have hm := graph_span _ (K H V) (Submodule.isClosed_orthogonal _)
    (compCoord H V T hs j) (L_op V.F (V.rep x.val)) ((R_op T.FA b).comp e) ht
    (ξ := ι V.F a) ha
  rw [L_op_ι,ContinuousLinearMap.comp_apply,he,R_op_ι,← L_op_ι T.FA,hb] at hm
  rw [delta,R_op_ι]
  exact hm

theorem whole_action (A : L2 V.F →L[ℂ] L2 V.F) (D : L2 T.FA →L[ℂ] L2 T.FA)
    (h : ∀ x : Outside H, ∀ j : Cosets H, A (delta V x.val) ∈ K H V ∧
      compCoord H V T hs j (A (delta V x.val)) =
        D (atCoset H V T j (imageVec H V T hs x))) (ξ : K H V) (j : Cosets H) :
    A ξ ∈ K H V ∧ compCoord H V T hs j (A ξ) = D (atCoset H V T j (embed H V T hs ξ)) := by
  have hξ : ξ ∈ (Submodule.span ℂ (Set.range (outsideVec H V))).topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, out_span, Submodule.bot_orthogonal_eq_top]
    exact Submodule.mem_top
  apply graph_span (outsideVec H V) (K H V) (Submodule.isClosed_orthogonal _)
    (compCoord H V T hs j) (A.comp (K H V).subtypeL)
    (D.comp ((atCoset H V T j).comp (embed H V T hs).toContinuousLinearMap)) _ hξ
  intro x
  change A (delta V x.val) ∈ K H V ∧ _ = D (atCoset H V T j (embed H V T hs (outsideVec H V x)))
  rw [embed_delta]
  exact h x j

/-- The complement is isometrically embedded and intertwined over all
bounded elements of the subgroup von Neumann algebra. -/
def coarse (hs : Small H) (out : Outside H) :
    CoarseEmbedding T (algebra H V) (K H V) (Cosets H) where
  closed := Submodule.isClosed_orthogonal _
  emb := embed H V T hs
  left a ha ξ := (whole_action H V T hs _ _ (left_delta H V T hs a ha) ξ (coset H out)).1
  right a ha ξ := (whole_action H V T hs _ _ (right_delta H V T hs a ha) ξ (coset H out)).1
  map_left a ha ξ j := by
    have h := whole_action H V T hs _ _ (left_delta H V T hs a ha) ξ j
    exact (compCoord_mem H V T hs j ⟨_,h.1⟩).symm.trans h.2
  map_right a ha ξ j := by
    have h := whole_action H V T hs _ _ (right_delta H V T hs a ha) ξ j
    exact (compCoord_mem H V T hs j ⟨_,h.1⟩).symm.trans h.2

end Compression.LowerFive.DoubleCoset
