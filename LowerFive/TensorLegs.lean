import LowerFive.GNS

/-! Continuous extensions of the two tensor inclusions in the trace norm on L². -/
noncomputable section
namespace Compression.LowerFive.TensorOpData
open Library MulOpposite
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} (T : TensorOpData F)

theorem tensor_ext (f : M →ₗ[ℂ] T.A) (hf : ∀ a, T.FA.n2 (f a) = F.n2 a) :
    ∃ e : L2 F →L[ℂ] L2 T.FA, ∀ x, e (ι F x) = ι T.FA (f x) := by
  let e : PreL2 F →L[ℂ] L2 F := UniformSpace.Completion.toComplL
  let p : PreL2 F →ₗ[ℂ] L2 T.FA := (ι T.FA).comp (f.comp (pre F).symm.toLinearMap)
  have h : ∀ x, ‖p x‖ ≤ 1 * ‖x‖ := by
    intro x
    change ‖ι T.FA (f ((pre F).symm x))‖ ≤ 1 * ‖x‖
    rw [norm_ι,hf,one_mul]
    exact le_rfl
  have hi : IsUniformInducing e :=
    (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℂ) (E := PreL2 F)).isometry.isUniformInducing
  have hd : DenseRange e := UniformSpace.Completion.denseRange_coe
  exact ⟨(p.mkContinuous 1 h).extend e hd hi,
    fun x => (p.mkContinuous 1 h).extend_eq e hd hi (pre F x)⟩

theorem tensor_left :
    ∃ e : L2 F →L[ℂ] L2 T.FA, ∀ x, e (ι F x) = ι T.FA (T.L x) := by
  apply tensor_ext T T.L.toAlgHom.toLinearMap
  intro a
  change T.FA.n2 (T.L a) = F.n2 a
  unfold II1.n2 II1.n2sq
  rw [← T.L_star,← map_mul,T.L_tr]

theorem tensor_right :
    ∃ e : L2 F →L[ℂ] L2 T.FA, ∀ x, e (ι F x) = ι T.FA (T.R (op x)) := by
  let f : M →ₗ[ℂ] T.A :=
    { toFun := fun x => T.R (op x)
      map_add' := by intros; rw [op_add,map_add]
      map_smul' := by intros; rw [op_smul,map_smul]; rfl }
  apply tensor_ext T f
  intro a
  change T.FA.n2 (T.R (op a)) = F.n2 a
  unfold II1.n2 II1.n2sq
  rw [← T.R_star,← T.R_mul,T.R_tr,F.traceFacts.cyclic]

end Compression.LowerFive.TensorOpData
