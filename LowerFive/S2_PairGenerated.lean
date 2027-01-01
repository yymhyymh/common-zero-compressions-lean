import LowerFive.S2_Regroup

/-! Restriction of elementary correlations to any two of the three rows. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {w x : M} {q : Fin 3 → M} {p : ℂ} {α : Set (Fin 3)}

def retained (w : M) (q : Fin 3 → M) (α : Set (Fin 3)) : Colors M
  | false => alphabetAlg w q α
  | true => StarAlgebra.adjoin ℂ ({w} : Set M)

omit [WStarAlgebra M] in
theorem alphabet_unit (w : M) (q : Fin 3 → M) (α : Set (Fin 3)) : w ∈ alphabetAlg w q α :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inl rfl)

omit [WStarAlgebra M] in
theorem alphabet_letter {i : Fin 3} (hi : i ∈ α) : q i ∈ alphabetAlg w q α :=
  StarAlgebra.subset_adjoin ℂ _ (Or.inr ⟨i,hi,rfl⟩)

omit [WStarAlgebra M] in
theorem alphabet_comm (hw : Projection w) (hq : ∀ i, Piece (q i) w)
    (hx : x ∈ alphabetAlg w q α) : x*w=w*x := by
  apply adjoin_comm hw _ hx
  rintro _ (rfl|⟨i,_,rfl⟩)
  · rfl
  exact (hq i).right.trans (hq i).left.symm

omit [WStarAlgebra M] in
theorem retained_le (w : M) (q : Fin 3 → M) (α : Set (Fin 3)) (i : Bool) :
    retained w q α i ≤ grouped w q α i := by
  cases i
  · exact le_rfl
  · apply StarAlgebra.adjoin_le
    rintro _ rfl
    exact alphabet_unit _ _ _

omit [WStarAlgebra M] in
theorem retained_eq (w : M) (q : Fin 3 → M) (α : Set (Fin 3)) :
    colorsAlg (retained w q α) = alphabetAlg w q α := by
  apply le_antisymm
  · apply colors_le
    rintro (_|_)
    · exact le_rfl
    apply StarAlgebra.adjoin_le
    rintro _ rfl
    exact alphabet_unit _ _ _
  · exact fun _ hx => color_mem (i:=false) hx

theorem group_compatible (hw : Projection w) (h₂ : F.tau w ≠ 0)
    (hq : ∀ i, Piece (q i) w) (α : Set (Fin 3)) :
    Compatible F (1-w) (grouped w q α) (retained w q α) := by
  refine ⟨retained_le w q α,?_,?_,?_⟩
  · intro i
    cases i
    · exact (alphabetAlg w q α).sub_mem (alphabetAlg w q α).one_mem (alphabet_unit w q α)
    · exact (retained w q α true).sub_mem (retained w q α true).one_mem
        (StarAlgebra.subset_adjoin ℂ _ rfl)
  · intro i x hx
    rw [sub_sub_cancel]
    exact alphabet_comm hw hq (retained_le w q α i hx)
  intro i x hx
  cases i
  · rw [sub_sub_cancel]
    have h := alphabet_unit w q α
    exact Submodule.subset_span (Or.inl ((alphabetAlg w q α).mul_mem
      ((alphabetAlg w q α).mul_mem h hx) h))
  · exact only_scalars (by rw [sub_sub_cancel];exact hw) (by rw [sub_sub_cancel];exact h₂)
      (by rw [sub_sub_cancel];rfl) (retained_le w q α true) hx

omit [WStarAlgebra M] in
theorem rowsAlg_mem (w : M) (q : Fin 3 → M) (i : Fin 3) : q i ∈ rowsAlg w q :=
  StarAlgebra.subset_adjoin ℂ _ (by fin_cases i <;> simp)

omit [WStarAlgebra M] in
theorem rows_le_grouped (w : M) (q : Fin 3 → M) (α : Set (Fin 3)) :
    rowsAlg w q ≤ colorsAlg (grouped w q α) := by
  have h (i : Fin 3) : q i ∈ colorsAlg (grouped w q α) := by
    by_cases hi : i ∈ α
    · exact color_mem (i:=false) (alphabet_letter hi)
    · exact color_mem (i:=true) (alphabet_letter (α:=αᶜ) hi)
  apply StarAlgebra.adjoin_le
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact color_mem (i:=false) (alphabet_unit _ _ _)
  · exact h 0
  · exact h 1
  · exact h 2

omit [WStarAlgebra M] in
theorem alphabet_le_rows (w : M) (q : Fin 3 → M) (α : Set (Fin 3)) :
    alphabetAlg w q α ≤ rowsAlg w q := by
  apply StarAlgebra.adjoin_le
  rintro _ (rfl|⟨i,_,rfl⟩)
  · exact StarAlgebra.subset_adjoin ℂ _ (by simp)
  exact rowsAlg_mem _ _ _

omit [WStarAlgebra M] in
theorem rows_scalar (hw : Projection w) (hq : ∀ i, Piece (q i) w) :
    ScalarOn (rowsAlg w q) (1-w) := by
  have hE := ((piece_one hw).compl proj_one).proj
  have h (i) : q i*(1-w)=0 := by rw [mul_sub,mul_one,(hq i).right,sub_self]
  apply scalar_on_adjoin hE
  intro x hx
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact scalar_kill hE hw (by rw [mul_sub,mul_one,hw.sq,sub_self])
  · exact scalar_kill hE (hq 0).proj (h 0)
  · exact scalar_kill hE (hq 1).proj (h 1)
  · exact scalar_kill hE (hq 2).proj (h 2)

theorem alphabet_generated (hw : Projection w) (h₁ : F.tau (1-w) ≠ 0) (h₂ : F.tau w ≠ 0)
    (hq : ∀ i, Piece (q i) w) (ht : ∀ i, (F.tr (q i):ℂ) = p*F.tr w)
    (hf : FreeInCorner F w (projectionSpaces w q)) (α : Set (Fin 3))
    (hx : Generated F (closureAlg F (rowsAlg w q)) x) :
    Generated F (closureAlg F (alphabetAlg w q α)) x := by
  let A := closureAlg F (alphabetAlg w q α)
  have hA : A ≤ closureAlg F (rowsAlg w q) := closed_le (closureAlg_closed F _)
    (le_trans (alphabet_le_rows w q α) (sub_closure F _))
  refine Generated.trans ?_ hA hx
  intro z hz
  have hE := ((piece_one hw).compl proj_one).proj
  have hd : Diagonal F (1-w) (grouped w q α) :=
    ⟨hE,h₁,by rw [sub_sub_cancel];exact h₂,fun i =>
      (grouped w q α i).sub_mem (grouped w q α i).one_mem (alphabet_unit _ _ _)⟩
  have hr := group_relative hw h₁ h₂ hq ht hf α
  have hz' : z ∈ closureAlg F (colorsAlg (grouped w q α)) :=
    closed_le (closureAlg_closed F _) (le_trans (rows_le_grouped w q α) (sub_closure F _)) hz
  have hu : Generated F A (comp w z) := by
    have hm := generated_compression (group_compatible hw h₂ hq α) hd hr
      (A:=A) (by rw [retained_eq];exact sub_closure F _) (by rw [retained_eq]) hz'
    rwa [sub_sub_cancel] at hm
  obtain ⟨c,hc,hc'⟩ := scalar_block hE h₁ (A:=rowsAlg w q)
    (fun y hy => (rows_scalar hw hq y hy).imp (fun _ h => h.1)) hz
  have hE' : 1-w ∈ A := A.sub_mem A.one_mem (sub_closure F _ (alphabet_unit w q α))
  have heq : z = comp w z + c • (1-w) := by
    have h : z*w = z-c • (1-w) := by
      rw [mul_sub,mul_one] at hc
      rw [← hc,sub_sub_cancel]
    have h' : w*z=z-c • (1-w) := by
      rw [sub_mul,one_mul] at hc'
      rw [← hc',sub_sub_cancel]
    rw [comp,h',sub_mul,h,smul_mul_assoc,sub_mul,one_mul,hw.sq,sub_self,smul_zero,
      sub_zero,sub_add_cancel]
  intro ε hε
  obtain ⟨a,ha,hε'⟩ := hu ε hε
  refine ⟨_,(rankSpan F A).add_mem ha (rank_small F (A.smul_mem hE' c)),?_⟩
  rw [heq,add_sub_add_right_eq_sub]
  exact hε'

omit [WStarAlgebra M] in
theorem pair_alphabet (w : M) (q : Fin 3 → M) (i j : Fin 3) :
    alphabetAlg w q {i,j} = StarAlgebra.adjoin ℂ ({w,q i,q j} : Set M) := by
  have h : q '' {i,j} = ({q i,q j} : Set M) := by
    ext a
    simp only [Set.mem_image,Set.mem_insert_iff,Set.mem_singleton_iff]
    constructor
    · rintro ⟨k,rfl|rfl,rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl|rfl)
      · exact ⟨i,Or.inl rfl,rfl⟩
      · exact ⟨j,Or.inr rfl,rfl⟩
  rw [alphabetAlg,h]

variable (FT : FreeTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

theorem pair_generated (i j : Fin 3) (hx : InCorner (cornerW FT e he hu) x) :
    let w := cornerW FT e he hu
    let q := rows FT e he hu
    Generated F (closureAlg F (StarAlgebra.adjoin ℂ ({w,q i,q j} : Set M))) x := by
  have h₁ := (ambient_diagonal FT e he hu).2.1
  have h₂ := (ambient_diagonal FT e he hu).2.2.1
  obtain ⟨hw,htw⟩ := cornerW_spec FT e he hu
  dsimp only
  rw [← pair_alphabet]
  apply alphabet_generated hw (by rw [cornerW,sub_sub_cancel];exact h₁) h₂
    (fun k => (rows_spec FT e he hu k).1) (p:=↑((1-bias e)/2)) _ (rows_free FT e he hu) _
    (ambient_generated FT e he hu hx)
  intro k
  rw [(rows_spec FT e he hu k).2,htw,mul_comm]
  exact_mod_cast (mass_balance e hu).symm

end Compression.LowerFive.Ch02_03_04
