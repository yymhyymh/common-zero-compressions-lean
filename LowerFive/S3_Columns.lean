import LowerFive.S3_Active
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical
def count (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) :=
  (Finset.univ.filter (active W P a)).card

structure Columns (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3)
    (U V K : M) (h : Fin 4 → M) : Prop where
  span : Piece V U
  core : Projection K
  mass : F.tr K = (count W P a:ℝ)*e - F.tr V
  full : ∀ i, V*(U*col W P a i*W.E) = U*col W P a i*W.E
  least : ∀ y, Projection y → (∀ i, y*(U*col W P a i*W.E)=U*col W P a i*W.E) → Piece V y
  rep : ∃ b : Fin 4 → M, V=F.ls (∑ i,U*col W P a i*W.E*b i)
  eqn : (∑ i, U*col W P a i*W.E*h i)=0
  target : ∀ i, W.E*h i=h i
  initial : ∀ i, h i*K=h i
  live : ∀ i, ¬active W P a i → h i=0
  bound : F.tr K ≤ ∑ i, F.rk (h i)

theorem rk_sum (F : II1 M) {ι : Type*} [Fintype ι] (f : ι → M) :
    F.rk (∑ i, f i) ≤ ∑ i, F.rk (f i) := by
  suffices ∀ u : Finset ι, F.rk (∑ i ∈ u, f i) ≤ ∑ i ∈ u, F.rk (f i) from this _
  intro u
  induction u using Finset.induction_on with
  | empty => simp [(U08.rk_eq_zero_iff F 0).mpr rfl]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (F.rk_add _ _).trans (add_le_add le_rfl ih)

theorem build_columns (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3)
    {U : M} (hu : ActiveOn W P a U) :
    ∃ V K h, Columns W P a U V K h := by
  obtain ⟨p,hp,tp⟩ := U03.four_atoms F
  choose q b hq hb using fun i => F.compareProj W.projE (hp.proj i)
    (by rw [W.trE,tp]; linarith [(e_range W).1])
  let A := active W P a
  let S : Finset (Fin 4) := Finset.univ.filter A
  have fam : OrthogonalFamily q := by
    refine ⟨fun i => (hq i).proj,fun i j hij => ?_⟩
    rw [← (hq i).right,← (hq j).left,mul_assoc,← mul_assoc (p i),hp.sep i j hij,zero_mul,mul_zero]
  let Q := ∑ i ∈ S, q i
  have proj : Projection Q := (U01.finite_merge_II1 F (X := W.X) fam S).1
  have trQ : F.tr Q = (count W P a : ℝ)*e := by
    unfold Q
    rw [map_sum]
    have tr (i) : F.tr (q i)=e := (F.trace_equiv (hb i)).symm.trans W.trE
    simp only [tr,Finset.sum_const,nsmul_eq_mul]
    rfl
  have sep (i j) (h : i≠j) : star (b i)*b j=0 := by
    have z : star (b i)*q i=star (b i) := by
      simpa only [star_mul,(hq i).proj.sa] using congrArg star (hb i).onDst
    rw [← z,← (hb j).onDst,mul_assoc,← mul_assoc (q i),fam.sep i j h,zero_mul,mul_zero]
  let f (i) := U*col W P a i*W.E
  let t := ∑ i, f i*star (b i)
  have fb (i) : f i*W.E=f i := by unfold f; rw [mul_assoc,W.projE.sq]
  have ft (i) (hi : ¬A i) : f i=0 := by unfold f; rw [hu.off _ hi,zero_mul]
  have tb (i) : t*b i=f i := by
    unfold t
    rw [Finset.sum_mul,Finset.sum_eq_single_of_mem i (Finset.mem_univ _),mul_assoc,
      (hb i).initial,fb]
    exact fun j _ hj => by rw [mul_assoc,sep _ _ hj,mul_zero]
  have tQ : t*Q=t := by
    unfold Q t
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : A i
    · have hmem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩
      rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hmem]
      · rw [mul_assoc,← (hb i).final,← mul_assoc (star (b i)),(hb i).initial,← mul_assoc,fb]
      · intro j _ hj
        rw [mul_assoc,← (hb j).final,← mul_assoc (star (b i)),sep _ _ hj.symm,zero_mul,mul_zero]
    · rw [ft i hi,zero_mul,zero_mul]
  let V := F.ls t
  let K := Q-F.rs t
  have hv := F.ls_spec t
  have sub : Piece V U := hv.least _ hu.cut.1.proj (by
    unfold t f
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [← mul_assoc,hu.cut.1.proj.sq])
  have hK : Piece K Q := ((F.rs_spec t).least _ proj tQ).compl proj
  have tK : t*K=0 := by unfold K; rw [mul_sub,tQ,(F.rs_spec t).fix,sub_self]
  let c (i) := if A i then star (b i)*K else 0
  refine ⟨V,K,c,sub,hK.proj,?_,?_,?_,⟨fun i => star (b i),rfl⟩,?_,?_,?_,?_,?_⟩
  · unfold K V
    rw [map_sub,trQ,← F.rk_right]; rfl
  · intro i
    change V*f i=f i
    rw [← tb i,← mul_assoc,show V*t=t from hv.fix]
  · intro y hy h
    apply hv.least _ hy
    unfold t f
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,h]
  · change ∑ i, f i*c i = 0
    rw [← tK]
    unfold t
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold c
    split
    · exact (mul_assoc (f i) (star (b i)) K).symm
    · rename_i hi; rw [ft i hi,zero_mul,zero_mul,zero_mul]
  · intro i
    unfold c
    split
    · have he : W.E*star (b i)=star (b i) := by
        simpa only [star_mul,W.projE.sa] using congrArg star (hb i).onSrc
      rw [← mul_assoc,he]
    · rw [mul_zero]
  · intro i; unfold c; split <;> simp [mul_assoc,hK.proj.sq]
  · intro i hi; exact if_neg hi
  · have id : (∑ i,b i*c i)=K := by
      rw [← hK.left]
      change (∑ i, b i*c i)=(∑ i ∈ S, q i)*K
      rw [Finset.sum_mul,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      unfold c
      split
      · rw [← mul_assoc,(hb i).final]
      · rw [mul_zero]
    have le := rk_sum F (fun i => b i*c i)
    rw [id,F.rk_proj hK.proj] at le
    exact le.trans (Finset.sum_le_sum fun i _ => F.rk_mul_right _ _)

