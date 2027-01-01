import LowerFive.S3_JointAtoms
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}
open StarPoly MulOpposite
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)

open scoped Classical

def groupTerm (d : M → B.MN) (p g : M) := box B p p*(Rop B (star g)*d g)

def groupMean (d : M → B.MN) (p : M) (G : Finset M) :=
  (G.card : ℝ)⁻¹ • ∑ g ∈ G, groupTerm B d p g

theorem term_shift {p x u g : M} (hp : Projection p) (c : p*x=x*p)
    (hx : FlipAt x p u) (pg : p*g=g) (sg : g*star g=p)
    {t : ℝ} (ht : x*p=t • u) {d : M → B.MN}
    (prod : tests B d (.product x g)) (scale : tests B d (.scale t (u*g))) :
    Rop B x * groupTerm B d p (u*g)=box B p p*d x + L B x*groupTerm B d p g := by
  have ux : u*x=t • p := by
    calc
      u*x = u*(p*x) := by rw [← mul_assoc,hx.right]
      _ = _ := by rw [c,ht,mul_smul_comm,hx.sq]
  have gx : star (u*g)*x=t • star g := by
    have h : star g*p=star g := by simpa [hp.sa] using congrArg star pg
    rw [star_mul,hx.sa,mul_assoc,ux,mul_smul_comm,h]
  have xg : x*g=t • (u*g) := by rw [← pg,← mul_assoc,ht,smul_mul_assoc,pg]
  rw [tests,xg,scale] at prod
  have r : Rop B x*box B p p=box B p p*Rop B x := by
    rw [box,← mul_assoc,← lr,mul_assoc,mul_assoc,← r_mul,c,r_mul]
  have l : L B x*box B p p=box B p p*L B x := by
    rw [box,← mul_assoc,← l_mul,← c,l_mul,mul_assoc,lr,← mul_assoc]
  rw [groupTerm,groupTerm,← mul_assoc,r,mul_assoc,← mul_assoc (Rop B x),← r_mul,gx,r_scale,
    smul_mul_assoc,← mul_smul_comm,prod,mul_add,← mul_assoc (Rop B (star g)),← r_mul,sg,
    ← mul_assoc (Rop B (star g)),← lr,mul_assoc (L B x),mul_add,
    ← mul_assoc (box B p p),show box B p p*Rop B p=box B p p by
      rw [box,mul_assoc,← r_mul,hp.sq],← mul_assoc (L B x) (box B p p),l,mul_assoc]

theorem group_average {p x u : M} (hp : Projection p) (c : p*x=x*p)
    (hx : FlipAt x p u) {t : ℝ} (ht : x*p=t • u)
    {G : Finset M} (pg : p ∈ G) (hg : ∀ g ∈ G,p*g=g ∧ g*p=g ∧ g*star g=p)
    (perm : ∀ g ∈ G,u*g ∈ G) {d : M → B.MN}
    (ck : ∀ g ∈ G, tests B d (.product x g) ∧ tests B d (.scale t (u*g))) :
    innerJet B (groupMean B d p G) x=box B p p*d x := by
  have invol (g) (h : g ∈ G) : u*(u*g)=g := by rw [← mul_assoc,hx.sq,(hg g h).1]
  have sum : ∑ g ∈ G,groupTerm B d p g = ∑ g ∈ G,groupTerm B d p (u*g) := by
    exact Finset.sum_bij' (fun g _ => u*g) (fun g _ => u*g) perm perm invol invol
      (fun g h => by rw [invol g h])
  have s : Rop B x * (∑ g ∈ G,groupTerm B d p g) =
      (G.card:ℝ) • (box B p p*d x)+L B x*(∑ g ∈ G,groupTerm B d p g) := by
    conv_lhs => rw [sum,Finset.mul_sum]
    rw [Finset.mul_sum,Nat.cast_smul_eq_nsmul,← Finset.sum_const,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g h =>
      term_shift B hp c hx (hg g h).1 (hg g h).2.2 ht (ck g h).1 (ck g h).2
  have hn : (G.card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr ⟨p,pg⟩).ne'
  rw [innerJet,groupMean,mul_smul_comm,mul_smul_comm,s,smul_add,inv_smul_smul₀ hn,
    add_sub_cancel_right]


theorem term_pin {d : M → B.MN} (hd : Pinned B d) (p g : M) :
    pin B*groupTerm B d p g=groupTerm B d p g := by
  rw [groupTerm,← mul_assoc,pinBox,mul_assoc,← mul_assoc (pin B),pinR,
    mul_assoc (Rop B (star g)),hd]

theorem atom_rules (T : TensorOpData F) {S : Finset M} {p : M} (hp : Projection p)
    (sa : ∀ x ∈ S, star x=x)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    (c : ∀ x ∈ S,p*x=x*p) (sq : ScalarSquares S p) :
    ∃ s : Finset (Rule M), ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
      (d : M → B.MN), Pinned B d → Checks B d s →
      ∃ v, pin B*v=v ∧ ∀ x ∈ S,innerJet B v x=box B p p*d x := by
  have one (x) (h : x ∈ S) : ∃ u, FlipAt x p u := by
    obtain ⟨t,ht⟩ := sq x h
    exact normalize_flip F hp (sa _ h) (c _ h) ht
  choose! u hu using one
  choose! t ht using fun x (h : x ∈ S) => (hu x h).value
  obtain ⟨G,pg,_,hg,cl⟩ := signed_words hp c rel u hu
  let s := S.biUnion fun x => G.biUnion fun g =>
    ({Rule.product x g,Rule.scale (t x) (u x*g)} : Finset (Rule M))
  refine ⟨s,fun {_ _} B d hd ck => ⟨groupMean B d p G,?_,?_⟩⟩
  · rw [groupMean,mul_smul_comm,Finset.mul_sum]
    simp only [term_pin B hd]
  · intro x h
    apply group_average B hp (c x h) (hu x h) (ht x h) pg hg (cl _ h)
    intro g hg
    constructor <;> exact ck _ (Finset.mem_biUnion.mpr ⟨x,h,Finset.mem_biUnion.mpr ⟨g,hg,by simp⟩⟩)


theorem cell_rules (T : TensorOpData F) {S : Finset M} {p : M} (hp : Projection p)
    (sa : ∀ x ∈ S, star x=x)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    (c : ∀ x ∈ S,p*x=x*p) {δ : ℝ} (hd : 0<δ)
    (sq : ScalarSquares S p ∨ F.tr p ≤ δ) :
    ∃ s : Finset (Rule M), ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
      (d : M → B.MN), Pinned B d → Checks B d s →
      ∃ v, pin B*v=v ∧ Pay B ((S.card:ℝ)*δ * F.tr p) (fun y =>
        ∀ x ∈ S, (box B p p*d x-innerJet B v x)*y=0) := by
  rcases sq with sq|small
  · obtain ⟨s,hs⟩ := atom_rules T hp sa rel c sq
    refine ⟨s,fun {_ _} B d hd' ck => ?_⟩
    obtain ⟨v,pv,eq⟩ := hs B d hd' ck
    refine ⟨v,pv,0,?_,fun _ _ x hx => by rw [eq x hx,sub_self,zero_mul]⟩
    rw [cost,B.FN.rk_proj (show Projection (0:B.MN) from ⟨zero_mul _,star_zero _⟩),
      map_zero,mul_zero]
    exact mul_nonneg (by positivity) (F.traceFacts.nonneg hp)
  · refine ⟨∅,fun {_ _} B d pd _ => ⟨0,mul_zero _,?_⟩⟩
    have cost (x : ↥S) := pay_box B hp hp (pd x.val)
    apply (pay_sum cost).mono
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (F.traceFacts.nonneg hp))
        (Nat.cast_nonneg _)
    · intro y hy x hx
      rw [innerJet,mul_zero,mul_zero,sub_self,sub_zero,mul_assoc]
      exact hy ⟨x,hx⟩

theorem joint_inner (T : TensorOpData F) (S : Finset M)
    (sa : ∀ x ∈ S, star x=x)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset (Rule M), ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
      (d : M → B.MN), Pinned B d → Checks B d s →
      ∃ v, pin B*v=v ∧ Pay B δ (fun u => ∀ x ∈ S, adjust B d v x * u=0) := by
  let ε := δ / ((S.card:ℝ)+1)
  have he : 0<ε := by unfold ε; positivity
  obtain ⟨n,p,hp,cp,sp⟩ := joint_cells F S sa rel he S (Finset.Subset.refl _)
  choose s hs using fun i => cell_rules T (hp.proj i) sa rel (cp i) he (sp i)
  let f := fun x => freezeRules x p (fun _ => 0)
  refine ⟨Finset.univ.biUnion s ∪ S.biUnion f,fun {_ _} B d pd ck => ?_⟩
  choose v pv paid using fun i => hs i B d pd (fun r hr => ck _
    (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hr⟩)))
  refine ⟨transport B d p + ∑ i,v i,by
    rw [mul_add,transport_pin B pd,Finset.mul_sum]; simp only [pv],?_⟩
  apply (pay_sum paid).mono
  · rw [← Finset.mul_sum,← map_sum,hp.tot,F.traceFacts.one,mul_one]
    have t : ((S.card:ℝ)+1)*ε=δ := mul_div_cancel₀ _ (by positivity)
    linarith
  · intro y hy x hx
    have win : Window F x 1 p := ⟨hp,fun i => (cp i _ hx).symm,fun i =>
      .inr ((F.piece_trace (show Piece (p i) 1 from
        ⟨hp.proj i,mul_one _,one_mul _⟩) oneP).trans_eq F.traceFacts.one)⟩
    have c : Checks B d (freezeRules x p (fun _ => 0)) :=
      fun r hr => ck _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x,hx,hr⟩))
    have eq : innerJet B (∑ i,v i) x=∑ i,innerJet B (v i) x := by
      simp only [innerJet,Finset.mul_sum,Finset.sum_sub_distrib]
    rw [← adjust_add,adjust,diagonal_part B win c,eq,← Finset.sum_sub_distrib,Finset.sum_mul]
    exact Finset.sum_eq_zero fun i _ => hy i x hx

