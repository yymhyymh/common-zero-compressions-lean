import LowerFive.Bridge345Cells

/-! Rules for the joint atomic part and a separate estimate on the
complement of the kernel of the sum of squared differences. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Bridge345
open Ch07_11 StarPoly
open scoped Classical
universe u
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N}

open MulOpposite

theorem valid_atom (T : TensorOpData F) {S : Finset M} (hS : ∀ x ∈ S, Gen W P x)
    {p : M} (hp : Projection p) (gp : Gen W P p)
    (sa : ∀ x ∈ S, star x=x)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    (c : ∀ x ∈ S,p*x=x*p) (sq : ScalarSquares S p) :
    ∃ s : Finset (Rule M), Valid W P s ∧ ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
      (d : M → B.MN), Pinned B d → Checks B d s →
      ∃ v, pin B*v=v ∧ ∀ x ∈ S,innerJet B v x=box B p p*d x := by
  have one (x) (h : x ∈ S) : ∃ u, FlipAt x p u := by
    obtain ⟨t,ht⟩ := sq x h
    exact normalize_flip F hp (sa _ h) (c _ h) ht
  choose! u hu using one
  choose! t ht using fun x (h : x ∈ S) => (hu x h).value
  have gu (x) (hx : x ∈ S) : Gen W P (u x) := by
    rcases (hu x hx).form with h|⟨r,h⟩
    · rw [h]; exact gp
    · rw [h]; exact ((hS _ hx).mul gp).scale r
  obtain ⟨G,pg,_,hg,cl⟩ := signed_words hp c rel u hu
  -- The invariant finite subset containing the identity suffices for averaging.
  let A := G.filter (Gen W P)
  have pg' : p ∈ A := Finset.mem_filter.mpr ⟨pg,gp⟩
  have cl' (x) (hx : x ∈ S) (g) (h : g ∈ A) : u x*g ∈ A := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨cl x hx g h₁,(gu x hx).mul h₂⟩
  let s := S.biUnion fun x => A.biUnion fun g =>
    ({Rule.product x g,Rule.scale (t x) (u x*g)} : Finset (Rule M))
  refine ⟨s,?_,fun {_ _} B d hd ck => ⟨groupMean B d p A,?_,?_⟩⟩
  · apply Valid.biUnion
    intro x hx
    apply Valid.biUnion
    intro g h
    have gg := (Finset.mem_filter.mp h).2
    intro r hr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl|rfl
    · exact ⟨hS x hx,gg⟩
    · exact (gu x hx).mul gg
  · rw [groupMean,mul_smul_comm,Finset.mul_sum]
    simp only [term_pin B hd]
  · intro x h
    apply group_average B hp (c x h) (hu x h) (ht x h) pg'
      (fun g h => hg g (Finset.mem_filter.mp h).1) (cl' _ h)
    intro g hg
    constructor <;> exact ck _ (Finset.mem_biUnion.mpr ⟨x,h,Finset.mem_biUnion.mpr ⟨g,hg,by simp⟩⟩)

theorem valid_cell (T : TensorOpData F) {S : Finset M} (hS : ∀ x ∈ S, Gen W P x) {p : M} (hp : Projection p)
    (sa : ∀ x ∈ S, star x=x)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    (c : ∀ x ∈ S,p*x=x*p) {δ : ℝ} (hd : 0<δ)
    (sq : (ScalarSquares S p ∧ Gen W P p) ∨ F.tr p ≤ δ) :
    ∃ s : Finset (Rule M), Valid W P s ∧ ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
      (d : M → B.MN), Pinned B d → Checks B d s →
      ∃ v, pin B*v=v ∧ Pay B ((S.card:ℝ)*δ * F.tr p) (fun y =>
        ∀ x ∈ S, (box B p p*d x-innerJet B v x)*y=0) := by
  rcases sq with ⟨sq,gp⟩|small
  · obtain ⟨s,hg,hs⟩ := valid_atom T hS hp gp sa rel c sq
    refine ⟨s,hg,fun {_ _} B d hd' ck => ?_⟩
    obtain ⟨v,pv,eq⟩ := hs B d hd' ck
    refine ⟨v,pv,0,?_,fun _ _ x hx => by rw [eq x hx,sub_self,zero_mul]⟩
    rw [cost,B.FN.rk_proj (show Projection (0:B.MN) from ⟨zero_mul _,star_zero _⟩),
      map_zero,mul_zero]
    exact mul_nonneg (by positivity) (F.traceFacts.nonneg hp)
  · refine ⟨∅,valid_empty,fun {_ _} B d pd _ => ⟨0,mul_zero _,?_⟩⟩
    have cost (x : ↥S) := pay_box B hp hp (pd x.val)
    apply (pay_sum cost).mono
    · rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right small (F.traceFacts.nonneg hp))
        (Nat.cast_nonneg _)
    · intro y hy x hx
      rw [innerJet,mul_zero,mul_zero,sub_self,sub_zero,mul_assoc]
      exact hy ⟨x,hx⟩

theorem joint_on_kernel (T : TensorOpData F) (S : Finset M) (hS : ∀ x ∈ S, Gen W P x)
    (sa : ∀ x ∈ S, star x=x)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    {z : T.A} (sz : star z=z) (hz : lap T S*z=0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset (Rule M), Valid W P s ∧ ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
      (d : M → B.MN), Pinned B d → Checks B d s →
      ∃ v, pin B*v=v ∧ Pay B δ (fun u => ∀ x ∈ S, B.ι z * (adjust B d v x * u)=0) := by
  let ε := δ / ((S.card:ℝ)+1)
  have he : 0<ε := by unfold ε; positivity
  obtain ⟨n,p,hp,cp,zp,sp⟩ := spectral_cells T S z hS (tied_lap sa hz) sa rel he S
    (Finset.Subset.refl _)
  choose s gs hs using fun i => valid_cell T hS (hp.proj i) sa rel (cp i) he (sp i)
  refine ⟨Finset.univ.biUnion s,Valid.biUnion (fun i _ => gs i),fun {_ _} B d pd ck => ?_⟩
  choose v pv paid using fun i => hs i B d pd (fun r hr => ck _
    (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hr⟩))
  refine ⟨∑ i,v i,by rw [Finset.mul_sum]; simp only [pv],?_⟩
  apply (pay_sum paid).mono
  · rw [← Finset.mul_sum,← map_sum,hp.tot,F.traceFacts.one,mul_one]
    have t : ((S.card:ℝ)+1)*ε=δ := mul_div_cancel₀ _ (by positivity)
    linarith
  · intro y hy x hx
    have diag := boxes_on_lap B hp zp 1
    rw [mul_one,← Finset.sum_mul] at diag
    have diag' := congrArg star diag
    simp only [star_mul,star_sum,← map_star,sz,(boxP B (hp.proj _) (hp.proj _)).sa] at diag'
    have eq : innerJet B (∑ i,v i) x=∑ i,innerJet B (v i) x := by
      simp only [innerJet,Finset.mul_sum,Finset.sum_sub_distrib]
    have hh : (∑ i, (box B (p i) (p i) * d x - innerJet B (v i) x)) * y = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun i _ => hy i x hx
    rw [Finset.sum_sub_distrib,← Finset.sum_mul] at hh
    have h := congrArg (B.ι z * ·) hh
    simp only [← mul_assoc,mul_sub,diag',mul_zero] at h
    rw [adjust,eq,← mul_assoc,mul_sub]
    exact h


theorem valid_off {S : Finset M} (hS : ∀ x ∈ S, Gen W P x) : Valid W P (offRules S) := by
  apply Valid.biUnion
  intro x hx
  apply Valid.biUnion
  intro y hy r hr
  have a := (hS x hx).mul (hS x hx)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hr
  rcases hr with rfl|rfl
  · exact ⟨a,hS y hy⟩
  · exact ⟨hS y hy,a⟩

/-- Use the positive square for the inverse cutoff, so the trace of the
omitted part is measured relative to the full right support. -/
theorem split_inverse (F : II1 M) {a : M} (sa : star a=a) {η : ℝ} (hη : 0<η) :
    ∃ b p : M, b*a=p ∧ (∀ y, a*y=y*a → b*y=y*b) ∧
      (∀ y, a*y=y*a → (1-F.rs a)*y=y*(1-F.rs a)) ∧ F.rk (F.rs a-p) ≤ η := by
  have sq : star (star a*a)=star a*a := by simp
  obtain ⟨ε,b,hε,hb,ht,cb⟩ := inverse_cut F sq hη
  let p := F.spectral (star a*a) (Set.Ici ε)
  have comm (y : M) (h : a*y=y*a) : star a*a*y=y*(star a*a) := by
    rw [sa,mul_assoc,h,← mul_assoc,h,mul_assoc]
  refine ⟨b*star a,p,by rw [mul_assoc]; exact hb,?_,?_,?_⟩
  · intro y h
    rw [mul_assoc,sa,h,← mul_assoc,cb _ (comm _ h),mul_assoc]
  · intro y h
    have hc : F.rs a*y=y*F.rs a := by
      rw [U06.rs_spectral]
      exact F.fc_commute sq (comm _ h) (chi_ok _ measurableSet_Ioi)
    rw [sub_mul,mul_sub,hc,mul_one,one_mul]
  · have hp : Piece p (F.rs a) := by
      rw [U06.rs_spectral]
      exact F.borel.mono sq measurableSet_Ici measurableSet_Ioi (Set.Ici_subset_Ioi.mpr hε)
    rw [F.rk_proj (hp.compl (F.rs_spec a).proj).proj,map_sub,U06.rs_spectral]
    exact ht.le

theorem pay_cut (B : MatrixFactorData T.FA N hn) (q : T.A) {x : B.MN} (hx : pin B*x=x) :
    Pay B (T.FA.rk q) (fun y => B.ι q*(x*y)=0) := by
  refine ⟨B.ι q*x,?_,fun y hy => by dsimp only; rwa [← mul_assoc]⟩
  have h := B.FN.rk_mul_left (S5.Amp.cell B (pivot hn) (pivot hn) q) x
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)
  rw [S5.Amp.cell_rank,S5.Amp.cell,← show pin B = B.e (pivot hn) (pivot hn) from rfl,
    show pin B * B.ι q = B.ι q * pin B from B.comm_e _ _ _,mul_assoc,hx] at hh
  exact hh

theorem certified_inner (T : TensorOpData F) (S : Finset M) (hS : ∀ x ∈ S, Gen W P x)
    (sa : ∀ x ∈ S, star x=x)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset (Rule M), Valid W P s ∧ ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
      (d : M → B.MN), Pinned B d → Checks B d s →
      ∃ v, pin B*v=v ∧ Pay B δ (fun u => ∀ x ∈ S, adjust B d v x * u=0) := by
  let η := (δ/2) / ((S.card:ℝ)+1)
  have he : 0<η := by unfold η; positivity
  obtain ⟨b,p,hb,cb,cz,ht⟩ := split_inverse T.FA (lap_sa T sa) he
  let r := T.FA.rs (lap T S)
  let z := 1-r
  have sz : star z=z := (complP (T.FA.rs_spec _).proj).sa
  have hz : lap T S*z=0 := by
    unfold z r
    rw [mul_sub,mul_one,(T.FA.rs_spec _).fix,sub_self]
  obtain ⟨s,gs,hs⟩ := joint_on_kernel T S hS sa rel sz hz (half_pos hδ)
  refine ⟨s ∪ offRules S,gs.union (valid_off hS),fun {_ _} B d pd check => ?_⟩
  obtain ⟨v,pv,hv⟩ := hs B d pd (fun r hr => check r (Finset.mem_union_left _ hr))
  have ck : Checks B d (offRules S) := fun r hr => check r (Finset.mem_union_right _ hr)
  let w := squarePotential B S b d
  have comm (a) : pin B*B.ι a=B.ι a*pin B := B.comm_e _ _ _
  have pw : pin B*w=w := by
    unfold w squarePotential
    rw [← mul_assoc,comm,mul_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,comm,mul_assoc,pd]
  refine ⟨w+B.ι z*v,by rw [mul_add,pw,← mul_assoc,comm,mul_assoc,pv],?_⟩
  have cost (x : ↥S) := pay_cut B (r-p) (pd x.val)
  apply (hv.and (pay_sum cost)).mono
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul]
    have hcost := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) S.card)
    have t : ((S.card:ℝ)+1)*η=δ/2 := mul_div_cancel₀ _ (by positivity)
    unfold r
    linarith only [t,he,hcost]
  intro y hy x hx
  have g (a) (ha : a ∈ S) := gap_comm T (rel a ha x hx)
  have eq : innerJet B (B.ι z*v) x=B.ι z*innerJet B v x :=
    inner_comm B (x:=x) (cz _ (lap_comm T fun a ha => (g a ha).1))
      (cz _ (lap_comm T fun a ha => (g a ha).2)) v
  have hw : innerJet B w x=B.ι p*d x := off_inner B rel ck hb cb hx
  have h : adjust B d (w+B.ι z*v) x=B.ι z*adjust B d v x+B.ι (r-p)*d x := by
    rw [← adjust_add,adjust,adjust,hw,eq,adjust,mul_sub]
    unfold z
    simp only [map_sub,map_one,sub_mul,one_mul]
    abel
  rw [h,add_mul,mul_assoc,mul_assoc,hy.1 x hx,hy.2 ⟨x,hx⟩,zero_add]

end Compression.LowerFive.Bridge345
