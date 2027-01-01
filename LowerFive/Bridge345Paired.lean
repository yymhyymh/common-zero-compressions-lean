import LowerFive.Bridge345Rules
import LowerFive.Bridge345Inner
import LowerFive.Bridge345Rank

/-! The marker estimates use one certified differential table, simultaneously
for the two loss estimates. The price and the remaining budget are those of
Chapters 7–11. -/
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

section Price
variable (B : MatrixFactorData T.FA N hn)
variable {a : Fin 3} {U V K X : M} {h : Fin 4 → M} {d : M → B.MN} {v : B.MN}

theorem pay_range (hP : Row W.X 1 P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) (fix : ∀ x ∈ generators W P a U, adjust B d v x=0)
    (ck : Checks B d (rangeRules W P a U V))
    {I J : B.MN} (pi : pin B*I=I) (bi : box B (W.Q a) W.E*I=I)
    (he : adjust B d v W.E=I+J) (hj : L B W.E*J=J) :
    Pay B (F.tr (W.Q a)*F.tr W.E-(theta/16-20*e)*F.tr K) (fun y => I*y=0) := by
  have z : B.ι (trimmed T W P a U V h)*I=0 := by
    simpa only [trimmed,kernelOp,rect,box,L,Rop,map_sub,map_one,map_mul,map_sum] using
      range_diff B hh fix ck he hj
  have sub : trimmed T W P a U V h * rect T (W.Q a) W.E = trimmed T W P a U V h := by
    rw [trimmed,mul_assoc,(kernel_support T hP hu hh).1]
  exact (rs_box T B (qHalf W a).1 W.projE sub pi bi z).mono
    (sub_le_sub_left (rank_trim T hP hu hh) _) (fun _ h => h)

theorem pay_certified_row (hP : Row W.X 1 P) (hc : Coarse W P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) (fix : ∀ x ∈ generators W P a U, adjust B d v x=0)
    (ck : Checks B d (rangeRules W P a U V)) (cs : Checks B d (sliceRules W P a))
    (h0 : ∀ i, d (P i)=0) (hx : Piece X (W.Q a) ∧ U*X=0)
    {I J : B.MN} (pi : pin B*I=I) (bi : box B (W.Q a) W.E*I=I)
    (pj : pin B*J=J) (bj : box B W.E (W.Q a)*J=J)
    (he : adjust B d v W.E=I+J) (mode : Bool) :
    Pay B (e-e*F.tr V-e*F.tr X-reduction W P mode (F.tr K))
      (fun y => I*y=0 ∧ Rop B (W.Q a-V-X)*(J*y)=0) := by
  let p := W.Q a-V-X
  obtain ⟨hp,sub⟩ := tail_piece hP hu hh hx.1 hx.2
  have hj := (box_fix B W.projE (qHalf W a).1 bj).1
  have jp : pin B*(Rop B p*J)=Rop B p*J := by rw [← mul_assoc,pinR,mul_assoc,pj]
  have jb : box B W.E p*(Rop B p*J)=Rop B p*J := by
    rw [box,mul_assoc,← mul_assoc (Rop _ _) (Rop _ _),← r_mul,show p*p=p from hp.proj.sq,
      ← mul_assoc,lr,mul_assoc,hj]
  cases mode
  · apply (pay_slices B hP hc hu hh fix cs h0 hp.proj sub pi bi jp jb he hj).mono
      _ (fun y hy => ⟨hy.1,by rw [← mul_assoc]; exact hy.2⟩)
    simp only [p,map_sub,(qHalf W a).2,W.trE,reduction,Bool.false_eq_true,if_false]
    exact le_of_eq (by ring)
  · apply ((pay_range B hP hu hh fix ck pi bi he hj).and
      (pay_in_box B W.projE hp.proj jp jb)).mono
      _ (fun y hy => ⟨hy.1,by rw [← mul_assoc]; exact hy.2⟩)
    simp only [p,map_sub,(qHalf W a).2,W.trE,reduction,if_true]
    exact le_of_eq (by ring)

end Price

theorem certified_price (T : TensorOpData F) (hP : Row W.X 1 P) (hc : Coarse W P)
    {U V K : Fin 3 → M} {f : Fin 3 → Fin 4 → M}
    (hu : ∀ a, ActiveOn W P a (U a))
    (hh : ∀ a, Columns W P a (U a) (V a) (K a) (f a))
    (i b k : Fin 3) (mode : Bool) :
    MarkerPrice T W P U (pricedRules W P U V)
      (totalLoss W P i b k mode (∑ a, F.tr (K a))) := by
  intro n hn B d v w pd check cm h0 pw hw pv fix
  have per (a) : Checks B d (rangeRules W P a (U a) (V a) ∪
      (sliceRules W P a ∪ momentRules W P a)) := fun r hr =>
    check _ (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hr⟩)
  have ck (a) : Checks B d (rangeRules W P a (U a) (V a)) :=
    fun r hr => per a r (Finset.mem_union_left _ hr)
  have cs (a) : Checks B d (sliceRules W P a) :=
    fun r hr => per a r (Finset.mem_union_right _ (Finset.mem_union_left _ hr))
  have ct (a) : Checks B d (momentRules W P a) :=
    fun r hr => per a r (Finset.mem_union_right _ (Finset.mem_union_right _ hr))
  let I (a) := mark B W.E (d W.E) w (v a)
  let J (a) := dualMark B W.E (d W.E) w (v a)
  have bx (a) := marks_box B (a:=a) cm hw (fix a _ (Finset.mem_insert_self _ _))
  have pn (a) := mark_pin B (p:=W.E) (pd W.E) pw (pv a)
  have he (a) : adjust B d (v a) W.E=I a+J a := marks_sum B cm w (v a)
  have rows (a) := pay_certified_row B hP hc (hu a) (hh a) (fix a) (ck a) (cs a) h0
    (extra_piece (hu a) i b k) (pn a).1 (bx a).1 (pn a).2 (bx a).2 (he a) mode
  have shared := pay_moments B W P (I:=I) (J:=J) (fun a => (pn a).1) (fun a => (pn a).2)
    (fun a => (bx a).1) (fun a => (bx a).2)
  apply ((pay_sum rows).and shared).mono (le_of_eq (cost_balance hh i b k mode))
  intro y hy
  exact recover_marks B hP hc hu hh i b k (I:=I) (J:=J) (fun a => (bx a).2)
    (fun a => moment_zero B cm (v a) w hw a)
    (fun a c j => (common_moment B (j:=j) cm (ct a) (fix a) hw).trans
      (common_moment B cm (ct c) (fix c) hw).symm)
    (fun a => extra_kill B hP (ct a) (fix a) (box_fix B (qHalf W a).1 W.projE (bx a).1).2
      (he a)) hy.1 hy.2

theorem certified_freeze
    (hMF : S5.Amplifications T) (hP : Row W.X 1 P) (hBase : S5.CertifiedBase F T e W P)
    {U : Fin 3 → M} (hu : ∀ a, CentralCut W P a (U a)) (gu : ∀ a, Gen W P (U a))
    {s : Finset (Rule M)} (hs : Valid W P s) {δ : ℝ} (hd : 0 < δ) :
    ∃ (N : ℕ) (hn : 0 < N) (B : MatrixFactorData T.FA N hn) (d : M → B.MN)
      (w : Tags → B.MN) (v : Fin 3 → B.MN),
      Pinned B d ∧ Checks B d s ∧ (∀ l, d (P l)=0) ∧
      (∀ i, pin B*w i=w i) ∧ (∀ i, box B (source W P i) (source W P i)*w i=w i) ∧
      (∀ a, pin B*v a=v a) ∧ (∀ a i, box B (atom W P a i) (atom W P a i)*v a=w (some (a,i))) ∧
      (∀ a, ∀ x ∈ generators W P a (U a), adjust B d (v a) x=0) ∧
      ∀ b, Pay B b (fun y => (∀ i, d (base W P i)*y=0) ∧ ∀ i, w i*y=0) →
        3/2-e-e^2 + (e^2 + ∑ a, c W P a) - (1 - ∑ l, F.tr (P l)^2) - δ ≤ b := by
  choose f gf hf using fun a => certified_inner T _ (gen_generators (a := a) (gu a))
    (gen_rel hP (hu a)).1 (gen_rel hP (hu a)).2
    (show 0 < δ/3 by positivity)
  let S := flagRules P ∪ (s ∪ Finset.univ.biUnion f)
  have valid : Valid W P S := valid_flag.union (hs.union (Valid.biUnion (fun a _ => gf a)))
  obtain ⟨n,hn,B,d,hsize,pd,ck,h⟩ := certified_table F T hMF e W P hP hBase valid
  obtain ⟨w,pw,bw,lower⟩ := with_sources B hP hsize pd h
  have pf := flag_price B hP.toPartition (fun r hr => ck r (Finset.mem_union_left _ hr)) pd
  obtain ⟨u,pu,lu⟩ := Pay.restrict B _ pf lower
  let d' := fun x => d x*u
  have pd' : Pinned B d' := fun x => by unfold d'; rw [← mul_assoc,pd]
  have ck' : Checks B d' S := adjust_right B ck u
  have ca (a) : Checks B d' (f a) := fun r hr =>
    ck' r (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hr⟩)))
  choose v pv pay using fun a => hf a B d' pd' (ca a)
  have pn (i) : pin B*(w i*u)=w i*u := by rw [← mul_assoc,pw]
  have bn (i) : box B (source W P i) (source W P i)*(w i*u)=w i*u := by rw [← mul_assoc,bw]
  choose z pz bz hz using fun a => gauge B hP (hu a) (fun i => w (some (a,i))*u)
    (fun i => pn _) (fun i => bn (some (a,i))) (pv a)
  have pc := pay_sum pay
  have he : (∑ _ : Fin 3, δ/3) = δ := by rw [Fin.sum_univ_three]; ring
  rw [he] at pc
  obtain ⟨t,pt,lt⟩ := Pay.restrict B _ pc lu
  refine ⟨n,hn,B,fun x => d' x*t,fun i => w i*u*t,fun a => z a*t,
    fun x => by rw [← mul_assoc,pd'],?_,?_,fun i => by rw [← mul_assoc,pn],
    fun i => by rw [← mul_assoc,bn],fun a => by rw [← mul_assoc,pz],
    fun a i => by rw [← mul_assoc,bz],?_,?_⟩
  · exact adjust_right B (fun r hr => ck' r
      (Finset.mem_union_right _ (Finset.mem_union_left _ hr))) t
  · intro l
    dsimp only [d']
    rw [pu l,zero_mul]
  · intro a x hx
    have h0 := pt a x hx
    rw [adjust,← hz a x hx,innerJet,sub_mul,sub_mul,mul_assoc (Rop _ _),mul_assoc (L _ _)] at h0
    exact h0
  · intro b hb
    apply lt
    apply hb.mono le_rfl
    intro y hy
    simp only [d',mul_assoc] at hy
    exact hy

theorem certified_ceiling (hMF : S5.Amplifications T) (hP : Row W.X 1 P)
    (hBase : S5.CertifiedBase F T e W P)
    {U : Fin 3 → M} (hu : ∀ a, CentralCut W P a (U a)) (gu : ∀ a, Gen W P (U a))
    {s : Finset (Rule M)} {loss : ℝ} (hs : Valid W P s) (price : MarkerPrice T W P U s loss)
    (δ : ℝ) (hd : 0 < δ) : 3/2-e-e^2 ≤ ceilingDim W P loss + δ := by
  let rules := s ∪ (markRules W ∪ Finset.univ.biUnion (halfRules W P))
  obtain ⟨n,hn,B,d,w,v,pd,check,h0,pw,bw,pv,bv,fix,lower⟩ :=
    certified_freeze hMF hP hBase hu gu
      (show Valid W P rules from hs.union (valid_marks.union
        (Valid.biUnion fun a _ => valid_half a))) hd
  have cs : Checks B d s := fun r hr => check _ (Finset.mem_union_left _ hr)
  have cm : Checks B d (markRules W) := fun r hr => check _
    (Finset.mem_union_right _ (Finset.mem_union_left _ hr))
  have ch (a) : Checks B d (halfRules W P a) := fun r hr => check _
    (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hr⟩)))
  have he (a) := implement_diagonal B hP (ch a) h0 (v a) (fix a _ (Finset.mem_insert_self _ _))
    (fun j => fix a _ (by simp [generators]))
  have pc := price B d v (w none) pd cs cm h0 (pw none) (bw none) pv fix
  have pr := remaining_pay B hP (d W.E) (w none) pv
  suffices 3/2-e-e^2 + (e^2 + ∑ a, c W P a) - (1 - ∑ l, F.tr (P l)^2) - δ ≤
      3*e-loss + remaining W P by
    unfold remaining at this
    unfold ceilingDim
    linarith only [this]
  apply lower
  apply (pc.and pr).mono le_rfl
  intro y hy
  let X (a) := diagonal B P (W.Q a) (v a)
  have hz (a) : mark B W.E (d W.E) (w none) (X a)*y=0 ∧
      dualMark B W.E (d W.E) (w none) (X a)*y=0 := by
    have eq := mark_eq B (d := d W.E) (w := w none) (qPiece W a) (he a)
    unfold X
    rw [eq.1,eq.2]
    exact hy.1 a
  have hx : ∀ a, X a*y=0 := hy.2 hz
  have hq (a) : L B (W.Q a)*(v a*y)=0 ∧ Rop B (W.Q a)*(v a*y)=0 := by
    have l : L B (W.Q a)*X a=L B (W.Q a)*v a := (he a).1
    have r : Rop B (W.Q a)*X a=Rop B (W.Q a)*v a := (he a).2
    rw [← mul_assoc,← mul_assoc,l.symm,r.symm,mul_assoc,mul_assoc (Rop _ _),hx,mul_zero,mul_zero]
    exact ⟨rfl,rfl⟩
  obtain ⟨hl,hr⟩ := hz 0
  simp only [mark,dualMark,add_mul,sub_mul,mul_assoc,hx,sub_zero,add_zero] at hl hr
  have ee := cm (.product W.E W.E) (Finset.mem_insert_self _ _)
  rw [tests,W.projE.sq] at ee
  have de : d W.E*y=0 := by
    calc
      _ = (Rop B W.E*d W.E+L B W.E*d W.E)*y := congrArg (· * y) ee
      _ = _ := by rw [add_mul,mul_assoc,mul_assoc (L _ _),sub_eq_zero.mp hr,hl]
  rw [de,mul_zero,zero_add] at hl
  exact recover B hP h0 bv fix hq de hl

/-- Only certified base tables and the observed five-projection table enter
the derivation of the paired flag. -/
theorem force_paired_of_certified (hMF : S5.Amplifications T) (hP : Row W.X 1 P)
    (hBase : S5.CertifiedBase F T e W P) (low : Short10 T W) : PairedFlag4 F W.X P := by
  have hm := certified_ceiling hMF hP hBase (central_G hP) (gen_G hP) valid_empty
    (price_zero T W P (G W P))
  have hc := coarse_bounds hP (le_refl 0) (master_of_ceiling hP hm)
  have htiers := tiers hP hc (no_tier7 hMF low hP hc)
  have ht : 8 ≤ tier W P := by rcases htiers with ⟨h,_⟩|⟨h,_⟩ <;> omega
  choose U hu gu using certified_active hP hc
  choose V K f hh using fun a => build_columns W P a (hu a)
  let lam := ∑ a, F.tr (K a)
  have hl : 0 ≤ lam := Finset.sum_nonneg (fun a _ => F.traceFacts.nonneg (hh a).core)
  have h (a b j) : tier W P=8 ∧ bonus W P a b j=0 ∧ (∀ l, F.tr (P l)=1/4) := by
    have bound (mode : Bool) := master_of_ceiling hP
      (certified_ceiling hMF hP hBase (fun c => (hu c).cut) gu (valid_priced gu hh)
        (certified_price T hP hc hu hh a b j mode))
    have finish (mode : Bool)
        (hk : totalLoss W P a b j true lam ≤ totalLoss W P a b j mode lam)
        (hz : totalLoss W P a b j false lam ≤ totalLoss W P a b j mode lam) :
        tier W P=8 ∧ bonus W P a b j=0 ∧ (∀ l, F.tr (P l)=1/4) := by
      obtain ⟨h8,_,_,_,h0,_,he⟩ := tier8_equalities hP hc (bound mode)
        (convex_cost W P (B := budget W P) (ξ := bonus W P a b j) hl hk hz)
        (bonus_nn W P a b j) hl ht
      exact ⟨h8,h0,he⟩
    rcases le_total (totalLoss W P a b j true lam) (totalLoss W P a b j false lam) with h|h
    · exact finish false h le_rfl
    · exact finish true le_rfl h
  obtain ⟨h8,_,he⟩ := h 0 0 0
  rcases htiers with ⟨h9,_⟩|⟨_,j,⟨a,b,hab,ha,hb'⟩,_⟩
  · omega
  refine ⟨hP,he,a,b,j,hab,?_⟩
  have hj := D_symm hP.toPartition j
  dsimp only
  rw [W.X_def,W.X_def]
  exact ⟨flip_full (qHalf W a).1 (qHalf W a).2 hj.1 hj.2
    (bonus_zero hab ha hb' (h a b j).2.1),flip_full (qHalf W b).1 (qHalf W b).2 hj.1 hj.2
      (bonus_zero hab.symm hb' ha (h b a j).2.1)⟩

end Compression.LowerFive.Bridge345
