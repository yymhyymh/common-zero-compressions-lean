import LowerFive.S3_Deriv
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

/-- In the complementary half corners the common zero piece is maximal. -/
theorem meetE (W : CommonPieceWitness F e) : ∀ u, Piece u (W.Q 0) → Piece u (W.Q 1) → Piece u W.E := by
  have h := qHalf W
  obtain ⟨m,h₀,h₁,hm,ht,_⟩ := U06.meet F (h 0).1 (h 1).1
  obtain ⟨n,g₁,g₀,_,gt,_⟩ := U06.meet F (complP (h 1).1) (complP (h 0).1)
  have eq : F.tr m = F.tr n := by
    rw [sub_sub_cancel,show W.Q 0*(1-W.Q 1) = star ((1-W.Q 1)*W.Q 0) by
      rw [star_mul,(h 0).1.sa,star_sub,star_one,(h 1).1.sa],F.rk_star,map_sub,F.traceFacts.one,
      (h 1).2] at gt
    rw [(h 0).2] at ht
    linarith
  have qn (i : Fin 3) (g : Piece n (1-W.Q i)) : W.Q i * n=0 := by
    have hh := g.left
    rwa [sub_mul,one_mul,sub_eq_self] at hh
  have en : W.E*n=0 := by rw [← (qPiece W 0).right,mul_assoc,qn 0 g₀,mul_zero]
  have hn : Piece n W.w := subOfFix g₀.proj (by rw [W.w_def]; exact complP W.projE)
    (by rw [W.w_def,sub_mul,one_mul,en,sub_zero])
  have zn (i) (g : Piece n (1-W.Q i)) : W.q i * n=0 := by
    have hh := qn i g
    rwa [W.Q_def,add_mul,en,zero_add] at hh
  obtain ⟨f,hf,tf,_,_,big⟩ := W.pair_f 0 1 (by decide)
  have le := F.piece_trace (big n hn (zn 0 g₀) (zn 1 g₁)) hf.proj
  have em := hm W.E (qPiece W 0) (qPiece W 1)
  have he := F.piece_eq em h₀.proj (le_antisymm (F.piece_trace em h₀.proj)
    (by rw [W.trE,eq,← tf]; exact le))
  intro u u₀ u₁
  rw [he]
  exact hm u u₀ u₁

theorem tr_amp (x : T.A) : B.FN.tr (B.ι x) = T.FA.tr x := by
  have ht : B.FN.tau (B.ι x) = T.FA.tau x := by
    calc
      _ = B.FN.tau ((∑ i, B.e i i) * B.ι x) := by rw [B.sum_e,one_mul]
      _ = _ := by
        rw [Finset.sum_mul,map_sum]
        simp only [B.tau_entry,if_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          nsmul_eq_mul,mul_inv_cancel_left₀ (by exact_mod_cast hn.ne' : (N : ℂ) ≠ 0)]
  exact congrArg Complex.re ht

def ampLeg (J : Leg F T.FA) : Leg F B.FN where
  f := B.ι.toAddMonoidHom.comp J.f
  unit := by change B.ι (J.f 1)=1; rw [J.unit,map_one]
  adj x := by change B.ι (J.f (star x))=star (B.ι (J.f x)); rw [J.adj,map_star]
  order := by
    rcases J.order with h|h
    · left; intro x y; exact (congrArg B.ι (h x y)).trans (map_mul _ _ _)
    · right; intro x y; exact (congrArg B.ι (h x y)).trans (map_mul _ _ _)
  trace x := (tr_amp B (J.f x)).trans (J.trace _)

theorem E_fixed (W : CommonPieceWitness F e) {x : B.MN} (h : Tangent B W.E x)
    (l : ∀ a, L B (W.Q a)*x=x) (r : ∀ a, Rop B (W.Q a)*x=x) : x=0 := by
  have hl : L B W.E*x=x := (ampLeg B (leftLeg T)).meet (qHalf W 0).1 (qHalf W 1).1
    W.projE (meetE W) (l 0) (l 1)
  have hr : Rop B W.E*x=x := (ampLeg B (rightLeg T)).meet (qHalf W 0).1 (qHalf W 1).1
    W.projE (meetE W) (r 0) (r 1)
  unfold Tangent at h
  rwa [hl,hr,add_eq_left] at h

/-- The null space on the positive half is sent into the negative half. -/
theorem flip_piece {p d h : M} (hp : Projection p) (hs : star d=d) (hd : d*d=1)
    (hh : Piece h p) (hz : p*d*h=0) : Piece (d*h*d) (1-p) ∧ F.tr (d*h*d) = F.tr h := by
  have g : Projection (d*h*d) := by
    constructor
    · calc
        _ = d*h*(d*d)*h*d := by simp only [mul_assoc]
        _ = _ := by rw [hd,mul_one,mul_assoc d h,hh.proj.sq]
    · rw [star_mul,star_mul,hs,hh.proj.sa,mul_assoc]
  constructor
  · refine subOfFix g (complP hp) ?_
    rw [sub_mul,one_mul,← mul_assoc p,← mul_assoc p,hz,zero_mul,sub_zero]
  · rw [F.traceFacts.cyclic _ d,← mul_assoc,hd,one_mul]

theorem flip_full {p d : M} (hp : Projection p) (ht : F.tr p=1/2)
    (hs : star d=d) (hd : d*d=1) (hz : comp p d=0) :
    ((2:ℝ) • p-1) * d * ((2:ℝ) • p-1) = -d := by
  obtain ⟨h,ht'⟩ := flip_piece (F := F) hp hs hd (show Piece p p from ⟨hp,hp.sq,hp.sq⟩) hz
  have eq := F.piece_eq h (complP hp) (by rw [ht',map_sub,F.traceFacts.one,ht]; norm_num)
  have he := congrArg (· * d) eq
  dsimp only at he
  rw [mul_assoc _ d d,hd,mul_one,sub_mul,one_mul] at he
  unfold comp at hz
  rw [sub_mul,one_mul,smul_mul_assoc,mul_sub,mul_one,mul_smul_comm,sub_mul,smul_mul_assoc,hz,he]
  module


theorem null_cost {p d h : M} (hp : Projection p) (ht : F.tr p = 1/2)
    (hs : star d = d) (hd : d*d=1) (hh : Piece h p) (hz : p*d*h=0)
    (trh : F.tr h = 1/2 - F.rk (comp p d)) {x : B.MN} (hx : pin B*x=x) :
    Pay B (1/4+F.rk (comp p d)*(1-F.rk (comp p d)))
      (fun y => Tangent B p (x*y) → L B p * (x*y)=0 ∧
        (L B (h*d) * (Rop B h * (x*y)) = 0 → x*y=0)) := by
  obtain ⟨hg,tg⟩ := flip_piece (F := F) hp hs hd hh hz
  have a := (pay_box B hp (complP hp) hx).and (pay_except B (complP hp) hp hg hh hx)
  refine a.mono (by rw [map_sub,F.traceFacts.one,tg,trh,ht]; exact le_of_eq (by ring)) ?_
  intro y hpay hy
  obtain ⟨ha,hb⟩ := tangent_parts B hp hy
  have l := ha.symm.trans hpay.1
  refine ⟨l,fun z => ?_⟩
  have r : Rop B p*(x*y) = box B (d*h*d) h * (x*y) := hb.symm.trans hpay.2
  unfold Tangent at hy
  rw [l,add_zero,r,box,mul_assoc d h d,l_mul,mul_assoc,mul_assoc,z,mul_zero] at hy
  exact hy.symm

def nullPoly {n : ℕ} (p d h : StarPoly n) := (h.mul p).mul (d.mul (p.mul h))

theorem null_eval {n : ℕ} {w : Fin n → M} {p d h : StarPoly n}
    (hh : Piece (eval w h) (eval w p)) (hz : eval w p * eval w d * eval w h = 0) :
    eval w (nullPoly p d h) = 0 := by
  rw [nullPoly,eval,eval,eval,eval,hh.left,mul_assoc (eval w h),← mul_assoc (eval w p),hz,mul_zero]

theorem null_jet {n : ℕ} {w : Fin n → M} {z : Fin (2*n) → B.MN} {p d h : StarPoly n}
    (hs : star (eval w d)=eval w d) (hp : Projection (eval w p))
    (hh : Piece (eval w h) (eval w p)) (hz : eval w p * eval w d * eval w h = 0)
    (jd : jet B w z d = 0) (jp : L B (eval w p) * jet B w z p = 0)
    (j : jet B w z (nullPoly p d h) = 0) :
    L B (eval w h * eval w d) * (Rop B (eval w h) * jet B w z p) = 0 := by
  have hz' := congrArg star hz
  rw [star_mul,star_mul,hh.proj.sa,hs,hp.sa,star_zero,← mul_assoc] at hz'
  have h0 : L B (eval w h) * jet B w z p = 0 := by
    rw [← hh.right,l_mul,mul_assoc,jp,mul_zero]
  simp only [nullPoly,jet_mul,eval,hh.left,hh.right,jd,mul_zero,h0,add_zero,zero_add] at j
  rw [← mul_assoc,← r_mul,← mul_assoc (eval w p),hz,r_zero,zero_mul,zero_add,
      ← mul_assoc,← l_mul,mul_add,← mul_assoc (L _ _) (L _ _),
      ← l_mul,hz',l_zero,zero_mul,add_zero] at j
  exact j


namespace Table
def gen {n : ℕ} (i : Fin n) := StarPoly.var i
def idem {n : ℕ} (i : Fin n) := subPoly ((gen i).mul (gen i)) (gen i)
def sa {n : ℕ} (i : Fin n) := subPoly (.varStar i) (gen i)
def emb (a : Fin 3) : Fin 8 := ⟨a.val+1,lt_of_lt_of_le (Nat.add_lt_add_right a.isLt 1) (by decide)⟩
def ker (a : Fin 3) : Fin 8 := ⟨a.val+5,Nat.add_lt_add_right a.isLt 5⟩
def cut : StarPoly 8 := subPoly ((gen 4).add (gen 4)) (.const 1)
def leftEq (a : Fin 3) := subPoly ((gen (emb a)).mul (gen 0)) (gen 0)
def rightEq (a : Fin 3) := subPoly ((gen 0).mul (gen (emb a))) (gen 0)
def nullEq (a : Fin 3) := nullPoly (gen (emb a)) cut (gen (ker a))
def entries (a : Fin 3) : List (StarPoly 8) :=
  [idem (emb a),sa (emb a),leftEq a,rightEq a,nullEq a]
def table : List (StarPoly 8) := [idem 0,sa 0,idem 4] ++ (List.ofFn entries).flatten

theorem entry_mem (a : Fin 3) {p} (hp : p ∈ entries a) : p ∈ table := by
  exact List.mem_append_right _ (List.mem_flatten.mpr ⟨entries a,
    List.mem_ofFn.mpr ⟨a,rfl⟩,hp⟩)

theorem eval_idem {n : ℕ} {w : Fin n → M} {i} (hp : Projection (w i)) :
    eval w (idem i) = 0 := by simp only [idem,eval_sub,gen,eval,hp.sq,sub_self]
theorem eval_sa {n : ℕ} {w : Fin n → M} {i} (hp : Projection (w i)) :
    eval w (sa i) = 0 := by rw [sa,eval_sub,gen,eval,eval,hp.sa,sub_self]
theorem eval_cut (w : Fin 8 → M) : eval w cut = (2:ℝ) • w 4-1 := by
  simp [cut,eval_sub,gen,eval,two_smul]

theorem jet_idem {n : ℕ} {w : Fin n → M} {z : Fin (2*n) → B.MN} {i}
    (h : jet B w z (idem i)=0) : Tangent B (w i) (z (ix i)) := by
  rwa [idem,jet_sub,gen,jet_mul,eval,jet_var,sub_eq_zero] at h
theorem jet_sa {n : ℕ} {w : Fin n → M} {z : Fin (2*n) → B.MN} {i}
    (h : jet B w z (sa i)=0) : z (ix' i)=z (ix i) := by
  rwa [sa,jet_sub,gen,jet_star,jet_var,sub_eq_zero] at h


structure Good (W : CommonPieceWitness F e) (w : Fin 8 → M) : Prop where
  E : w 0 = W.E
  Q : ∀ a, w (emb a) = W.Q a
  p : Projection (w 4)
  sub : ∀ a, Piece (w (ker a)) (W.Q a)
  kill : ∀ a, W.Q a * eval w cut * w (ker a) = 0
  tr : ∀ a, F.tr (w (ker a)) = 1/2 - F.rk (comp (W.Q a) (eval w cut))

variable {w : Fin 8 → M}
theorem Good.true_table (h : Good W w) : ∀ p ∈ table, eval w p = 0 := by
  have ep : Projection (w 0) := h.E.symm ▸ W.projE
  intro p hp
  rcases List.mem_append.mp hp with h1|h2
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at h1
    rcases h1 with rfl|rfl|rfl
    · exact eval_idem ep
    · exact eval_sa ep
    · exact eval_idem h.p
  obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp h2
  obtain ⟨a,rfl⟩ := List.mem_ofFn.mp hl
  have qp : Projection (w (emb a)) := by rw [h.Q]; exact (qHalf W a).1
  simp only [entries,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl
  · exact eval_idem qp
  · exact eval_sa qp
  · simp only [leftEq,eval_sub,gen,eval,h.E,h.Q,(qPiece W a).left,sub_self]
  · simp only [rightEq,eval_sub,gen,eval,h.E,h.Q,(qPiece W a).right,sub_self]
  · apply null_eval
    · simp only [gen,eval,h.Q]; exact h.sub a
    · rw [gen,gen,eval,eval,h.Q]; exact h.kill a

theorem Good.nulls (h : Good W w) {z : Fin (2*8) → B.MN}
    (sol : ∀ p ∈ table, jet B w z p = 0)
    (zero : z (ix 4) = 0) (a : Fin 3) (l : L B (W.Q a) * z (ix (emb a))=0) :
    L B (w (ker a) * eval w cut) * (Rop B (w (ker a)) * z (ix (emb a))) = 0 := by
  have hp : Projection (eval w (gen (emb a))) := by rw [gen,eval,h.Q]; exact (qHalf W a).1
  have hn := sol (nullEq a) (entry_mem a (by simp [entries]))
  have j := null_jet B (w := w) (z := z) (p := gen (emb a)) (d := cut) (h := gen (ker a))
    (by rw [eval_cut]; exact (reflection h.p).1) hp
    (by rw [gen,gen,eval,eval,h.Q]; exact h.sub a)
    (by rw [gen,gen,eval,eval,h.Q]; exact h.kill a)
    (by rw [cut,jet_sub,jet_add,gen,jet_var,zero,jet_const,add_zero,sub_self])
    (by rw [gen,eval,h.Q,jet_var]; exact l) hn
  rwa [gen,eval,gen,jet_var] at j

theorem Good.fixed (h : Good W w) {z : Fin (2*8) → B.MN}
    (sol : ∀ p ∈ table, jet B w z p = 0)
    (zero : ∀ a, z (ix (emb a))=0) :
    ∀ j : Fin (2*8), j.val < 8 → z j = 0 := by
  have he := jet_idem B (i := 0) (sol _ (by simp [table]))
  rw [h.E] at he
  have e₀ := E_fixed B W he (by
    intro a
    have b := sol (leftEq a) (entry_mem a (by simp [entries]))
    simpa only [leftEq,jet_sub,gen,jet_mul,eval,jet_var,h.Q,zero,mul_zero,
      zero_add,sub_eq_zero] using b) (by
    intro a
    have b := sol (rightEq a) (entry_mem a (by simp [entries]))
    simpa only [rightEq,jet_sub,gen,jet_mul,eval,jet_var,h.Q,zero,mul_zero,
      add_zero,sub_eq_zero] using b)
  have e₁ := (jet_sa B (i := 0) (sol _ (by simp [table]))).trans e₀
  have z' (a) := (jet_sa B (i := emb a) (sol _ (entry_mem a (by simp [entries])))).trans (zero a)
  intro j hj
  have hs : j = ix (0:Fin 8) ∨ j = ix' (0:Fin 8) ∨
      ∃ a : Fin 3, j = ix (emb a) ∨ j = ix' (emb a) := by
    exact (show ∀ i : Fin (2*8), i.val < 8 → i = ix (0:Fin 8) ∨ i = ix' (0:Fin 8) ∨
      ∃ a : Fin 3, i = ix (emb a) ∨ i = ix' (emb a) by decide) j hj
  rcases hs with rfl|rfl|⟨a,rfl|rfl⟩
  · exact e₀
  · exact e₁
  · exact zero a
  · exact z' a


def penalty (r : ℝ) := r*(1-r)

theorem Good.bound (h : Good W w) (hm : table.length ≤ N) (hk : 2*8 ≤ N) :
    matrixProjKerDim B hm hk (fun i k => dEval T w (table.get i) k)
      (Finset.univ.filter (fun k => k.val < 8)) ≤
    5/4 - 2*(F.tr (w 4)-1/2)^2 +
    ∑ a, penalty (F.rk (comp (W.Q a) (eval w cut))) := by
  let X := kernelMat B w table hm hk
  let d := rowAt B hk X
  have hp := pay_tangent B h.p (rowPin B hk X (ix 4))
  have hd : star (eval w cut) = eval w cut ∧ eval w cut * eval w cut=1 := by
    rw [eval_cut]
    exact reflection h.p
  have hc := pay_sum (fun a : Fin 3 => null_cost B (qHalf W a).1 (qHalf W a).2 hd.1 hd.2
    (h.sub a) (h.kill a) (h.tr a) (rowPin B hk X (ix (emb a))))
  let s := Finset.univ.filter (fun k : Fin (2*8) => k.val < 8)
  change cost B (coordProj B hk s * X) ≤ _
  apply Pay.bound
  apply (hp.and hc).mono
  · rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,penalty]
    push_cast
    exact le_of_eq (by ring)
  intro y hpay
  let z (k) := d k * y
  have sol : ∀ p ∈ table, jet B w z p = 0 := jet_kernel B w table hm hk y
  have hz : z (ix 4)=0 := hpay.1 (jet_idem B (sol _ (by simp [table])))
  have ha (a) : z (ix (emb a))=0 := by
    have t := jet_idem B (i := emb a) (sol _ (entry_mem a (by simp [entries])))
    rw [h.Q] at t
    obtain ⟨l,r⟩ := hpay.2 a t
    exact r (h.nulls B sol hz a l)
  apply coord_zero B hk s X y
  intro j hj
  exact h.fixed B sol ha j (Finset.mem_filter.mp hj).2

end Table
open Table

theorem rank_obstruction
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (hNoFlag : NoFlagDerivLowerBound F T e W)
    {p : M} (hp : Projection p) :
    let d := (2:ℝ) • p - 1
    let r := fun a => F.rk (comp (W.Q a) d)
    1/4 + 2*(F.tr p-1/2)^2-e-2*e^2 ≤ ∑ a, r a*(1-r a) := by
  intro d r
  choose H Hsub Hkill Htr Hmax using fun a => F.kernelIn (qHalf W a).1 (W.Q a*d)
  let aux : Fin 4 → M := Fin.cons p H
  let w : Fin (4+4) → M := fun i =>
    if h0 : i.val = 0 then W.E
    else if h1 : i.val < 4 then W.Q ⟨i.val - 1, by omega⟩
    else aux ⟨i.val-4,by omega⟩
  have wp : w 4 = p := rfl
  have wh (a) : w (ker a) = H a := by fin_cases a <;> rfl
  have wd : eval w cut = d := by rw [eval_cut,wp]
  have good : Good W w := by
    refine ⟨rfl,fun a => by fin_cases a <;> rfl,wp.symm ▸ hp,?_,?_,?_⟩
    · intro a; rw [wh]; exact Hsub a
    · intro a; rw [wh,wd]; exact Hkill a
    · intro a; rw [wh,wd,Htr,(qHalf W a).2]; rfl
  let n := table.length + 2*8
  have hn : 0 < n := by unfold n; exact Nat.add_pos_right _ (by decide)
  obtain ⟨B⟩ := hMF n hn
  have hm : table.length ≤ n := Nat.le_add_right _ _
  have hk : 2*8 ≤ n := Nat.le_add_left _ _
  have lower := hNoFlag 4 aux table good.true_table n hn B hm hk
  have h := le_trans lower (good.bound B hm hk)
  rw [wd,wp] at h
  change 3/2-e-2*e^2 ≤ 5/4 - 2*(F.tr p-1/2)^2 + ∑ a, r a*(1-r a) at h
  linarith

theorem not_all_small
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (hNoFlag : NoFlagDerivLowerBound F T e W)
    {p : M} (hp : Projection p) :
    ¬∀ a, F.rk (comp (W.Q a) ((2:ℝ) • p-1)) < 0.09 := by
  intro h
  have lo := rank_obstruction F T hMF e W hNoFlag hp
  let r := fun a => F.rk (comp (W.Q a) ((2:ℝ) • p-1))
  have hi : (∑ a, r a*(1-r a)) ≤ ∑ _ : Fin 3, (0.09:ℝ)*(1-0.09) := by
    apply Finset.sum_le_sum
    intro a _
    have ha : r a < 0.09 := h a
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ 1-0.09-r a by linarith)]
  have hh := le_trans lo hi
  norm_num at hh
  have he := W.he_le
  norm_num at he
  nlinarith [W.he_pos,sq_nonneg (F.tr p-1/2),mul_self_le_mul_self W.he_pos.le he]

