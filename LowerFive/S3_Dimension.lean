import LowerFive.S3_Finite
import LowerFive.S3_MasterBound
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

theorem pin_cost : cost B (pin B) = 1 := by
  have h := pinBoxTr B oneP oneP
  rw [box,l_one,r_one,one_mul,mul_one,F.traceFacts.one,mul_one] at h
  rw [cost,B.FN.rk_proj (pinP B)]
  exact h

theorem small_row {x : B.MN} (hx : pin B*x=x) : cost B x ≤ 1 := by
  rw [← pin_cost B]
  have h := B.FN.rk_mul_left (pin B) x
  rw [hx] at h
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem Pay.realize {α : Type*} [Fintype α] (v : α → B.MN) (p : ∀ i, pin B*v i=v i) :
    ∃ r, Projection r ∧ cost B r ≤ (Fintype.card α:ℝ) ∧
      ∀ y, r*y=0 ↔ ∀ i, v i*y=0 := by
  obtain ⟨r,hr⟩ := B.FN.supExists (Set.range fun i => B.FN.rs (v i)) (by
    rintro _ ⟨i,rfl⟩
    exact (B.FN.rs_spec _).proj)
  have iff' (y) : r*y=0 ↔ ∀ i, v i*y=0 := by
    constructor
    · intro h i
      have he := (hr.upper _ ⟨i,rfl⟩).right
      dsimp only at he
      rw [← (B.FN.rs_spec (v i)).fix,mul_assoc,← he,mul_assoc,h,mul_zero,mul_zero]
    · intro h
      have le := hr.least _ (complP (B.FN.ls_spec y).proj) (by
        rintro _ ⟨i,rfl⟩
        have z := U12.cancelSupport B.FN (B.FN.ls_spec y) (cancelRS B.FN (h i))
        have k := (B.FN.rs_spec (v i)).proj
        exact subOfFix k (complP (B.FN.ls_spec y).proj)
          (by rw [sub_mul,one_mul,rev_prod k (B.FN.ls_spec y).proj z,sub_zero]))
      rw [← le.right,mul_assoc,sub_mul,one_mul,(B.FN.ls_spec y).fix,sub_self,mul_zero]
  refine ⟨r,hr.proj,?_,iff'⟩
  have h (i) : Pay B 1 (fun y => v i*y=0) := ⟨v i,small_row B (p i),fun _ e => e⟩
  have t := pay_sum h
  apply Pay.bound
  exact t.mono (by simp) fun y h => (iff' y).mpr h

theorem reserve {α : Type*} [Fintype α] (f : α → M) (hf : ∀ i, Projection (f i))
    {r : B.MN} (hr : Projection r)
    (hsize : cost B r + (Fintype.card α:ℝ) ≤ N) :
    ∃ (w : α → B.MN) (s : B.MN), Projection s ∧
      cost B s = cost B r + ∑ i, F.tr (f i)^2 ∧
      (∀ i, pin B * w i=w i) ∧ (∀ i, box B (f i) (f i)*w i=w i) ∧
      ∀ y, s*y=0 ↔ r*y=0 ∧ ∀ i, w i*y=0 := by
  have go (u : Finset α) : ∃ (w : α → B.MN) (s : B.MN), Projection s ∧
      cost B s = cost B r + ∑ i ∈ u, F.tr (f i)^2 ∧
      (∀ i ∈ u, pin B * w i=w i) ∧ (∀ i ∈ u, box B (f i) (f i)*w i=w i) ∧
      (∀ y, s*y=0 ↔ r*y=0 ∧ ∀ i ∈ u, w i*y=0) := by
    induction u using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,r,hr,by simp⟩
    | @insert i u hi ih =>
      obtain ⟨w,s,hs,ts,hp,hq,kill⟩ := ih
      let t := pin B * box B (f i) (f i)
      have ht : Projection t := pinBoxP B (hf i) (hf i)
      have tt : (N:ℝ)*B.FN.tr t = F.tr (f i)^2 := by
        rw [pow_two]; exact pinBoxTr B (hf i) (hf i)
      have sub : B.FN.tr t ≤ B.FN.tr (1-s) := by
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < N)
        rw [tt,map_sub,B.FN.traceFacts.one,mul_sub,mul_one]
        have le (j) (_ : j ∈ insert i u) : F.tr (f j)^2 ≤ 1 := by
          nlinarith [F.traceFacts.nonneg (hf j),F.trace_le_one (hf j)]
        have l := Finset.sum_le_sum le
        rw [Finset.sum_const,nsmul_eq_mul,mul_one,Finset.sum_insert hi] at l
        have c : ((insert i u).card:ℝ) ≤ Fintype.card α :=
          by exact_mod_cast (Finset.card_le_univ (insert i u))
        rw [cost,B.FN.rk_proj hs] at ts
        linarith only [ts,l,c,hsize]
      obtain ⟨q,v,hq',hv⟩ := B.FN.compareProj ht (complP hs) sub
      have sq : s*q=0 := by
        have l := hq'.left
        rwa [sub_mul,one_mul,sub_eq_self] at l
      have sv := merge_proj hs hq'.proj sq
      have on : t*star v=star v := by
        simpa only [star_mul,ht.sa] using congrArg star hv.onSrc
      refine ⟨Function.update w i (star v),s+q,sv,?_,?_,?_,?_⟩
      · rw [cost,B.FN.rk_proj sv,map_add,← B.FN.trace_equiv hv,mul_add,tt,
          Finset.sum_insert hi]
        rw [cost,B.FN.rk_proj hs] at ts
        linarith only [ts]
      · intro j hj
        by_cases e : j=i
        · subst j
          rw [Function.update_self]
          calc
            _ = pin B * (t*star v) := by rw [on]
            _ = _ := by rw [← mul_assoc,show pin B*t=t by unfold t; rw [← mul_assoc,(pinP B).sq],on]
        · rw [Function.update_of_ne e]
          exact hp j ((Finset.mem_insert.mp hj).resolve_left e)
      · intro j hj
        by_cases e : j=i
        · subst j
          rw [Function.update_self]
          calc
            _ = box B (f i) (f i) * (t*star v) := by rw [on]
            _ = _ := by
              rw [← mul_assoc,show box B (f i) (f i)*t=t by
                unfold t; rw [← mul_assoc,← pinBox,mul_assoc,(boxP B (hf i) (hf i)).sq],on]
        · rw [Function.update_of_ne e]
          exact hq j ((Finset.mem_insert.mp hj).resolve_left e)
      · intro y
        have iff' : q*y=0 ↔ star v*y=0 := by
          constructor
          · intro e
            have h : star v*q=star v := by
              simpa only [star_mul,hq'.proj.sa] using congrArg star hv.onDst
            rw [← h,mul_assoc,e,mul_zero]
          · intro e; rw [← hv.final,mul_assoc,e,mul_zero]
        constructor
        · intro z
          obtain ⟨h1,h2⟩ := sum_zero_proj B.FN hs hq'.proj z
          obtain ⟨r0,w0⟩ := (kill y).mp h1
          refine ⟨r0,fun j hj => ?_⟩
          by_cases e : j=i
          · rw [e,Function.update_self]; exact iff'.mp h2
          · rw [Function.update_of_ne e]
            exact w0 j ((Finset.mem_insert.mp hj).resolve_left e)
        · rintro ⟨r0,w0⟩
          have h1 := (kill y).mpr ⟨r0,fun j hj => by
            have e : j≠i := by rintro rfl; contradiction
            simpa [e] using w0 j (Finset.mem_insert_of_mem hj)⟩
          have h2 := iff'.mpr (by simpa using w0 i (Finset.mem_insert_self _ _))
          rw [add_mul,h1,h2,add_zero]
  simpa using go Finset.univ


abbrev Tags := Option (Fin 3 × EndIndex)
def source (W : CommonPieceWitness F e) (P : Fin 4 → M) : Tags → M
  | none => W.E
  | some (a,i) => atom W P a i

theorem source_cost (W : CommonPieceWitness F e) (P : Fin 4 → M) :
    ∑ i, F.tr (source W P i)^2 = e^2 + ∑ a, c W P a := by
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [source,W.trE,c]

theorem with_sources (hP : Row W.X 1 P) (hn' : 32 ≤ N) {d : M → B.MN}
    (p : Pinned B d) (h : Large B W P d) :
    ∃ w : Tags → B.MN, (∀ i, pin B*w i=w i) ∧
      (∀ i, box B (source W P i) (source W P i)*w i=w i) ∧
      ∀ b, Pay B b (fun y => (∀ i, d (base W P i)*y=0) ∧ ∀ i, w i*y=0) →
        3/2-e-e^2 + (e^2 + ∑ a, c W P a) ≤ b := by
  obtain ⟨r,hr,low,equiv⟩ := Pay.realize B (fun i => d (base W P i)) (fun i => p _)
  have high := h (cost B r) ⟨r,le_rfl,fun y hy => (equiv y).mp hy⟩
  have hf (i) : Projection (source W P i) := by
    rcases i with _|⟨a,i⟩
    · exact W.projE
    · exact (atomPiece hP a i).proj
  have size : cost B r + (Fintype.card Tags : ℝ) ≤ N := by
    rw [show Fintype.card Tags=19 by decide]
    rw [Fintype.card_fin] at low
    have n : (32:ℝ) ≤ N := by exact_mod_cast hn'
    push_cast at *
    linarith
  obtain ⟨w,s,_,ts,hpin,hbox,hkill⟩ := reserve B _ hf hr size
  refine ⟨w,hpin,hbox,fun b hb => ?_⟩
  have hs : Pay B b (fun y => s*y=0) :=
    hb.mono le_rfl fun y hy => (hkill y).mpr ⟨(equiv y).mpr hy.1,hy.2⟩
  rw [source_cost] at ts
  linarith [hs.bound]

