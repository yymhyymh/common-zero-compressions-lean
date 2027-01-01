import LowerFive.S3_KernelLoss
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical
variable {U V K : M} {h : Fin 4 → M} {a : Fin 3}

def selected (W : CommonPieceWitness F e) (P : Fin 4 → M) (i b k a : Fin 3) :=
  a=i ∧ (i ≠ b ∧ small W P i k ∧ small W P b k)

def extra (W : CommonPieceWitness F e) (P : Fin 4 → M) (i b k a : Fin 3) :=
  if selected W P i b k a then
    F.ls (if Tj W P a k * W.E = 0 then Tj W P a k else Tj W P a k * W.E)
  else 0

theorem extra_trace (W : CommonPieceWitness F e) (P : Fin 4 → M) (i b k : Fin 3) :
    e*(∑ a,F.tr (extra W P i b k a)) = bonus W P i b k := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · simp only [extra,selected,true_and,bonus]
    split_ifs <;> simp [II1.rk]
  · exact fun a _ ha => by simp [extra,selected,ha]

theorem has_spare (hP : Row W.X 1 P) (hc : Coarse W P) (i b k : Fin 3) {j : Fin 3}
    (h : ¬ ∀ a, ¬small W P a j) :
    ∃ a, small W P a j ∧ extra W P i b k a=0 := by
  obtain ⟨a,ha⟩ := not_forall.mp h
  have hs := not_not.mp ha
  by_cases t : selected W P i b k a
  · obtain ⟨rfl,ab,hk,hb⟩ := t
    rw [unique_small hP hc hs hk]
    exact ⟨b,hb,by simp [extra,selected,ab.symm]⟩
  · exact ⟨a,hs,if_neg t⟩

theorem off_T (hu : ActiveOn W P a U) {k} (hk : small W P a k) : U*Tj W P a k=0 := by
  simpa [col] using hu.off k.succ (by simp [active,hk])

theorem extra_piece (hu : ActiveOn W P a U) (i b k : Fin 3) :
    Piece (extra W P i b k a) (W.Q a) ∧ U * extra W P i b k a=0 := by
  unfold extra
  split
  next hs =>
    have t := off_T hu (k:=k) (hs.1.symm ▸ hs.2.2.1)
    split
    · exact ⟨(F.ls_spec _).least _ (qHalf W a).1 (Tj_corner W P a k).1,
        U12.cancelSupport F (F.ls_spec _) t⟩
    · exact ⟨(F.ls_spec _).least _ (qHalf W a).1 (by rw [← mul_assoc,(Tj_corner W P a k).1]),
        U12.cancelSupport F (F.ls_spec _) (by rw [← mul_assoc,t,zero_mul])⟩
  · exact ⟨⟨⟨zero_mul _,star_zero _⟩,zero_mul _,mul_zero _⟩,mul_zero _⟩

theorem tail_piece (hP : Row W.X 1 P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) {X : M} (hx : Piece X (W.Q a)) (ux : U*X=0) :
    Piece (W.Q a - V - X) (W.Q a) ∧ Piece (U-V) (W.Q a - V - X) := by
  have uq := hu.cut.1.trans (G_piece hP a)
  have vq := hh.span.trans uq
  have qp := (vq.compl (qHalf W a).1)
  have vx : V*X=0 := by rw [← hh.span.right,mul_assoc,ux,mul_zero]
  have xt : Piece X (W.Q a-V) := subOfFix hx.proj qp.proj (by rw [sub_mul,hx.left,vx,sub_zero])
  have hp := xt.compl qp.proj
  refine ⟨hp.trans qp,subOfFix (hh.span.compl uq.proj).proj hp.proj ?_⟩
  have xu : X*U=0 := by simpa [hx.proj.sa,uq.proj.sa] using congrArg star ux
  have xv : X*V=0 := by simpa [hx.proj.sa,vq.proj.sa] using congrArg star vx
  rw [sub_mul,sub_mul,mul_sub,mul_sub,mul_sub,uq.left,vq.left,hh.span.right,
    vq.proj.sq,xu,xv,sub_self,sub_self,sub_zero,sub_zero]

/-- A common trace bound leaves room to charge the two directions separately. -/
theorem slices (hP : Row W.X 1 P) (hc : Coarse W P) (hu : ActiveOn W P a U)
    (hh : Columns W P a U V K h) :
    ∃ S : Fin 4 → M, (∀ l, Piece (S l) (U-V)) ∧ (∀ l, Piece (S l) (R W P a l)) ∧
      (∀ l, S l * W.E=0) ∧ (∀ l, 0.249 ≤ F.tr (S l)) ∧
      (∀ l k, l≠k → NoMeet (S l) (S k)) := by
  have sub := (hh.span.compl hu.cut.1.proj).trans hu.cut.1
  choose S hr hs _ _ ht using fun l =>
    U06.meet_in F (G_piece hP a).proj (GR_piece hP a l).1 sub
  refine ⟨S,hs,fun l => (hr l).trans (GR_piece hP a l).2.1,?_,?_,?_⟩
  · intro l
    have hv := hh.full 0
    simp only [col,Fin.cons_zero,(hu.cut.1.trans (G_piece hP a)).right] at hv
    have t : (U-V)*W.E=0 := by
      rw [sub_mul,sub_eq_zero,← hv,← mul_assoc V,hh.span.right]
    rw [← (hs l).right,mul_assoc,t,mul_zero]
  · intro l
    have t := ht l
    rw [(GR_piece hP a l).2.2,map_sub,G_trace hP] at t
    have big := hu.large
    unfold theta at big
    linarith only [t,big,span_bound hh,hc.mass a,(e_range W).1]
  · intro l k hlk u ul uk
    exact GR_disjoint hP a l k hlk u (ul.trans (hr l)) (uk.trans (hr k))


def toll (W : CommonPieceWitness F e) (P : Fin 4 → M) (j : Fin 3) :=
  if ∀ a, ¬small W P a j then e^2 else 0

theorem tier_count (W : CommonPieceWitness F e) (P : Fin 4 → M) :
    ∑ a,(count W P a : ℝ)*e^2 = budget W P + ∑ j,toll W P j := by
  have col_count (j) : nActive W P j = (min 2 (nActive W P j)) +
      (if ∀ a, ¬small W P a j then 1 else 0 : ℕ) := by
    by_cases hj : ∀ a, ¬small W P a j
    · simp [nActive,hj]
    · have t : nActive W P j < 3 := by
        apply lt_of_le_of_ne
        · exact (Finset.card_le_univ _).trans (by simp)
        · intro h
          have u : Finset.univ.filter (fun a => ¬small W P a j) = Finset.univ :=
            Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by
              change _ ≤ nActive W P j
              rw [h]; simp)
          exact hj fun a => (Finset.mem_filter.mp (show a ∈ Finset.univ.filter (fun y => ¬small W P y j) by rw [u]; simp)).2
      rw [if_neg hj]; omega
  have sum : ∑ a,count W P a = tier W P + ∑ j : Fin 3,(if ∀ a, ¬small W P a j then 1 else 0 : ℕ) := by
    have row (a) : count W P a=1+∑ j,(if ¬small W P a j then 1 else 0 : ℕ) := by
      calc
        count W P a = ∑ l,(if active W P a l then 1 else 0 : ℕ) := by simp [count,Finset.sum_boole]
        _ = _ := by rw [Fin.sum_univ_succ]; simp [active]
    simp only [row,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      smul_eq_mul,mul_one]
    rw [Finset.sum_comm]
    have u (j) : ∑ a,(if ¬small W P a j then 1 else 0 : ℕ) = nActive W P j := by
      simp only [nActive,Finset.sum_boole,Nat.cast_id]
    simp only [u]
    rw [Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl (fun j _ => col_count j),
      Finset.sum_add_distrib,tier,add_assoc]
  rw [← Finset.sum_mul,← Nat.cast_sum,sum,Nat.cast_add,add_mul,Nat.cast_sum,Finset.sum_mul]
  unfold budget
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  unfold toll
  split <;> simp

def reduction (W : CommonPieceWitness F e) (P : Fin 4 → M) (mode : Bool) (lam : ℝ) :=
  if mode then (theta/16-20*e)*lam else 1.12/3 * Z W P

def totalLoss (W : CommonPieceWitness F e) (P : Fin 4 → M) (i b k : Fin 3) (mode : Bool) (lam : ℝ) :=
  budget W P - e*lam + bonus W P i b k +
    if mode then (theta/16-20*e)*lam else 1.12*Z W P

theorem cost_balance {u v k' : Fin 3 → M} {f : Fin 3 → Fin 4 → M}
    (hh : ∀ a, Columns W P a (u a) (v a) (k' a) (f a)) (i b k : Fin 3) (mode : Bool) :
    (∑ a, (e-e*F.tr (v a)-e*F.tr (extra W P i b k a)-reduction W P mode (F.tr (k' a))))
      + ∑ j,toll W P j =
      3*e-totalLoss W P i b k mode (∑ a,F.tr (k' a)) := by
  have h (a) : e*F.tr (v a)=(count W P a:ℝ)*e^2-e*F.tr (k' a) := by rw [(hh a).mass]; ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat,tier_count,← Finset.mul_sum,extra_trace]
  unfold totalLoss reduction
  cases mode <;> simp only [Bool.false_eq_true,if_false,if_true,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] <;> ring

