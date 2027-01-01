import LowerFive.S3_Selection
import LowerFive.S3_MarkRules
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
variable {d : M → B.MN} {w v : B.MN}

def momentRules (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) :=
  insert (.plus 0 0) (Finset.univ.biUnion fun j => productRules W.E (Tj W P a j) W.E)

theorem common_moment {a j : Fin 3} {u : M}
    (cm : Checks B d (markRules W)) (ck : Checks B d (momentRules W P a))
    (fix : ∀ x ∈ generators W P a u, adjust B d v x=0) (hw : box B W.E W.E*w=w) :
    moment B W.E (Tj W P a j) (mark B W.E (d W.E) w v) (dualMark B W.E (d W.E) w v) =
      d (comp W.E (D P j)) - Rop B (comp W.E (D P j))*(d W.E+w) -
        L B (comp W.E (D P j))*(d W.E-w) := by
  rw [moment_formula B cm (fix (Tj W P a j) (by simp [generators]))
    (fun r hr => ck r (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
      ⟨j,Finset.mem_univ _,hr⟩))) hw]
  have eq : comp W.E (Tj W P a j)=comp W.E (D P j) := by
    rw [Tj,comp,comp,comp,mul_assoc W.E _ W.E,mul_assoc _ (W.Q a) W.E,(qPiece W a).left,
      ← mul_assoc W.E,← mul_assoc W.E,(qPiece W a).right]
  rw [eq]

theorem extra_kill {a i b k : Fin 3} {u : M} {I J y : B.MN}
    (hP : Row W.X 1 P) (ck : Checks B d (momentRules W P a))
    (fix : ∀ x ∈ generators W P a u, adjust B d v x=0)
    (di : Rop B W.E*I=I) (de : adjust B d v W.E=I+J)
    (t : Rop B (Tj W P a k * W.E)*(J*y)=0) :
    Rop B (extra W P i b k a)*(J*y)=0 := by
  unfold extra
  split
  · apply supportR
    split
    next h =>
      have c := adjust_check B v ck
      have rt := extra_zero B W.projE (Tj_sa hP a k) h
        (c _ (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
          ⟨k,Finset.mem_univ _,Finset.mem_insert_self _ _⟩)))
        (jet_nil B (c _ (Finset.mem_insert_self _ _))) di de
        (fix _ (by simp [generators]))
      rw [← mul_assoc,rt,zero_mul]
    · exact t
  · rw [r_zero,zero_mul]

theorem recover_V {a : Fin 3} {U V K : M} {h : Fin 4 → M} {x : B.MN}
    (hh : Columns W P a U V K h) (hv : Rop B V*x=x)
    (hz : ∀ l, Rop B (col W P a l * W.E)*x=0) : x=0 := by
  have hu : Rop B U*x=x := by
    calc
      Rop B U*x = Rop B U*(Rop B V*x) := by rw [hv]
      _ = x := by rw [← mul_assoc,← r_mul,hh.span.right,hv]
  obtain ⟨b,r⟩ := hh.rep
  suffices Rop B V*x=0 from hv.symm.trans this
  rw [r]
  apply supportR
  rw [r_sum,Finset.sum_mul]
  apply Finset.sum_eq_zero
  intro i _
  rw [r_mul,mul_assoc,mul_assoc U,r_mul,mul_assoc (Rop B (col W P a i * W.E)),
    hu,hz,mul_zero]

theorem fix_V {q V X : M} {x : B.MN} (hq : Rop B q*x=x)
    (ht : Rop B (q-V-X)*x=0) (hx : Rop B X*x=0) : Rop B V*x=x := by
  rw [r_sub,r_sub,sub_mul,sub_mul,hq,hx,sub_zero,sub_eq_zero] at ht
  exact ht.symm


theorem pay_moments (W : CommonPieceWitness F e) (P : Fin 4 → M)
    {I J : Fin 3 → B.MN} (pi : ∀ a,pin B*I a=I a) (pj : ∀ a,pin B*J a=J a)
    (bi : ∀ a,box B (W.Q a) W.E*I a=I a) (bj : ∀ a,box B W.E (W.Q a)*J a=J a) :
    Pay B (∑ j,toll W P j) (fun y => ∀ j, (∀ a, ¬small W P a j) →
      moment B W.E (Tj W P 0 j) (I 0) (J 0)*y=0) := by
  apply pay_sum
  intro j
  unfold toll
  by_cases h : ∀ a, ¬small W P a j
  · rw [if_pos h]
    have t := moment_box B (t:=Tj W P 0 j) (qHalf W 0).1 W.projE (bi 0) (bj 0)
    apply (pay_box B W.projE W.projE (moment_pin B (E:=W.E) (t:=Tj W P 0 j)
      (pi 0) (pj 0))).mono (by rw [W.trE,sq])
    intro y h' _
    rwa [← mul_assoc,t] at h'
  · rw [if_neg h]
    have hp : Projection (0:B.MN) := ⟨zero_mul _,star_zero _⟩
    exact ⟨0,by simp [cost,B.FN.rk_proj hp],fun _ _ t => (h t).elim⟩

theorem read_moment {p t : M} {I J y : B.MN} (hi : I*y=0) :
    moment B p t I J*y = Rop B (t*p)*(J*y) := by
  rw [moment,add_mul,mul_assoc,mul_assoc,hi,mul_zero,add_zero]


theorem recover_marks (hP : Row W.X 1 P) (hc : Coarse W P)
    {U V K : Fin 3 → M} {f : Fin 3 → Fin 4 → M}
    (hu : ∀ a, ActiveOn W P a (U a))
    (hh : ∀ a, Columns W P a (U a) (V a) (K a) (f a))
    (i b k : Fin 3) {I J : Fin 3 → B.MN}
    (bj : ∀ a, box B W.E (W.Q a)*J a=J a)
    (base : ∀ a, moment B W.E (W.Q a) (I a) (J a)=0)
    (common : ∀ a c j, moment B W.E (Tj W P a j) (I a) (J a) =
      moment B W.E (Tj W P c j) (I c) (J c))
    {y : B.MN}
    (xk : ∀ a, Rop B (Tj W P a k*W.E)*(J a*y)=0 →
      Rop B (extra W P i b k a)*(J a*y)=0)
    (rows : ∀ a, I a*y=0 ∧ Rop B (W.Q a-V a-extra W P i b k a)*(J a*y)=0)
    (paid : ∀ j, (∀ a, ¬small W P a j) → moment B W.E (Tj W P 0 j) (I 0) (J 0)*y=0) :
    ∀ a, I a*y=0 ∧ J a*y=0 := by
  have q (a) : Rop B (W.Q a)*(J a*y) = J a*y := by
    rw [← mul_assoc,(box_fix B W.projE (qHalf W a).1 (bj a)).2]
  have all (a j) : Rop B (Tj W P a j * W.E)*(J a*y)=0 := by
    rw [← read_moment B (rows a).1]
    by_cases full : ∀ a, ¬small W P a j
    · rw [common a 0,paid j full]
    · obtain ⟨c,hs,hx⟩ := has_spare hP hc i b k full
      have hv := fix_V B (q c) (rows c).2 (by rw [hx,r_zero,zero_mul])
      have vt : V c*Tj W P c j=0 := by
        rw [← (hh c).span.right,mul_assoc,off_T (hu c) hs,mul_zero]
      rw [common a c,read_moment B (rows c).1,← hv,← mul_assoc,← r_mul,← mul_assoc (V c),vt,
        zero_mul,r_zero,zero_mul]
  intro a
  refine ⟨(rows a).1,recover_V B (hh a) (fix_V B (q a) (rows a).2 (xk a (all a k))) ?_⟩
  intro l
  cases l using Fin.cases with
  | zero =>
    simp only [col,Fin.cons_zero]
    rw [← read_moment B (rows a).1,base,zero_mul]
  | succ j => simpa [col] using all a j

