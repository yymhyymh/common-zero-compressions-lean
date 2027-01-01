import LowerFive.Bridge345Cells
import LowerFive.Ch07_08_09_10_11_ForcePaired

/-! Construction of the certified row data. The common column range is
intrinsic even though a choice of coordinates on the column kernel is not.
The rule for the range uses no partial isometries. -/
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

variable {a : Fin 3} {U V K : M} {h : Fin 4 → M}

theorem Gen.compression {p q : M} (hp : Gen W P p) (hq : Gen W P q) : Gen W P (comp p q) :=
  (hp.mul hq).mul hp

theorem gen_D (j : Fin 3) : Gen W P (D P j) :=
  (((Gen.flag 0).add (.flag j.succ)).scale 2).sub .one

theorem gen_T (a j : Fin 3) : Gen W P (Tj W P a j) :=
  (Gen.Q a).compression (gen_D j)

theorem gen_col (a : Fin 3) (i : Fin 4) : Gen W P (col W P a i) := by
  cases i using Fin.cases with
  | zero => exact Gen.Q a
  | succ j => simpa only [col,Fin.cons_succ] using gen_T (W := W) (P := P) a j

theorem gen_G (hP : Row W.X 1 P) (a : Fin 3) : Gen W P (G W P a) :=
  (Gen.Q a).sub (Gen.sum _ fun i _ => (gen_T a i.1).point (Tj_sa hP a i.1) (point i.2))

theorem gen_generators (hu : Gen W P U) : ∀ x ∈ generators W P a U, Gen W P x := by
  intro x hx
  simp only [generators,Finset.mem_insert,Finset.mem_image] at hx
  rcases hx with rfl|rfl|⟨j,_,rfl⟩
  · exact .Q _
  · exact hu
  · exact gen_T _ _

/-- Enlarge any active cut to the largest cut in G annihilating the inactive
columns. Its defining positive operator involves only the given columns. -/
theorem certified_active (hP : Row W.X 1 P) (hc : Coarse W P) (a : Fin 3) :
    ∃ U, ActiveOn W P a U ∧ Gen W P U := by
  obtain ⟨A,hA⟩ := active_cut hP hc a
  let S := Finset.univ.filter (fun i => ¬active W P a i)
  let f := col W P a
  let d := ∑ i ∈ S, star (f i)*f i
  let k := 1 - F.rs d
  let g := G W P a
  have pg : Projection g := (G_piece hP a).proj
  have pk : Projection k := complP (F.rs_spec _).proj
  have dk : d*k=0 := by unfold k; rw [mul_sub,mul_one,(F.rs_spec d).fix,sub_self]
  have hd : star d=d := by simp [d,star_sum]
  have mem (i) : f i ∈ generators W P a g := by
    cases i using Fin.cases with
    | zero => exact Finset.mem_insert_self _ _
    | succ j => simp [f,col,generators]
  have comm (y) (hy : y ∈ generators W P a g) : k*y=y*k := by
    have cd : d*y=y*d := by
      unfold d
      rw [Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      have h := gen_rel hP (central_G hP a)
      rw [h.1 _ (mem i)]
      exact right_square (h.2 _ (mem i) _ hy)
    have hr : F.rs d*y=y*F.rs d := by
      rw [U06.rs_spectral]
      exact F.fc_commute (by simp) (by rw [hd,mul_assoc,cd,← mul_assoc,cd,mul_assoc])
        (chi_ok _ measurableSet_Ioi)
    unfold k
    rw [sub_mul,mul_sub,hr,one_mul,mul_one]
  have cg : k*g=g*k := comm g (by simp [generators])
  have pu : Projection (g*k) := by
    constructor
    · rw [mul_assoc,← mul_assoc k,cg,mul_assoc g k,pk.sq,← mul_assoc,pg.sq]
    · rw [star_mul,pk.sa,pg.sa,cg]
  have sub : Piece A (g*k) := by
    have da : d*A=0 := by
      unfold d
      rw [Finset.sum_mul]
      apply Finset.sum_eq_zero
      intro i hi
      have hz : f i*A=0 := (col_comm hP hA i).symm.trans (hA.off i (Finset.mem_filter.mp hi).2)
      rw [mul_assoc,hz,mul_zero]
    apply subOfFix hA.cut.1.proj pu
    rw [mul_assoc,show k*A=A by unfold k; rw [sub_mul,one_mul,cancelRS F da,sub_zero]]
    exact hA.cut.1.left
  have gd : Gen W P d := Gen.sum S fun i _ => (gen_col a i).starred.mul (gen_col a i)
  refine ⟨g*k,⟨⟨subOfFix pu pg (by rw [← mul_assoc,pg.sq]),?_⟩,
    hA.large.trans (F.piece_trace sub pu),?_,?_⟩,(gen_G hP a).mul gd.compl_rs⟩
  · intro j
    have c : g*Tj W P a j=Tj W P a j*g := G_comm_T hP a j
    rw [mul_assoc,comm _ (by simp [generators]),← mul_assoc,c,mul_assoc]
  · intro i hi
    apply (hA.live _ hi).trans
    have hb := F.rk_mul_right A (g*k*col W P a i)
    rwa [← mul_assoc,sub.right] at hb
  · intro i hi
    have hz := gram_zero F S f dk i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩)
    change g*k*f i=0
    rw [mul_assoc,comm _ (mem i),hz,mul_zero]

/-- The support of the Gram sum is the least common range of all columns. -/
theorem gen_range (hu : Gen W P U) (hh : Columns W P a U V K h) : Gen W P V := by
  let f (i) := U*col W P a i*W.E
  let b (i) := star (f i)
  let d := ∑ i, star (b i)*b i
  let r := F.rs d
  have pr : Projection r := (F.rs_spec _).proj
  have sub : Piece r V := by
    apply (F.rs_spec d).least _ hh.span.proj
    unfold d
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have h : b i*V=b i := by
      simpa only [star_mul,hh.span.proj.sa,b,f] using congrArg star (hh.full i)
    rw [mul_assoc,h]
  have dr : d*(1-r)=0 := by unfold r; rw [mul_sub,mul_one,(F.rs_spec _).fix,sub_self]
  have rev : Piece V r := by
    apply hh.least _ pr
    intro i
    have z := gram_zero F Finset.univ b dr i (Finset.mem_univ _)
    rw [mul_sub,mul_one,sub_eq_zero] at z
    simpa only [b,f,star_mul,pr.sa,star_star] using congrArg star z.symm
  have he : V=r := rev.right.symm.trans sub.left
  rw [he]
  apply Gen.rs
  apply Gen.sum
  intro i _
  have gb : Gen W P (b i) := ((hu.mul (gen_col a i)).mul .E).starred
  exact gb.starred.mul gb

def rangeRules (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (U V : M) :=
  Finset.univ.biUnion fun i => ({Rule.product U (col W P a i),
    Rule.product (U*col W P a i) W.E, Rule.product V (U*col W P a i*W.E)} : Finset (Rule M))

def pricedRules (W : CommonPieceWitness F e) (P : Fin 4 → M) (U V : Fin 3 → M) :=
  Finset.univ.biUnion fun a =>
    rangeRules W P a (U a) (V a) ∪ (sliceRules W P a ∪ momentRules W P a)


theorem valid_flag : Valid W P (flagRules P) := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact ⟨.zero,.zero⟩
  obtain ⟨i,_,ht⟩ := Finset.mem_biUnion.mp ht
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ht
  exact ⟨.flag i,.flag j⟩

theorem valid_marks : Valid W P (markRules W) := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact ⟨.E,.E⟩
  obtain ⟨i,_,ht⟩ := Finset.mem_biUnion.mp ht
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact ⟨.Q i,.E⟩
  · exact ⟨.E,.Q i⟩

theorem valid_product {x y z : M} (hx : Gen W P x) (hy : Gen W P y) (hz : Gen W P z) :
    Valid W P (productRules x y z) := by
  intro t ht
  simp only [productRules,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl
  · exact ⟨hx,hy⟩
  · exact ⟨hx.mul hy,hz⟩

theorem valid_half (a : Fin 3) : Valid W P (halfRules W P a) := by
  apply Valid.union
  · apply Valid.biUnion
    intro l _ t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact .flag l
    · exact valid_product (.flag l) (.Q a) (.flag l) t ht
  · apply Valid.biUnion
    intro j _
    apply Valid.union (valid_product (.Q a) (gen_D j) (.Q a))
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨.flag 0,.flag j.succ⟩
    · exact (Gen.flag 0).add (.flag j.succ)
    · exact ⟨gen_D j,.one⟩
    · trivial

theorem valid_slice (a : Fin 3) : Valid W P (sliceRules W P a) := by
  apply Valid.union (valid_half a)
  apply Valid.biUnion
  intro l _
  have hc : Gen W P (comp (W.Q a) (P l)) := (Gen.Q a).compression (.flag l)
  have hr : Gen W P (R W P a l) := hc.scale 2
  have hh : Gen W P (H W P l) := Gen.E.sub ((Gen.flag l).mul .E).rs
  apply Valid.union
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact hc
    · exact valid_product (.Q a) (.flag l) (.Q a) t ht
  · intro t ht
    simp only [edgeRules,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl|rfl
    · exact ⟨hr,hh⟩
    · exact ⟨hh,hr⟩
    · exact ⟨.E,hh⟩
    · exact ⟨hh,.E⟩
    · exact ⟨.zero,.zero⟩

theorem valid_moment (a : Fin 3) : Valid W P (momentRules W P a) := by
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact ⟨.zero,.zero⟩
  obtain ⟨j,_,ht⟩ := Finset.mem_biUnion.mp ht
  exact valid_product .E (gen_T a j) .E t ht

theorem valid_range (a : Fin 3) (hu : Gen W P U) (hv : Gen W P V) :
    Valid W P (rangeRules W P a U V) := by
  apply Valid.biUnion
  intro i _ t ht
  have hc := hu.mul (gen_col a i)
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl
  · exact ⟨hu,gen_col a i⟩
  · exact ⟨hc,.E⟩
  · exact ⟨hv,hc.mul .E⟩

theorem valid_priced {U V K : Fin 3 → M} {f : Fin 3 → Fin 4 → M}
    (gu : ∀ a, Gen W P (U a)) (hh : ∀ a, Columns W P a (U a) (V a) (K a) (f a)) :
    Valid W P (pricedRules W P U V) :=
  Valid.biUnion fun a _ => (valid_range a (gu a) (gen_range (gu a) (hh a))).union
    ((valid_slice a).union (valid_moment a))

open MulOpposite
variable (B : MatrixFactorData T.FA N hn) {d : M → B.MN} {v : B.MN}

/-- Differentiate V fᵢ = fᵢ for fᵢ = U colᵢ E. Multiplication by the
coefficients hᵢ is performed only after differentiation, so the right side
sums to zero by the actual kernel equation. -/
theorem range_diff (hh : Columns W P a U V K h)
    (fix : ∀ x ∈ generators W P a U, adjust B d v x=0)
    (ck : Checks B d (rangeRules W P a U V))
    {I J : B.MN} (he : adjust B d v W.E=I+J) (hj : L B W.E*J=J) :
    (1-L B V)*(∑ i, box B (U*col W P a i) (h i))*I=0 := by
  let D := adjust B d v
  let X (i) := U*col W P a i
  let f (i) := X i*W.E
  have check := adjust_check B v ck
  have per (i) : (1-L B V)*(box B (X i) (h i)*I)=Rop B (f i*h i)*D V := by
    have r (t) (ht : t ∈ ({Rule.product U (col W P a i),Rule.product (X i) W.E,
        Rule.product V (f i)} : Finset (Rule M))) : tests B D t :=
      check _ (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,ht⟩)
    have x0 : D (X i)=0 := by
      unfold X
      rw [r _ (Finset.mem_insert_self _ _),show D U=0 from fix U (by simp [generators]),
        show D (col W P a i)=0 from freeze_col B fix i,mul_zero,mul_zero,zero_add]
    have full : V*f i=f i := hh.full i
    have vj : (1-L B V)*(L B (X i)*J)=0 := by
      have vz : (1-L B V)*L B (X i*W.E)=0 := by
        rw [sub_mul,one_mul,← l_mul,show V*(X i*W.E)=X i*W.E from full,sub_self]
      rw [← hj,← mul_assoc (L _ _) (L _ _),← l_mul,← mul_assoc,vz,zero_mul]
    have dv : (1-L B V)*D (f i)=Rop B (f i)*D V := by
      have b := r (.product V (f i)) (by simp)
      rw [tests,full] at b
      rw [sub_mul,one_mul,sub_eq_iff_eq_add]
      exact b
    have di : D (f i)=L B (X i)*I+L B (X i)*J := by
      unfold f
      rw [r (.product (X i) W.E) (by simp),x0,mul_zero,zero_add,show D W.E=I+J from he,
        mul_add]
    rw [di,mul_add,vj,add_zero] at dv
    have hv : (1-L B V)*Rop B (h i)=Rop B (h i)*(1-L B V) := by
      rw [sub_mul,mul_sub,one_mul,mul_one,lr]
    rw [box,lr,mul_assoc (Rop _ _),← mul_assoc,hv,mul_assoc,dv,r_mul B (f i) (h i),mul_assoc]
  have hz : ∑ i, Rop B (f i*h i) = 0 := by
    have hsum : ∑ i, MulOpposite.op (f i*h i) = 0 :=
      (map_sum (MulOpposite.opAddEquiv : M ≃+ Mᵐᵒᵖ) (fun i => f i*h i) Finset.univ).symm.trans
        (by rw [show (∑ i, f i*h i)=0 from hh.eqn,map_zero])
    simp only [Rop,← map_sum,hsum,map_zero]
  rw [mul_assoc,Finset.sum_mul,Finset.mul_sum]
  change (∑ i, (1-L B V)*(box B (X i) (h i)*I))=0
  simp_rw [per]
  rw [← Finset.sum_mul,hz,zero_mul]

end Compression.LowerFive.Bridge345
