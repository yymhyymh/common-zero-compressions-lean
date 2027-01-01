import ApprovedV2
import LowerFive.S3_Finite
import LowerFive.S5_Witnesses

/-! Finite closure under the operations that can be registered in S5.
Intermediate kernels are retained in the tuple, even if a pricing rule uses
only a polynomial in those kernels. -/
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

variable {x y : M} {s t : Finset M} {r : ℕ}

def Slot (W : CommonPieceWitness F e) (P : Fin 4 → M) (aux : Fin r → M) :=
  S5.Built F (S5.vars8 W P aux)
    (fun j => S5.dx j ∈ S5.coords (8+r) 16 ∧ S5.dxs j ∈ S5.coords (8+r) 16)

theorem slot_base (aux : Fin r → M) (j : Fin (8+r)) (hj : j.val < 8) :
    Slot W P aux j := by
  apply S5.Built.given
  simp only [S5.coords,Finset.mem_filter,Finset.mem_univ,true_and,S5.dx,S5.dxs]
  omega

def ClosedTable (W : CommonPieceWitness F e) (P : Fin 4 → M) (s : Finset M) : Prop :=
  ∀ {r : ℕ} (aux : Fin r → M), (∀ x ∈ s, ∃ i, S5.vars8 W P aux i = x) →
    ∀ i, S5.vars8 W P aux i ∈ s → Slot W P aux i

def Gen (W : CommonPieceWitness F e) (P : Fin 4 → M) (x : M) : Prop :=
  ∃ s : Finset M, x ∈ s ∧ ClosedTable W P s

theorem ClosedTable.union (hs : ClosedTable W P s) (ht : ClosedTable W P t) :
    ClosedTable W P (s ∪ t) := by
  intro r aux h i hi
  rcases Finset.mem_union.mp hi with hi|hi
  · exact hs aux (fun x hx => h x (Finset.mem_union_left _ hx)) i hi
  · exact ht aux (fun x hx => h x (Finset.mem_union_right _ hx)) i hi

theorem ClosedTable.extend (hs : ClosedTable W P s)
    (h : ∀ {r : ℕ} (aux : Fin r → M),
      (∀ z ∈ s, ∃ j, S5.vars8 W P aux j = z ∧ Slot W P aux j) →
      ∀ i, S5.vars8 W P aux i = x → Slot W P aux i) : Gen W P x := by
  refine ⟨insert x s,Finset.mem_insert_self ..,?_⟩
  intro r aux hc i hi
  have cov (z) (hz : z ∈ s) := hc z (Finset.mem_insert_of_mem hz)
  have prev := hs aux cov
  rcases Finset.mem_insert.mp hi with hi|hi
  · apply h aux _ i hi
    intro z hz
    obtain ⟨j,hj⟩ := cov z hz
    exact ⟨j,hj,prev j (hj.symm ▸ hz)⟩
  · exact prev i hi

theorem empty_closed : ClosedTable W P ∅ := by simp [ClosedTable]

theorem Gen.orig (W : CommonPieceWitness F e) (P : Fin 4 → M) (l : Fin 8) :
    Gen W P (base W P l) := by
  apply empty_closed.extend
  intro r aux _ i hi
  refine .poly (s := Slot W P aux) (a := .var (Fin.castAdd r l))
    (slot_base aux _ l.isLt) (fun _ h => h) ?_
  rw [hi,eval]
  simp only [S5.vars8,show (Fin.castAdd r l).val=l.val from rfl,base,dif_pos l.isLt]

theorem Gen.E : Gen W P W.E := Gen.orig W P 0
theorem Gen.Q (a : Fin 3) : Gen W P (W.Q a) := by
  convert Gen.orig W P (⟨a.val+1,by omega⟩) using 1
  fin_cases a <;> rfl
theorem Gen.flag (l : Fin 4) : Gen W P (P l) := by
  convert Gen.orig W P ⟨l.val+4,by omega⟩ using 1

theorem Gen.one : Gen W P 1 := by
  apply empty_closed.extend
  intro r aux _ i hi
  exact .poly (s := Slot W P aux) (a := .const 1) trivial (fun _ h => h)
    (by rw [hi,eval,one_smul])

theorem Gen.scale (hx : Gen W P x) (a : ℝ) : Gen W P (a • x) := by
  obtain ⟨s,hs,h⟩ := hx
  apply h.extend
  intro r aux prev i hi
  obtain ⟨j,hj,bj⟩ := prev x hs
  exact .poly (s := Slot W P aux) (a := .mul (.const a) (.var j))
    ⟨trivial,bj⟩ (fun _ h => h) (by rw [hi,eval,eval,eval,hj,smul_mul_assoc,one_mul,Complex.coe_smul])

theorem Gen.zero : Gen W P 0 := by
  simpa only [zero_smul] using (Gen.one (W := W) (P := P)).scale 0

theorem Gen.starred (hx : Gen W P x) : Gen W P (star x) := by
  obtain ⟨s,hs,h⟩ := hx
  apply h.extend
  intro r aux prev i hi
  obtain ⟨j,hj,bj⟩ := prev x hs
  exact .poly (s := Slot W P aux) (a := .varStar j) bj (fun _ h => h) (by rw [hi,eval,hj])

theorem Gen.compl_rs (hx : Gen W P x) : Gen W P (1 - F.rs x) := by
  obtain ⟨s,hs,h⟩ := hx
  apply h.extend
  intro r aux prev i hi
  obtain ⟨j,hj,bj⟩ := prev x hs
  exact .kernel (s := Slot W P aux) (p := .const 1) (d := .var j)
    trivial bj (fun _ h => h) (by rw [eval,one_smul]; exact oneP)
    (by rw [hi,eval,eval,hj,one_smul,mul_one])

theorem Gen.mul (hx : Gen W P x) (hy : Gen W P y) : Gen W P (x * y) := by
  obtain ⟨s,hs,h⟩ := hx
  obtain ⟨t,ht,g⟩ := hy
  apply ClosedTable.extend (h.union g)
  intro r aux prev i hi
  obtain ⟨j,hj,bj⟩ := prev x (Finset.mem_union_left _ hs)
  obtain ⟨k,hk,bk⟩ := prev y (Finset.mem_union_right _ ht)
  exact .poly (s := Slot W P aux) (a := .mul (.var j) (.var k))
    ⟨bj,bk⟩ (fun _ h => h) (by rw [hi,eval,eval,eval,hj,hk])

theorem Gen.add (hx : Gen W P x) (hy : Gen W P y) : Gen W P (x + y) := by
  obtain ⟨s,hs,h⟩ := hx
  obtain ⟨t,ht,g⟩ := hy
  apply ClosedTable.extend (h.union g)
  intro r aux prev i hi
  obtain ⟨j,hj,bj⟩ := prev x (Finset.mem_union_left _ hs)
  obtain ⟨k,hk,bk⟩ := prev y (Finset.mem_union_right _ ht)
  exact .poly (s := Slot W P aux) (a := .add (.var j) (.var k))
    ⟨bj,bk⟩ (fun _ h => h) (by rw [hi,eval,eval,eval,hj,hk])

theorem Gen.sub (hx : Gen W P x) (hy : Gen W P y) : Gen W P (x-y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using hx.add (hy.scale (-1))

theorem Gen.rs (hx : Gen W P x) : Gen W P (F.rs x) := by
  simpa only [sub_sub_cancel] using Gen.one.sub hx.compl_rs

theorem Gen.ls (hx : Gen W P x) : Gen W P (F.ls x) := by
  simpa only [← F.ls_star,star_star] using hx.starred.rs

theorem Gen.sum {ι : Type*} {f : ι → M} (s : Finset ι) (h : ∀ i ∈ s, Gen W P (f i)) :
    Gen W P (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem close_finite (h : ∀ x ∈ s, Gen W P x) :
    ∃ t, s ⊆ t ∧ ClosedTable W P t := by
  induction s using Finset.induction_on with
  | empty => exact ⟨∅,Finset.Subset.refl _,empty_closed⟩
  | @insert i s _ ih =>
    obtain ⟨a,ha,ca⟩ := h i (Finset.mem_insert_self ..)
    obtain ⟨b,hb,cb⟩ := ih (fun x hx => h x (Finset.mem_insert_of_mem hx))
    exact ⟨a ∪ b,Finset.insert_subset (Finset.mem_union_left _ ha)
      (hb.trans Finset.subset_union_right),ca.union cb⟩

theorem certified_cover (h : ∀ x ∈ s, Gen W P x) :
    ∃ (r : ℕ) (aux : Fin r → M) (idx : M → Fin (8+r)),
      (∀ x ∈ s, tuple W P aux (idx x) = x) ∧
      S5.Certified F (S5.vars8 W P aux) (S5.coords (8+r) 16) := by
  obtain ⟨t,sub,cl⟩ := close_finite h
  let r := Fintype.card (↥t)
  let j : (↥t) ≃ Fin r := Fintype.equivFin _
  let aux := fun i => (j.symm i).val
  let idx (x : M) : Fin (8+r) := if h : x ∈ t then Fin.natAdd 8 (j ⟨x,h⟩) else 0
  have ht (i : Fin r) : S5.vars8 W P aux (Fin.natAdd 8 i) = aux i := by
    simp only [S5.vars8,show (Fin.natAdd 8 i).val=8+i.val from rfl]
    split_ifs
    · omega
    · omega
    · omega
    · exact congrArg aux (Fin.ext (by dsimp; omega))
  have he (x) (hx : x ∈ t) : S5.vars8 W P aux (idx x) = x := by
    unfold idx
    rw [dif_pos hx,ht]
    simp [aux]
  refine ⟨r,aux,idx,fun x hx => he x (sub hx),S5.built_certified ?_⟩
  intro i
  by_cases hi : i.val < 8
  · exact slot_base aux i hi
  · apply cl aux (fun x hx => ⟨idx x,he x hx⟩)
    rw [S5.vars8,dif_neg (by omega),dif_neg (by omega),dif_neg hi]
    exact (j.symm _).property


def Inputs (W : CommonPieceWitness F e) (P : Fin 4 → M) : Rule M → Prop
  | .product x y | .plus x y => Gen W P x ∧ Gen W P y
  | .scale _ x => Gen W P x
  | .unit => True

def Valid (W : CommonPieceWitness F e) (P : Fin 4 → M) (s : Finset (Rule M)) :=
  ∀ t ∈ s, Inputs W P t

theorem rule_gen {t : Rule M} (ht : Inputs W P t) : ∀ z ∈ t.vars, Gen W P z := by
  cases t with
  | product x y =>
    simp only [Inputs] at ht
    simp [Rule.vars,Finset.forall_mem_insert,ht.1,ht.2,ht.1.mul ht.2]
  | plus x y =>
    simp only [Inputs] at ht
    simp [Rule.vars,Finset.forall_mem_insert,ht.1,ht.2,ht.1.add ht.2]
  | scale a x =>
    simp only [Inputs] at ht
    simp [Rule.vars,Finset.forall_mem_insert,ht,ht.scale a]
  | unit => simp [Rule.vars,Gen.one]

theorem Valid.union {s t : Finset (Rule M)} (hs : Valid W P s) (ht : Valid W P t) :
    Valid W P (s ∪ t) := Finset.forall_mem_union.mpr ⟨hs,ht⟩

theorem Valid.biUnion {ι : Type*} {s : Finset ι} {f : ι → Finset (Rule M)}
    (h : ∀ i ∈ s, Valid W P (f i)) : Valid W P (s.biUnion f) := by
  intro t ht
  obtain ⟨i,hi,ht⟩ := Finset.mem_biUnion.mp ht
  exact h i hi _ ht

theorem valid_empty : Valid W P ∅ := by simp [Valid]

/-- The finite differential test on a closed cover, with the same observed
base and the same dimension normalization as the original finite table. -/
theorem certified_table
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : S5.CertifiedBase F T e W P) {s : Finset (Rule M)} (hs : Valid W P s) :
    ∃ (N : ℕ) (hn : 0 < N) (B : MatrixFactorData T.FA N hn) (d : M → B.MN),
      32 ≤ N ∧ Pinned B d ∧ Checks B d s ∧ Large B W P d := by
  have allGen : ∀ z ∈ s.biUnion Rule.vars ∪ Finset.univ.image (base W P), Gen W P z := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · obtain ⟨t,ht,h⟩ := Finset.mem_biUnion.mp h
      exact rule_gen (hs _ ht) _ h
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      exact Gen.orig W P i
  obtain ⟨r,aux,j,hj,hcert⟩ := certified_cover allGen
  let w := tuple W P aux
  let g (x : M) := StarPoly.var (j x)
  have rule (t) (ht : t ∈ s) (x) (hx : x ∈ Rule.vars t) : eval w (g x)=x := by
    simp only [g,eval]
    exact hj x (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨t,ht,hx⟩))
  have orig (i : Fin 8) : eval w (g (base W P i)) = base W P i := by
    simp only [g,eval]
    exact hj _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))
  have same (i : Fin 8) : w (Fin.castAdd r i) = base W P i := by
    simp only [w,tuple,show (Fin.castAdd r i).val=i.val from rfl,base,dif_pos i.isLt]
  let eqs := s.toList.map (Rule.poly g) ++ (List.ofFn (baseTests g (base W P))).flatten
  have heqs : ∀ p ∈ eqs, eval w p=0 := by
    intro p hp
    rcases List.mem_append.mp hp with h|h
    · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
      exact rule_eval g w t (rule t (Finset.mem_toList.mp ht))
    · obtain ⟨l,hl,hp⟩ := List.mem_flatten.mp h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hl
      simp only [baseTests,List.mem_cons,List.not_mem_nil,or_false] at hp
      rcases hp with rfl|rfl
      · rw [eval_sub,orig,eval,same,sub_self]
      · rw [eval_sub,orig,eval,same,(base_proj hP i).sa,sub_self]
  let n := eqs.length + 2*(8+r) + 32
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨B⟩ := hMF n hn
  have hm : eqs.length ≤ n := by unfold n; omega
  have hk : 2*(8+r) ≤ n := by unfold n; omega
  let K := kernelMat B w eqs hm hk
  let u := rowAt B hk K
  let d (x) := jet B w u (g x)
  have all (p) (h : p ∈ eqs) : jet B w u p=0 := by
    simpa only [mul_one] using jet_kernel B w eqs hm hk 1 p h
  refine ⟨n,hn,B,d,by unfold n; omega,?_,?_,?_⟩
  · intro x
    simp only [d,g,jet_var]
    exact rowPin B hk K _
  · intro t ht
    apply rule_jet B g w u t (rule t ht)
    exact all _ (List.mem_append_left _ (List.mem_map.mpr ⟨t,Finset.mem_toList.mpr ht,rfl⟩))
  · intro b h
    have bound := hBase r aux eqs hcert heqs n hn B hm hk
    apply le_trans bound
    let S := Finset.univ.filter (fun k : Fin (2*(8+r)) => k.val < 16)
    change cost B (coordProj B hk S * K) ≤ b
    apply Pay.bound
    apply h.mono le_rfl
    intro y hy
    apply coord_zero B hk S K y
    intro k hks
    have h16 := (Finset.mem_filter.mp hks).2
    let i : Fin 8 := ⟨k.val/2,by omega⟩
    have ht (p) (hp : p ∈ baseTests g (base W P) i) : jet B w u p=0 :=
      all _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨_,
        List.mem_ofFn.mpr ⟨i,rfl⟩,hp⟩))
    have hd : u k = d (base W P i) := by
      have cases : k = ix (Fin.castAdd r i) ∨ k = ix' (Fin.castAdd r i) := by
        simp only [Fin.ext_iff,ix,ix',show (Fin.castAdd r i).val=i.val from rfl,i]; omega
      rcases cases with eq|eq
      · have h1 := ht (subPoly (.var (Fin.castAdd r i)) (g (base W P i))) (by simp [baseTests])
        rw [jet_sub,jet_var,sub_eq_zero] at h1
        exact (congrArg u eq).trans h1
      · have h1 := ht (subPoly (.varStar (Fin.castAdd r i)) (g (base W P i))) (by simp [baseTests])
        rw [jet_sub,jet_star,sub_eq_zero] at h1
        exact (congrArg u eq).trans h1
    exact (congrArg (· * y) hd).trans (hy i)

end Compression.LowerFive.Bridge345
