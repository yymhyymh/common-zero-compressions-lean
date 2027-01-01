import LowerFive.S3_Inner
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}
open StarPoly MulOpposite
section
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)

open scoped Classical

def Rule.vars : Rule M → Finset M
  | .product x y => {x,y,x*y}
  | .plus x y => {x,y,x+y}
  | .scale t x => {x,t • x}
  | .unit => {1}

def Rule.poly {n : ℕ} (g : M → StarPoly n) : Rule M → StarPoly n
  | .product x y => subPoly (g (x*y)) ((g x).mul (g y))
  | .plus x y => subPoly (g (x+y)) ((g x).add (g y))
  | .scale t x => subPoly (g (t • x)) ((StarPoly.const t).mul (g x))
  | .unit => subPoly (g 1) (.const 1)

theorem rule_eval {n : ℕ} (g : M → StarPoly n) (w : Fin n → M) (r : Rule M)
    (h : ∀ x ∈ r.vars, eval w (g x) = x) : eval w (r.poly g)=0 := by
  cases r with
  | product x y =>
    rw [Rule.poly,eval_sub,eval,h _ (by simp [Rule.vars]),h x (by simp [Rule.vars]),
      h y (by simp [Rule.vars]),sub_self]
  | plus x y =>
    rw [Rule.poly,eval_sub,eval,h _ (by simp [Rule.vars]),h x (by simp [Rule.vars]),
      h y (by simp [Rule.vars]),sub_self]
  | scale t x =>
    rw [Rule.poly,eval_sub,eval,h _ (by simp [Rule.vars]),h x (by simp [Rule.vars]),
      eval,Complex.coe_smul,smul_mul_assoc,one_mul,sub_self]
  | unit => rw [Rule.poly,eval_sub,eval,h _ (by simp [Rule.vars]),one_smul,sub_self]

theorem rule_jet {n : ℕ} (g : M → StarPoly n) (w : Fin n → M) (z : Fin (2*n) → B.MN)
    (r : Rule M) (h : ∀ x ∈ r.vars, eval w (g x) = x)
    (hz : jet B w z (r.poly g)=0) : tests B (fun x => jet B w z (g x)) r := by
  cases r with
  | product x y =>
    rw [Rule.poly,jet_sub,jet_mul,h x (by simp [Rule.vars]),h y (by simp [Rule.vars]),
      sub_eq_zero] at hz
    exact hz
  | plus x y =>
    rw [Rule.poly,jet_sub,jet_add,sub_eq_zero] at hz
    exact hz
  | scale t x =>
    rw [Rule.poly,jet_sub,jet_mul,jet_const,mul_zero,zero_add,eval,Complex.coe_smul,
      l_scale,l_one,smul_mul_assoc,one_mul,sub_eq_zero] at hz
    exact hz
  | unit => rwa [Rule.poly,jet_sub,jet_const,sub_zero] at hz

end
open scoped Classical
def base (W : CommonPieceWitness F e) (P : Fin 4 → M) (i : Fin 8) :=
  if h0 : i.val=0 then W.E
  else if h1 : i.val<4 then W.Q ⟨i.val-1,by omega⟩
  else P ⟨i.val-4,by omega⟩

theorem base_proj (hP : Row W.X 1 P) (i : Fin 8) : Projection (base W P i) := by
  unfold base
  split_ifs
  · exact W.projE
  · exact (qHalf W _).1
  · exact hP.proj _

def tuple (W : CommonPieceWitness F e) (P : Fin 4 → M) {r : ℕ} (aux : Fin r → M)
    (i : Fin (8+r)) :=
  if h0 : i.val=0 then W.E
  else if h1 : i.val<4 then W.Q ⟨i.val-1,by omega⟩
  else if h2 : i.val<8 then P ⟨i.val-4,by omega⟩
  else aux ⟨i.val-8,by omega⟩

theorem cover_vars (W : CommonPieceWitness F e) (P : Fin 4 → M) (s : Finset M) :
    ∃ (r : ℕ) (aux : Fin r → M) (idx : M → Fin (8+r)),
      ∀ x ∈ s, tuple W P aux (idx x) = x := by
  let r := Fintype.card (↥s)
  let j : (↥s) ≃ Fin r := Fintype.equivFin _
  let aux := fun i => (j.symm i).val
  refine ⟨r,aux,fun x => if h : x ∈ s then Fin.natAdd 8 (j ⟨x,h⟩) else 0,?_⟩
  intro x hx
  dsimp only
  rw [dif_pos hx]
  have ht (i : Fin r) : tuple W P aux (Fin.natAdd 8 i) = aux i := by
    simp only [tuple,show (Fin.natAdd 8 i).val=8+i.val from rfl]
    split_ifs
    · omega
    · omega
    · omega
    · exact congrArg aux (Fin.ext (by dsimp; omega))
  rw [ht]
  simp [aux]

def baseTests {n : ℕ} (g : M → StarPoly (8+n)) (w : Fin 8 → M) (i : Fin 8) :=
  [subPoly (.var (Fin.castAdd n i)) (g (w i)),subPoly (.varStar (Fin.castAdd n i)) (g (w i))]

open StarPoly MulOpposite
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
def Large (W : CommonPieceWitness F e) (P : Fin 4 → M) (d : M → B.MN) :=
  ∀ b, Pay B b (fun y => ∀ i, d (base W P i) * y=0) → 3/2-e-e^2 ≤ b


theorem finite_table
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P) (s : Finset (Rule M)) :
    ∃ (N : ℕ) (hn : 0 < N) (B : MatrixFactorData T.FA N hn) (d : M → B.MN),
      32 ≤ N ∧ Pinned B d ∧ Checks B d s ∧ Large B W P d := by
  obtain ⟨r,aux,j,hj⟩ := cover_vars W P
    (s.biUnion Rule.vars ∪ Finset.univ.image (base W P))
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
    have bound := hBase r aux eqs heqs n hn B hm hk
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

