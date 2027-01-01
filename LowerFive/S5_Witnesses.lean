import LowerFive.S5_Targets

/-! Construct the finite true equations for polynomial witnesses and for
actual right kernels of arbitrary rectangular operators in a corner.
Each construction may use earlier entries of the same tuple. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5


variable {x : Fin n → M} {s known : Fin n → Prop} {i : Fin n}
  {ps qs : List (StarPoly n)} {R : Finset (Fin (2*n))}

theorem rename_same (p : StarPoly n) : rename id p = p := by
  induction p <;> simp [rename, *]

theorem forced_mono (h : Forced F x ps known i) (hsub : ∀ p ∈ ps, p ∈ qs) :
    Forced F x qs known i :=
  forced_rename (f := id) h rfl (by simpa only [rename_same] using hsub) (fun _ he => he)

theorem combine_lists (h : ∀ j, s j → ∃ rs, TrueOn x rs ∧ Forced F x rs known j) :
    ∃ rs, TrueOn x rs ∧ ∀ j, s j → Forced F x rs known j := by
  classical
  have hh (j) : ∃ rs, TrueOn x rs ∧ (s j → Forced F x rs known j) := by
    by_cases hj : s j
    · obtain ⟨rs,ht,hf⟩ := h j hj
      exact ⟨rs,ht,fun _ => hf⟩
    · exact ⟨[],by simp [TrueOn],fun hs => (hj hs).elim⟩
  choose q hq using hh
  refine ⟨Finset.univ.toList.flatMap q,?_,?_⟩
  · intro p hp
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
    exact (hq j).1 _ hj
  · intro j hj
    exact forced_mono ((hq j).2 hj) (fun p hp => List.mem_flatMap.mpr ⟨j,by simp,hp⟩)

inductive Built (F : II1 M) (x : Fin n → M) (known : Fin n → Prop) : Fin n → Prop
  | given {j} (h : known j) : Built F x known j
  | poly {j} {a : StarPoly n} {s : Fin n → Prop}
      (ha : On s a) (earlier : ∀ l, s l → Built F x known l) (val : x j = eval x a) :
      Built F x known j
  | kernel {j} {p d : StarPoly n} {s : Fin n → Prop}
      (hp : On s p) (hd : On s d) (earlier : ∀ l, s l → Built F x known l)
      (proj : Projection (eval x p))
      (val : x j = eval x p - F.rs (eval x d * eval x p)) : Built F x known j

theorem square_support (F : II1 M) (b : M) : F.rs (star b*b) = F.rs b := by
  have he : F.rk (star b*b) = F.rk b :=
    U06.rk_mul_left_of_rs F (show F.rs (star b * F.ls b) = F.ls b by
      rw [show star b * F.ls b = star b by
        simpa only [star_mul,(F.ls_spec b).proj.sa] using congrArg star (F.ls_spec b).fix,
        ← F.ls_star,star_star]) (F.ls_spec b).fix
  rw [F.rk_right,F.rk_right] at he
  exact F.piece_eq ((F.rs_spec _).least _ (F.rs_spec b).proj
    (by rw [mul_assoc,(F.rs_spec b).fix])) (F.rs_spec b).proj he

def kernelList (i : Fin n) (p a : StarPoly n) : List (StarPoly n) :=
  [rel (.varStar i) (.var i),rel (.mul (.var i) (.var i)) (.var i),
   rel (.mul p (.var i)) (.var i),rel (.mul (.var i) p) (.var i),
   rel (.mul a (.var i)) (.const 0),rel (.mul (.var i) a) (.const 0)]

theorem build_kernel {p d : StarPoly n} (hp : On s p) (hd : On s d)
    (ht : TrueOn x ps) (h : ∀ j, s j → Forced F x ps known j)
    (hproj : Projection (eval x p)) (hv : x i = eval x p - F.rs (eval x d * eval x p)) :
    ∃ qs, TrueOn x qs ∧ Forced F x qs known i := by
  let b := eval x d * eval x p
  let a := StarPoly.mul (adj (.mul d p)) (.mul d p)
  have ha : eval x a = star b * b := by simp [a,eval,b]
  have hon : On s a := ⟨adj_on (p := .mul d p) ⟨hd,hp⟩,hd,hp⟩
  have hsa : star (eval x a) = eval x a := by rw [ha]; simp
  have hs : b * eval x p = b := by unfold b; rw [mul_assoc,hproj.sq]
  have hi : Piece (x i) (eval x p) := by
    rw [hv]
    exact ((F.rs_spec b).least _ hproj hs).compl hproj
  have hl : eval x a * x i = 0 := by
    rw [ha,hv,mul_assoc,mul_sub,hs,(F.rs_spec b).fix,sub_self,mul_zero]
  have hr : x i * eval x a = 0 := by
    simpa only [star_mul,hi.proj.sa,hsa,star_zero] using congrArg star hl
  refine ⟨kernelList i p a ++ ps,plus_true ?_ ht,?_⟩
  · simp only [TrueOn,kernelList,List.forall_mem_cons,List.not_mem_nil,false_implies,
      forall_const,eval_rel,eval,hi.proj.sa,hi.proj.sq,hi.left,hi.right,hl,hr,zero_smul]
    simp
  · refine Forced.kernel hp hon (fun j hj => forced_mono (h j hj)
      (fun _ => List.mem_append_right _)) hproj hi hsa ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · rw [ha,square_support,hv,sub_sub_cancel]
    all_goals simp [kernelList]

theorem build_list (h : Built F x known i) :
    ∃ ps, TrueOn x ps ∧ Forced F x ps known i := by
  induction h with
  | given h => exact ⟨[],by simp [TrueOn],.given h⟩
  | @poly j a s ha _ hv ih =>
    obtain ⟨rs,ht,hr⟩ := combine_lists ih
    let ls := [rel (.var j) a,rel (.varStar j) (adj a)]
    refine ⟨ls ++ rs,plus_true ?_ ht,?_⟩
    · simp [TrueOn,ls,eval_rel,eval,hv]
    · exact Forced.poly ha (adj_on ha) (fun l hl => forced_mono (hr l hl)
        (fun _ => List.mem_append_right _)) (by simp [ls]) (by simp [ls])
  | kernel hp hd _ hproj hv ih =>
    obtain ⟨rs,ht,hr⟩ := combine_lists ih
    exact build_kernel hp hd ht hr hproj hv

theorem built_certified (h : ∀ j, Built F x (fun l => dx l ∈ R ∧ dxs l ∈ R) j) :
    Certified F x R := by
  obtain ⟨rs,ht,hr⟩ := combine_lists (s := fun _ => True) (fun j _ => build_list (h j))
  exact ⟨rs,ht,fun j => hr j trivial⟩

theorem zero_certified (F : II1 M) (h : ∀ j, (dx j ∈ R ∧ dxs j ∈ R) ∨ x j = 0) :
    Certified F x R := by
  apply built_certified
  intro j
  rcases h j with hj|hj
  · exact .given hj
  · exact .poly (s := fun _ => False) (a := .const 0) trivial
      (fun _ h => h.elim) (by simp [eval,hj])

end S5
end Compression.LowerFive

