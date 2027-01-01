import LowerFive.S5_Tables

/-! Explicit construction of finite polynomial lists from the Chapter 05 data. -/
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

set_option maxHeartbeats 3000000
variable {W : CommonPieceWitness F e} {x : Fin n → M} {I : Indices n}
  {s : Finset (Fin n)} {ps : List (StarPoly n)}

def TrueOn (x : Fin n → M) (ps : List (StarPoly n)) := ∀ p ∈ ps, eval x p = 0
def FixedList (s : Finset (Fin n)) (ps : List (StarPoly n)) := ∀ p ∈ ps, On (· ∉ s) p

theorem eval_rel (x : Fin n → M) (a b : StarPoly n) :
    eval x (rel a b) = 0 ↔ eval x a = eval x b := by
  rw [rel,eval,eval,← sub_eq_add_neg,sub_eq_zero]

theorem on_mono {f g : Fin n → Prop} {p : StarPoly n} (h : On f p) (hs : ∀ j, f j → g j) :
    On g p := by
  induction p <;> simp only [On] at * <;> first | exact hs _ h | tauto

def symCorner (I : Indices n) (j : Fin 3) :=
  rel (.add (I.q j) (I.q j)) I.w

def obsPoly (I : Indices n) :=
  let Z := rel (.const 1) I.L
  let b := StarPoly.mul (symCorner I 0) (symCorner I 1)
  StarPoly.mul (.mul Z (.mul (.const ((1/2:ℝ):ℂ)) (.add b (adj b)))) Z

theorem symCorner_eval (o : OriginalRows W x I) (j) :
    eval x (symCorner I j) = (2:ℝ) • W.q j - W.w := by
  have ew : eval x I.w = W.w := by simp [Indices.w,rel,eval,o.evalE,W.w_def,sub_eq_add_neg]
  rw [symCorner,rel,eval,eval,eval,q_eval o,ew]
  module

theorem obs_eval (o : OriginalRows W x I) : eval x (obsPoly I) = observable W := by
  have hL : eval x I.L = W.E + W.f := by rw [Indices.L,eval,eval,eval,o.evalE,o.evalf]
  have he : eval x (rel (.const 1) I.L) = 1-(W.E+W.f) := by
    rw [rel,eval,eval,eval,hL,one_smul,sub_eq_add_neg]
  unfold obsPoly observable
  dsimp only
  rw [eval,eval,he,eval,eval,eval,eval_adj,eval,symCorner_eval o,symCorner_eval o,
    smul_mul_assoc,one_mul,Complex.coe_smul]

theorem obs_on (I : Indices n) : On (fun j => I.shared j ∨ j = I.f) (obsPoly I) := by
  let f := fun j => I.shared j ∨ j = I.f
  have he : f I.E := Or.inl (Or.inl rfl)
  have hq (j) : f (I.Q j) := Or.inl (Or.inr ⟨j,rfl⟩)
  have hw : On f I.w := ⟨trivial,he⟩
  have hz : On f (rel (.const 1) I.L) := ⟨trivial,he,Or.inr rfl⟩
  have ha (j) : On f (symCorner I j) := ⟨⟨⟨hq j,he⟩,⟨hq j,he⟩⟩,hw⟩
  have hb : On f (.mul (symCorner I 0) (symCorner I 1)) := ⟨ha 0,ha 1⟩
  exact ⟨⟨hz,trivial,hb,adj_on hb⟩,hz⟩

def rowList (I : Indices n) : List (StarPoly n) :=
  [rel (.var I.A) (.var (I.Q 0)),
   rel (.varStar I.A) (.var I.A),rel (.varStar I.B) (.var I.B),
   rel (.varStar I.C) (.var I.C),rel (.varStar I.f) (.var I.f),
   rel (.mul (.var I.f) (.var I.f)) (.var I.f),
   rel (.mul I.w (.var I.f)) (.var I.f),rel (.mul (.var I.f) I.w) (.var I.f),
   rel (.mul I.sumQ (.var I.f)) (.const 0),rel (.mul (.var I.f) I.sumQ) (.const 0),
   rel (.mul (.var I.B) (.var I.B)) (.var I.B),
   rel (.mul I.L (.var I.B)) (.mul (.var I.B) I.L),
   rel (.mul (obsPoly I) (.var I.B)) (.mul (.var I.B) (obsPoly I)),
   rel (.mul (.var I.C) (.var I.C)) (.var I.C),
   rel (.mul (I.q 2) (.var I.C)) (I.q 2),rel (.mul (.var I.C) (I.q 2)) (I.q 2)]

theorem rowList_true (o : OriginalRows W x I)
    (hb : observable W * x I.B = x I.B * observable W) : TrueOn x (rowList I) := by
  have ew : eval x I.w = W.w := by simp [Indices.w,rel,eval,o.evalE,W.w_def,sub_eq_add_neg]
  have eq : eval x I.sumQ = W.q 0 + W.q 1 := by rw [Indices.sumQ,eval,q_eval o,q_eval o]
  have hL : eval x I.L = W.E + W.f := by rw [Indices.L,eval,eval,eval,o.evalE,o.evalf]
  have hf : (W.q 0 + W.q 1) * W.f = 0 := by rw [add_mul,o.kill₀,o.kill₁,zero_add]
  have hf' : W.f * (W.q 0 + W.q 1) = 0 := by
    simpa only [star_mul,star_add,W.projf.sa,(W.projq _).sa,star_zero] using congrArg star hf
  simp only [TrueOn,rowList,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
    eval_rel, eval,ew,eq,hL,obs_eval o,q_eval o,zero_smul,o.evalQ,o.evalf,o.Aeq,
    (proj_Q W 0).sa,o.Bproj.sa,o.Cproj.sa,W.projf.sa,W.projf.sq,W.f_in_w.left,W.f_in_w.right,
    hf,hf',o.Bproj.sq,o.Bcomm,hb,o.Cproj.sq,o.Cpiece.left,o.Cpiece.right,and_self]
  simp

theorem rowList_fixed (h : ∀ j, I.shared j → j ∉ s) (ha : I.A ∉ s) (hb : I.B ∉ s)
    (hc : I.C ∉ s) (hf : I.f ∉ s) : FixedList s (rowList I) := by
  have he := h I.E (Or.inl rfl)
  have hq (j) := h (I.Q j) (Or.inr ⟨j,rfl⟩)
  have ho : On (· ∉ s) (obsPoly I) := on_mono (obs_on I) (by
    rintro j (hj|rfl)
    · exact h j hj
    · exact hf)
  simp only [FixedList,rowList,List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,
    Indices.sumQ,Indices.L,Indices.q,Indices.w,rel,On,ho,hq,he,ha,hb,hc,hf,and_self]
  simp

theorem rowList_registered (o : OriginalRows W x I)
    (h : ∀ p ∈ rowList I, p ∈ ps) : Registered W x I ps := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨obsPoly I,obs_on I,obs_eval o,?_⟩,?_,?_,?_⟩
  all_goals first | apply h; simp [rowList] | (rintro j (rfl|rfl|rfl|rfl) <;> apply h <;> simp [rowList])

def shareList (i j : Fin n) : List (StarPoly n) :=
  [rel (.varStar j) (.var j),rel (.mul (.var i) (.var j)) (.var i),
    rel (.mul (.var j) (.var i)) (.var i)]

def sharedSet (I : Indices n) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter I.shared

@[simp] theorem mem_sharedSet {j : Fin n} : j ∈ sharedSet I ↔ I.shared j := by
  classical
  simp [sharedSet]

def sharedList (I : Indices n) : List (StarPoly n) :=
  (sharedSet I).toList.flatMap (shareList I.E)


theorem shared_data (o : OriginalRows W x I) {j} (hj : I.shared j) :
    Projection (x j) ∧ Piece (x I.E) (x j) := by
  rw [o.evalE]
  rcases hj with rfl | ⟨l,rfl⟩
  · rw [o.evalE]
    exact ⟨W.projE,W.projE,W.projE.sq,W.projE.sq⟩
  · rw [o.evalQ]
    exact ⟨proj_Q W l,piece_E W l⟩

theorem sharedList_true (o : OriginalRows W x I) : TrueOn x (sharedList I) := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨ha,he⟩ := shared_data o (mem_sharedSet.mp (Finset.mem_toList.mp hj))
  simp only [shareList,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> simp only [eval_rel,eval,ha.sa,he.left,he.right]

theorem sharedList_fixed (h : ∀ j, I.shared j → j ∉ s) :
    FixedList s (sharedList I) := by
  intro p hp
  obtain ⟨j,hj,hp⟩ := List.mem_flatMap.mp hp
  have he := h I.E (Or.inl rfl)
  have hh := h j (mem_sharedSet.mp (Finset.mem_toList.mp hj))
  simp only [shareList,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl <;> simp [rel,On,he,hh]

theorem split_table (o : OriginalRows W x I) (h : ∀ j, I.shared j → j ∉ s)
    (hs : ∀ p ∈ sharedList I, p ∈ ps)
    (hsep : ∀ p ∈ ps, On (· ∉ s) p ∨ On (fun j => j ∈ s ∨ I.shared j) p) :
    SplitAt x ps s (sharedSet I) I.E := by
  have hh (j) (hj : j ∈ sharedSet I) (p) (hp : p ∈ shareList I.E j) : p ∈ ps :=
    hs p (List.mem_flatMap.mpr ⟨j,Finset.mem_toList.mpr hj,hp⟩)
  refine ⟨mem_sharedSet.mpr (Or.inl rfl),fun j hj => h j (mem_sharedSet.mp hj),
    fun _ hj => (shared_data o (mem_sharedSet.mp hj)).1,
    fun _ hj => (shared_data o (mem_sharedSet.mp hj)).2,
    fun j hj => hh j hj _ (by simp [shareList]),fun j hj => hh j hj _ (by simp [shareList]),
    fun j hj => hh j hj _ (by simp [shareList]), ?_⟩
  simpa only [mem_sharedSet] using hsep

end S5
end Compression.LowerFive
