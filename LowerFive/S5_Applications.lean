import LowerFive.S5_Extension

/-! Insert the generator variables, original projections and actual kernel.
This step gives bounds in the coordinate system of the input list. -/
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

open Layout

variable {W : CommonPieceWitness F e} {B C : M} {y : Fin n → M}
  {R : Finset (Fin (2*n))} {ps : List (StarPoly n)}

/-- Optional flag data for the short tuple. -/
structure FlagIn (D : Core W y R) where
  j : Fin 4 → Fin n
  row : Row W.X 1 (y ∘ j)
  neE : ∀ l, j l ≠ D.i
  neQ : ∀ l a, j l ≠ D.j a
  seen : ∀ l, dx (j l) ∈ R ∧ dxs (j l) ∈ R

def Allow (D : Core W y R) (bonus : ℝ) : Prop :=
  bonus = 0 ∨ bonus = e^2 ∧ Nonempty (FlagIn D)

theorem flags {D : Core W y R} (p : FlagIn D) (g : Fin m → M) :
    Row W.X 1 (full g W B C y ∘ (old m ∘ p.j)) := by
  rw [← Function.comp_assoc,full_old]
  exact p.row

theorem plus_true {a b : List (StarPoly n)} (h : TrueOn y a) (h' : TrueOn y b) :
    TrueOn y (a++b) :=
  fun p hp => (List.mem_append.mp hp).elim (h p) (h' p)

section Triple
variable {G : FreeTriple F} {k : ℕ}

def firstRows (I : Indices k) : Fin 3 → Fin k := ![I.A,I.B,I.C]

def connect (i j : Fin k) : List (StarPoly k) :=
  [rel (.var i) (symP j), rel (.varStar i) (.var i)]

def tripleList (D : Core W y R) : List (StarPoly (3+(4+n))) :=
  Finset.univ.toList.flatMap (fun i : Fin 3 => connect (gen n i) (firstRows (pos 3 D) i))

def Linked (G : FreeTriple F) (W : CommonPieceWitness F e) (B C : M) :=
  G.X₀ 0 = sym (W.Q 0) ∧ G.X₀ 1 = sym B ∧ G.X₀ 2 = sym C

theorem triple_link (D : Core W y R) (h : Linked G W B C) :
    TrueOn (full G.X₀ W B C y) (tripleList D) := by
  have he (i : Fin 3) : G.X₀ i =
      sym (full G.X₀ W B C y (firstRows (pos 3 D) i)) := by
    rcases h with ⟨h₀,h₁,h₂⟩
    fin_cases i <;> simp [firstRows,pos,h₀,h₁,h₂]
  intro p hp
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  simp only [connect,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl
  · rw [eval_rel,eval,symP_eval,val_gen,he]
  · rw [eval_rel,eval,eval,val_gen,(G.hX₀ j).1]

theorem triple_fix (D : Core W y R) : FixedList (moving 3 D) (tripleList D) := by
  intro p hp
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  have he : gen n j ∉ moving 3 D := gen_fixed D 3 _
  have ha : firstRows (pos 3 D) j ∉ moving 3 D := by
    fin_cases j
    · exact extra_fixed D 3 0
    · exact extra_fixed D 3 1
    · exact extra_fixed D 3 2
  simp only [connect,List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl <;> simp [rel,symP,On,he,ha]

theorem triple_forced (D : Core W y R) (G : FreeTriple F) (B C : M) (ps : List (StarPoly n))
    (j : Fin 3) :
    Forced F (full G.X₀ W B C y) (joint D (tripleList D) ps) (Known (pos 3 D) (seen 3 R))
      (gen n j) := by
  have hmem (p) (hp : p ∈ connect (gen n j) (firstRows (pos 3 D) j)) :
      p ∈ joint D (tripleList D) ps := by
    have he : p ∈ tripleList D := List.mem_flatMap.mpr ⟨j,by simp,hp⟩
    simp [joint,he]
  have hrow : Known (pos 3 D) (seen 3 R) (firstRows (pos 3 D) j) := by
    fin_cases j <;> simp [Known,firstRows]
  exact .saPoly (s := Known (pos 3 D) (seen 3 R)) (a := symP (firstRows (pos 3 D) j))
    ⟨⟨hrow,hrow⟩,trivial⟩ (fun _ => Forced.given)
    (hmem _ (by simp [connect])) (hmem _ (by simp [connect]))

theorem triple_short (D : Core W y R) (o : Rows W B C) (h : Linked G W B C)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T G.X₀ (3/2))
    (ht : TrueOn y ps) (hc : Certified F y R) {bonus : ℝ} (hb : Allow D bonus) :
    Projected T y ps R (3/2 - e - 2*e^2 + bonus) := by
  obtain ⟨aux,ht',haux⟩ := hc
  let all := ps ++ aux
  let qs := joint D (tripleList D) all
  let x := full G.X₀ W B C y
  have ho := extra_rows G.X₀ D o
  have hr : Registered W x (pos 3 D) qs := joint_reg G.X₀ D o
  have hh : TrueOn x qs := joint_true G.X₀ D o (plus_true ht ht') (triple_link D h)
  have hf : ∀ j, Forced F x qs (Known (pos 3 D) (seen 3 R)) j :=
    force_joint G.X₀ D (fun _ h => h) haux (fun _ => List.mem_append_right _)
      (triple_forced D G B C all)
  apply lower_transfer (x := x) (qs := qs) hamp (old 3) (full_old _)
    (joint_sub D (fun _ => List.mem_append_left _))
  intro N hN MF hm hk
  rcases hb with h0|⟨h0,⟨p⟩⟩
  · rw [h0,add_zero]
    exact triple_no_flag hbase (full_gen _) hh ho hr (visible D 3) hf MF hm hk
  · rw [h0,show (3/2:ℝ)-e-2*e^2+e^2 = 3/2-e-e^2 by ring]
    exact triple_flag hbase (full_gen _) hh ho hr (visible D 3) hf (flags p G.X₀)
      (joint_split G.X₀ D o (triple_fix D)) (gen_fixed D 3) (old 3 ∘ p.j)
      (fun l => old_flag D 3 _ (p.neE l) (p.neQ l)) rfl
      (fun l => seen_both 3 (p.seen l)) MF hm hk

end Triple


section Group
variable {g : Fin 2 → M}

structure GroupRows (W : CommonPieceWitness F e) (B C : M) (g : Fin 2 → M) : Prop where
  u : Haar F (g 0)
  v : Haar F (g 1)
  au : W.Q 0 * g 0 = g 0 * W.Q 0
  bv : B * g 1 = g 1 * B
  c : sym C = g 0 ^ 2 * (g 1 ^ 2 * sym (W.Q 0) * star (g 1 ^ 2)) * star (g 0 ^ 2)
  prod : Haar F (sym B * (g 1 ^ 2 * sym (W.Q 0) * star (g 1 ^ 2)))

def groupList (D : Core W y R) : List (StarPoly (2+(4+n))) :=
  let u := gen n (m := 2) 0
  let w := gen n (m := 2) 1
  let i := pos 2 D
  [rel (.mul (.var u) (.varStar u)) (.const 1),
   rel (.mul (.var w) (.varStar w)) (.const 1),
   rel (.mul (.var i.A) (.var u)) (.mul (.var u) (.var i.A)),
   rel (.mul (.var i.B) (.var w)) (.mul (.var w) (.var i.B)),
   rel (.mul (symP i.C) (uv u w)) (.mul (uv u w) (symP i.A))]

theorem group_true (D : Core W y R) (a : GroupRows W B C g) :
    TrueOn (full g W B C y) (groupList D) := by
  have hc : sym C * (g 0 ^ 2 * g 1 ^ 2) = g 0 ^ 2 * g 1 ^ 2 * sym (W.Q 0) := by
    rw [a.c,mul_assoc,← mul_assoc (star (g 0 ^ 2)),unitary_sq a.u.1,one_mul,mul_assoc,
      mul_assoc (g 1 ^ 2 * _),unitary_sq a.v.1,mul_one,mul_assoc]
  have he : eval (full g W B C y) (uv (gen n (m := 2) 0) (gen n (m := 2) 1)) =
      g 0 ^ 2 * g 1 ^ 2 := by simp [uv,eval,sq]
  simp only [TrueOn,groupList,List.forall_mem_cons,eval_rel,eval,one_smul,symP_eval,
    he,val_gen,pos,val_extra]
  simp [a.u.2.1,a.v.2.1,a.au,a.bv,hc]

theorem group_fix (D : Core W y R) : FixedList (moving 2 D) (groupList D) := by
  have hg (i : Fin 2) : gen n i ∉ moving 2 D := gen_fixed D 2 i
  have he (i : Fin 4) := extra_fixed D 2 i
  simp only [FixedList,groupList,List.forall_mem_cons,pos,symP,uv,rel,On,hg,he]
  simp

theorem group_reg (D : Core W y R) (a : GroupRows W B C g) (ps : List (StarPoly n)) :
    HaarRows F (full g W B C y) (pos 2 D) (joint D (groupList D) ps)
      (gen n (m := 2) 0) (gen n (m := 2) 1) := by
  have htr : F.tr (W.Q 0) = 1/2 := by
    rw [W.Q_def,map_add,W.trE,W.trq]
    ring
  have hm (p) (hp : p ∈ groupList D) : p ∈ joint D (groupList D) ps := by simp [joint,hp]
  constructor
  · simpa [pos] using proj_Q W 0
  · simpa [pos] using htr
  · simpa using a.u
  · simpa using a.v
  · simpa [pos] using a.bv
  · simpa [pos] using a.c
  · simpa [pos] using a.prod
  all_goals apply hm; simp [groupList]

theorem group_short (D : Core W y R) (o : Rows W B C) (a : GroupRows W B C g)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T g 2)
    (ht : TrueOn y ps) (hc : Certified F y R) {bonus : ℝ}
    (hb : bonus = 0 ∨ bonus = e^2 ∧ Nonempty (FlagIn D) ∧ (PolyDense F g ∨ Moves F g)) :
    Projected T y ps R (3/2 - e - 2*e^2 + bonus) := by
  obtain ⟨aux,ht',haux⟩ := hc
  let all := ps ++ aux
  let qs := joint D (groupList D) all
  let x := full g W B C y
  have ho := extra_rows g D o
  have hr : Registered W x (pos 2 D) qs := joint_reg g D o
  have hh : TrueOn x qs := joint_true g D o (plus_true ht ht') (group_true D a)
  have hf : ∀ j, Forced F x qs
      (KnownUV (pos 2 D) (seen 2 R) (gen n (m := 2) 0) (gen n (m := 2) 1)) j := by
    apply force_joint g D (fun _ h => Or.inl h) haux (fun _ => List.mem_append_right _)
    intro j
    apply Forced.given
    right
    fin_cases j <;> simp
  apply lower_transfer (x := x) (qs := qs) hamp (old 2) (full_old _)
    (joint_sub D (fun _ => List.mem_append_left _))
  intro N hN MF hm hk
  rcases hb with h0|⟨h0,⟨p⟩,hd⟩
  · rw [h0,add_zero]
    exact free_group_no_flag hbase (full_gen _) hh ho hr (visible D 2) (group_reg D a all)
      hf MF hm hk
  · rw [h0,show (3/2:ℝ)-e-2*e^2+e^2 = 3/2-e-e^2 by ring]
    exact free_group_flag hbase (full_gen _) hh ho hr (visible D 2) (group_reg D a all) hf
      (flags p g) (joint_split g D o (group_fix D)) (gen_fixed D 2) (old 2 ∘ p.j)
      (fun l => old_flag D 2 _ (p.neE l) (p.neQ l)) rfl (fun l => seen_both 2 (p.seen l))
      (Fin.castAdd (4+n)) (gen_fixed D 2) (by rw [full_gen]; exact hd) MF hm hk

end Group
end S5
end Compression.LowerFive

