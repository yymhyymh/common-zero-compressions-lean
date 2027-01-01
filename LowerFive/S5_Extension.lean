import LowerFive.S5_Register
import LowerFive.S5_Restriction
import LowerFive.S5_Results

/-! Extending a list and its certificates. The finite set R is in the
coordinate numbering of the shorter tuple, before the extra variables. -/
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

variable {k : ℕ} {y : Fin n → M} {x : Fin k → M} {ps : List (StarPoly n)}
  {qs : List (StarPoly k)} {R : Finset (Fin (2*n))} {W : CommonPieceWitness F e}

def Certified (F : II1 M) (y : Fin n → M) (R : Finset (Fin (2*n))) : Prop :=
  ∃ ps, TrueOn y ps ∧ ∀ j, Forced F y ps (fun l => dx l ∈ R ∧ dxs l ∈ R) j

theorem certified_full (F : II1 M) (y : Fin n → M) (h : ∀ i, i ∈ R) :
    Certified F y R := ⟨[], by simp [TrueOn],fun _ => .given ⟨h _,h _⟩⟩

theorem on_rename {s : Fin n → Prop} {t : Fin k → Prop} {p : StarPoly n}
    (h : On s p) {f : Fin n → Fin k} (hf : ∀ j, s j → t (f j)) :
    On t (rename f p) := by
  induction p <;> simp only [On,rename] at * <;> first | exact hf _ h | tauto

theorem forced_rename {s : Fin n → Prop} {t : Fin k → Prop} {i : Fin n}
    (h : Forced F y ps s i) {f : Fin n → Fin k} (hy : x ∘ f = y)
    (hlist : ∀ p ∈ ps, rename f p ∈ qs) (hf : ∀ j, s j → t (f j)) :
    Forced F x qs t (f i) := by
  subst y
  have lift {u : Fin n → Prop} {p : StarPoly n} (hp : On u p)
      (ih : ∀ l, u l → Forced F x qs t (f l)) : On (Forced F x qs t) (rename f p) :=
    on_rename hp ih
  induction h with
  | given hj => exact .given (hf _ hj)
  | poly ha hb _ h h' ih =>
    exact .poly (lift ha ih) (lift hb ih) (fun _ h => h) (hlist _ h) (hlist _ h')
  | saPoly ha _ h h' ih =>
    exact .saPoly (lift ha ih) (fun _ h => h) (hlist _ h) (hlist _ h')
  | kernel hp ha _ proj sub sa full hsa hsq hl hr h₁ h₂ ih =>
    refine .kernel (lift hp ih) (lift ha ih) (fun _ h => h) ?_ ?_ ?_ ?_
      (hlist _ hsa) (hlist _ hsq) (hlist _ hl) (hlist _ hr) (hlist _ h₁) (hlist _ h₂)
    · rwa [eval_rename]
    · rw [eval_rename]; exact sub
    · rwa [eval_rename]
    · rw [eval_rename,eval_rename]; exact full

/-- External data from the original-row construction, apart from the
choice of free generators. A is the first shared projection. -/
structure Rows (W : CommonPieceWitness F e) (B C : M) : Prop where
  q₀f : W.q 0 * W.f = 0
  q₁f : W.q 1 * W.f = 0
  projB : Projection B
  commL : (W.E+W.f)*B = B*(W.E+W.f)
  trBL : F.tr (B*(W.E+W.f)) = e
  commX : observable W * B = B * observable W
  diffuse : DiffuseOn F (1-(W.E+W.f)) (observable W)
  projC : Projection C
  trC : F.tr C = 1/2
  piece : Piece (W.q 2) C

/-- Indices of E and Q in the short list. -/
structure Core (W : CommonPieceWitness F e) (y : Fin n → M) (R : Finset (Fin (2*n))) where
  i : Fin n
  j : Fin 3 → Fin n
  eVal : y i = W.E
  qVal : ∀ a, y (j a) = W.Q a
  eSeen : dx i ∈ R ∧ dxs i ∈ R
  qSeen : ∀ a, dx (j a) ∈ R ∧ dxs (j a) ∈ R

namespace Layout
variable {B C : M} (g : Fin m → M) (D : Core W y R)

def full (g : Fin m → M) (W : CommonPieceWitness F e) (B C : M) (y : Fin n → M) :
    Fin (m+(4+n)) → M :=
  Fin.append g (Fin.append ![W.Q 0,B,C,W.f] y)

def old (m : ℕ) (j : Fin n) := Fin.natAdd m (Fin.natAdd 4 j)
def extra (m n : ℕ) (j : Fin 4) := Fin.natAdd m (Fin.castAdd n j)
def gen (n : ℕ) (j : Fin m) := Fin.castAdd (4+n) j
def pos (m : ℕ) (D : Core W y R) : Indices (m+(4+n)) :=
  ⟨old m D.i,old m ∘ D.j,extra m n 3,extra m n 0,extra m n 1,extra m n 2⟩
def seen (m : ℕ) (R : Finset (Fin (2*n))) := R.image (slots (old m))

@[simp] theorem val_old (j : Fin n) : full g W B C y (old m j) = y j := by
  simp [full,old]
@[simp] theorem val_extra (j : Fin 4) :
    full g W B C y (extra m n j) = ![W.Q 0,B,C,W.f] j := by
  simp [full,extra]
@[simp] theorem val_gen (j : Fin m) : full g W B C y (gen n j) = g j := by
  simp [full,gen]

theorem full_old : full g W B C y ∘ old m = y := funext (val_old g)
theorem full_gen : full g W B C y ∘ Fin.castAdd (4+n) = g := funext (val_gen g)

theorem extra_rows (o : Rows W B C) : OriginalRows W (full g W B C y) (pos m D) := by
  refine ⟨?_,?_,?_,o.q₀f,o.q₁f,?_,?_,?_,?_,o.diffuse,?_,?_,?_⟩
  all_goals simp [pos,D.eVal,D.qVal,o.projB,o.commL,o.trBL,o.projC,o.trC,o.piece]

theorem seen_both (m : ℕ) {j : Fin n} (h : dx j ∈ R ∧ dxs j ∈ R) :
    dx (old m j) ∈ seen m R ∧ dxs (old m j) ∈ seen m R := by
  exact ⟨Finset.mem_image.mpr ⟨_,h.1,slots_dx _ _⟩,Finset.mem_image.mpr ⟨_,h.2,slots_dxs _ _⟩⟩

theorem visible (m : ℕ) : (pos m D).Visible (seen m R) := by
  rintro j (rfl|⟨a,rfl⟩)
  · exact seen_both m D.eSeen
  · exact seen_both m (D.qSeen a)

def moving (m : ℕ) (D : Core W y R) :=
  Finset.univ.filter fun j : Fin (m+(4+n)) =>
    m+4 ≤ j.val ∧ j ∉ sharedSet (pos m D)

theorem extra_fixed (m : ℕ) (a : Fin 4) : extra m n a ∉ moving m D := by
  intro h
  have hh := (Finset.mem_filter.mp h).2.1
  change m+4 ≤ m+a.val at hh
  omega

theorem gen_fixed (m : ℕ) (a : Fin m) : Fin.castAdd (4+n) a ∉ moving m D := by
  intro h
  have hh := (Finset.mem_filter.mp h).2.1
  change m+4 ≤ a.val at hh
  omega

theorem common_fixed (m : ℕ) : ∀ j, (pos m D).shared j → j ∉ moving m D :=
  fun _ hj h => (Finset.mem_filter.mp h).2.2 (mem_sharedSet.mpr hj)

theorem flag_side (m : ℕ) (j : Fin n) :
    old m j ∈ moving m D ∨ (pos m D).shared (old m j) := by
  by_cases h : (pos m D).shared (old m j)
  · exact Or.inr h
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change m+4 ≤ m+(4+j.val); omega,fun h' => h (mem_sharedSet.mp h')⟩)

theorem old_flag (m : ℕ) (j : Fin n) (hne : j ≠ D.i) (hnq : ∀ a, j ≠ D.j a) :
    old m j ∈ moving m D := by
  apply (flag_side D m j).resolve_right
  have hi : Function.Injective (old m (n := n)) := by
    intro u v h
    have hh := congrArg Fin.val h
    change m+(4+u.val) = m+(4+v.val) at hh
    exact Fin.ext (by omega)
  rintro (h|⟨a,h⟩)
  · exact hne (hi h)
  · exact hnq a (hi h)


variable {more : List (StarPoly (m+(4+n)))} {aux : List (StarPoly n)}

def joint (D : Core W y R) (more : List (StarPoly (m+(4+n)))) (ps : List (StarPoly n)) :=
  rowList (pos m D) ++ sharedList (pos m D) ++ more ++ ps.map (rename (old m))

theorem joint_sub (h : ∀ p ∈ aux, p ∈ ps) : ∀ p ∈ aux, rename (old m) p ∈ joint D more ps :=
  fun p hp => List.mem_append_right _ (List.mem_map.mpr ⟨p,h p hp,rfl⟩)

theorem joint_reg (o : Rows W B C) :
    Registered W (full g W B C y) (pos m D) (joint D more ps) := by
  apply rowList_registered (extra_rows g D o)
  intro p hp
  simp [joint,hp]

theorem joint_true (o : Rows W B C) (ht : TrueOn y ps) (ht' : TrueOn (full g W B C y) more) :
    TrueOn (full g W B C y) (joint D more ps) := by
  have ho := extra_rows g D o
  have hb : observable W * full g W B C y (pos m D).B =
      full g W B C y (pos m D).B * observable W := by
    simpa [pos] using o.commX
  intro p hp
  simp only [joint,List.mem_append] at hp
  rcases hp with ((h|h)|h)|h
  · exact rowList_true ho hb p h
  · exact sharedList_true ho p h
  · exact ht' p h
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
    rw [eval_rename,full_old]
    exact ht q hq

theorem joint_split (o : Rows W B C) (h : FixedList (moving m D) more) :
    SplitAt (full g W B C y) (joint D more ps) (moving m D) (sharedSet (pos m D)) (pos m D).E := by
  apply split_table (extra_rows g D o) (common_fixed D m)
  · intro p hp
    simp [joint,hp]
  intro p hp
  simp only [joint,List.mem_append] at hp
  rcases hp with ((a|a)|a)|a
  · exact Or.inl (rowList_fixed (common_fixed D m) (extra_fixed D m 0) (extra_fixed D m 1)
      (extra_fixed D m 2) (extra_fixed D m 3) p a)
  · exact Or.inl (sharedList_fixed (common_fixed D m) p a)
  · exact Or.inl (h p a)
  · obtain ⟨q,_,rfl⟩ := List.mem_map.mp a
    right
    apply on_rename (s := fun _ => True) _ (fun i _ => flag_side D m i)
    suffices hall : ∀ b : StarPoly n, On (fun _ => True) b from hall q
    intro b
    induction b <;> simp [On, *]

theorem force_joint {known : Fin (m+(4+n)) → Prop}
    (h : ∀ i, Known (pos m D) (seen m R) i → known i)
    (haux : ∀ j, Forced F y aux (fun l => dx l ∈ R ∧ dxs l ∈ R) j)
    (hsub : ∀ p ∈ aux, p ∈ ps)
    (hg : ∀ j, Forced F (full g W B C y) (joint D more ps) known (gen n j)) :
    ∀ j, Forced F (full g W B C y) (joint D more ps) known j := by
  intro j
  induction j using Fin.addCases
  · exact hg _
  · rename_i a
    induction a using Fin.addCases
    · rename_i i
      apply Forced.given
      apply h
      right
      fin_cases i <;> simp [pos,extra]
    · rename_i j
      exact forced_rename (haux j) (full_old g) (joint_sub D hsub)
        (fun _ hj => h _ (Or.inl (seen_both m hj)))

end Layout

/-- Availability of the given matrix-factor interface for larger tables.
This is an explicit parameter on applications to a short target. -/
def Amplifications (T : TensorOpData F) : Prop :=
  ∀ N (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN)

def Projected (T : TensorOpData F) (y : Fin n → M) (ps : List (StarPoly n))
    (R : Finset (Fin (2*n))) (b : ℝ) : Prop :=
  ∀ (N : ℕ) (hN : 0 < N) (MF : MatrixFactorData T.FA N hN)
    (hm : ps.length ≤ N) (hk : 2*n ≤ N), b ≤ matrixProjKerDim MF hm hk (jac T y ps) R

theorem lower_transfer {b : ℝ} (hamp : Amplifications T)
    (f : Fin n → Fin k) (hy : x ∘ f = y) (hps : ∀ p ∈ ps, rename f p ∈ qs)
    (h : Projected T x qs (R.image (slots f)) b) : Projected T y ps R b := by
  intro N hN MF hm hk
  let l := qs.length + 2*k + 2*n + 1
  have hl : 0 < l := Nat.succ_pos _
  obtain ⟨A⟩ := hamp l hl
  have h₁ : qs.length ≤ l := by unfold l; omega
  have h₂ : 2*k ≤ l := by unfold l; omega
  have h₃ : 2*n ≤ l := by unfold l; omega
  exact (h l hl A h₁ h₂).trans
    (restrict_projected A MF h₁ h₂ hm hk h₃ f hy hps _ R (Finset.Subset.refl _))

end S5
end Compression.LowerFive

