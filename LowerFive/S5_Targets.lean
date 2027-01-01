import LowerFive.S5_Applications

/-! The two coordinate orders of LowerFive.Spec. For an empty auxiliary tuple
all variables are observed, so certification is automatic. With witnesses the
certificate can use a different list of true relations from the input list. -/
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

variable {W : CommonPieceWitness F e} {P : Fin 4 → M} {B C : M} {g : Fin 2 → M}
  {G : FreeTriple F}

def vars4 (W : CommonPieceWitness F e) (aux : Fin r → M) (j : Fin (4+r)) :=
  if h₀ : j.val = 0 then W.E
  else if h₁ : j.val < 4 then W.Q ⟨j.val-1,by omega⟩
  else aux ⟨j.val-4,by omega⟩

def vars8 (W : CommonPieceWitness F e) (P : Fin 4 → M) (aux : Fin r → M) (j : Fin (8+r)) :=
  if h₀ : j.val = 0 then W.E
  else if h₁ : j.val < 4 then W.Q ⟨j.val-1,by omega⟩
  else if h₂ : j.val < 8 then P ⟨j.val-4,by omega⟩
  else aux ⟨j.val-8,by omega⟩

def coords (n k : ℕ) := (Finset.univ : Finset (Fin (2*n))).filter (fun i => i.val < k)

def core4 (W : CommonPieceWitness F e) (aux : Fin r → M) :
    Core W (vars4 W aux) (coords (4+r) 8) where
  i := ⟨0,by omega⟩
  j := fun a => ⟨a.val+1,by omega⟩
  eVal := by simp [vars4]
  qVal := by
    intro a
    simp [vars4,show a.val + 1 < 4 by omega]
  eSeen := by simp [coords,dx,dxs]
  qSeen := by
    intro a
    simp only [coords,Finset.mem_filter,Finset.mem_univ,true_and,dx,dxs]
    omega

def core8 (W : CommonPieceWitness F e) (P : Fin 4 → M) (aux : Fin r → M) :
    Core W (vars8 W P aux) (coords (8+r) 16) where
  i := ⟨0,by omega⟩
  j := fun a => ⟨a.val+1,by omega⟩
  eVal := by simp [vars8]
  qVal := by
    intro a
    simp [vars8,show a.val + 1 < 4 by omega]
  eSeen := by simp [coords,dx,dxs]
  qSeen := by
    intro a
    simp only [coords,Finset.mem_filter,Finset.mem_univ,true_and,dx,dxs]
    omega

def flag8 (W : CommonPieceWitness F e) (P : Fin 4 → M) (aux : Fin r → M)
    (h : Row W.X 1 P) : FlagIn (core8 W P aux) where
  j := fun l => ⟨l.val+4,by omega⟩
  row := by
    have he : vars8 W P aux ∘ (fun l : Fin 4 => ⟨l.val+4,by omega⟩) = P := by
      funext l
      simp [vars8,show ¬ l.val+4 < 4 by omega,show l.val+4 < 8 by omega]
    rw [he]
    exact h
  neE := by
    intro l hl
    have hh := congrArg Fin.val hl
    change l.val + 4 = 0 at hh
    omega
  neQ := by intro l a; simp only [core8,ne_eq,Fin.ext_iff]; omega
  seen := by
    intro l
    simp only [coords,Finset.mem_filter,Finset.mem_univ,true_and,dx,dxs]
    omega

/-- Restricted version of NoFlagDerivLowerBound. -/
def CertifiedNoFlag (F : II1 M) (T : TensorOpData F) (e : ℝ)
    (W : CommonPieceWitness F e) : Prop :=
  ∀ (r : ℕ) (aux : Fin r → M) (ps : List (StarPoly (4+r))),
    Certified F (vars4 W aux) (coords (4+r) 8) →
    TrueOn (vars4 W aux) ps →
    Projected T (vars4 W aux) ps (coords (4+r) 8) (3/2-e-2*e^2)

/-- Restricted version of BaseDerivLowerBound. -/
def CertifiedBase (F : II1 M) (T : TensorOpData F) (e : ℝ)
    (W : CommonPieceWitness F e) (P : Fin 4 → M) : Prop :=
  ∀ (r : ℕ) (aux : Fin r → M) (ps : List (StarPoly (8+r))),
    Certified F (vars8 W P aux) (coords (8+r) 16) →
    TrueOn (vars8 W P aux) ps →
    Projected T (vars8 W P aux) ps (coords (8+r) 16) (3/2-e-e^2)

theorem triple_no_flag_bound (o : Rows W B C) (h : Linked G W B C)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T G.X₀ (3/2)) :
    CertifiedNoFlag F T e W := by
  intro r aux ps hc ht
  simpa only [add_zero] using
    triple_short (core4 W aux) o h hamp hbase ht hc (bonus := 0) (Or.inl rfl)

theorem triple_base_bound (o : Rows W B C) (h : Linked G W B C)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T G.X₀ (3/2))
    (hP : Row W.X 1 P) : CertifiedBase F T e W P := by
  intro r aux ps hc ht
  rw [show (3/2:ℝ)-e-e^2 = 3/2-e-2*e^2+e^2 by ring]
  exact triple_short (core8 W P aux) o h hamp hbase ht hc (Or.inr ⟨rfl,⟨flag8 W P aux hP⟩⟩)

theorem group_no_flag_bound (o : Rows W B C) (a : GroupRows W B C g)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T g 2) :
    CertifiedNoFlag F T e W := by
  intro r aux ps hc ht
  simpa only [add_zero] using
    group_short (core4 W aux) o a hamp hbase ht hc (bonus := 0) (Or.inl rfl)

theorem group_base_bound (o : Rows W B C) (a : GroupRows W B C g)
    (hamp : Amplifications T) (hbase : MicrostatesKerLowerBound F T g 2)
    (hd : PolyDense F g ∨ Moves F g) (hP : Row W.X 1 P) : CertifiedBase F T e W P := by
  intro r aux ps hc ht
  rw [show (3/2:ℝ)-e-e^2 = 3/2-e-2*e^2+e^2 by ring]
  exact group_short (core8 W P aux) o a hamp hbase ht hc
    (Or.inr ⟨rfl,⟨flag8 W P aux hP⟩,hd⟩)

theorem no_flag_empty (h : CertifiedNoFlag F T e W) (ps : List (StarPoly 4))
    (ht : TrueOn (vars4 W Fin.elim0) ps) :
    Projected T (vars4 W Fin.elim0) ps (coords 4 8) (3/2-e-2*e^2) := by
  apply h 0 Fin.elim0 ps _ ht
  exact certified_full F _ (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩)

theorem base_empty (h : CertifiedBase F T e W P) (ps : List (StarPoly 8))
    (ht : TrueOn (vars8 W P Fin.elim0) ps) :
    Projected T (vars8 W P Fin.elim0) ps (coords 8 16) (3/2-e-e^2) := by
  apply h 0 Fin.elim0 ps _ ht
  exact certified_full F _ (fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _,i.isLt⟩)

end S5
end Compression.LowerFive

