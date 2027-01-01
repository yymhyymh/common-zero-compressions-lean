import LowerFive.S5_Witnesses
import LowerFive.S5_Elimination

/-! A table may contain entirely free auxiliary blocks and arbitrary
relations within them. Only the block coupled to the observed tuple
needs certification in this application. -/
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


variable {x y : Fin n → M} {ps : List (StarPoly n)} {R : Finset (Fin (2*n))}
  {W : CommonPieceWitness F e} {P : Fin 4 → M}

theorem separate (T : TensorOpData F) (s : Fin n → Prop)
    (he : ∀ j, s j → x j = y j) (hs : ∀ k ∈ R, s (base k)) (ht : TrueOn x ps)
    (h : ∀ p ∈ ps, On s p ∨ On (fun i => ¬ s i) p) :
    ∃ qs, TrueOn y qs ∧ Eliminates (jac T x ps) (jac T y qs) R := by
  classical
  let qs := ps.filter (fun p => decide (On s p))
  have hm (p) : p ∈ qs ↔ p ∈ ps ∧ On s p := by simp [qs]
  refine ⟨qs,?_,?_⟩
  · intro p hp
    obtain ⟨h₁,h₂⟩ := (hm p).mp hp
    have ha := on_same (T := T) (u := 0) (v := 0) h₂ he (fun _ _ => rfl)
    rw [← ha.1,ht _ h₁]
  apply eliminates_of_solvable
  intro v hv
  let w (k) := if s (base k) then (0 : T.A) else v k
  refine ⟨w,?_,?_⟩
  · funext k
    by_cases hk : k ∈ R
    · simp [Amp.mask,w,hk,hs _ hk]
    · simp [Amp.mask,hk]
  funext i
  let p := ps.get i
  change deriv T x w p = deriv T x v p
  have hp : p ∈ ps := List.get_mem ..
  rcases h p hp with h₁|h₂
  · have ha := on_same (T := T) (u := v) (v := v) h₁ he (fun _ _ => rfl)
    rw [ha.2,sol_iff.mp hv p ((hm p).mpr ⟨hp,h₁⟩)]
    exact deriv_on_zero h₁ (fun j hj => by simp [w,hj])
  · exact (on_same (T := T) h₂ (x := x) (y := x) (u := w) (v := v)
      (fun _ _ => rfl) (fun _ h => if_neg h)).2

theorem separate_bound (s : Fin n → Prop) (he : ∀ j, s j → x j = y j)
    (hs : ∀ k ∈ R, s (base k)) (ht : TrueOn x ps)
    (h : ∀ p ∈ ps, On s p ∨ On (fun i => ¬ s i) p)
    {b : ℝ} (hamp : Amplifications T)
    (href : ∀ qs, TrueOn y qs → Projected T y qs R b) :
    Projected T x ps R b := by
  obtain ⟨qs,hq,hr⟩ := separate T s he hs ht h
  exact reduced_bound hamp (href qs hq) hr

theorem zeros4 (W : CommonPieceWitness F e) (r : ℕ) :
    Certified F (vars4 W (0 : Fin r → M)) (coords (4+r) 8) := by
  apply zero_certified
  intro j
  by_cases hj : j.val < 4
  · left
    simp only [coords,Finset.mem_filter,Finset.mem_univ,true_and,dx,dxs]
    omega
  · right
    simp [vars4,hj,show j.val ≠ 0 by omega]

theorem zeros8 (W : CommonPieceWitness F e) (P : Fin 4 → M) (r : ℕ) :
    Certified F (vars8 W P (0 : Fin r → M)) (coords (8+r) 16) := by
  apply zero_certified
  intro j
  by_cases hj : j.val < 8
  · left
    simp only [coords,Finset.mem_filter,Finset.mem_univ,true_and,dx,dxs]
    omega
  · right
    simp [vars8,hj,show ¬j.val < 4 by omega,show j.val ≠ 0 by omega]

theorem separate_no_flag (hamp : Amplifications T) (h : CertifiedNoFlag F T e W)
    (aux : Fin r → M) (ps : List (StarPoly (4+r))) (ht : TrueOn (vars4 W aux) ps)
    (hs : ∀ p ∈ ps, On (fun j => j.val < 4) p ∨ On (fun j => ¬j.val < 4) p) :
    Projected T (vars4 W aux) ps (coords (4+r) 8) (3/2-e-2*e^2) := by
  apply separate_bound (fun j => j.val < 4) _ _ ht hs hamp (fun qs => h _ _ qs (zeros4 W r))
  · intro j hj
    simp [vars4,hj]
  · intro k hk
    simp only [coords,Finset.mem_filter] at hk
    unfold base
    dsimp only
    omega

theorem separate_base (hamp : Amplifications T) (h : CertifiedBase F T e W P)
    (aux : Fin r → M) (ps : List (StarPoly (8+r))) (ht : TrueOn (vars8 W P aux) ps)
    (hs : ∀ p ∈ ps, On (fun j => j.val < 8) p ∨ On (fun j => ¬j.val < 8) p) :
    Projected T (vars8 W P aux) ps (coords (8+r) 16) (3/2-e-e^2) := by
  apply separate_bound (fun j => j.val < 8) _ _ ht hs hamp (fun qs => h _ _ qs (zeros8 W P r))
  · intro j hj
    simp [vars8,hj]
  · intro k hk
    simp only [coords,Finset.mem_filter] at hk
    unfold base
    dsimp only
    omega

end S5
end Compression.LowerFive

