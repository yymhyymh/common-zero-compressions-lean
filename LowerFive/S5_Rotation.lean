import LowerFive.S5_Differential

/-! A split equation list may have any number of witnesses on either side.
The shared coordinates include the projection E and projections containing it. -/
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

variable {x y : Fin n → M} {i : Fin n} {s c : Finset (Fin n)} {eqs : List (StarPoly n)}
  {g U : M}

def rel (a b : StarPoly n) : StarPoly n := .add a (.neg b)

/-- Explicit syntactic hypotheses for the joint table. The parameter s consists
of the flag-only indices, c consists of the shared indices and i indexes E. -/
structure SplitAt (x : Fin n → M) (eqs : List (StarPoly n))
    (s c : Finset (Fin n)) (i : Fin n) : Prop where
  common : i ∈ c
  fixed : ∀ j ∈ c, j ∉ s
  proj : ∀ j ∈ c, Projection (x j)
  piece : ∀ j ∈ c, Piece (x i) (x j)
  sa : ∀ j ∈ c, rel (.varStar j) (.var j) ∈ eqs
  left : ∀ j ∈ c, rel (.mul (.var i) (.var j)) (.var i) ∈ eqs
  right : ∀ j ∈ c, rel (.mul (.var j) (.var i)) (.var i) ∈ eqs
  split : ∀ p ∈ eqs, On (· ∉ s) p ∨ On (fun j => j ∈ s ∨ j ∈ c) p

def rotated (s : Finset (Fin n)) (g : M) (x : Fin n → M) (j : Fin n) :=
  if j ∈ s then g * x j * star g else x j

theorem split_rotated (h : SplitAt x eqs s c i) (g : M) :
    SplitAt (rotated s g x) eqs s c i := by
  have he (j) (hj : j ∈ c) : rotated s g x j = x j := if_neg (h.fixed j hj)
  refine ⟨h.common,h.fixed,?_,?_,h.sa,h.left,h.right,h.split⟩
  · intro j hj
    rw [he _ hj]; exact h.proj j hj
  · intro j hj
    rw [he _ hj,he _ h.common]; exact h.piece j hj

theorem rotate_inv (s : Finset (Fin n)) (x : Fin n → M) (hg : star g * g = 1) :
    rotated s (star g) (rotated s g x) = x := by
  funext j
  simp only [rotated,star_star]
  split
  · rw [← mul_assoc,← mul_assoc,hg,one_mul,mul_assoc,hg,mul_one]
  · rfl

theorem inner_correction {E : M} (hp : Projection E) {d : T.A}
    (h : right T E * d + T.L E * d = d) :
    bracket T (bracket T d E) E = d := by
  have hl := congrArg (fun a => T.L E * a) h
  dsimp only at hl
  rw [mul_add, ← mul_assoc (T.L E) (T.L E), (projL T hp).sq,add_eq_right] at hl
  rw [bracket,bracket,sub_mul,sub_mul,mul_sub,mul_sub,← mul_assoc,
    (projR T hp).sq,hl,← mul_assoc (right T E) (T.L E),← commute,mul_assoc,hl,
    ← mul_assoc,(projL T hp).sq,sub_zero,_root_.zero_sub,sub_neg_eq_add,h]

def correction (T : TensorOpData F) (x : Fin n → M) (i : Fin n)
    (v : Fin (2*n) → T.A) := bracket T (v (dx i)) (x i)

theorem residual_corner (h : SplitAt x eqs s c i) (ht : ∀ p ∈ eqs, eval x p = 0)
    {v : Fin (2*n) → T.A} (hv : Sol T x eqs v) :
    let u := v - innerV T x (correction T x i v)
    ∀ k, base k ∈ c → T.L (x i) * u k = 0 ∧ right T (x i) * u k = 0 := by
  let u := v - innerV T x (correction T x i v)
  have hu : Sol T x eqs u := (remove_inner ht _).mpr hv
  have h0 : u (dx i) = 0 := by
    have hh := hv _ (h.left i h.common)
    simp only [rel,dadd,dmul,eval,dvar,dneg,← sub_eq_add_neg,sub_eq_zero] at hh
    unfold u
    rw [Pi.sub_apply,
      innerV,entry_dx,correction,inner_correction (h.proj i h.common) hh,sub_self]
  have common (j) (hj : j ∈ c) : T.L (x i) * u (dx j) = 0 ∧ right T (x i) * u (dx j) = 0 := by
    have hl := hu _ (h.left j hj)
    have hr := hu _ (h.right j hj)
    simp only [rel,dadd,dmul,eval,dvar,dneg,h0, mul_zero,zero_add,neg_zero,add_zero] at hl hr
    exact ⟨hl,hr⟩
  dsimp only
  intro k hk
  change T.L (x i) * u k = 0 ∧ right T (x i) * u k = 0
  have hs := hu _ (h.sa _ hk)
  simp only [rel,dadd,dstar,dneg,dvar,← sub_eq_add_neg,sub_eq_zero] at hs
  have he : u k = u (dx (base k)) := by
    have hd : k = dx (base k) ∨ k = dxs (base k) := by
      simp only [Fin.ext_iff,dx,dxs,base]
      omega
    exact hd.elim (congrArg u) (fun hh => (congrArg u hh).trans hs)
  rw [he]
  exact common _ hk

theorem turn_comm {E a : M} (hu : EquivBy E E U) (ha : Piece E a) :
    turn E U * a = a * turn E U := by
  have hl : U * a = U := by rw [← hu.onSrc,mul_assoc,ha.right]
  have hr : a * U = U := by rw [← hu.onDst,← mul_assoc,ha.left]
  rw [turn,add_mul,mul_add,hl,hr,sub_mul,mul_sub,ha.left,ha.right,one_mul,mul_one]

theorem rot_corner {E : M} (he : Projection E) (hu : EquivBy E E U)
    {z : T.A} (hl : T.L E * z = 0) (hr : right T E * z = 0) :
    rot T (turn E U) * z = z := by
  have hl' : T.L U * z = 0 := by rw [← hu.onSrc,map_mul,mul_assoc,hl,mul_zero]
  have hs : E * star U = star U := by simpa only [star_mul,he.sa] using congrArg star hu.onSrc
  have hr' : right T (star U) * z = 0 := by rw [← hs,right_mul,mul_assoc,hr,mul_zero]
  rw [rot,rect,mul_assoc,turn,star_add,star_sub,star_one,he.sa,
    right_add,right_sub,right_one,add_mul,hr',zero_add,sub_mul,hr,sub_zero,one_mul,
    map_add,map_sub,map_one,add_mul,hl',zero_add,sub_mul,hl,sub_zero,one_mul]

def move (T : TensorOpData F) (x y : Fin n → M) (i : Fin n) (s : Finset (Fin n)) (g : M)
    (v : Fin (2*n) → T.A) (k : Fin (2*n)) :=
  if base k ∈ s then
    rot T g * (v k - innerV T x (correction T x i v) k) +
      innerV T y (correction T x i v) k
  else v k

theorem move_matrix (T : TensorOpData F) (x y : Fin n → M) (i : Fin n)
    (s : Finset (Fin n)) (g : M) :
    ∃ S, ∀ v, act S v = move T x y i s g v := by
  apply forms_matrix
  intro k
  by_cases hk : base k ∈ s
  · simp only [move,if_pos hk,innerV,bracket,correction]
    exact form_add (form_mul _ (form_sub (form_coord _) (form_mul _ (form_mul _ (form_coord _)))))
      (form_mul _ (form_mul _ (form_coord _)))
  · simp only [move,if_neg hk]
    exact form_coord _

theorem move_inverse (hi : i ∉ s) (he : y i = x i) (hg : star g * g = 1)
    (v : Fin (2*n) → T.A) :
    move T y x i s (star g) (move T x y i s g v) = v := by
  have hc : correction T y i (move T x y i s g v) = correction T x i v := by
    simp only [correction,move,base_dx,if_neg hi,he]
  funext k
  rw [move,hc,move]
  split
  · rw [add_sub_cancel_right,← mul_assoc,rot_inv hg,one_mul,sub_add_cancel]
  · rfl

theorem move_zero (T : TensorOpData F) (x y : Fin n → M) (i : Fin n)
    (s : Finset (Fin n)) (g : M) : move T x y i s g 0 = 0 := by
  funext k
  simp [move,innerV,correction,bracket]


/-- Subtract the common inner variation, conjugate the residual flag variables
and restore the same inner variation at the new point. -/
theorem move_solution (h : SplitAt x eqs s c i) (ht : ∀ p ∈ eqs, eval x p = 0)
    (hu : EquivBy (x i) (x i) U)
    {v : Fin (2*n) → T.A} (hv : Sol T x eqs v) :
    let a := turn (x i) U
    let y := rotated s a x
    (∀ p ∈ eqs, eval y p = 0) ∧ Sol T y eqs (move T x y i s a v) := by
  let a := turn (x i) U
  let y := rotated s a x
  let z := correction T x i v
  let w := move T x y i s a v
  have he := h.proj i h.common
  obtain ⟨hg,hg'⟩ := turn_unitary he hu
  have hres : Sol T x eqs (v - innerV T x z) := (remove_inner ht z).mpr hv
  have hf (j : Fin n) (hj : j ∉ s) : y j = x j := if_neg hj
  have hf' (k : Fin (2*n)) (hk : base k ∉ s) :
      (w - innerV T y z) k = (v - innerV T x z) k := by
    have he' : entry y k = entry x k := by rw [entry,entry,hf _ hk]
    rw [Pi.sub_apply,Pi.sub_apply,innerV,innerV,he']
    exact congrArg (· - bracket T z (entry x k)) (if_neg hk)
  have hm (j : Fin n) (hj : j ∈ s ∨ j ∈ c) : y j = a * x j * star a := by
    rcases hj with hs|hc
    · exact if_pos hs
    · rw [hf j (h.fixed j hc),show a * x j = x j * a from turn_comm hu (h.piece j hc),
        mul_assoc,show a * star a = 1 from hg',mul_one]
  have hm' (k : Fin (2*n)) (hk : base k ∈ s ∨ base k ∈ c) :
      (w - innerV T y z) k = rot T a * (v - innerV T x z) k := by
    rcases hk with hs|hc
    · change move T x y i s a v k - innerV T y z k = _
      rw [move,if_pos hs,show correction T x i v = z from rfl,add_sub_cancel_right,Pi.sub_apply]
    · obtain ⟨hl,hr⟩ := residual_corner h ht hv k hc
      exact (hf' k (h.fixed _ hc)).trans (rot_corner he hu hl hr).symm
  have both (p) (hp : p ∈ eqs) :
      eval y p = 0 ∧ deriv T y (w - innerV T y z) p = 0 := by
    rcases h.split p hp with h₁|h₂
    · obtain ⟨l,r⟩ := on_same h₁ hf hf'
      exact ⟨l.trans (ht p hp),r.trans (hres p hp)⟩
    · obtain ⟨l,r⟩ := on_rot (g := a) h₂ hg hg' hm hm'
      rw [l,r,ht p hp,hres p hp,mul_zero,zero_mul,mul_zero]
      exact ⟨rfl,rfl⟩
  have ht' : ∀ p ∈ eqs, eval y p = 0 := fun p hp => (both p hp).1
  exact ⟨ht', (remove_inner ht' z).mp (fun p hp => (both p hp).2)⟩

theorem rotated_true (h : SplitAt x eqs s c i) (ht : ∀ p ∈ eqs, eval x p = 0)
    (hu : EquivBy (x i) (x i) U) (T : TensorOpData F) :
    ∀ p ∈ eqs, eval (rotated s (turn (x i) U) x) p = 0 :=
  (move_solution (T := T) h ht hu (v := 0) (fun p _ => by simp [deriv,Amp.dot])).1

theorem rotate_dim_le (h : SplitAt x eqs s c i) (ht : ∀ p ∈ eqs, eval x p = 0)
    (hu : EquivBy (x i) (x i) U) {N : ℕ} {hN : 0 < N} (B : MatrixFactorData T.FA N hN)
    (hm : eqs.length ≤ N) (hk : 2*n ≤ N) :
    matrixKerDim B hm hk (jac T x eqs) ≤
      matrixKerDim B hm hk (jac T (rotated s (turn (x i) U) x) eqs) := by
  let a := turn (x i) U
  let y := rotated s a x
  have hi := h.fixed i h.common
  obtain ⟨S,hS⟩ := move_matrix T x y i s a
  apply Amp.compare_kernel B hm hk hm hk _ _ S
  · intro v hv
    rw [hS,sol_iff]
    exact (move_solution h ht hu (sol_iff.mp hv)).2
  · intro v _ hz
    rw [hS] at hz
    have hy : y i = x i := if_neg hi
    have hs : star a * a = 1 := (turn_unitary (h.proj i h.common) hu).1
    have hh := move_inverse hi hy hs v
    rw [hz,move_zero] at hh
    exact hh.symm

theorem rotate_dim (h : SplitAt x eqs s c i) (ht : ∀ p ∈ eqs, eval x p = 0)
    (hu : EquivBy (x i) (x i) U) {N : ℕ} {hN : 0 < N} (B : MatrixFactorData T.FA N hN)
    (hm : eqs.length ≤ N) (hk : 2*n ≤ N) :
    matrixKerDim B hm hk (jac T (rotated s (turn (x i) U) x) eqs) =
    matrixKerDim B hm hk (jac T x eqs) := by
  refine le_antisymm ?_ (rotate_dim_le h ht hu B hm hk)
  have he := h.proj i h.common
  let a := turn (x i) U
  let y := rotated s a x
  have hy : y i = x i := if_neg (h.fixed i h.common)
  have hu' : EquivBy (y i) (y i) (star U) := by
    rw [hy]
    refine ⟨by rw [star_star,hu.final], by rw [star_star,hu.initial], ?_, ?_⟩
    · simpa only [star_mul,he.sa] using congrArg star hu.onDst
    · simpa only [star_mul,he.sa] using congrArg star hu.onSrc
  have h' := rotate_dim_le (split_rotated h a) (rotated_true h ht hu T) hu' B hm hk
  have heq : turn (y i) (star U) = star a := by rw [hy]; simp [a,turn,he.sa]
  have hret : rotated s (turn (y i) (star U)) y = x := by
    rw [heq]
    exact rotate_inv s x (turn_unitary he hu).1
  change matrixKerDim B hm hk (jac T y eqs) ≤ matrixKerDim B hm hk
    (jac T (rotated s (turn (y i) (star U)) y) eqs) at h'
  rwa [hret] at h'

end S5
end Compression.LowerFive
