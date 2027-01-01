import LowerFive.S5_MatrixRank
import LowerFive.S5_OrbitJump

/-! Complexified derivatives with independent coordinates for the formal adjoints.
Both the inner variation and change of variables act on the right module. -/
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

variable {x y : Fin n → M} {v u : Fin (2*n) → T.A}

def dx (i : Fin n) : Fin (2*n) := ⟨2*i.val,by omega⟩
def dxs (i : Fin n) : Fin (2*n) := ⟨2*i.val+1,by omega⟩
def base (k : Fin (2*n)) : Fin n := ⟨k.val / 2,by omega⟩
def entry (x : Fin n → M) (k : Fin (2*n)) :=
  if k.val % 2 = 0 then x (base k) else star (x (base k))

@[simp] theorem base_dx (i : Fin n) : base (dx i) = i := Fin.ext (by simp [base,dx])
@[simp] theorem base_dxs (i : Fin n) : base (dxs i) = i := Fin.ext (by simp [base,dxs]; omega)
@[simp] theorem entry_dx (x : Fin n → M) (i : Fin n) : entry x (dx i) = x i := by
  simp [entry,show (dx i).val % 2 = 0 by unfold dx; dsimp; omega]
@[simp] theorem entry_dxs (x : Fin n → M) (i : Fin n) : entry x (dxs i) = star (x i) := by
  simp [entry,show (dxs i).val % 2 ≠ 0 by unfold dxs; dsimp; omega]

def deriv (T : TensorOpData F) (x : Fin n → M) (v : Fin (2*n) → T.A) (p : StarPoly n) :=
  Amp.dot (dEval T x p) v

@[simp] theorem dconst (c : ℂ) : deriv T x v (.const c) = 0 := by
  simp [deriv,Amp.dot,dEval]
@[simp] theorem dvar (i : Fin n) : deriv T x v (.var i) = v (dx i) := by
  have h (k : Fin (2*n)) : k.val = 2*i.val ↔ k = dx i := ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩
  simp [deriv,Amp.dot,dEval,h,ite_mul]
@[simp] theorem dstar (i : Fin n) : deriv T x v (.varStar i) = v (dxs i) := by
  have h (k : Fin (2*n)) : k.val = 2*i.val+1 ↔ k = dxs i := ⟨fun h => Fin.ext h,fun h => by rw [h]; rfl⟩
  simp [deriv,Amp.dot,dEval,h,ite_mul]
@[simp] theorem dadd (p q : StarPoly n) :
    deriv T x v (.add p q) = deriv T x v p + deriv T x v q := by
  simp only [deriv,Amp.dot,dEval,add_mul,Finset.sum_add_distrib]
@[simp] theorem dneg (p : StarPoly n) : deriv T x v (.neg p) = -deriv T x v p := by
  simp only [deriv,Amp.dot,dEval,neg_mul,Finset.sum_neg_distrib]
@[simp] theorem dmul (p q : StarPoly n) :
    deriv T x v (.mul p q) = right T (eval x q) * deriv T x v p +
      T.L (eval x p) * deriv T x v q := by
  simp only [deriv,Amp.dot,dEval,right,add_mul,Finset.sum_add_distrib,mul_assoc,Finset.mul_sum]

theorem dsub (p : StarPoly n) :
    deriv T x (v-u) p = deriv T x v p - deriv T x u p := by
  simp only [deriv,Amp.dot,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

def bracket (T : TensorOpData F) (z : T.A) (a : M) := (right T a - T.L a) * z
def innerV (T : TensorOpData F) (x : Fin n → M) (z : T.A) (k : Fin (2*n)) :=
  bracket T z (entry x k)

theorem bracket_mul (a b : M) (z : T.A) :
    right T b * bracket T z a + T.L a * bracket T z b = bracket T z (a*b) := by
  rw [bracket,bracket,bracket,right_mul,map_mul,← mul_assoc,← mul_assoc,← add_mul,
    mul_sub,mul_sub,commute T a b]
  abel_nf

theorem right_smul (T : TensorOpData F) (c : ℂ) (a : M) :
    right T (c • a) = c • right T a := by
  change T.R (c • MulOpposite.op a) = _
  rw [map_smul]; rfl

theorem inner_deriv (z : T.A) (p : StarPoly n) :
    deriv T x (innerV T x z) p = bracket T z (eval x p) := by
  induction p with
  | const c => simp [bracket,eval,right_smul]
  | var i => simp [innerV,eval]
  | varStar i => simp [innerV,eval]
  | add p q hp hq =>
    rw [dadd,hp,hq,eval,bracket,bracket,bracket,map_add,right_add,← add_mul]
    congr 1; abel
  | neg p hp =>
    have h (a : M) : right T (-a) = -right T a := by simp [right]
    rw [dneg,hp,eval,bracket,bracket,h,map_neg,← neg_mul,neg_sub,neg_sub_neg]
  | mul p q hp hq => rw [dmul,hp,hq,eval,bracket_mul]

def On (s : Fin n → Prop) : StarPoly n → Prop
  | .const _ => True
  | .var i | .varStar i => s i
  | .neg p => On s p
  | .add p q | .mul p q => On s p ∧ On s q

theorem on_same {s : Fin n → Prop} {p : StarPoly n} (hp : On s p)
    (he : ∀ i, s i → y i = x i)
    (hd : ∀ k, s (base k) → u k = v k) :
    eval y p = eval x p ∧ deriv T y u p = deriv T x v p := by
  induction p with
  | const c => simp [eval]
  | var i => simp [eval,he i hp,hd (dx i) (by simpa using (show s i from hp))]
  | varStar i => simp [eval,he i hp,hd (dxs i) (by simpa using (show s i from hp))]
  | neg p ih => simp [eval,(ih hp).1,(ih hp).2]
  | add p q ih jh =>
    obtain ⟨a,b⟩ := ih hp.1
    obtain ⟨c,d⟩ := jh hp.2
    simp [eval,a,b,c,d]
  | mul p q ih jh =>
    obtain ⟨a,b⟩ := ih hp.1
    obtain ⟨c,d⟩ := jh hp.2
    simp [eval,a,b,c,d]

def rot (T : TensorOpData F) (g : M) := rect T g (star g)

theorem rot_inv {g : M} (hg : star g * g = 1) :
    rot T (star g) * rot T g = 1 := by
  rw [rot,rot,rect_mul,star_star,hg,rect,right_one,map_one,mul_one]

theorem equivL {a b g : M} (hh : b * g = g * a) :
    T.L b * rot T g = rot T g * T.L a := by
  rw [rot,rect,← mul_assoc,← map_mul,hh,map_mul,mul_assoc,commute T a,← mul_assoc]

theorem equivR {a b g : M} (hh : star g * b = a * star g) :
    right T b * rot T g = rot T g * right T a := by
  rw [rot,rect,← mul_assoc,← commute,mul_assoc,← right_mul,hh,right_mul,mul_assoc]

theorem on_rot {g : M} {s : Fin n → Prop} {p : StarPoly n} (hp : On s p)
    (h₁ : star g * g = 1) (h₂ : g * star g = 1)
    (he : ∀ i, s i → y i = g * x i * star g)
    (hd : ∀ k, s (base k) → u k = rot T g * v k) :
    eval y p = g * eval x p * star g ∧ deriv T y u p = rot T g * deriv T x v p := by
  induction p with
  | const c => simp [eval,mul_smul_comm,smul_mul_assoc,h₂]
  | var i => simp [eval,he i hp,hd (dx i) (by simpa using (show s i from hp))]
  | varStar i =>
    simp [eval,he i hp,hd (dxs i) (by simpa using (show s i from hp)),star_mul,mul_assoc]
  | neg p ih => simp [eval,(ih hp).1,(ih hp).2]
  | add p q ih jh =>
    obtain ⟨a,b⟩ := ih hp.1
    obtain ⟨c,d⟩ := jh hp.2
    simp [eval,a,b,c,d,mul_add,add_mul]
  | mul p q ih jh =>
    obtain ⟨a,b⟩ := ih hp.1
    obtain ⟨c,d⟩ := jh hp.2
    have hl : eval y p * g = g * eval x p := by rw [a,mul_assoc,h₁,mul_one]
    have hr : star g * eval y q = eval x q * star g := by
      rw [c,← mul_assoc,← mul_assoc,h₁,one_mul]
    constructor
    · rw [eval,eval,a, mul_assoc (g * _),hr,← mul_assoc, mul_assoc g]
    · rw [dmul,dmul,b,d,← mul_assoc,← mul_assoc (T.L _),equivL hl,equivR hr,
        mul_assoc,mul_assoc,mul_add]

def jac (T : TensorOpData F) (x : Fin n → M) (eqs : List (StarPoly n)) :=
  fun i : Fin eqs.length => dEval T x (eqs.get i)

def Sol (T : TensorOpData F) (x : Fin n → M) (eqs : List (StarPoly n))
    (v : Fin (2*n) → T.A) : Prop := ∀ p ∈ eqs, deriv T x v p = 0

theorem sol_iff {eqs : List (StarPoly n)} :
    act (jac T x eqs) v = 0 ↔ Sol T x eqs v := by
  constructor
  · intro h p hp
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
    exact congrFun h i
  · intro h
    exact funext fun i => h _ (List.get_mem _ _)

theorem remove_inner {eqs : List (StarPoly n)} (h : ∀ p ∈ eqs, eval x p = 0) (z : T.A) :
    Sol T x eqs (v - innerV T x z) ↔ Sol T x eqs v := by
  unfold Sol
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [dsub,inner_deriv,h p hp,bracket,right_zero,map_zero,sub_self,zero_mul,sub_zero]


end S5
end Compression.LowerFive
