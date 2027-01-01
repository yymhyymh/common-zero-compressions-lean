import LowerFive.S5_JointBound
import LowerFive.S5_VerticalKernel
import LowerFive.S5_Haar

/-! Reading the vertical equations off an actual finite polynomial list.
The original three half-projections have their own indices. -/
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

variable {x : Fin n → M} {ps : List (StarPoly n)}
    {v : Fin (2*n) → T.A} {S : Finset (Fin (2*n))}

theorem sol_rel (h : Sol T x ps v) {a b : StarPoly n} (hmem : rel a b ∈ ps) :
    deriv T x v a = deriv T x v b := by
  have hh := h _ hmem
  rwa [rel,dadd,dneg,← sub_eq_add_neg,sub_eq_zero] at hh

theorem sol_tied (h : Sol T x ps v) {p q : StarPoly n}
    (hmem : rel (.mul p q) (.mul q p) ∈ ps) (hz : deriv T x v p = 0) :
    Tied T (eval x p) (deriv T x v q) := by
  have hh := sol_rel h hmem
  rwa [dmul,dmul,hz,mul_zero,zero_add,mul_zero,add_zero] at hh

theorem sol_proj (h : Sol T x ps v) {p : StarPoly n} (hmem : rel (.mul p p) p ∈ ps) :
    Tangent T (eval x p) (deriv T x v p) := by
  have hh := sol_rel h hmem
  rwa [dmul] at hh

theorem sol_sa (h : Sol T x ps v) {j : Fin n} (hs : rel (.varStar j) (.var j) ∈ ps) :
    v (dxs j) = v (dx j) := by simpa only [dvar,dstar] using sol_rel h hs

theorem deriv_on_zero {f : Fin n → Prop} {p : StarPoly n} (hp : On f p)
    (h : ∀ j, f j → v (dx j) = 0 ∧ v (dxs j) = 0) : deriv T x v p = 0 := by
  induction p with
  | const _ => simp
  | var j => rw [dvar,(h j hp).1]
  | varStar j => rw [dstar,(h j hp).2]
  | neg p ih => rw [dneg,ih hp,neg_zero]
  | add p q ih jh => rw [dadd,ih hp.1,jh hp.2,zero_add]
  | mul p q ih jh => rw [dmul,ih hp.1,jh hp.2,mul_zero,mul_zero,zero_add]

structure Indices (n : ℕ) where
  E : Fin n
  Q : Fin 3 → Fin n
  f : Fin n
  A : Fin n
  B : Fin n
  C : Fin n

namespace Indices
variable (I : Indices n)

def q (j : Fin 3) : StarPoly n := rel (.var (I.Q j)) (.var I.E)
def w : StarPoly n := rel (.const 1) (.var I.E)
def sumQ : StarPoly n := .add (I.q 0) (I.q 1)
def L : StarPoly n := .add (.var I.E) (.var I.f)

def shared (j : Fin n) := j = I.E ∨ (∃ a, j = I.Q a)

/-- The visible coordinates include both slots of E and the three Q's. -/
def Visible (S : Finset (Fin (2*n))) :=
  ∀ j, I.shared j → dx j ∈ S ∧ dxs j ∈ S

end Indices

/-- The facts supplied by the original-row construction. In particular the
bare common-piece interface alone does not identify f with this pair. -/
structure OriginalRows (W : CommonPieceWitness F e) (x : Fin n → M) (I : Indices n) : Prop where
  evalE : x I.E = W.E
  evalQ : ∀ j, x (I.Q j) = W.Q j
  evalf : x I.f = W.f
  kill₀ : W.q 0 * W.f = 0
  kill₁ : W.q 1 * W.f = 0
  Aeq : x I.A = W.Q 0
  Bproj : Projection (x I.B)
  Bcomm : (W.E+W.f) * x I.B = x I.B * (W.E+W.f)
  Btrace : F.tr (x I.B * (W.E+W.f)) = e
  diffuse : DiffuseOn F (1-(W.E+W.f)) (observable W)
  Cproj : Projection (x I.C)
  Ctrace : F.tr (x I.C) = 1/2
  Cpiece : Piece (W.q 2) (x I.C)

/-- Only membership in the finite equation list and the value of the
observable are used here. The observable may be written in any equivalent form. -/
structure Registered (W : CommonPieceWitness F e) (x : Fin n → M) (I : Indices n)
    (ps : List (StarPoly n)) : Prop where
  Aeq : rel (.var I.A) (.var (I.Q 0)) ∈ ps
  sa : ∀ j, j = I.A ∨ j = I.B ∨ j = I.C ∨ j = I.f → rel (.varStar j) (.var j) ∈ ps
  fproj : rel (.mul (.var I.f) (.var I.f)) (.var I.f) ∈ ps
  fleft : rel (.mul I.w (.var I.f)) (.var I.f) ∈ ps
  fright : rel (.mul (.var I.f) I.w) (.var I.f) ∈ ps
  fzeroL : rel (.mul I.sumQ (.var I.f)) (.const 0) ∈ ps
  fzeroR : rel (.mul (.var I.f) I.sumQ) (.const 0) ∈ ps
  Bproj : rel (.mul (.var I.B) (.var I.B)) (.var I.B) ∈ ps
  BL : rel (.mul I.L (.var I.B)) (.mul (.var I.B) I.L) ∈ ps
  BT : ∃ o, On (fun j => I.shared j ∨ j = I.f) o ∧ eval x o = observable W ∧
    rel (.mul o (.var I.B)) (.mul (.var I.B) o) ∈ ps
  Cproj : rel (.mul (.var I.C) (.var I.C)) (.var I.C) ∈ ps
  Cleft : rel (.mul (I.q 2) (.var I.C)) (I.q 2) ∈ ps
  Cright : rel (.mul (.var I.C) (I.q 2)) (I.q 2) ∈ ps

variable {W : CommonPieceWitness F e} {I : Indices n}

theorem shared_zero (hs : I.Visible S) (hv : Vertical (jac T x ps) S v)
    {p : StarPoly n} (hp : On I.shared p) : deriv T x v p = 0 :=
  deriv_on_zero hp fun j hj => ⟨hv.2 _ (hs j hj).1,hv.2 _ (hs j hj).2⟩

theorem q_eval (o : OriginalRows W x I) (j : Fin 3) : eval x (I.q j) = W.q j := by
  simp only [Indices.q,rel,eval,o.evalQ,o.evalE,W.Q_def]
  abel

theorem q_zero (hs : I.Visible S) (hv : Vertical (jac T x ps) S v) (j : Fin 3) :
    deriv T x v (I.q j) = 0 :=
  shared_zero hs hv (show On I.shared (I.q j) from ⟨Or.inr ⟨j,rfl⟩,Or.inl rfl⟩)

theorem f_zero (o : OriginalRows W x I) (r : Registered W x I ps)
    (hs : I.Visible S) (hv : Vertical (jac T x ps) S v) : v (dx I.f) = 0 := by
  have h := sol_iff.mp hv.1
  have ew : eval x I.w = W.w := by simp [Indices.w,rel,eval,o.evalE,W.w_def,sub_eq_add_neg]
  have dw : deriv T x v I.w = 0 := shared_zero hs hv (show On I.shared I.w from ⟨trivial,Or.inl rfl⟩)
  have eq : eval x I.sumQ = W.q 0 + W.q 1 := by rw [Indices.sumQ,eval,q_eval o,q_eval o]
  have dq : deriv T x v I.sumQ = 0 := by rw [Indices.sumQ,dadd,q_zero hs hv,q_zero hs hv,zero_add]
  have f₁ := sol_rel h r.fleft
  have f₂ := sol_rel h r.fright
  have f₃ := sol_rel h r.fzeroL
  have f₄ := sol_rel h r.fzeroR
  have f₅ := sol_proj h r.fproj
  simp only [dmul,dvar,dconst,dw,dq,mul_zero,zero_add,add_zero,ew,eq,eval,o.evalf]
    at f₁ f₂ f₃ f₄ f₅
  exact pair_df_zero W o.kill₀ o.kill₁ f₁ f₂ f₃ f₄ f₅

theorem A_zero (r : Registered W x I ps) (hs : I.Visible S)
    (hv : Vertical (jac T x ps) S v) : v (dx I.A) = 0 := by
  have hh := sol_rel (sol_iff.mp hv.1) r.Aeq
  rw [dvar,dvar] at hh
  exact hh.trans (hv.2 _ (hs _ (Or.inr ⟨0,rfl⟩)).1)

theorem B_constraints (o : OriginalRows W x I) (r : Registered W x I ps)
    (hs : I.Visible S) (hv : Vertical (jac T x ps) S v) :
    Tangent T (x I.B) (v (dx I.B)) ∧ Tied T (W.E+W.f) (v (dx I.B)) ∧
      Tied T (observable W) (v (dx I.B)) := by
  have h := sol_iff.mp hv.1
  have hf := f_zero o r hs hv
  have hE := hv.2 _ (hs I.E (Or.inl rfl)).1
  have hL : deriv T x v I.L = 0 := by rw [Indices.L,dadd,dvar,dvar,hE,hf,zero_add]
  have h₁ := sol_proj h r.Bproj
  have h₂ := sol_tied h r.BL hL
  obtain ⟨p,hp,he,hr⟩ := r.BT
  have h₃ := sol_tied h hr (deriv_on_zero hp (by
    rintro j (hj|rfl)
    · exact ⟨hv.2 _ (hs j hj).1,hv.2 _ (hs j hj).2⟩
    · exact ⟨hf,(sol_sa h (r.sa _ (by simp))).trans hf⟩))
  rw [he,dvar] at h₃
  rw [Indices.L,eval,eval,eval,o.evalE,o.evalf,dvar] at h₂
  rw [eval,dvar] at h₁
  exact ⟨h₁,h₂,h₃⟩

theorem C_constraints (o : OriginalRows W x I) (r : Registered W x I ps)
    (hs : I.Visible S) (hv : Vertical (jac T x ps) S v) :
    Tangent T (x I.C) (v (dx I.C)) ∧ T.L (W.q 2) * v (dx I.C) = 0 ∧
      right T (W.q 2) * v (dx I.C) = 0 := by
  have h := sol_iff.mp hv.1
  have h₁ := sol_proj h r.Cproj
  have h₂ := sol_rel h r.Cleft
  have h₃ := sol_rel h r.Cright
  simp only [dmul,dvar,q_zero hs hv,q_eval o,mul_zero,zero_add,add_zero,eval] at h₁ h₂ h₃
  exact ⟨h₁,h₂,h₃⟩

theorem original_cost (o : OriginalRows W x I) (r : Registered W x I ps)
    (hs : I.Visible S) {b : ℝ}
    (next : Cost T.FA (fun v => (Vertical (jac T x ps) S v ∧ v (dx I.B) = 0) ∧
      v (dx I.C) = 0) b) :
    Cost T.FA (Vertical (jac T x ps) S) (2*e^2 + (e + b)) :=
  B_cost W o.Bproj o.Bcomm o.Btrace o.diffuse (form_coord (dx I.B))
    (fun _ hv => B_constraints o r hs hv)
    (C_cost W o.Cproj o.Cpiece o.Ctrace (form_coord (dx I.C))
      (fun _ hv => C_constraints o r hs hv.1) next)


/-- A syntactic certificate for a fixed variable. Arbitrary functions of the
generators are not treated as polynomials. The kernel clause uses the actual
support at the point and only finite equations for its linearization. -/
inductive Forced (F : II1 M) (x : Fin n → M) (ps : List (StarPoly n))
    (known : Fin n → Prop) : Fin n → Prop
  | given {j} (hj : known j) : Forced F x ps known j
  | poly {j} {a b : StarPoly n} {s : Fin n → Prop}
      (ha : On s a) (hb : On s b) (earlier : ∀ l, s l → Forced F x ps known l)
      (h : rel (.var j) a ∈ ps) (h' : rel (.varStar j) b ∈ ps) : Forced F x ps known j
  | saPoly {j} {a : StarPoly n} {s : Fin n → Prop}
      (ha : On s a) (earlier : ∀ l, s l → Forced F x ps known l)
      (h : rel (.var j) a ∈ ps) (h' : rel (.varStar j) (.var j) ∈ ps) :
      Forced F x ps known j
  | kernel {j} {p a : StarPoly n} {s : Fin n → Prop} (hp : On s p) (ha : On s a)
      (earlier : ∀ l, s l → Forced F x ps known l)
      (proj : Projection (eval x p)) (sub : Piece (x j) (eval x p))
      (sa : star (eval x a) = eval x a) (full : F.rs (eval x a) = eval x p - x j)
      (hsa : rel (.varStar j) (.var j) ∈ ps)
      (hsq : rel (.mul (.var j) (.var j)) (.var j) ∈ ps)
      (hl : rel (.mul p (.var j)) (.var j) ∈ ps)
      (hr : rel (.mul (.var j) p) (.var j) ∈ ps)
      (h₁ : rel (.mul a (.var j)) (.const 0) ∈ ps)
      (h₂ : rel (.mul (.var j) a) (.const 0) ∈ ps) : Forced F x ps known j

theorem forced_zero {known : Fin n → Prop} {j : Fin n} (h : Forced F x ps known j)
    (hv : Sol T x ps v) (hk : ∀ l, known l → v (dx l) = 0 ∧ v (dxs l) = 0) :
    v (dx j) = 0 ∧ v (dxs j) = 0 := by
  induction h with
  | given hj => exact hk _ hj
  | poly ha hb _ h h' ih =>
    simpa only [dvar,dstar] using And.intro ((sol_rel hv h).trans (deriv_on_zero ha ih))
      ((sol_rel hv h').trans (deriv_on_zero hb ih))
  | saPoly ha _ h h' ih =>
    have he := (sol_rel hv h).trans (deriv_on_zero ha ih)
    rw [dvar] at he
    exact ⟨he,(sol_sa hv h').trans he⟩
  | kernel hp ha _ proj sub sa full hsa hsq hl hr h₁ h₂ ih =>
    have h := sol_proj hv hsq
    have l := sol_rel hv hl
    have r := sol_rel hv hr
    have l' := sol_rel hv h₁
    have r' := sol_rel hv h₂
    simp only [dmul,deriv_on_zero hp ih,deriv_on_zero ha ih,dvar,dconst,eval,
      mul_zero,zero_add,add_zero] at h l r l' r'
    have hz := kernel_vertical_zero proj sub.proj sub sa full l r l' r' h
    exact ⟨hz,(sol_sa hv hsa).trans hz⟩

theorem forced_all {known : Fin n → Prop} (h : ∀ j, Forced F x ps known j)
    (hv : Sol T x ps v) (hk : ∀ l, known l → v (dx l) = 0 ∧ v (dxs l) = 0) : v = 0 := by
  funext k
  have hh := forced_zero (h (base k)) hv hk
  have hd : k = dx (base k) ∨ k = dxs (base k) := by
    simp only [Fin.ext_iff,dx,dxs,base]
    omega
  exact hd.elim (fun he => (congrArg v he).trans hh.1) (fun he => (congrArg v he).trans hh.2)

def Known (I : Indices n) (S : Finset (Fin (2*n))) (j : Fin n) :=
  (dx j ∈ S ∧ dxs j ∈ S) ∨ j = I.A ∨ j = I.B ∨ j = I.C ∨ j = I.f

theorem known_zero (o : OriginalRows W x I) (r : Registered W x I ps)
    (hs : I.Visible S) (hv : Vertical (jac T x ps) S v)
    (hb : v (dx I.B) = 0) (hc : v (dx I.C) = 0) :
    ∀ j, Known I S j → v (dx j) = 0 ∧ v (dxs j) = 0 := by
  rintro j (h|h)
  · exact ⟨hv.2 _ h.1,hv.2 _ h.2⟩
  · rw [sol_sa (sol_iff.mp hv.1) (r.sa j h),and_self]
    rcases h with rfl|rfl|rfl|rfl
    · exact A_zero r hs hv
    · exact hb
    · exact hc
    · exact f_zero o r hs hv

theorem triple_cost (o : OriginalRows W x I) (r : Registered W x I ps)
    (hs : I.Visible S) (haux : ∀ j, Forced F x ps (Known I S) j) :
    Cost T.FA (Vertical (jac T x ps) S) (e + 2*e^2) := by
  rw [show e + 2*e^2 = 2*e^2 + (e + 0) by ring]
  apply original_cost o r hs
  apply Cost.zero
  rintro v ⟨⟨hv,hb⟩,hc⟩
  exact forced_all haux (sol_iff.mp hv.1) (known_zero o r hs hv hb hc)

def sym (p : M) := p + p - 1
def symP (i : Fin n) : StarPoly n := rel (.add (.var i) (.var i)) (.const 1)
def uv (u w : Fin n) : StarPoly n :=
  .mul (.mul (.var u) (.var u)) (.mul (.var w) (.var w))

theorem symP_eval (x : Fin n → M) (j : Fin n) : eval x (symP j) = sym (x j) := by
  simp [symP,sym,rel,eval,sub_eq_add_neg]

theorem symP_zero {j : Fin n} (h : v (dx j) = 0) : deriv T x v (symP j) = 0 := by
  simp [symP,rel,h]

theorem sym_tied {p : M} {d : T.A} (h : Tied T p d) : Tied T (sym p) d := by
  exact tied_sub (by rw [Tied,map_add,right_add,add_mul,add_mul,h]) (by simp [Tied])

/-- Explicit hypotheses at the free-group point. The third relation is
C U² V² = U² V² A. The table uses half-projections in the commutators. -/
structure HaarRows (F : II1 M) (x : Fin n → M) (I : Indices n)
    (ps : List (StarPoly n)) (u w : Fin n) : Prop where
  Aproj : Projection (x I.A)
  Atr : F.tr (x I.A) = 1/2
  U : Haar F (x u)
  V : Haar F (x w)
  BV : x I.B * x w = x w * x I.B
  C : sym (x I.C) = x u ^ 2 * (x w ^ 2 * sym (x I.A) * star (x w ^ 2)) * star (x u ^ 2)
  prod : Haar F (sym (x I.B) * (x w ^ 2 * sym (x I.A) * star (x w ^ 2)))
  Ueq : rel (.mul (.var u) (.varStar u)) (.const 1) ∈ ps
  Veq : rel (.mul (.var w) (.varStar w)) (.const 1) ∈ ps
  AUeq : rel (.mul (.var I.A) (.var u)) (.mul (.var u) (.var I.A)) ∈ ps
  BVeq : rel (.mul (.var I.B) (.var w)) (.mul (.var w) (.var I.B)) ∈ ps
  Ceq : rel (.mul (symP I.C) (uv u w)) (.mul (uv u w) (symP I.A)) ∈ ps

theorem unitary_slots {i : Fin n} (h : Sol T x ps v) (hu : star (x i) * x i = 1)
    (he : rel (.mul (.var i) (.varStar i)) (.const 1) ∈ ps) (hz : v (dx i) = 0) :
    v (dx i) = 0 ∧ v (dxs i) = 0 := by
  have hd := sol_rel h he
  simp only [dmul,dvar,dstar,eval,dconst] at hd
  exact ⟨hz,adjoint_fixed hu hz hd⟩

theorem V_zero {u w : Fin n} (o : OriginalRows W x I) (a : HaarRows F x I ps u w)
    (h : Sol T x ps v) (hA : v (dx I.A) = 0) (hB : v (dx I.B) = 0)
    (hC : v (dx I.C) = 0) (hu : v (dx u) = 0) : v (dx w) = 0 := by
  have hb : Tied T (x I.B) (v (dx w)) := by
    have hh := sol_tied h a.BVeq (by rw [dvar,hB])
    rwa [eval,dvar] at hh
  have hs : star (sym (x I.B)) = sym (x I.B) := by simp [sym,o.Bproj.sa]
  have hc : sym (x I.B) * x w = x w * sym (x I.B) := by
    rw [sym,sub_mul,mul_sub,add_mul,mul_add,a.BV,one_mul,mul_one]
  apply V_vertical_zero a.U.1 a.V hs hc a.C a.prod (sym_tied hb)
  have hh := sol_rel h a.Ceq
  simp only [dmul,symP_zero hC,symP_zero hA,symP_eval,mul_zero,zero_add,add_zero] at hh
  simp only [uv,dmul,eval,dvar,hu,mul_zero,add_zero,zero_add,← sq] at hh
  exact hh

def KnownUV (I : Indices n) (S : Finset (Fin (2*n))) (u w j : Fin n) :=
  Known I S j ∨ j = u ∨ j = w

theorem free_group_cost {u w : Fin n} (o : OriginalRows W x I) (r : Registered W x I ps)
    (hs : I.Visible S) (a : HaarRows F x I ps u w)
    (haux : ∀ j, Forced F x ps (KnownUV I S u w) j) :
    Cost T.FA (Vertical (jac T x ps) S) (1/2 + e + 2*e^2) := by
  rw [show 1/2 + e + 2*e^2 = 2*e^2 + (e + (1/2 + 0)) by ring]
  apply original_cost o r hs
  apply U_cost a.Aproj a.Atr (form_coord (dx u))
  · rintro v ⟨⟨hv,_⟩,_⟩
    have hh := sol_tied (sol_iff.mp hv.1) a.AUeq (by rw [dvar,A_zero r hs hv])
    rwa [eval,dvar] at hh
  · apply Cost.zero
    rintro v ⟨⟨⟨hv,hb⟩,hc⟩,hu⟩
    have h := sol_iff.mp hv.1
    have hw := V_zero o a h (A_zero r hs hv) hb hc hu
    apply forced_all haux h
    rintro j (hj|rfl|rfl)
    · exact known_zero o r hs hv hb hc j hj
    · exact unitary_slots h a.U.1 a.Ueq hu
    · exact unitary_slots h a.V.1 a.Veq hw

end S5
end Compression.LowerFive
