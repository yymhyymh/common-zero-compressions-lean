import LowerFive.S4_AntiDiag
import LowerFive.S4_Angle
import Mathlib.Data.List.Chain
import Mathlib.Data.List.OfFn

/-! Regrouping two of the three free projection algebras, including their
bounded elements in the two-norm closure. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work
open scoped ComplexConjugate

theorem trace_cont (F : II1 M) (a x : M) :
    ‖F.tau (a*x)‖ ≤ F.n2 a * F.n2 x := by
  simpa only [star_star,U08.n2_star] using trace_cs F (star a) x

theorem ClosedIn.zero {A : StarSubalgebra ℂ M} {x : M} (hx : ClosedIn F A x)
    (a : M) (ha : ∀ b ∈ A, F.tau (a*b) = 0) : F.tau (a*x) = 0 := by
  by_contra hn
  obtain ⟨b,hb,he⟩ := hx.approx (F.n2 a) (Real.sqrt_nonneg _) (norm_pos_iff.mpr hn)
  have h := trace_cont F a (x-b)
  rw [mul_sub,map_sub,ha b hb,sub_zero,mul_comm] at h
  exact (not_le_of_gt he) h

theorem tau_real (F : II1 M) (r : ℝ) (x : M) : F.tau (r • x) = r • F.tau x :=
  (F.tau.restrictScalars ℝ).map_smul r x

namespace Common
variable (W : CommonPieceWitness F e)

def s (_ : CommonPieceWitness F e) := e/(1-e)
def ν := U08.cornerTau F W.w
def X (i : Fin 3) := (2:ℝ) • W.q i - W.w + (s W) • W.w
theorem tw : F.tr W.w = 1-e := by rw [W.w_def, map_sub,F.traceFacts.one,W.trE]
theorem tw_pos : 0 < F.tr W.w := by
  rw [tw]
  have := W.he_le
  norm_num at this
  linarith
theorem w_ne : W.w ≠ 0 := by
  intro h
  have k := tw_pos W
  rw [h,map_zero] at k
  exact k.false
theorem νw : ν W W.w = 1 := U08.cornerTau_unit F (w_proj W) (w_ne W)
theorem ν_cyc (x y : M) : ν W (x*y) = ν W (y*x) := by
  rw [ν,U08.cornerTau_apply,F.cyclic]; rfl
theorem ν_zero (x : M) : ν W x = 0 ↔ F.tau x = 0 := by
  rw [ν,U08.cornerTau_apply,mul_eq_zero]
  simp [Complex.ofReal_ne_zero.mpr (tw_pos W).ne']
theorem ν_sa {x : M} (hx : star x = x) : ν W x = (F.cornerTr W.w x : ℂ) := by
  have h : (F.tr x : ℂ) = F.tau x :=
    Complex.conj_eq_iff_re.mp ((F.star_eq x).symm.trans (congrArg F.tau hx))
  rw [ν,U08.cornerTau_apply,F.cornerTr_apply,Complex.ofReal_div,h,div_eq_inv_mul]

variable (i : Fin 3)

theorem qpiece : Piece (W.q i) W.w := by
  refine ⟨W.projq i,?_,?_⟩
  · rw [W.w_def, mul_sub, mul_one, rev_prod W.projE (W.projq i) (W.orth_Eq i), sub_zero]
  · rw [W.w_def, sub_mul, one_mul, W.orth_Eq, sub_zero]

theorem X_corner : InCorner W.w (X W i) := by
  constructor <;> simp only [X, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm,
    smul_mul_assoc, (w_proj W).sq, (qpiece W i).left,(qpiece W i).right]

theorem X_star : star (X W i) = X W i := by
  simp only [X,star_add,star_sub,star_smul,star_trivial,(w_proj W).sa,(W.projq i).sa]

theorem X_zero : F.tau (X W i) = 0 := by
  have h : (F.tr (X W i) : ℂ) = F.tau (X W i) :=
    Complex.conj_eq_iff_re.mp ((F.star_eq _).symm.trans (congrArg F.tau (X_star W i)))
  rw [← h,Complex.ofReal_eq_zero,X,map_add,map_sub,map_smul,map_smul,smul_eq_mul,
    smul_eq_mul,W.trq,tw,s,div_mul_cancel₀ _ (by rw [← tw W]; exact (tw_pos W).ne')]
  ring

theorem X_sq : X W i * X W i = (1-s W^2) • W.w + (2*s W) • X W i := by
  simp only [X, mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    (w_proj W).sq,(qpiece W i).left,(qpiece W i).right,(W.projq i).sq]
  module

def word (l : List (Fin 3)) := (l.map (X W)).prod * W.w

@[simp] theorem word_nil : word W [] = W.w := by simp [word]
@[simp] theorem word_cons (l : List (Fin 3)) : word W (i::l) = X W i * word W l := by
  simp only [word,List.map_cons,List.prod_cons,mul_assoc]
theorem word_left (l : List (Fin 3)) : W.w * word W l = word W l := by
  cases l with
  | nil => rw [word_nil,(w_proj W).sq]
  | cons i l => rw [word_cons,← mul_assoc,(X_corner W i).1]
theorem word_append (l k : List (Fin 3)) : word W (l++k) = word W l * word W k := by
  induction l with
  | nil => rw [List.nil_append,word_nil,word_left]
  | cons i l ih => rw [List.cons_append,word_cons,word_cons,ih,mul_assoc]

theorem word_zero {l : List (Fin 3)} (hn : l ≠ []) (hc : l.Chain' (· ≠ ·)) :
    F.tau (word W l) = 0 := by
  have h : word W l = (l.map (X W)).prod := by
    induction l using List.reverseRecOn with
    | nil => contradiction
    | append_singleton l i =>
      unfold word
      rw [List.map_append,List.prod_append,List.map_singleton,List.prod_singleton,mul_assoc,
        (X_corner W i).2]
  rw [h, ← List.ofFn_getElem_eq_map]
  apply W.free_q l.length (fun j => l[j.val]) _
    (List.length_pos_of_ne_nil hn)
  · intro j hj
    exact List.chain'_iff_get.mp hc j.val (by omega)
  · intro j
    refine ⟨⟨((s W:ℝ):ℂ)-1,2,?_⟩,(X_corner W _),X_zero W _⟩
    rw [sub_smul,one_smul,Complex.coe_smul,show (2:ℂ) = ((2:ℝ):ℂ) by norm_num,Complex.coe_smul]
    unfold X
    abel

end Common

namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)

def allowed (l : List (Fin 3)) : Prop := T.l ∉ l ∧ l.Chain' (· ≠ ·)
def annihilates (a : M) : Prop := ∀ l, T.allowed l → F.tau (a*word W l) = 0
def acts (x : M) : Prop := ∀ a, T.annihilates a → T.annihilates (a*x)

theorem acts_X {i : Fin 3} (hi : i ≠ T.l) : T.acts (X W i) := by
  intro a ha l hl
  rw [mul_assoc]
  have ext (h : (i::l).Chain' (· ≠ ·)) : F.tau (a * (X W i * word W l)) = 0 := by
    rw [← word_cons]
    exact ha _ ⟨by simp [hi.symm,hl.1],h⟩
  cases l with
  | nil => exact ext (by simp)
  | cons j l =>
    by_cases h : i = j
    · subst j
      have tail : T.allowed l :=
        ⟨fun h => hl.1 (List.mem_cons_of_mem _ h),hl.2.tail⟩
      rw [word_cons, ← mul_assoc (X W i), X_sq, add_mul, smul_mul_assoc, word_left,
        smul_mul_assoc, ← word_cons, mul_add, mul_smul_comm, mul_smul_comm]
      simp only [map_add, tau_real, map_smul, ha _ tail, ha _ hl,smul_zero,add_zero]
    · exact ext (List.chain'_cons.mpr ⟨h,hl.2⟩)

theorem acts_w : T.acts W.w := by
  intro a ha l hl
  rw [mul_assoc,word_left,ha l hl]

theorem acts_q {i : Fin 3} (hi : i ≠ T.l) : T.acts (W.q i) := by
  intro a ha l hl
  have h := T.acts_X hi a ha l hl
  have k := T.acts_w a ha l hl
  simp only [X,mul_add,mul_sub,mul_smul_comm,add_mul,sub_mul,smul_mul_assoc,
    tau_real,map_sub,map_add,map_smul,k,smul_zero,sub_zero,add_zero] at h
  exact (smul_eq_zero.mp h).resolve_left (by norm_num)

theorem acts_pair {x : M} (hx : x ∈ pairAlg W T.i T.j) : T.acts x := by
  have aux {x y : M} (h : T.acts x) (k : T.acts y) : T.acts (x*y) := by
    intro a ha
    rw [← mul_assoc]
    exact k _ (h _ ha)
  have plus {x y : M} (h : T.acts x) (k : T.acts y) : T.acts (x+y) := by
    intro a ha l hl
    rw [mul_add,add_mul,map_add,h a ha l hl,k a ha l hl,add_zero]
  have scalar (c : ℂ) : T.acts (algebraMap ℂ M c) := by
    intro a ha l hl
    rw [Algebra.algebraMap_eq_smul_one,mul_smul_comm,mul_one,smul_mul_assoc,map_smul,
      ha _ hl,smul_zero]
  unfold pairAlg at hx
  suffices h : T.acts x ∧ T.acts (star x) from h.1
  induction hx using StarAlgebra.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
    rcases hy with rfl|rfl|rfl
    · rw [(w_proj W).sa]; exact ⟨T.acts_w,T.acts_w⟩
    · rw [(W.projq _).sa]; exact ⟨T.acts_q T.il,T.acts_q T.il⟩
    · rw [(W.projq _).sa]; exact ⟨T.acts_q T.jl,T.acts_q T.jl⟩
  | algebraMap c => 
    refine ⟨scalar _,?_⟩
    rw [Algebra.algebraMap_eq_smul_one,star_smul,star_one,← Algebra.algebraMap_eq_smul_one]
    exact scalar _
  | add _ _ _ _ h k => rw [star_add]; exact ⟨plus h.1 k.1,plus h.2 k.2⟩
  | mul _ _ _ _ h k => rw [star_mul]; exact ⟨aux h.1 k.1,aux k.2 h.2⟩
  | star _ _ h => rw [star_star]; exact h.symm

structure Color (d : M) : Prop where
  cl : ClosedIn F (pairAlg W T.i T.j) d
  left : W.w*d = d
  right : d*W.w = d

def X₀ := X W T.l
def ctr (W : CommonPieceWitness F e) (d : M) := d - ν W d • W.w

variable {T} {a d b y : M}
namespace Color

theorem mul (ha : T.Color a) (hd : T.Color d) : T.Color (a*d) :=
  ⟨ha.cl.mul hd.cl,by rw [← mul_assoc,ha.left],by rw [mul_assoc,hd.right]⟩

theorem add (ha : T.Color a) (hd : T.Color d) : T.Color (a+d) :=
  ⟨ha.cl.add hd.cl,by rw [mul_add,ha.left,hd.left],by rw [add_mul,ha.right,hd.right]⟩

theorem sub (ha : T.Color a) (hd : T.Color d) : T.Color (a-d) :=
  ⟨ha.cl.sub hd.cl,by rw [mul_sub,ha.left,hd.left],by rw [sub_mul,ha.right,hd.right]⟩

theorem smul (hd : T.Color d) (z : ℂ) : T.Color (z • d) :=
  ⟨hd.cl.smul z,by rw [mul_smul_comm,hd.left],by rw [smul_mul_assoc,hd.right]⟩

theorem real (hd : T.Color d) (z : ℝ) : T.Color (z • d) :=
  ⟨hd.cl.real z,by rw [mul_smul_comm,hd.left],by rw [smul_mul_assoc,hd.right]⟩

theorem adj (hd : T.Color d) : T.Color (star d) := by
  refine ⟨hd.cl.adj,?_,?_⟩
  · simpa only [star_mul,(w_proj W).sa] using congrArg star hd.right
  · simpa only [star_mul,(w_proj W).sa] using congrArg star hd.left
end Color

variable (T) in
theorem color_w : T.Color W.w :=
  ⟨ClosedIn.mem (StarAlgebra.subset_adjoin _ _ (by simp)),(w_proj W).sq,(w_proj W).sq⟩
variable (T) in
theorem color_f : T.Color T.f := ⟨T.closed_f,T.hf.left,T.hf.right⟩
variable (T) in
theorem color_r : T.Color T.r := ⟨T.closed_r,T.rw_piece.left,T.rw_piece.right⟩

theorem Color.test (hd : T.Color d) (ha : T.annihilates a) : F.tau (a*d) = 0 := by
  have h := hd.cl.zero (W.w*a) (by
    intro x hx
    have hh := T.acts_pair hx a ha [] ⟨by simp,by simp⟩
    rw [word_nil,F.cyclic] at hh
    rwa [mul_assoc])
  rwa [mul_assoc,F.cyclic,mul_assoc,hd.right] at h

theorem Color.center_test (hd : T.Color d) (hz : ν W d = 0)
    (ha : ∀ l, T.allowed l → l ≠ [] → F.tau (a*word W l) = 0) :
    F.tau (a*d) = 0 := by
  have h : T.annihilates (a-ν W (a*W.w) • W.w) := by
    intro l hl
    rw [sub_mul,smul_mul_assoc,word_left,map_sub,map_smul]
    by_cases hn : l = []
    · subst l
      rw [word_nil,sub_eq_zero,ν,U08.cornerTau_apply,smul_eq_mul,mul_comm _ (F.tau W.w),
        ← mul_assoc,show F.tau W.w * (F.tr W.w : ℂ)⁻¹ = 1 by
          rw [mul_comm]; exact νw W,one_mul]
    · rw [ha l hl hn,word_zero W hn hl.2,smul_zero,sub_zero]
  have r := hd.test h
  rwa [sub_mul,smul_mul_assoc,hd.left,map_sub,map_smul,(ν_zero W _).mp hz,smul_zero,sub_zero] at r

/-- Testing on prefixes that may precede the third color. -/
def Good (T : Pullback W) (y : M) :=
  ∀ l, (l ++ [T.l]).Chain' (· ≠ ·) → F.tau (word W l * y) = 0

theorem allowed.end_chain {l : List (Fin 3)} (h : T.allowed l) :
    (l ++ [T.l]).Chain' (· ≠ ·) := by
  apply h.2.append (by simp)
  intro x hx y hy
  simp at hy
  subst y
  intro he
  exact h.1 (he ▸ List.mem_of_mem_getLast? hx)

variable (T) in
theorem good_X : T.Good T.X₀ := by
  intro l hl
  have h := word_zero W (l := l ++ [T.l]) (by simp) hl
  rwa [word_append,word_cons,word_nil,(X_corner W T.l).2] at h

theorem Good.test (hy : T.Good y) (hd : T.Color d) : ν W (d*y) = 0 := by
  rw [ν_zero,F.cyclic]
  apply hd.test
  intro l hl
  rw [F.cyclic,hy l hl.end_chain]

theorem Good.step (hy : T.Good y) (hd : T.Color d) (hz : ν W d = 0) :
    T.Good (T.X₀*d*y) := by
  intro l hl
  have h := hd.center_test (a := y*(word W l*T.X₀)) hz (by
    intro k hk hn
    have chain : ((l ++ [T.l]) ++ (k ++ [T.l])).Chain' (· ≠ ·) := by
      apply hl.append hk.end_chain
      intro i hi j hj
      simp at hi
      subst i
      cases k with
      | nil => contradiction
      | cons x xs =>
        simp at hj
        subst j
        exact fun h => hk.1 (by simp [h])
    have h0 := hy ((l ++ [T.l]) ++ k) (by rwa [List.append_assoc (l ++ [T.l])])
    rw [word_append,word_append,word_cons,word_nil,(X_corner W T.l).2] at h0
    rw [mul_assoc y,F.cyclic]
    exact h0)
  rw [← mul_assoc,← mul_assoc,F.cyclic,← mul_assoc]
  exact h
end Pullback
end Compression.LowerFive.Ch12_14
