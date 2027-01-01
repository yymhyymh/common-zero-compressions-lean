import LowerFive.S5_Rotation
import LowerFive.S5_Pencil

/-! The one extra self-adjointness relation and the joint orbit lower bound. -/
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

variable {x : Fin n → M} {i : Fin n} {s c : Finset (Fin n)} {eqs : List (StarPoly n)}

def adj : StarPoly n → StarPoly n
  | .const c => .const (star c)
  | .var j => .varStar j
  | .varStar j => .var j
  | .neg p => .neg (adj p)
  | .add p q => .add (adj p) (adj q)
  | .mul p q => .mul (adj q) (adj p)

@[simp] theorem eval_adj (x : Fin n → M) (p : StarPoly n) :
    eval x (adj p) = star (eval x p) := by
  induction p <;> simp [adj,eval,star_smul, *]

theorem adj_on {f : Fin n → Prop} {p : StarPoly n} (h : On f p) : On f (adj p) := by
  induction p <;> simp only [On,adj] at * <;> tauto

def rename (f : Fin m → Fin n) : StarPoly m → StarPoly n
  | .const c => .const c
  | .var j => .var (f j)
  | .varStar j => .varStar (f j)
  | .neg p => .neg (rename f p)
  | .add p q => .add (rename f p) (rename f q)
  | .mul p q => .mul (rename f p) (rename f q)

theorem eval_rename (f : Fin m → Fin n) (p : StarPoly m) (x : Fin n → M) :
    eval x (rename f p) = eval (x ∘ f) p := by
  induction p <;> simp [rename,eval, *]

theorem rename_on {f : Fin m → Fin n} (hf : ∀ j, f j ∉ s) (p : StarPoly m) :
    On (· ∉ s) (rename f p) := by
  induction p <;> simp [rename,On,hf, *]

def flagV (T : TensorOpData F) (x : Fin n → M) (s : Finset (Fin n)) (z : T.A)
    (k : Fin (2*n)) := if base k ∈ s then innerV T x z k else 0

theorem fixed_deriv {z : T.A} {p : StarPoly n} (hp : On (· ∉ s) p) :
    deriv T x (flagV T x s z) p = 0 := by
  rw [(on_same (T := T) (x := x) (y := x) (u := flagV T x s z) (v := 0)
    hp (fun _ _ => rfl) (fun _ hk => if_neg hk)).2]
  simp [deriv,Amp.dot]

theorem flag_deriv (h : SplitAt x eqs s c i) {z : T.A} (hz : rect T (x i) (x i) * z = z)
    {p : StarPoly n} (hp : On (fun j => j ∈ s ∨ j ∈ c) p) :
    deriv T x (flagV T x s z) p = bracket T z (eval x p) := by
  have he := h.proj i h.common
  obtain ⟨hl,hr⟩ := rect_fix T he he hz
  have hs (k : Fin (2*n)) (hk : base k ∈ s ∨ base k ∈ c) :
      flagV T x s z k = innerV T x z k := by
    unfold flagV
    split
    · rfl
    · have hc := hk.resolve_left (by assumption)
      have ha : entry x k = x (base k) := by simp [entry,(h.proj _ hc).sa]
      have hL : T.L (x (base k)) * z = z := by
        rw [← hl,← mul_assoc,← map_mul,(h.piece _ hc).left]
      have hR : right T (x (base k)) * z = z := by
        rw [← hr,← mul_assoc,← right_mul,(h.piece _ hc).right]
      rw [innerV,ha,bracket,sub_mul,hL,hR,sub_self]
  rw [(on_same hp (fun _ _ => rfl) hs).2,inner_deriv]

theorem flag_sol (h : SplitAt x eqs s c i) {z : T.A} (hz : rect T (x i) (x i) * z = z)
    (ht : ∀ p ∈ eqs, eval x p = 0) : Sol T x eqs (flagV T x s z) := by
  intro p hp
  rcases h.split p hp with h₁|h₂
  · exact fixed_deriv h₁
  · rw [flag_deriv h hz h₂,ht p hp,bracket,right_zero,map_zero,sub_self,zero_mul]

/-- Each summand factors as a moving E-to-w block followed by a fixed polynomial. -/
theorem cross_term (h : SplitAt x eqs s c i) {z : T.A} (hz : rect T (x i) (x i) * z = z)
    {p q : StarPoly n} (hp : On (fun j => j ∈ s ∨ j ∈ c) p) (hq : On (· ∉ s) q)
    (he : eval x p * x i = 0) :
    deriv T x (flagV T x s z) (.mul p q) = right T (eval x (.mul p q)) * z ∧
    deriv T x (flagV T x s z) (adj (.mul p q)) = -(T.L (star (eval x (.mul p q))) * z) := by
  have hi := h.proj i h.common
  obtain ⟨hl,hr⟩ := rect_fix T hi hi hz
  have he' : x i * star (eval x p) = 0 := by
    simpa only [star_mul,hi.sa,star_zero] using congrArg star he
  have hL : T.L (eval x p) * z = 0 := by rw [← hl,← mul_assoc,← map_mul,he,map_zero,zero_mul]
  have hR : right T (star (eval x p)) * z = 0 := by
    rw [← hr,← mul_assoc,← right_mul,he',right_zero,zero_mul]
  constructor
  · rw [dmul,flag_deriv h hz hp,fixed_deriv hq,bracket,sub_mul,hL,sub_zero,mul_zero,
      add_zero,eval,right_mul,mul_assoc]
  · rw [adj,dmul,fixed_deriv (adj_on hq),flag_deriv h hz (adj_on hp),eval_adj,
      bracket,sub_mul,hR,_root_.zero_sub,mul_zero,zero_add,eval_adj,eval,star_mul,map_mul,
      mul_neg,mul_assoc]

theorem cross_equation (h : SplitAt x eqs s c i) (T : TensorOpData F)
    (j : Fin 4 → Fin n) (hj : ∀ l, j l ∈ s) (H : Fin 4 → StarPoly n)
    (hH : ∀ l, On (· ∉ s) (H l)) :
    let K := cross (x i) (x ∘ j) (fun l => eval x (H l))
    let z := rect T (x i) (x i)
    ∃ p : StarPoly n, eval x p = K ∧
      deriv T x (flagV T x s z) p = right T K * z ∧
      deriv T x (flagV T x s z) (adj p) = -(T.L (star K) * z) := by
  let z := rect T (x i) (x i)
  have he := h.proj i h.common
  let d := flagV T x s z
  let a (l) := x i * x (j l) * (1 - x i) * eval x (H l) * x i
  have single (l : Fin 4) : ∃ p : StarPoly n, eval x p = a l ∧
      deriv T x d p = right T (a l) * z ∧ deriv T x d (adj p) = -(T.L (star (a l)) * z) := by
    let p : StarPoly n := .mul (.mul (.var i) (.var (j l))) (rel (.const 1) (.var i))
    let q : StarPoly n := .mul (H l) (.var i)
    have hp : On (fun b => b ∈ s ∨ b ∈ c) p :=
      ⟨⟨Or.inr h.common,Or.inl (hj l)⟩, trivial,Or.inr h.common⟩
    have hq : On (· ∉ s) q := ⟨hH l,h.fixed i h.common⟩
    have h0 : eval x p * x i = 0 := by
      simp only [p,rel,eval,one_smul,← sub_eq_add_neg]
      rw [mul_assoc,sub_mul,one_mul,he.sq,sub_self,mul_zero]
    have heq : eval x (.mul p q) = a l := by
      simp only [p,q,rel,eval,one_smul,← sub_eq_add_neg,a,mul_assoc]
    have hh := cross_term h (rect_proj T he he).sq hp hq h0
    rw [heq] at hh
    exact ⟨_,heq,hh⟩
  have many (t : Finset (Fin 4)) : ∃ p : StarPoly n, eval x p = ∑ l ∈ t, a l ∧
      deriv T x d p = right T (∑ l ∈ t, a l) * z ∧
      deriv T x d (adj p) = -(T.L (star (∑ l ∈ t, a l)) * z) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨.const 0, by simp [adj,eval]⟩
    | @insert l t hl ih =>
      obtain ⟨p,hp,hp₁,hp₂⟩ := single l
      obtain ⟨q,hq,hq₁,hq₂⟩ := ih
      refine ⟨.add p q, ?_⟩
      simp only [Finset.sum_insert hl,eval,hp,hq,adj,dadd,hp₁,hp₂,hq₁,hq₂,right_add,
        star_add,map_add,add_mul,neg_add, true_and]
  exact many Finset.univ


/-- Multiply the derivative of a true relation on the left by the adjoint
of a coefficient of the Jacobian, still using a true polynomial relation. -/
theorem dual_row (T : TensorOpData F) (x : Fin n → M) (k : Fin (2*n)) (q : StarPoly n) :
    ∀ p : StarPoly n, eval x p = 0 →
    ∃ r : StarPoly n, eval x r = 0 ∧
      ∀ v, deriv T x v r = star (dEval T x q k) * deriv T x v p := by
  induction q with
  | const c =>
    intro p _
    exact ⟨.const 0,by simp [eval],by simp [dEval]⟩
  | var i =>
    intro p hp
    by_cases h : k.val = 2 * i.val
    · exact ⟨p,hp, by simp [dEval,h]⟩
    · exact ⟨.const 0,by simp [eval],by simp [dEval,h]⟩
  | varStar i =>
    intro p hp
    by_cases h : k.val = 2 * i.val + 1
    · exact ⟨p,hp, by simp [dEval,h]⟩
    · exact ⟨.const 0,by simp [eval],by simp [dEval,h]⟩
  | neg a ih =>
    intro p hp
    obtain ⟨r,hr,h⟩ := ih p hp
    exact ⟨.neg r, by simp [eval,hr],by simp [dEval,h]⟩
  | add a b ih jh =>
    intro p hp
    obtain ⟨r,hr,h⟩ := ih p hp
    obtain ⟨s,hs,l⟩ := jh p hp
    exact ⟨.add r s, by simp [eval,hr,hs],by simp [dEval,h,l,add_mul]⟩
  | mul a b ih jh =>
    intro p hp
    obtain ⟨r,hr,h⟩ := ih (.mul p (adj b)) (by simp [eval,hp])
    obtain ⟨s,hs,l⟩ := jh (.mul (adj a) p) (by simp [eval,hp])
    refine ⟨.add r s,by simp [eval,hr,hs],fun v => ?_⟩
    simp only [dadd,h,l,dmul,hp,eval_adj,right_star,map_star,map_zero,right_zero,
      zero_mul,zero_add,add_zero,dEval,star_add,star_mul,add_mul,mul_assoc]
    rfl

theorem gram_row (T : TensorOpData F) (x : Fin n → M) (k : Fin (2*n))
    (ps : List (StarPoly n)) (ht : ∀ p ∈ ps, eval x p = 0) :
    ∃ r : StarPoly n, eval x r = 0 ∧ ∀ v, deriv T x v r =
      (ps.map (fun p => star (dEval T x p k) * deriv T x v p)).sum := by
  induction ps with
  | nil => exact ⟨.const 0, by simp [eval], by simp⟩
  | cons a ps ih =>
    obtain ⟨r,hr,h⟩ := dual_row T x k a a (ht a (by simp))
    obtain ⟨s,hs,l⟩ := ih (fun p hp => ht p (by simp [hp]))
    exact ⟨.add r s, by simp [eval,hr,hs],by simp [h,l]⟩

theorem gram_energy (T : TensorOpData F) (x : Fin n → M) (ps : List (StarPoly n))
    (v : Fin (2*n) → T.A) :
    (∑ k, star (v k) * (ps.map (fun p => star (dEval T x p k) * deriv T x v p)).sum) =
      (ps.map (fun p => star (deriv T x v p) * deriv T x v p)).sum := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons,mul_add,Finset.sum_add_distrib,ih]
    congr 1
    simp only [deriv,Amp.dot,star_sum,star_mul,Finset.sum_mul,mul_assoc]

theorem gram_zero (T : TensorOpData F) (x : Fin n → M) (ps : List (StarPoly n))
    (v : Fin (2*n) → T.A)
    (hz : (ps.map (fun p => star (deriv T x v p) * deriv T x v p)).sum = 0) :
    Sol T x ps v := by
  have hh (t : List (StarPoly n)) :
      0 ≤ T.FA.tr (t.map (fun p => star (deriv T x v p) * deriv T x v p)).sum := by
    induction t with
    | nil => simp
    | cons a t ih =>
      rw [List.map_cons,List.sum_cons,map_add]
      exact add_nonneg (T.FA.n2sq_nonneg _) ih
  induction ps with
  | nil => simp [Sol]
  | cons p ps ih =>
    rw [List.map_cons,List.sum_cons] at hz
    have ht := congrArg T.FA.tr hz
    rw [map_add,map_zero] at ht
    have h0 : deriv T x v p = 0 := by
      apply (U08.n2sq_eq_zero_iff T.FA _).mp
      apply le_antisymm _ (T.FA.n2sq_nonneg _)
      unfold II1.n2sq
      exact (le_add_of_nonneg_right (hh ps)).trans_eq ht
    rw [h0,mul_zero,zero_add] at hz
    intro q hq
    rcases List.mem_cons.mp hq with hq|hq
    · exact hq.symm ▸ h0
    · exact ih hz q hq

/-- D*D uses at most as many equations as input coordinates, even when
the original list plus the extra equation would overflow the amplification. -/
theorem gram_system (T : TensorOpData F) (x : Fin n → M) (ps : List (StarPoly n))
    (ht : ∀ p ∈ ps, eval x p = 0) :
    ∃ rs : List (StarPoly n), rs.length = 2*n ∧ (∀ p ∈ rs, eval x p = 0) ∧
      ∀ v, Sol T x rs v ↔ Sol T x ps v := by
  choose r hr hd using fun k => gram_row T x k ps ht
  refine ⟨List.ofFn r,List.length_ofFn,?_,?_⟩
  · intro p hp
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
    exact hr k
  · intro v
    constructor
    · intro h
      apply gram_zero
      rw [← gram_energy]
      exact Finset.sum_eq_zero fun k _ => by
        rw [← hd, h _ (List.mem_ofFn.mpr ⟨k,rfl⟩),mul_zero]
    · intro h p hp
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hp
      rw [hd]
      exact List.sum_eq_zero (by
        intro a ha
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ha
        rw [h q hq,mul_zero])


variable {b : ℝ} {gen : Fin m → M} {N : ℕ} {hN : 0 < N}

theorem micro_apply (h : MicrostatesKerLowerBound F T gen b)
    {y : Fin (m+r) → M} (hy : y ∘ Fin.castAdd r = gen)
    {ps : List (StarPoly (m+r))} (ht : ∀ p ∈ ps, eval y p = 0)
    (B : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(m+r) ≤ N) :
    b ≤ matrixKerDim B hm hk (jac T y ps) := by
  have hy' : Fin.append gen (fun i => y (Fin.natAdd m i)) = y := by
    rw [← hy]
    exact Fin.append_castAdd_natAdd
  have hh := h r (fun i => y (Fin.natAdd m i)) ps
  dsimp only at hh
  rw [hy'] at hh
  exact hh ht N hN B hm hk

theorem fixed_point_jump (hmicro : MicrostatesKerLowerBound F T gen b)
    {y : Fin (m+r) → M} (hy : y ∘ Fin.castAdd r = gen)
    {ps : List (StarPoly (m+r))} {u : Fin (m+r)} {a d : Finset (Fin (m+r))}
    (h : SplitAt y ps a d u) (ht : ∀ p ∈ ps, eval y p = 0)
    (j : Fin 4 → Fin (m+r)) (hj : ∀ l, j l ∈ a)
    (H : Fin 4 → StarPoly (m+r)) (hH : ∀ l, On (· ∉ a) (H l))
    {K : M} (hK : cross (y u) (y ∘ j) (fun l => eval y (H l)) = K)
    (hp : Library.Pos K)
    (B : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(m+r) ≤ N) :
    b + (F.tr (y u) ^ 2 - F.tr (y u - F.rs K) ^ 2) ≤ matrixKerDim B hm hk (jac T y ps) := by
  let z := rect T (y u) (y u)
  have he := h.proj u h.common
  have hc : InCorner (y u) K := by rw [← hK]; exact cross_corner he _ _
  have hs : star K = K := by obtain ⟨q,rfl⟩ := hp; simp
  have heq := cross_equation h T j hj H hH
  dsimp only at heq
  rw [hK] at heq
  obtain ⟨p,hp₀,hp₁,hp₂⟩ := heq
  let f := rel p (adj p)
  let allEqs := f :: rel (adj p) p :: ps
  have htrue : ∀ q ∈ allEqs, eval y q = 0 := by
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · simp [f,rel,eval,hp₀,hs]
    rcases List.mem_cons.mp hq with rfl|hq
    · simp [rel,eval,hp₀,hs]
    exact ht q hq
  obtain ⟨rs,hlen,htr,hsol⟩ := gram_system T y allEqs htrue
  have hr := hlen.le.trans hk
  have low := micro_apply hmicro hy htr B hr hk
  have added := Amp.append_cost B hm hk hr (jac T y ps) (jac T y rs) (dEval T y f)
    (flagV T y a z)
    (fun v hv => sol_iff.mpr (fun q hq => (hsol v).mp (sol_iff.mp hv) q
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))
    (fun v hv => (hsol v).mp (sol_iff.mp hv) f (List.mem_cons_self ..))
    (sol_iff.mpr (flag_sol h (rect_proj T he he).sq ht))
  have hd : Amp.dot (dEval T y f) (flagV T y a z) = (T.L K + right T K) * z := by
    change deriv T y (flagV T y a (rect T (y u) (y u))) (rel p (adj p)) = _
    rw [rel,dadd,dneg,hp₁,hp₂,hs,neg_neg,add_comm,add_mul]
  rw [hd,lyapunov_rank T he hc hp] at added
  exact (add_le_add low le_rfl).trans added

open Filter
open scoped Topology

/-- Chapter 05.2, for any split table. The extra generator tuple f may also
include generators of the ambient algebra outside the counted first m entries. -/
theorem orbit_jump_via (hmicro : MicrostatesKerLowerBound F T gen b)
    (W : CommonPieceWitness F e) {P : Fin 4 → M} (hP : Row W.X 1 P)
    {x : Fin (m+r) → M} (hx : x ∘ Fin.castAdd r = gen)
    {ps : List (StarPoly (m+r))} {u : Fin (m+r)} {a d : Finset (Fin (m+r))}
    (h : SplitAt x ps a d u) (ht : ∀ p ∈ ps, eval x p = 0)
    (hgen : ∀ l, Fin.castAdd r l ∉ a)
    (he : x u = W.E) (j : Fin 4 → Fin (m+r)) (hj : ∀ l, j l ∈ a) (hval : x ∘ j = P)
    {k : ℕ} (f : Fin k → Fin (m+r)) (hf : ∀ l, f l ∉ a) (hd : PolyDense F (x ∘ f) ∨ Moves F (x ∘ f))
    (B : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(m+r) ≤ N) :
    b + e^2 ≤ matrixKerDim B hm hk (jac T x ps) := by
  have per (ε : ℝ) (hε : 0 < ε) :
      b + (e^2 - (4*ε^2)^2) ≤ matrixKerDim B hm hk (jac T x ps) := by
    obtain ⟨H,hH⟩ := hd.elim (fun h => polynomial_kernel W hP h hε) (fun h => moved_kernel hP h hε)
    let K := cross W.E P (fun l => eval (x ∘ f) (H l))
    change InCorner W.E K ∧ F.tr (W.E - F.rs K) ≤ 4*ε^2 at hH
    obtain ⟨U,hu,_,hp,hr⟩ := polar_unitary F W.projE hH.1
    have hu' : EquivBy (x u) (x u) U := he.symm ▸ hu
    let y := rotated a (turn (x u) U) x
    have hfix (l : Fin (m+r)) (hl : l ∉ a) : y l = x l := if_neg hl
    have hy : y ∘ Fin.castAdd r = gen := (funext fun l => hfix _ (hgen l)).trans hx
    have hyf : y ∘ f = x ∘ f := funext fun l => hfix _ (hf l)
    have he' : y u = W.E := (hfix u (h.fixed u h.common)).trans he
    have hj' : y ∘ j = fun l => turn W.E U * P l * star (turn W.E U) := by
      funext l
      change rotated a (turn (x u) U) x (j l) = _
      rw [rotated,if_pos (hj l),he,show x (j l) = P l from congrFun hval l]
    have heq : cross (y u) (y ∘ j) (fun l => eval y (rename f (H l))) = U*K := by
      simp only [he',hj',eval_rename,hyf,cross_turn W.projE hu]
      rfl
    have low := fixed_point_jump hmicro hy (split_rotated h _) (rotated_true h ht hu' T)
      j hj (fun l => rename f (H l)) (fun l => rename_on hf _) heq hp B hm hk
    rw [he',W.trE,hr,rotate_dim h ht hu' B hm hk] at low
    have hn := F.traceFacts.nonneg (((F.rs_spec K).least _ W.projE hH.1.2).compl W.projE).proj
    exact (add_le_add le_rfl (sub_le_sub_left (pow_le_pow_left₀ hn hH.2 2) _)).trans low
  have hlim : Tendsto (fun ε : ℝ => b + (e^2 - (4*ε^2)^2)) (𝓝[>] 0) (𝓝 (b+e^2)) := by
    have hc : Continuous (fun ε : ℝ => b + (e^2 - (4*ε^2)^2)) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  exact le_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun ε hε => per ε hε)

theorem orbit_jump (hmicro : MicrostatesKerLowerBound F T gen b)
    (W : CommonPieceWitness F e) {P : Fin 4 → M} (hP : Row W.X 1 P)
    {x : Fin (m+r) → M} (hx : x ∘ Fin.castAdd r = gen)
    {ps : List (StarPoly (m+r))} {u : Fin (m+r)} {a d : Finset (Fin (m+r))}
    (h : SplitAt x ps a d u) (ht : ∀ p ∈ ps, eval x p = 0)
    (hgen : ∀ l, Fin.castAdd r l ∉ a)
    (he : x u = W.E) (j : Fin 4 → Fin (m+r)) (hj : ∀ l, j l ∈ a) (hval : x ∘ j = P)
    {k : ℕ} (f : Fin k → Fin (m+r)) (hf : ∀ l, f l ∉ a) (hd : PolyDense F (x ∘ f))
    (B : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*(m+r) ≤ N) :
    b + e^2 ≤ matrixKerDim B hm hk (jac T x ps) := by
  exact orbit_jump_via hmicro W hP hx h ht hgen he j hj hval f hf (Or.inl hd) B hm hk

end S5
end Compression.LowerFive

