import LowerFive.Spec
import Nodes.U06
import Nodes.U08

/-! Finite trace rank calculations in the tensor product.
No spectral compatibility of the embeddings is assumed. -/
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

open Filter MeasureTheory
open scoped Topology

theorem compl_proj {p : M} (hp : Projection p) : Projection (1-p) :=
  (Piece.compl (show Piece p 1 from ⟨hp,mul_one _,one_mul _⟩) ⟨one_mul _,star_one _⟩).proj

theorem rs_kill (F : II1 M) {x y : M} (h : x * y = 0) : F.rs x * y = 0 := by
  have hz : star x * x * y = y * 0 := by rw [mul_assoc, h, mul_zero, mul_zero]
  have hs : star (star x * x) = star x * x := by rw [star_mul,star_star]
  have valid (a : M) : ValidBorel a (chi (Set.Ioi 0)) := by
    refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const,1,fun t _ => ?_⟩
    unfold chi
    split <;> simp
  have hi := F.borel.intertwine hs (star_zero M) hz (valid _) (valid _)
  change F.spectral (star x*x) (Set.Ioi 0) * y = y * F.fc 0 (chi (Set.Ioi 0)) at hi
  rw [U06.rs_spectral, hi, F.fc_zero (valid 0).1]
  simp [chi]


theorem left_fixed (F : II1 M) {x y : M} (h : x * y = 0) : x * F.ls y = 0 := by
  have he : star y * star x = 0 := by simpa only [star_mul,star_zero] using congrArg star h
  have hh := rs_kill F he
  rw [← F.ls_star,star_star] at hh
  simpa only [star_mul,(F.ls_spec y).proj.sa,star_star,star_zero] using congrArg star hh

theorem injective_rank (F : II1 M) {p x : M} (hp : Projection p)
    (h : ∀ y, p * y = y → x * y = 0 → y = 0) :
    F.rk (x * p) = F.tr p := by
  rw [F.rk_right, (U06.rs_eq_iff F hp x).mpr (fun u hu => h u hu.left)]

theorem rank_cuts (F : II1 M) {x : M} (hx : star x = x) {c : ℝ}
    (bound : ∀ p : M, Projection p → (∃ a : M, p = a * x ∧ p = x * a) → F.tr p ≤ c) :
    F.tr (F.rs x) ≤ c := by
  let S (n : ℕ) := Set.Ioi (1 / ((n:ℝ)+1))
  have hm : Monotone S := fun i j hij => Set.Ioi_subset_Ioi
    (one_div_le_one_div_of_le (by positivity)
      (add_le_add_right (Nat.cast_le.mpr hij) _))
  have hu : (⋃ n, S n) = Set.Ioi 0 := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact lt_trans (by positivity : 0 < 1/((n:ℝ)+1)) hn
    · exact fun ht => exists_nat_one_div_lt (show 0 < t from ht)
  let y := star x * x
  have hy : star y = y := by simp [y]
  letI := F.borel.prob hy
  have hlim : Tendsto (fun n => F.tr (F.spectral y (S n))) atTop (𝓝 (F.tr (F.rs x))) := by
    have h := tendsto_measure_iUnion_atTop (μ := F.borel.μ y) hm
    rw [hu] at h
    rw [U06.rs_spectral, F.spectral_mass (show star (star x*x) = star x*x from hy) measurableSet_Ioi]
    simp only [S, F.spectral_mass hy measurableSet_Ioi]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  apply le_of_tendsto hlim
  refine Eventually.of_forall fun n => bound _ (F.spectral_proj hy measurableSet_Ioi) ?_
  let g (t : ℝ) : ℂ := if t ∈ S n then (t : ℂ)⁻¹ else 0
  have vg : ValidBorel y g := by
    refine ⟨Measurable.ite (show MeasurableSet (S n) from measurableSet_Ioi)
      Complex.measurable_ofReal.inv measurable_const, (n:ℝ) + 1, fun t _ => ?_⟩
    unfold g
    split
    · rename_i ht
      change 1 / ((n:ℝ)+1) < t at ht
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_trans (by positivity) ht)]
      simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (by positivity) ht.le
    · rw [norm_zero]; positivity
  have vid : ValidBorel y (fun t => (t : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖y‖, fun t ht => by simpa using ht⟩
  have hf : chi (S n) = fun t : ℝ => g t * (t : ℂ) := by
    funext t
    by_cases ht : t ∈ S n
    · have ht0 : 0 < t := lt_trans (by positivity : 0 < 1 / ((n:ℝ)+1)) ht
      simp [chi,g,ht,ht0.ne']
    · simp [chi,g,ht]
  have he : F.spectral y (S n) = F.fc y g * y := by
    rw [II1.spectral, II1.fc, hf, F.borel.prod hy vg vid, F.borel.coord hy]; rfl
  have comm := F.fc_commute hy (show y * x = x * y by simp [y,hx,mul_assoc]) vg
  refine ⟨F.fc y g * x, ?_, ?_⟩
  · rw [he]; simp only [y,hx,mul_assoc]
  · rw [he, ← mul_assoc x, ← comm]; simp only [y,hx,mul_assoc]

def right (T : TensorOpData F) (x : M) := T.R (MulOpposite.op x)

@[simp] theorem right_mul (T : TensorOpData F) (x y : M) :
    right T (x*y) = right T y * right T x := by simp [right]
@[simp] theorem right_add (T : TensorOpData F) (x y : M) :
    right T (x+y) = right T x + right T y := by simp [right]
@[simp] theorem right_sub (T : TensorOpData F) (x y : M) :
    right T (x-y) = right T x - right T y := by simp [right]
@[simp] theorem right_one (T : TensorOpData F) : right T 1 = 1 := by simp [right]
@[simp] theorem right_zero (T : TensorOpData F) : right T 0 = 0 := by simp [right]
@[simp] theorem right_star (T : TensorOpData F) (x : M) :
    right T (star x) = star (right T x) := by
  change T.R (star (MulOpposite.op x)) = _
  exact map_star _ _

theorem commute (T : TensorOpData F) (x y : M) :
    T.L x * right T y = right T y * T.L x := T.comm x y

theorem projL (T : TensorOpData F) {p : M} (hp : Projection p) : Projection (T.L p) :=
  ⟨by rw [← map_mul, hp.sq], by rw [← map_star, hp.sa]⟩

theorem projR (T : TensorOpData F) {p : M} (hp : Projection p) : Projection (right T p) :=
  ⟨by rw [← right_mul, hp.sq], by rw [← right_star, hp.sa]⟩

def rect (T : TensorOpData F) (p q : M) := T.L p * right T q

theorem rect_proj (T : TensorOpData F) {p q : M} (hp : Projection p) (hq : Projection q) :
    Projection (rect T p q) := by
  unfold rect
  constructor
  · rw [mul_assoc, ← mul_assoc (right T q), ← commute, mul_assoc, (projR T hq).sq,
      ← mul_assoc, (projL T hp).sq]
  · rw [star_mul,(projL T hp).sa,(projR T hq).sa,commute]

theorem rect_trace (T : TensorOpData F) {p q : M} (hp : Projection p) (_hq : Projection q) :
    T.FA.tr (rect T p q) = F.tr p * F.tr q := by
  have hr : (F.tau p).im = 0 := by
    have h := congrArg Complex.im (F.star_eq p)
    rw [hp.sa, Complex.star_def, Complex.conj_im] at h
    linarith
  rw [rect, right, T.FA.tr_eq_re,T.prod_tau,Complex.mul_re,hr,zero_mul,sub_zero]
  rfl

theorem traceL (T : TensorOpData F) (x : M) : T.FA.tr (T.L x) = F.tr x := by
  have h := T.prod_tau x 1
  rw [MulOpposite.op_one,map_one,mul_one,F.one,mul_one] at h
  rw [T.FA.tr_eq_re, h]; rfl

theorem traceR (T : TensorOpData F) (x : M) : T.FA.tr (right T x) = F.tr x := by
  have h := T.prod_tau 1 x
  rw [map_one,one_mul,F.one,one_mul] at h
  rw [T.FA.tr_eq_re,right, h]; rfl

theorem supportL (T : TensorOpData F) {x : M} (hx : star x = x) :
    T.FA.rs (T.L x) = T.L (F.rs x) := by
  have hp := projL T (F.rs_spec x).proj
  have h := (T.FA.rs_spec (T.L x)).least _ hp (by rw [← map_mul,(F.rs_spec x).fix])
  apply T.FA.piece_eq h hp
  refine le_antisymm (T.FA.piece_trace h hp) ?_
  rw [traceL]
  apply rank_cuts F hx
  rintro p hp ⟨a,ha,_⟩
  rw [← traceL T, ← T.FA.rk_proj (projL T hp),ha,map_mul, ← T.FA.rk_right]
  exact T.FA.rk_mul_right _ _

theorem supportR (T : TensorOpData F) {x : M} (hx : star x = x) :
    T.FA.rs (right T x) = right T (F.rs x) := by
  have hp := projR T (F.rs_spec x).proj
  have hl : F.rs x * x = x := by rw [← F.ls_star,hx,(F.ls_spec _).fix]
  have h := (T.FA.rs_spec (right T x)).least _ hp (by rw [← right_mul, hl])
  apply T.FA.piece_eq h hp
  refine le_antisymm (T.FA.piece_trace h hp) ?_
  rw [traceR]
  apply rank_cuts F hx
  rintro p hp ⟨a,_,ha⟩
  rw [← traceR T, ← T.FA.rk_proj (projR T hp),ha,right_mul, ← T.FA.rk_right]
  exact T.FA.rk_mul_right _ _


theorem rect_mul (T : TensorOpData F) (p q a b : M) :
    rect T p q * rect T a b = rect T (p*a) (b*q) := by
  rw [rect, rect, rect, map_mul, right_mul, mul_assoc, ← mul_assoc (right T q),
    ← commute, mul_assoc, mul_assoc]

theorem rect_piece (T : TensorOpData F) {p q a b : M} (hp : Piece p a) (hq : Piece q b) :
    Piece (rect T p q) (rect T a b) :=
  ⟨rect_proj T hp.proj hq.proj, by rw [rect_mul,hp.right,hq.left],
    by rw [rect_mul,hp.left,hq.right]⟩

theorem rect_fix (T : TensorOpData F) {p q : M} (hp : Projection p) (hq : Projection q)
    {z : T.A} (hz : rect T p q * z = z) : T.L p * z = z ∧ right T q * z = z := by
  constructor
  · rw [← hz, ← mul_assoc, rect, ← mul_assoc, (projL T hp).sq]
  · rw [← hz, ← mul_assoc, rect, commute, ← mul_assoc, (projR T hq).sq]

theorem positive_sum_kill (F : II1 M) {a b z : M}
    (h : (star a * a + star b * b) * z = 0) :
    star a * a * z = 0 ∧ star b * b * z = 0 := by
  have hz := congrArg (fun v => F.tr (star z * v)) h
  have hh : F.n2sq (a*z) + F.n2sq (b*z) = 0 := by
    simpa only [II1.n2sq,star_mul,add_mul,mul_add,map_add,mul_zero,map_zero,mul_assoc]
      using hz
  have ha := F.n2sq_nonneg (a*z)
  have hb := F.n2sq_nonneg (b*z)
  have h₁ : a*z = 0 := (U08.n2sq_eq_zero_iff F _).mp (by linarith)
  have h₂ : b*z = 0 := (U08.n2sq_eq_zero_iff F _).mp (by linarith)
  rw [mul_assoc, h₁, mul_zero, mul_assoc, h₂, mul_zero]
  exact ⟨rfl,rfl⟩

theorem kernel_legs (T : TensorOpData F) {K : M} (hp : Library.Pos K)
    {z : T.A} (hz : (T.L K + right T K) * z = 0) :
    T.L (F.rs K) * z = 0 ∧ right T (F.rs K) * z = 0 := by
  have hs : star K = K := by obtain ⟨a, rfl⟩ := hp; simp
  have hk : T.L K * z = 0 ∧ right T K * z = 0 := by
    obtain ⟨a,rfl⟩ := hp
    rw [map_mul,map_star,right_mul,right_star] at hz ⊢
    exact positive_sum_kill T.FA (a := T.L a) (b := star (right T a)) (by rwa [star_star]) |>.imp
      id (by simpa only [star_star] using (fun h : right T a * star (right T a) * z = 0 => h))
  rw [← supportL T hs, ← supportR T hs]
  exact ⟨rs_kill T.FA hk.1, rs_kill T.FA hk.2⟩

theorem kernel_in_double (T : TensorOpData F) {E K : M} (hE : Projection E)
    (hp : Library.Pos K) {z : T.A} (he : rect T E E * z = z)
    (hz : (T.L K + right T K) * z = 0) :
    rect T (E - F.rs K) (E - F.rs K) * z = z := by
  obtain ⟨hl,hr⟩ := kernel_legs T hp hz
  obtain ⟨el,er⟩ := rect_fix T hE hE he
  rw [rect,mul_assoc,map_sub,right_sub,sub_mul (right T E),er,hr,sub_zero,sub_mul,el,hl,sub_zero]

theorem subtract_kernel (F : II1 M) {x p q : M} (hp : Projection p) (hq : Piece q p)
    (hz : x * q = 0)
    (hk : ∀ y, p * y = y → x * y = 0 → q * y = y) :
    F.rk (x * p) = F.tr p - F.tr q := by
  have hr := hq.compl hp
  have h := injective_rank F (x := x) hr.proj (by
    intro y hy hz'
    have hpy : p * y = y := by rw [← hy, ← mul_assoc,hr.left]
    have hqy := hk y hpy hz'
    rwa [sub_mul,hpy,hqy,sub_self,eq_comm] at hy)
  rwa [mul_sub,hz,sub_zero,map_sub] at h

/-- Exact sum-trace rank of the extra skew equation on the flag orbit. -/
theorem lyapunov_rank (T : TensorOpData F) {E K : M} (hE : Projection E)
    (hc : InCorner E K) (hp : Library.Pos K) :
    T.FA.rk ((T.L K + right T K) * rect T E E) =
      F.tr E ^ 2 - F.tr (E - F.rs K) ^ 2 := by
  have hs : star K = K := by obtain ⟨a, rfl⟩ := hp; simp
  have hr := (F.rs_spec K).least E hE hc.2
  have hb := hr.compl hE
  have hz : K * (E - F.rs K) = 0 := by rw [mul_sub,hc.2,(F.rs_spec K).fix, sub_self]
  have hz' : (E - F.rs K) * K = 0 := by
    simpa only [star_mul,hb.proj.sa,hs,star_zero] using congrArg star hz
  have hzero : (T.L K + right T K) * rect T (E - F.rs K) (E - F.rs K) = 0 := by
    rw [add_mul,rect,← mul_assoc,← map_mul,hz,map_zero,zero_mul,zero_add,commute,
      ← mul_assoc,← right_mul,hz',right_zero,zero_mul]
  rw [subtract_kernel T.FA (rect_proj T hE hE) (rect_piece T hb hb) hzero
    (fun _ => kernel_in_double T hE hp),rect_trace T hE hE,rect_trace T hb.proj hb.proj,sq,sq]

end S5
end Compression.LowerFive

