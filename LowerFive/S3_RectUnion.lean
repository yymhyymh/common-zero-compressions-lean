import LowerFive.S3_HalfCorner
import Nodes.U12
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open MeasureTheory Filter MulOpposite
open scoped Topology
variable {A : Type u} [CStarAlgebra A] [WStarAlgebra A] {FA : II1 A}

theorem cut_support (F : II1 M) (x : M) {b : ℝ}
    (bound : ∀ p, Projection p → (∃ y, p = y*x) → F.tr p ≤ b) :
    F.tr (F.rs x) ≤ b := by
  rw [U06.rs_spectral]
  let z := star x * x
  have sz : star z = z := by simp [z]
  let C : ℕ → Set ℝ := fun n => Set.Ici (1 / ((n:ℝ)+1))
  have mono : Monotone C := by
    intro m n h
    exact Set.Ici_subset_Ici.mpr (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 1))
  have total : (⋃ n, C n) = Set.Ioi 0 := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)) hn
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (Set.mem_Ioi.mp ht)
      exact ⟨n,hn.le⟩
  letI := F.borel.prob sz
  have lim : Tendsto (fun n => F.tr (F.spectral z (C n))) atTop
      (𝓝 (F.tr (F.spectral z (Set.Ioi 0)))) := by
    have ht := tendsto_measure_iUnion_atTop (μ := F.borel.μ z) mono
    rw [total] at ht
    simp only [C,F.spectral_mass sz measurableSet_Ici,F.spectral_mass sz measurableSet_Ioi]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  apply le_of_tendsto lim
  filter_upwards with n
  apply bound _ (F.spectral_proj sz measurableSet_Ici)
  let f : ℝ → ℂ := fun t => if t ∈ C n then (t:ℂ)⁻¹ else 0
  have hv : ValidBorel z f := by
    refine ⟨Measurable.ite measurableSet_Ici Complex.measurable_ofReal.inv measurable_const,
      (n:ℝ)+1, fun t _ => ?_⟩
    dsimp [f]
    split
    · rename_i ht
      have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)) ht
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      simpa only [one_div,inv_inv] using one_div_le_one_div_of_le (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)) (show 1 / ((n:ℝ)+1) ≤ t from ht)
    · rw [norm_zero]; positivity
  have hc : ValidBorel z (fun t => (t:ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖z‖, fun t ht => by simpa using ht⟩
  have eq : (fun t => f t * (t:ℂ)) = chi (C n) := by
    funext t
    by_cases h : t ∈ C n
    · have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)) h
      simp [f,chi,h,hp.ne']
    · simp [f,chi,h]
  refine ⟨F.borel.val z f * star x, ?_⟩
  have a := F.borel.prod sz hv hc
  rw [eq,F.borel.coord sz] at a
  rw [mul_assoc]
  exact a

theorem tau_real (F : II1 M) {p : M} (hp : Projection p) :
    F.tau p = (F.tr p : ℂ) := by
  apply Complex.ext
  · rfl
  · have h := congrArg Complex.im (F.star_eq p)
    rw [hp.sa,Complex.star_def,Complex.conj_im] at h
    rw [Complex.ofReal_im]; linarith

structure Leg (F : II1 M) (FA : II1 A) where
  f : M →+ A
  unit : f 1 = 1
  adj : ∀ x, f (star x) = star (f x)
  order : (∀ x y, f (x*y) = f x * f y) ∨ (∀ x y, f (x*y) = f y * f x)
  trace : ∀ x, FA.tr (f x) = F.tr x

namespace Leg
variable (L : Leg F FA)
theorem proj {p : M} (hp : Projection p) : Projection (L.f p) := by
  refine ⟨?_, by rw [← L.adj,hp.sa]⟩
  rcases L.order with h|h <;> rw [← h,hp.sq]

theorem zero {x : M} (hx : star x=x) {y : A} (hz : L.f x * y=0) :
    L.f (F.rs x) * y = 0 := by
  let r := F.rs x
  have hr : Projection r := (F.rs_spec x).proj
  have fix : x*r=x := (F.rs_spec x).fix
  have fix' : r*x=x := by simpa only [star_mul,hx,hr.sa] using congrArg star fix
  have hsub := (FA.rs_spec (L.f x)).least _ (L.proj hr) (by
    rcases L.order with h|h
    · rw [← h,fix]
    · rw [← h,fix'])
  have hh : FA.rs (L.f x) = L.f r := by
    refine FA.piece_eq hsub (L.proj hr) (le_antisymm (FA.piece_trace hsub (L.proj hr)) ?_)
    rw [L.trace]
    apply cut_support
    rintro p hp ⟨a,ha⟩
    rw [← L.trace,← FA.rk_proj (L.proj hp),← FA.rk_right,ha]
    rcases L.order with h|h
    · rw [h]; exact FA.rk_mul_right _ _
    · have he : a*x=x*star a := by
        have eq := congrArg star ha
        rw [hp.sa,star_mul,hx] at eq
        exact ha.symm.trans eq
      rw [he,h]; exact FA.rk_mul_right _ _
  rw [← show FA.rs (L.f x) = L.f (F.rs x) from hh]
  have t := U12.cancelSupport FA (FA.ls_spec (star (L.f x))) (show star y * star (L.f x) = 0 by
    rw [← star_mul,hz,star_zero])
  rw [FA.ls_star] at t
  simpa only [star_mul,star_star,(FA.rs_spec _).proj.sa,star_zero] using congrArg star t
end Leg


variable (T : TensorOpData F)
def leftLeg : Leg F T.FA where
  f := T.L.toAddMonoidHom
  unit := map_one T.L
  adj := map_star T.L
  order := .inl (map_mul T.L)
  trace := by
    intro x
    have h := T.prod_tau x 1
    rw [op_one,map_one,mul_one,F.one,mul_one] at h
    exact congrArg Complex.re h

def rightLeg : Leg F T.FA where
  f := T.R.toAddMonoidHom.comp (opAddEquiv : M ≃+ Mᵐᵒᵖ).toAddMonoidHom
  unit := map_one T.R
  adj x := map_star T.R (op x)
  order := .inr (fun x y => map_mul T.R (op y) (op x))
  trace := by
    intro x
    have h := T.prod_tau 1 x
    rw [map_one,one_mul,F.one,one_mul] at h
    exact congrArg Complex.re h

def rect (p q : M) := T.L p * T.R (op q)

theorem rectP {p q : M} (hp : Projection p) (hq : Projection q) : Projection (rect T p q) := by
  have a : Projection (T.L p) := (leftLeg T).proj hp
  have b : Projection (T.R (op q)) := (rightLeg T).proj hq
  unfold rect
  constructor
  · rw [mul_assoc,← mul_assoc (T.R _),← T.comm,mul_assoc (T.L _),b.sq,← mul_assoc,a.sq]
  · rw [star_mul,b.sa,a.sa,← T.comm]

theorem rectTr {p q : M} (hp : Projection p) (hq : Projection q) :
    T.FA.tr (rect T p q) = F.tr p * F.tr q := by
  rw [rect,II1.tr_eq_re,T.prod_tau,tau_real F hp,tau_real F hq,← Complex.ofReal_mul,Complex.ofReal_re]

theorem sum_zero_proj (F : II1 M) {p q y : M} (hp : Projection p) (hq : Projection q)
    (h : (p+q)*y=0) : p*y=0 ∧ q*y=0 := by
  have eq : star (p*y)*(p*y) + star (q*y)*(q*y) = 0 := by
    rw [star_mul,star_mul,hp.sa,hq.sa,mul_assoc,mul_assoc,← mul_assoc p,
      ← mul_assoc q,hp.sq,hq.sq,← mul_add,← add_mul,h,mul_zero]
  have h1 := congrArg F.tr eq
  rw [map_add,map_zero] at h1
  have p1 : 0 ≤ F.tr (star (p*y)*(p*y)) := F.positive _
  have p2 : 0 ≤ F.tr (star (q*y)*(q*y)) := F.positive _
  exact ⟨F.faithful _ (show F.tr _ = 0 by linarith),F.faithful _ (show F.tr _ = 0 by linarith)⟩

theorem cancelRS (F : II1 M) {x y : M} (hz : x*y=0) : F.rs x * y=0 := by
  have t := U12.cancelSupport F (F.ls_spec (star x)) (show star y * star x = 0 by
    rw [← star_mul,hz,star_zero])
  rw [F.ls_star] at t
  simpa only [star_mul,star_star,(F.rs_spec _).proj.sa,star_zero] using congrArg star t


def NoMeet (p q : M) := ∀ u, Piece u p → Piece u q → u = 0
def NoTriple (p q r : M) := ∀ u, Piece u p → Piece u q → Piece u r → u = 0

theorem Leg.meet (L : Leg F FA) {p q m : M} (hp : Projection p) (hq : Projection q)
    (_hm : Projection m) (maximal : ∀ u, Piece u p → Piece u q → Piece u m)
    {y : A} (hy : L.f p*y=y) (hy' : L.f q*y=y) : L.f m*y=y := by
  let x := (1-p)+(1-q)
  let u := 1 - F.rs x
  have hu : Projection u := complP (F.rs_spec x).proj
  have hxu : x*u=0 := by rw [show u=1-F.rs x from rfl,mul_sub,mul_one,(F.rs_spec x).fix,sub_self]
  obtain ⟨pu,qu⟩ := sum_zero_proj F (complP hp) (complP hq) hxu
  rw [sub_mul,one_mul,sub_eq_zero] at pu qu
  have um := maximal u (subOfFix hu hp pu.symm) (subOfFix hu hq qu.symm)
  have mz : L.f m * L.f u = L.f u := by
    rcases L.order with h|h
    · rw [← h,um.left]
    · rw [← h,um.right]
  have he := L.zero (show star x=x by simp [x,hp.sa,hq.sa])
    (show L.f x*y=0 by
      rw [show x=(1-p)+(1-q) from rfl,map_add,map_sub,map_sub,L.unit,add_mul,
        sub_mul,sub_mul,one_mul,hy,hy',sub_self,add_zero])
  have hey : L.f u*y=y := by simp only [u,map_sub,L.unit,sub_mul,one_mul,he,sub_zero]
  calc
    _ = L.f m*(L.f u*y) := by rw [hey]
    _ = y := by rw [← mul_assoc,mz,hey]

theorem Leg.disjoint (L : Leg F FA) {p q : M} (hp : Projection p) (hq : Projection q)
    (hm : NoMeet p q) {y : A} (hy : L.f p*y=y) (hy' : L.f q*y=y) : y=0 := by
  obtain ⟨r,hr,hs,h,_,_⟩ := U06.meet F hp hq
  have hz := L.meet hp hq hr.proj h hy hy'
  rw [hm r hr hs,map_zero,zero_mul] at hz
  exact hz.symm

theorem Leg.triple (L : Leg F FA) {p q r : M} (hp : Projection p) (hq : Projection q)
    (hr : Projection r) (hm : NoTriple p q r) {y : A} (hy : L.f p*y=y)
    (hy' : L.f q*y=y) (hy'' : L.f r*y=y) : y=0 := by
  obtain ⟨s,hs,ht,h,_,_⟩ := U06.meet F hp hq
  exact L.disjoint hs.proj hr (fun u a b => hm u (a.trans hs) (a.trans ht) b)
    (L.meet hp hq hs.proj h hy hy') hy''

theorem rectFix {p q : M} (hp : Projection p) (hq : Projection q)
    {y : T.A} (h : rect T p q*y=y) : T.L p*y=y ∧ T.R (op q)*y=y := by
  have a : Projection (T.L p) := (leftLeg T).proj hp
  have b : Projection (T.R (op q)) := (rightLeg T).proj hq
  constructor
  · calc
      _ = T.L p*(rect T p q*y) := by rw [h]
      _ = y := by rw [rect,← mul_assoc,← mul_assoc,a.sq]; exact h
  · calc
      _ = T.R (op q)*(rect T p q*y) := by rw [h]
      _ = y := by rw [rect,← mul_assoc,← mul_assoc,← T.comm,mul_assoc (T.L p) (T.R _) (T.R _),b.sq]; exact h


theorem join_add (F : II1 M) {p q : M} (hp : Projection p) (hq : Projection q)
    (hd : NoMeet p q) : ∃ j, ProjSup {p,q} j ∧ F.tr j = F.tr p + F.tr q := by
  obtain ⟨m,hmp,hmq,_,hm,_⟩ := U06.meet F hp hq
  obtain ⟨j,hj,ht,_⟩ := U06.join F hp hq
  rw [hd m hmp hmq,map_zero] at hm
  exact ⟨j,hj,by linarith⟩

theorem join_kill (F : II1 M) {p q j x : M} (hj : ProjSup {p,q} j)
    (hp : x*p=0) (hq : x*q=0) : x*j=0 := by
  have hj' := hj.least _ (complP (F.rs_spec x).proj) (by
    intro y hy
    apply subOfFix (hj.upper y hy).proj (complP (F.rs_spec x).proj)
    rw [sub_mul,one_mul,cancelRS F (show x*y=0 by
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hy
      rcases hy with rfl|rfl <;> assumption),sub_zero])
  rw [← hj'.left,← mul_assoc,mul_sub,mul_one,(F.rs_spec x).fix,sub_self,zero_mul]

/-- A relation with a third rectangle forces the second leg to lie under
both earlier second-leg projections. The argument works on the closed join. -/
theorem rectCross {p q r a b : M} {j : T.A} (hq : Projection q) (hr : Projection r)
    (ha : Projection a) (hqr : NoMeet q r)
    (hjoin : ProjSup {rect T p a,rect T q b} j)
    {y : T.A} (hy : j*y=y) (hry : T.L r*y=y) :
    T.R (op a)*y=y := by
  have za : Projection (T.R (op a)) := (rightLeg T).proj ha
  have zq : Projection (T.L q) := (leftLeg T).proj hq
  have flip (s t : M) : (1-T.R (op s))*T.L t = T.L t*(1-T.R (op s)) := by
    rw [sub_mul,one_mul,← T.comm,mul_sub,mul_one]
  have hz := join_kill T.FA hjoin (x := (1-T.L q)*(1-T.R (op a))) (by
    rw [rect,mul_assoc,← mul_assoc (1-T.R _),flip,mul_assoc (T.L _),
      sub_mul (1:T.A) (T.R (op a)),one_mul,za.sq,sub_self,mul_zero,mul_zero]) (by
    rw [rect,mul_assoc,← mul_assoc (1-T.R _),flip,← mul_assoc,← mul_assoc,
      sub_mul,one_mul,zq.sq,sub_self,zero_mul,zero_mul])
  have hzy := congrArg (fun v => v*y) hz
  simp only [mul_assoc,hy,zero_mul] at hzy
  rw [sub_mul,one_mul,sub_eq_zero] at hzy
  have he := (leftLeg T).disjoint hq hr hqr hzy.symm (by
    change T.L r*((1-T.R (op a))*y) = _
    rw [← mul_assoc,← flip,mul_assoc,hry])
  rw [sub_mul,one_mul,sub_eq_zero] at he
  exact he.symm


section Four
variable {S H : Fin 4 → M} (hs : ∀ i, Projection (S i)) (hh : ∀ i, Projection (H i))
  (ds : ∀ i j, i ≠ j → NoMeet (S i) (S j))
  (dh : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → NoTriple (H i) (H j) (H k))
include hs hh ds dh
theorem three_rectangles {z : T.A} (hz : Projection z)
    (upper : ∀ i, Piece (rect T (S i) (H i)) z)
    (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    F.tr (S i)*F.tr (H i)+F.tr (S j)*F.tr (H j)+F.tr (S k)*F.tr (H k) ≤ T.FA.tr z := by
  have h (l) := rectP T (hs l) (hh l)
  obtain ⟨u,hu,htu⟩ := join_add T.FA (h i) (h j) (by
    intro y yi yj
    exact (leftLeg T).disjoint (hs i) (hs j) (ds i j ij)
      (rectFix T (hs i) (hh i) yi.left).1 (rectFix T (hs j) (hh j) yj.left).1)
  have hu' := hu
  rw [Set.pair_comm] at hu'
  obtain ⟨w,hw,htw⟩ := join_add T.FA hu.proj (h k) (by
    intro y yu yk
    obtain ⟨hl,hr⟩ := rectFix T (hs k) (hh k) yk.left
    exact (rightLeg T).triple (hh i) (hh j) (hh k) (dh i j k ij ik jk)
      (rectCross T (hq := hs j) (hr := hs k) (hh i) (ds j k jk) hu yu.left hl)
      (rectCross T (hq := hs i) (hr := hs k) (hh j) (ds i k ik) hu' yu.left hl) hr)
  have uz := hu.least z hz (by
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl | rfl <;> exact upper _)
  have wz := hw.least z hz (by
    intro p hp
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hp
    rcases hp with rfl|rfl
    · exact uz
    · exact upper _)
  have hb := T.FA.piece_trace wz hz
  rwa [htw,htu,rectTr T (hs i) (hh i),rectTr T (hs j) (hh j),rectTr T (hs k) (hh k)] at hb

theorem four_rectangles {g : ℝ} (ht : ∀ i, F.tr (S i) = g/2)
    {z : T.A} (hz : Projection z) (upper : ∀ i, Piece (rect T (S i) (H i)) z) :
    (3 * g / 8) * ∑ l, F.tr (H l) ≤ T.FA.tr z := by
  have h := three_rectangles T hs hh ds dh hz upper
  have a := h 0 1 2 (by decide) (by decide) (by decide)
  have b := h 0 1 3 (by decide) (by decide) (by decide)
  have c := h 0 2 3 (by decide) (by decide) (by decide)
  have d := h 1 2 3 (by decide) (by decide) (by decide)
  simp only [ht] at a b c d
  rw [Fin.sum_univ_four]
  linarith only [a,b,c,d]

theorem four_rectangle_union {G : M} (hG : ∀ i, Piece (S i) G)
    (ht : ∀ i, F.tr (S i) = F.tr G/2) :
    ∃ z, ProjSup (Set.range fun l => rect T (S l) (H l)) z ∧
      (3 * F.tr G / 8) * ∑ l, F.tr (H l) ≤ T.FA.tr z := by
  obtain ⟨z,hz⟩ := T.FA.supExists (Set.range fun l => rect T (S l) (H l)) (by
    rintro _ ⟨l,rfl⟩
    exact rectP T (hG l).proj (hh l))
  exact ⟨z,hz,four_rectangles T hs hh ds dh ht hz.proj
    (fun i => hz.upper _ ⟨i,rfl⟩)⟩
end Four

