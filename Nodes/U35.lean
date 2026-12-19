import Approved
import Nodes.U32
import Nodes.U34

/-! U35 · §10.5–10.6。拼装只用逐格估计。识别和取向在逐格实现时才出现。 -/
open Compression Compression.Book Compression.Library MeasureTheory Set Filter
open scoped Topology
namespace Compression.Work.U35
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M : Type*} [CStarAlgebra M] {ι : Type*}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

section Sums
variable {a b x y : M} {q r : ι → M}

theorem proj_norm (ha : Projection a) : ‖a‖ ≤ 1 := by
  have e := CStarRing.norm_star_mul_self (x := a)
  rw [ha.sa, ha.sq] at e
  nlinarith

private theorem mul_right (x : M) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

private theorem mul_left (hx : ‖x‖ ≤ 1) (y : M) : ‖x*y‖ ≤ ‖y‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hx)

private theorem perp (h : a*b = 0) (hx : x*a = x) (hy : b*y = y) : x*y = 0 := by
  rw [← hx, ← hy, ← mul_assoc, mul_assoc x, h, mul_zero, zero_mul]

private theorem reverse_zero (ha : Projection a) (hb : Projection b) (h : a*b = 0) :
    b*a = 0 := by simpa only [star_mul,ha.sa,hb.sa,star_zero] using congrArg star h

private theorem proj_sum (hp : ∀ i, Projection (q i))
    (ho : Pairwise fun i j => q i*q j = 0) (s : Finset ι) :
    Projection (∑ i ∈ s, q i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact ⟨zero_mul _,star_zero _⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply merge_proj (hp i) ih
    rw [Finset.mul_sum]
    exact Finset.sum_eq_zero fun j hj => ho (by rintro rfl; contradiction)

private theorem diag_mul (s : Finset ι) (h : ∀ i j, i ≠ j → q i * r j = 0) :
    (∑ i ∈ s, q i) * (∑ j ∈ s, r j) = ∑ i ∈ s, q i * r i := by
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i hi =>
    Finset.sum_eq_single_of_mem i hi fun j _ hji => h i j (Ne.symm hji)

/-- 正交角上直和的范数界，允许空子集和零投影。 -/
theorem norm_sum_orth_le (s : Finset ι) (hp : ∀ i, Projection (q i))
    (ho : Pairwise fun i j => q i*q j = 0) {f : ι → M}
    (hc : ∀ i, InCorner (q i) (f i)) {B : ℝ} (hb : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B) : ‖∑ i ∈ s, f i‖ ≤ B := by
  have cross (i j : ι) (ne : i ≠ j) : star (f i) * f j = 0 :=
    perp (ho ne) (by simpa only [star_mul,(hp i).sa] using congrArg star (hc i).1) (hc j).1
  have le : star (∑ i ∈ s, f i) * (∑ i ∈ s, f i) ≤ algebraMap ℝ M (B^2) := by
    rw [star_sum, diag_mul s cross, Algebra.algebraMap_eq_smul_one]
    have sumP := proj_sum hp ho s
    have nn {z : M} (hz : Projection z) : 0 ≤ z := by
      simpa only [hz.sa,hz.sq] using star_mul_self_nonneg z
    have le1 := (CStarAlgebra.norm_le_one_iff_of_nonneg _ (nn sumP)).mp (proj_norm sumP)
    refine le_trans ?_ (smul_le_smul_of_nonneg_left le1 (sq_nonneg B))
    rw [Finset.smul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have h := CStarAlgebra.conjugate_le_norm_smul (a := q i) (b := star (f i)*f i)
      (.of_nonneg (star_mul_self_nonneg _))
    have e : q i * star (f i) = star (f i) := by
      simpa only [star_mul,(hp i).sa] using congrArg star (hc i).2
    rw [(hp i).sa, ← mul_assoc, e, mul_assoc, (hc i).2, CStarRing.norm_star_mul_self,
      ← sq, (hp i).sq] at h
    exact h.trans (smul_le_smul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hf i hi) 2)
      (nn (hp i)))
  have t := (CStarAlgebra.norm_le_iff_le_algebraMap _ (sq_nonneg B)
    (star_mul_self_nonneg _)).mpr le
  rw [CStarRing.norm_star_mul_self] at t
  nlinarith

variable [Fintype ι]

private theorem sum_fix (hp : ∀ i, Projection (q i))
    (ho : Pairwise fun i j => q i*q j = 0) (hr : ∀ i, Piece (r i) (q i)) (i : ι) :
    q i * (∑ j, r j) = r i ∧ (∑ j, r j) * q i = r i := by
  constructor
  · rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), (hr i).left]
    exact fun j _ ne => perp (ho ne.symm) (hp i).sq (hr j).left
  · rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i (Finset.mem_univ _), (hr i).right]
    exact fun j _ ne => perp (ho ne) (hr j).right (hp i).sq

private theorem sum_piece (hp : ∀ i, Projection (q i))
    (ho : Pairwise fun i j => q i*q j = 0) (s : Finset ι) :
    Piece (∑ i ∈ s, q i) (∑ i, q i) := by
  have fix := sum_fix hp ho (r := q) (fun i => ⟨hp i,(hp i).sq,(hp i).sq⟩)
  exact ⟨proj_sum hp ho s, by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (fix i).1,
    by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (fix i).2⟩

end Sums

variable [WStarAlgebra M] {F : II1 M}

private theorem rank_sum (F : II1 M) (s : Finset ι) (x : ι → M) :
    F.rk (∑ i ∈ s, x i) ≤ ∑ i ∈ s, F.rk (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, F.rk_proj (show Projection (0:M) from
      ⟨zero_mul _,star_zero _⟩),map_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (F.rk_add _ _).trans (add_le_add le_rfl ih)

def width (k : ℕ) : ℝ := (2 : ℝ) ^ (-(k : ℤ))
theorem width_pos (k : ℕ) : 0 < width k := by unfold width; positivity

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  unfold width
  simpa only [zpow_neg,zpow_natCast,inv_pow] using
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num)

def cellLabel (k : ℕ) (j : Fin (2^k)) := (U34.lo k j + U34.hi k j)/2

theorem label_mem (k : ℕ) (j : Fin (2^k)) :
    cellLabel k j ∈ Icc (U34.lo k j) (U34.hi k j) := by
  have h := (U34.endpoints k j).2.1
  unfold cellLabel
  exact ⟨by linarith,by linarith⟩

def T (r l y : M) := l*y*r
def S (r l y : M) := star (T r l y)*T r l y
def H (r y : M) := comp r y

/-- 支持逐格替换的输入。ρ 已计入 U33 的因子 2。 -/
structure Blocks (F : II1 M) (y : M) (q r l J : ι → M) (ρ : ι → ℝ) (w : ℝ) : Prop where
  sa : star y = y
  norm : ‖y‖ ≤ 1
  proj : ∀ i, Projection (q i)
  orth : Pairwise fun i j => q i*q j = 0
  reduce : ∀ i, q i*y = y*q i
  right : ∀ i, Piece (r i) (q i)
  left : ∀ i, Piece (l i) (q i)
  split : ∀ i, r i+l i = q i
  half : ∀ i, F.tr (r i) = F.tr (q i)/2
  zero : ∀ i, comp (l i) y = 0
  trace : ∀ i, F.tr (comp (r i) y) = 0
  small : ∀ i, ‖comp (r i) y‖ ≤ w
  rank : ∀ i, F.rk (comp (r i) y) ≤ ρ i
  signSq : ∀ i, star (J i)*J i = q i

structure Rows (F : II1 M) (y q r l : M) (w loss : ℝ) : Prop where
  projQ : Projection q
  projR : Projection r
  projL : Projection l
  right : Piece r q
  left : Piece l q
  orth : r*l = 0
  split : r+l = q
  equal : F.tr r = F.tr l
  half : F.tr r = F.tr q / 2
  reduce : q*y = y*q
  zero : comp l y = 0
  matrix : comp q y = H r y + T r l y + star (T r l y)
  column : y*r = H r y + T r l y
  cornerH : InCorner r (H r y)
  saH : star (H r y) = H r y
  trace : F.tr (H r y) = 0
  norm : ‖H r y‖ ≤ w
  rank : 2 * F.rk (H r y) ≤ 2 * loss
  rangeT : l * T r l y = T r l y
  sourceT : T r l y * r = T r l y
  cornerS : InCorner r (S r l y)
  saS : star (S r l y) = S r l y
  normS : ‖S r l y‖ ≤ 1
  square : S r l y = r*(y*y)*r - H r y*H r y


namespace Blocks
variable [Fintype ι] {y : M} {q r l J : ι → M} {ρ : ι → ℝ} {w : ℝ}
  (b : Blocks F y q r l J ρ w)
local notation "Q₁" => (∑ j, q j)
local notation "R₁" => (∑ j, r j)
local notation "L₁" => (∑ j, l j)
local notation "S₁" => S R₁ L₁ y
local notation "H₁" => H R₁ y
local notation "T₁" => T R₁ L₁ y
include b

omit [Fintype ι] in
theorem orthR : Pairwise fun i j => r i*r j = 0 :=
  fun i j ne => perp (b.orth ne) (b.right i).right (b.right j).left

omit [Fintype ι] in
theorem orthL : Pairwise fun i j => l i*l j = 0 :=
  fun i j ne => perp (b.orth ne) (b.left i).right (b.left j).left

theorem fixR (i : ι) : q i * R₁ = r i ∧ R₁ * q i = r i :=
  sum_fix b.proj b.orth b.right i

theorem fixL (i : ι) : q i * L₁ = l i ∧ L₁ * q i = l i :=
  sum_fix b.proj b.orth b.left i

theorem diagonal {f : ι → M} (hf : ∀ i, Piece (f i) (q i)) :
    comp (∑ i, f i) y = ∑ i, comp (f i) y := by
  unfold comp
  rw [Finset.sum_mul]
  refine diag_mul _ fun i j ne => perp (b.orth ne) ?_ (hf j).left
  rw [mul_assoc, ← b.reduce, ← mul_assoc, (hf i).right]

omit [Fintype ι] in
theorem half_sum (s : Finset ι) : F.tr (∑ i ∈ s, r i) = F.tr (∑ i ∈ s, q i)/2 := by
  rw [map_sum,map_sum,Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => b.half i

omit [Fintype ι] in
theorem corner (i : ι) : InCorner (q i) (comp (r i) y) :=
  ⟨by rw [comp,← mul_assoc,← mul_assoc,(b.right i).left],
    by rw [comp,mul_assoc,(b.right i).right]⟩

theorem rows (hw : 0 ≤ w) : Rows F y Q₁ R₁ L₁ w (∑ i, ρ i) := by
  have pq := proj_sum b.proj b.orth Finset.univ
  have pr := proj_sum (fun i => (b.right i).proj) b.orthR Finset.univ
  have pl := proj_sum (fun i => (b.left i).proj) b.orthL Finset.univ
  have eq : R₁ + L₁ = Q₁ := by rw [← Finset.sum_add_distrib]; simp_rw [b.split]
  have cr : Piece R₁ Q₁ :=
    ⟨pr,by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (b.fixR i).2,
      by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (b.fixR i).1⟩
  have cl : Piece L₁ Q₁ := by
    have t := cr.compl pq
    rwa [← eq,add_sub_cancel_left,eq] at t
  have red : Q₁*y = y*Q₁ := (Commute.sum_left _ q y fun i _ => b.reduce i).eq
  have z : comp L₁ y = 0 := by rw [b.diagonal b.left]; simp [b.zero]
  have half := b.half_sum Finset.univ
  have col : y*R₁ = H₁ + T₁ := by
    rw [H,comp,T,← add_mul,← add_mul,eq,red,mul_assoc,cr.left]
  have sh : star H₁ = H₁ := by rw [H,comp,star_mul,star_mul,pr.sa,b.sa,mul_assoc]
  have st : star T₁ = R₁*y*L₁ := by rw [T,star_mul,star_mul,pr.sa,pl.sa,b.sa,mul_assoc]
  have tr : T₁ * R₁ = T₁ := by rw [T,mul_assoc,pr.sq]
  have tl : L₁ * T₁ = T₁ := by rw [T,← mul_assoc,← mul_assoc,pl.sq]
  have hh : H₁ = ∑ i, comp (r i) y := b.diagonal b.right
  refine ⟨pq,pr,pl,cr,cl,?_,eq,?_,half,red,z,?_,col,(U05.corner_iff pr).mpr ⟨y,rfl⟩,
    sh,?_,?_,?_,tl,tr,?_,?_,?_,?_⟩
  · have t := cr.right
    rw [← eq,mul_add,pr.sq,add_eq_left] at t
    exact t
  · rw [← eq,map_add] at half
    linarith
  · unfold comp at z ⊢
    rw [← eq,mul_add,add_mul,add_mul,add_mul,z,add_zero,st]
    rfl
  · rw [hh,map_sum]; simp [b.trace]
  · rw [hh]; exact norm_sum_orth_le _ b.proj b.orth b.corner hw fun i _ => b.small i
  · rw [hh]
    exact mul_le_mul_of_nonneg_left ((rank_sum F _ _).trans
      (Finset.sum_le_sum fun i _ => b.rank i)) (by norm_num)
  · have rt : R₁ * star T₁ = star T₁ := by simpa only [star_mul,pr.sa] using congrArg star tr
    exact ⟨by rw [S,← mul_assoc,rt],by rw [S,mul_assoc,tr]⟩
  · rw [S,star_mul,star_star]
  · have ht : ‖T₁‖ ≤ 1 := (mul_right _ (proj_norm pr)).trans
      ((mul_left (proj_norm pl) _).trans b.norm)
    exact (mul_right _ ht).trans (by rw [norm_star]; exact ht)
  · have e : star (y*R₁)*(y*R₁) = R₁*(y*y)*R₁ := by
      rw [star_mul,pr.sa,b.sa,← mul_assoc, mul_assoc R₁]
    have ht : H₁*T₁ = 0 := by
      have hz : R₁*L₁ = 0 := by
        have t := cr.right
        rwa [← eq,mul_add,pr.sq,add_eq_left] at t
      exact perp hz (by rw [H,comp,mul_assoc,pr.sq]) tl
    have th : star T₁*H₁ = 0 := by simpa only [star_mul,sh,star_zero] using congrArg star ht
    rw [← e,col,star_add,sh,add_mul,mul_add,mul_add,ht,th,add_zero,zero_add,
      add_sub_cancel_left]
    rfl


theorem commuteS (i : ι) : Commute (q i) S₁ := by
  have cr : Commute (q i) R₁ := (b.fixR i).1.trans (b.fixR i).2.symm
  have cl : Commute (q i) L₁ := (b.fixL i).1.trans (b.fixL i).2.symm
  have cy : Commute (q i) y := b.reduce i
  have ct : Commute (q i) T₁ := (cl.mul_right cy).mul_right cr
  have cs : Commute (q i) (star T₁) := by
    simpa only [star_mul,(b.proj i).sa] using congrArg star ct.eq.symm
  exact cs.mul_right ct

theorem restrictH (i : ι) : H₁ * q i = comp (r i) y := by
  rw [H,comp,mul_assoc,(b.fixR i).2]
  have e : R₁*y*r i = R₁*y*(q i*r i) := by rw [(b.right i).left]
  rw [e,← mul_assoc,mul_assoc R₁,← b.reduce,← mul_assoc,(b.fixR i).2]
  rfl

theorem restrictS (hw : 0 ≤ w) (i : ι) :
    S₁ * r i = star (y*r i)*(y*r i) - comp (r i) y * comp (r i) y := by
  have a := b.rows hw
  have e : S₁ * r i = S₁ * q i := by rw [← (b.fixR i).2,← mul_assoc,a.cornerS.2]
  have c : Commute (q i) R₁ := (b.fixR i).1.trans (b.fixR i).2.symm
  have d : Commute (q i) y := b.reduce i
  have ch : Commute (q i) H₁ := (c.mul_right d).mul_right c
  have aux (z : M) (cz : Commute (q i) z) :
      z*z*q i = z*q i*(z*q i) := by
    rw [mul_assoc z (q i),← mul_assoc (q i),cz.eq,mul_assoc z (q i),(b.proj i).sq,mul_assoc]
  have yy : R₁*(y*y)*R₁ = star (y*R₁)*(y*R₁) := by
    simp only [star_mul,a.projR.sa,b.sa,mul_assoc]
  have cm := (d.mul_right c).eq
  have qsq : q i * (y*R₁*q i) = y*R₁*q i := by
    rw [← mul_assoc,cm,mul_assoc,(b.proj i).sq]
  rw [e,a.square,sub_mul,aux _ ch,b.restrictH,yy,mul_assoc]
  congr 1
  have f : y*r i = y*R₁*q i := by rw [mul_assoc,(b.fixR i).2]
  have cm' : q i * star (y*R₁) = star (y*R₁) * q i := by
    simpa only [star_mul,(b.proj i).sa] using congrArg star cm.symm
  rw [f,star_mul _ (q i),(b.proj i).sa,cm',mul_assoc _ (q i),qsq]

theorem label (hw : 0 ≤ w) (i : ι) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (happ : ‖y*q i - x • J i‖ ≤ w) :
    ‖S₁*r i - (x^2) • r i‖ ≤ 2*w+w^2 ∧
    ‖T₁*r i - x • (J i*r i)‖ ≤ 2*w := by
  have a := b.rows hw
  have pr := (b.right i).proj
  have hr := proj_norm pr
  have h0 : ‖y*r i - x • (J i*r i)‖ ≤ w := by
    have t := (mul_right (y*q i - x • J i) hr).trans happ
    rwa [sub_mul,smul_mul_assoc,mul_assoc,(b.right i).left] at t
  have nr := (mul_right y hr).trans b.norm
  have js : star (J i*r i)*(J i*r i) = r i := by
    rw [star_mul,pr.sa,← mul_assoc,mul_assoc (r i),b.signSq,(b.right i).right,pr.sq]
  have nj : ‖J i*r i‖ ≤ 1 := by
    have t := CStarRing.norm_star_mul_self (x := J i*r i)
    rw [js] at t
    nlinarith
  have nx : ‖x • (J i*r i)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact mul_le_one₀ hx.2 (norm_nonneg _) nj
  have sqDiff {u v : M} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) (he : ‖u-v‖ ≤ w) :
      ‖star u*u - star v*v‖ ≤ 2*w := by
    rw [show star u*u-star v*v = star u*(u-v) + star (u-v)*v by
      rw [mul_sub,star_sub,sub_mul]; abel,two_mul]
    exact (norm_add_le _ _).trans (add_le_add
      ((mul_left (by rw [norm_star];exact hu) _).trans he)
      ((mul_right _ hv).trans (by rw [norm_star]; exact he)))
  constructor
  · have z := sqDiff nr nx h0
    rw [star_smul,star_trivial x,smul_mul_assoc,mul_smul_comm,js,smul_smul,← sq x] at z
    rw [b.restrictS hw,sub_right_comm]
    exact (norm_sub_le _ _).trans (add_le_add z ((norm_mul_le _ _).trans
      (by rw [sq]; exact mul_self_le_mul_self (norm_nonneg _) (b.small i))))
  · have ht : T₁*r i = y*r i - comp (r i) y := by
      rw [← b.restrictH,← (b.fixR i).2,← mul_assoc,a.sourceT,← mul_assoc,a.column,
        add_mul,add_sub_cancel_left]
    rw [ht,sub_right_comm,two_mul]
    exact (norm_sub_le _ _).trans (add_le_add h0 (b.small i))
end Blocks

structure Window (F : II1 M) (y q r l P D : M) : Prop where
  pieceP : Piece P q
  pieceR : Piece D r
  mul : P*r = D
  mul' : r*P = D
  half : F.tr D = F.tr P / 2
  commR : P*r = r*P
  commL : P*l = l*P
  commY : P*y = y*P
  commS : D*S r l y = S r l y*D

namespace Blocks
variable [Fintype ι] {y : M} {q r l J : ι → M} {ρ : ι → ℝ} {w : ℝ}
  (b : Blocks F y q r l J ρ w)
local notation "R₁" => (∑ j, r j)
local notation "L₁" => (∑ j, l j)
local notation "S₁" => S R₁ L₁ y
include b

theorem window (hw : 0 ≤ w) (s : Finset ι) :
    Window F y (∑ j, q j) R₁ L₁ (∑ i ∈ s, q i) (∑ i ∈ s, r i) := by
  have a := b.rows hw
  have e : (∑ i ∈ s, q i)*R₁ = ∑ i ∈ s, r i := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => (b.fixR i).1
  have f : R₁*(∑ i ∈ s, q i) = ∑ i ∈ s, r i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => (b.fixR i).2
  have c : Commute R₁ S₁ := a.cornerS.1.trans a.cornerS.2.symm
  refine ⟨sum_piece b.proj b.orth _,sum_piece (fun i => (b.right i).proj) b.orthR _,
    e,f,b.half_sum s,e.trans f.symm,?_,?_,?_⟩
  · exact (Commute.sum_left s q L₁ fun i _ => (b.fixL i).1.trans (b.fixL i).2.symm).eq
  · exact (Commute.sum_left s q y fun i _ => b.reduce i).eq
  · rw [← e]
    exact ((Commute.sum_left s q S₁ fun i _ => b.commuteS i).mul_left c).eq

theorem window_bound (hw : 0 ≤ w) (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i, x i ∈ Icc (0:ℝ) 1) (happ : ∀ i, ‖y*q i-x i • J i‖ ≤ w)
    {d η : ℝ} (hd : d ∈ Icc (0:ℝ) 1) (hη : 0 ≤ η)
    (hs : ∀ i ∈ s, |x i-d| ≤ η) :
    ‖(S₁ - (d^2) • R₁)*(∑ i ∈ s, r i)‖ ≤ 2*w+w^2+2*η := by
  have fix := sum_fix (fun i => (b.right i).proj) b.orthR (r := r)
    (fun i => ⟨(b.right i).proj,(b.right i).proj.sq,(b.right i).proj.sq⟩)
  rw [Finset.mul_sum]
  refine norm_sum_orth_le s b.proj b.orth (fun i => ?_) (by positivity) (fun i hi => ?_)
  · have c : Commute (q i) R₁ := (b.fixR i).1.trans (b.fixR i).2.symm
    have t : Commute (q i) (S₁ - (d^2) • R₁) := (b.commuteS i).sub_right (c.smul_right _)
    exact ⟨by rw [← mul_assoc,t.eq,mul_assoc,(b.right i).left],
      by rw [mul_assoc,(b.right i).right]⟩
  · rw [sub_mul,smul_mul_assoc,(fix i).2]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((x i)^2 • r i) _).trans
      (add_le_add (b.label hw i (hx i) (happ i)).1 ?_)
    rw [← sub_smul,norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_right (abs_nonneg _) (proj_norm (b.right i).proj)).trans ?_
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (hx i).1 hd.1)]
    exact mul_le_mul (by linarith [(hx i).2,hd.2]) (hs i hi) (abs_nonneg _) (by norm_num)
end Blocks


section Spectral
variable (F : II1 M) {Y e : M} {S T : Set ℝ}

/- U34 的反射计算与 U31 的绝对值交织计算在此用于任意去点格。 -/
omit [WStarAlgebra M] in
private theorem valid (Y : M) (hs : MeasurableSet S) : ValidBorel Y (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun _ _ => ?_⟩
  unfold chi
  split <;> simp

private theorem cut_inter (hy : star Y = Y) (hs : MeasurableSet S) (ht : MeasurableSet T) :
    F.spectral Y (S ∩ T) = F.spectral Y S * F.spectral Y T := by
  have eq : chi (S ∩ T) = fun t => chi S t * chi T t := by
    funext t
    by_cases h : t ∈ S <;> by_cases g : t ∈ T <;> simp [chi,h,g]
  unfold II1.spectral II1.fc
  rw [eq, F.borel.prod hy (valid Y hs) (valid Y ht)]

private theorem cut_compl (hy : star Y = Y) (hs : MeasurableSet S) :
    F.spectral Y Sᶜ = 1 - F.spectral Y S := by
  have eq : (fun t => chi Sᶜ t + chi S t) = fun _ => 1 := by
    funext t
    by_cases h : t ∈ S <;> simp [chi,h]
  apply eq_sub_iff_add_eq.mpr
  unfold II1.spectral II1.fc
  rw [← F.borel.sum hy (valid Y hs.compl) (valid Y hs), eq, F.borel.scalar hy, one_smul]

/-- 先反射半直线，再用交和补扣去有限个单点。 -/
private theorem reflect_cell (hy : star Y = Y) (k : ℕ) (W : Finset ℝ) (j : Fin (2^k)) :
    F.spectral (-Y) (U25.puncturedCell k W j) =
      F.spectral Y (Neg.neg ⁻¹' U25.puncturedCell k W j) := by
  let R := fun S : Set ℝ => F.spectral (-Y) S = F.spectral Y (Neg.neg ⁻¹' S)
  have hn : star (-Y) = -Y := by rw [star_neg, hy]
  have inter {S T : Set ℝ} (hs : MeasurableSet S) (ht : MeasurableSet T)
      (a : R S) (b : R T) : R (S ∩ T) := by
    unfold R at *
    rw [cut_inter F hn hs ht, preimage_inter, cut_inter F hy (hs.preimage measurable_neg)
      (ht.preimage measurable_neg), a, b]
  have ic (t : ℝ) : R (Iic t) := by
    unfold R
    rw [U23.spectral_neg_Iic F hy, show Neg.neg ⁻¹' Iic t = Ici (-t) from
      Set.ext fun x => show -x ≤ t ↔ -t ≤ x from neg_le]
  have single (t : ℝ) : R {t} := by
    rw [← Icc_self, ← Ici_inter_Iic]
    apply inter measurableSet_Ici measurableSet_Iic _ (ic _)
    unfold R
    rw [U23.spectral_neg_Ici F hy, show Neg.neg ⁻¹' Ici t = Iic (-t) from
      Set.ext fun x => show t ≤ -x ↔ x ≤ -t from le_neg]
  induction W using Finset.induction_on with
  | empty =>
    change R (U25.puncturedCell k ∅ j)
    rw [U25.puncturedCell, Finset.coe_empty, diff_empty, U25.dyadicCell, ← Ioi_inter_Iic]
    apply inter measurableSet_Ioi measurableSet_Iic _ (ic _)
    unfold R
    rw [U23.spectral_neg_Ioi F hy, show Neg.neg ⁻¹' Ioi (j.val / (2^k : ℝ)) =
      Iio (-(j.val / (2^k : ℝ))) from Set.ext fun x => show _ < -x ↔ x < -_ from lt_neg]
  | @insert t W _ ih =>
    have eq : U25.puncturedCell k (insert t W) j = U25.puncturedCell k W j ∩ {t}ᶜ := by
      ext s
      simp [U25.puncturedCell]
      tauto
    rw [eq]
    apply inter (U25.puncturedCell_measurable k W j) (measurableSet_singleton t).compl ih
    unfold R
    rw [cut_compl F hn (measurableSet_singleton t), preimage_compl,
      cut_compl F hy ((measurableSet_singleton t).preimage measurable_neg), single t]

omit [WStarAlgebra M] in
private theorem coord (x : M) : ValidBorel x (fun t => (t : ℂ)) :=
  ⟨Complex.measurable_ofReal, ‖x‖, fun t ht => by simpa using ht⟩

private theorem spectral_union (sy : star Y = Y) (hs : MeasurableSet S)
    (ht : MeasurableSet T) (d : Disjoint S T) :
    F.spectral Y (S ∪ T) = F.spectral Y S + F.spectral Y T := by
  have eq : chi (S ∪ T) = fun t => chi S t + chi T t := by
    funext t
    by_cases s : t ∈ S
    · simp [chi, s, Set.disjoint_left.mp d s]
    · by_cases r : t ∈ T
      · simp [chi, s, r]
      · simp [chi, s, r, show t ∉ S ∪ T from fun h => h.elim s r]
  rw [II1.spectral, eq]
  exact F.borel.sum sy (valid _ hs) (valid _ ht)

private theorem spectral_empty (sy : star Y = Y) : F.spectral Y ∅ = 0 := by
  simp [II1.spectral, II1.fc, show chi ∅ = fun _ => 0 by ext1; simp [chi],
    F.borel.scalar sy]

private theorem modulus_abs (sy : star Y = Y) :
    F.modulus Y = F.fc Y (fun t => Complex.ofReal |t|) := by
  have ab : ValidBorel Y (fun t => Complex.ofReal |t|) :=
    ⟨Complex.measurable_ofReal.comp continuous_abs.measurable, ‖Y‖,
      fun t ht => by simpa using ht⟩
  have ha : F.modulus Y * F.modulus Y = star Y * Y := (F.pol Y).sq
  have hp : 0 ≤ F.modulus Y := by
    obtain ⟨x, hx⟩ := (F.pol Y).pos
    change F.modulus Y = star x*x at hx
    rw [hx]
    exact star_mul_self_nonneg _
  refine (CFC.sqrt_unique ha hp).symm.trans (CFC.sqrt_unique ?_ ?_)
  · have eq : (fun t : ℝ => Complex.ofReal |t| * Complex.ofReal |t|) = fun t : ℝ => (t : ℂ) * t := by
      funext t
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← sq, sq_abs, sq]
    unfold II1.fc
    rw [← F.borel.prod sy ab ab, eq, F.borel.prod sy (coord _) (coord _),
      F.borel.coord sy, sy]
  · obtain ⟨x, hx⟩ := F.borel.pos sy ab (by intro t _; simp)
    unfold II1.fc
    rw [hx]
    exact star_mul_self_nonneg _

theorem modulus_preimage (sy : star Y = Y) (hs : MeasurableSet S)
    (reflected : F.spectral (-Y) S = F.spectral Y (Neg.neg ⁻¹' S)) :
    F.spectral (F.modulus Y) S = F.spectral Y (abs ⁻¹' S) := by
  have ab : ValidBorel Y (fun t => Complex.ofReal |t|) :=
    ⟨Complex.measurable_ofReal.comp continuous_abs.measurable, ‖Y‖,
      fun t ht => by simpa using ht⟩
  have sm : star (F.modulus Y) = F.modulus Y := (F.pol Y).sa
  have pos : F.modulus Y * F.spectral Y (Set.Ici 0) = F.spectral Y (Set.Ici 0) * Y := by
    rw [modulus_abs F sy, II1.spectral, F.fc_commute sy rfl (valid _ measurableSet_Ici)]
    unfold II1.fc
    rw [← F.borel.prod sy ab (valid _ measurableSet_Ici),
      show (fun t : ℝ => Complex.ofReal |t| * chi (Set.Ici 0) t) =
          fun t : ℝ => (t : ℂ) * chi (Set.Ici 0) t by
        funext t
        by_cases ht : 0 ≤ t
        · rw [abs_of_nonneg ht]
        · simp [chi, ht],
      F.borel.prod sy (coord _) (valid _ measurableSet_Ici), F.borel.coord sy]
  have neg : F.modulus Y * F.spectral Y (Set.Iio 0) = F.spectral Y (Set.Iio 0) * (-Y) := by
    rw [modulus_abs F sy, II1.spectral, mul_neg,
      F.fc_commute sy rfl (valid _ measurableSet_Iio)]
    have eq : (fun t : ℝ => Complex.ofReal |t| * chi (Set.Iio 0) t) +
        (fun t : ℝ => (t : ℂ) * chi (Set.Iio 0) t) = fun _ => 0 := by
      funext t
      by_cases ht : t < 0
      · simp [abs_of_neg ht]
      · simp [chi, ht]
    have val : ValidBorel Y (fun t : ℝ => (t : ℂ) * chi (Set.Iio 0) t) := by
      refine ⟨(coord Y).1.mul (valid Y measurableSet_Iio).1, ‖Y‖, fun t ht => ?_⟩
      by_cases ht' : t < 0 <;> simp [chi, ht', ht]
    have va : ValidBorel Y (fun t : ℝ => Complex.ofReal |t| * chi (Set.Iio 0) t) := by
      refine ⟨ab.1.mul (valid Y measurableSet_Iio).1, ‖Y‖, fun t ht => ?_⟩
      by_cases ht' : t < 0 <;> simp [chi, ht', ht]
    have hsum := F.borel.sum sy va val
    change (fun t : ℝ => Complex.ofReal |t| * chi (Set.Iio 0) t +
      (t : ℂ) * chi (Set.Iio 0) t) = fun _ => 0 at eq
    rw [eq, F.borel.scalar sy, zero_smul, F.borel.prod sy ab (valid _ measurableSet_Iio),
      F.borel.prod sy (coord _) (valid _ measurableSet_Iio), F.borel.coord sy] at hsum
    exact eq_neg_of_add_eq_zero_left hsum.symm
  have splitY : F.spectral Y (Set.Ici 0) + F.spectral Y (Set.Iio 0) = 1 := by
    rw [← spectral_union F sy measurableSet_Ici measurableSet_Iio
      (Set.disjoint_left.mpr fun _ ha hb => (not_lt.mpr (Set.mem_Ici.mp ha)) (Set.mem_Iio.mp hb)),
      show Set.Ici (0:ℝ) ∪ Set.Iio 0 = Set.univ by ext; simp [Set.mem_union, le_or_gt],
      II1.spectral, show chi Set.univ = fun _ => 1 by ext1; simp [chi],
      II1.fc, F.borel.scalar sy, one_smul]
  have h₁ : F.spectral (F.modulus Y) S * F.spectral Y (Set.Ici 0) =
      F.spectral Y (Set.Ici 0) * F.spectral Y S :=
    F.borel.intertwine sm sy pos (valid _ hs) (valid _ hs)
  have h₂ : F.spectral (F.modulus Y) S * F.spectral Y (Set.Iio 0) =
      F.spectral Y (Set.Iio 0) * F.spectral (-Y) S :=
    F.borel.intertwine sm (by rw [star_neg, sy]) neg
      (valid _ hs) (valid _ hs)
  rw [← mul_one (F.spectral (F.modulus Y) S), ← splitY, mul_add, h₁, h₂, reflected,
    ← cut_inter F sy measurableSet_Ici hs,
    ← cut_inter F sy measurableSet_Iio (hs.preimage measurable_neg),
    ← spectral_union F sy (measurableSet_Ici.inter hs)
      (measurableSet_Iio.inter (hs.preimage measurable_neg))
      (Set.disjoint_left.mpr fun _ ha hb => (not_lt.mpr (Set.mem_Ici.mp ha.1)) (Set.mem_Iio.mp hb.1))]
  congr 1
  ext t
  rcases lt_or_ge t 0 with ht | ht
  · simp [preimage, ht, not_le.mpr ht, abs_of_neg ht]
  · simp [preimage, ht, not_lt.mpr ht, abs_of_nonneg ht]



private theorem fc_eq_on_unit {x : M} {f g : ℝ → ℂ} (hp : Compression.Library.Pos x)
    (hn : ‖x‖ ≤ 1) (hf : ValidBorel x f) (hg : ValidBorel x g)
    (he : Set.EqOn f g (Icc 0 1)) : F.fc x f = F.fc x g := by
  obtain ⟨a, rfl⟩ := hp
  let x := star a * a
  let P := F.spectral x (Set.Ioi 0)
  have hs : star x = x := by simp [x]
  have hχ : ValidBorel x (chi (Set.Ioi 0)) := by
    refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const, 1, fun t _ => ?_⟩
    unfold chi
    split <;> simp
  have mask {u : ℝ → ℂ} (hu : ValidBorel x u) :
      ValidBorel x (fun t => u t * chi (Set.Ioi 0) t) := by
    obtain ⟨B, hb⟩ := hu.2
    refine ⟨hu.1.mul hχ.1, max B 0, fun t ht => ?_⟩
    simp only [chi]
    split
    · rw [mul_one]; exact (hb t ht).trans (le_max_left _ _)
    · rw [mul_zero, norm_zero]; exact le_max_right _ _
  have pos : F.fc x f * P = F.fc x g * P := by
    refine (F.borel.prod hs hf hχ).symm.trans
      ((F.borel.agree hs (mask hf) (mask hg) ?_).trans (F.borel.prod hs hg hχ))
    intro t ht
    by_cases ht' : 0 < t
    · rw [he ⟨ht'.le, (le_abs_self t).trans (ht.trans hn)⟩]
    · simp [chi, ht']
  have null : x * (1-P) = (1-P) * 0 := by
    have fix : x * P = x := by
      unfold P x
      rw [← U06.rs_spectral, mul_assoc, (F.rs_spec a).fix]
    rw [mul_sub, mul_one, fix, sub_self, mul_zero]
  have ker {u : ℝ → ℂ} (hu : ValidBorel x u) :
      F.fc x u * (1-P) = (1-P) * (u 0 • (1:M)) := by
    rw [← F.fc_zero hu.1]
    apply F.borel.intertwine hs (star_zero M) null hu
    exact ⟨hu.1, ‖u 0‖, fun t ht => by
      rw [abs_nonpos_iff.mp (by simpa only [norm_zero] using ht : |t| ≤ 0)]⟩
  calc
    F.fc x f = F.fc x f * P + F.fc x f * (1-P) := by rw [← mul_add, add_sub_cancel, mul_one]
    _ = F.fc x g := by
      rw [pos, ker hf, he (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩),
        ← ker hg, ← mul_add, add_sub_cancel, mul_one]



theorem complement_cut (hn : ‖Y‖ ≤ 1) (he : Projection e)
    (W : Finset ℝ) :
    F.fcCorner e (F.modulus Y) (chi (Icc 0 1 \ (W : Set ℝ))) =
      e - F.fcCorner e (F.modulus Y) (chi W) := by
  have sm : star (F.modulus Y) = F.modulus Y := (F.pol Y).sa
  have n : ‖F.modulus Y‖ ≤ 1 := by
    have t := CStarRing.norm_star_mul_self (x := F.modulus Y)
    have sq : F.modulus Y * F.modulus Y = star Y * Y := (F.pol Y).sq
    rw [sm,sq,CStarRing.norm_star_mul_self] at t
    nlinarith [norm_nonneg Y]
  have eq := fc_eq_on_unit F (show Library.Pos (F.modulus Y) from (F.pol Y).pos) n
    (valid _ ((measurableSet_Icc (a := (0:ℝ)) (b := 1)).diff W.measurableSet)) (valid _ W.measurableSet.compl)
    (fun t ht => by simp [chi,ht.1,ht.2])
  change comp e (F.fc _ _) = e - comp e (F.fc _ _)
  rw [eq]
  change comp e (F.spectral _ _) = e - comp e (F.spectral _ _)
  rw [cut_compl F sm W.measurableSet,comp,comp,mul_sub,mul_one,sub_mul,he.sq]

def region (k : ℕ) (W : Finset ℝ) (s : Finset (Fin (2^k))) :=
  ⋃ j ∈ s, U25.puncturedCell k W j

theorem region_meas (k : ℕ) (W : Finset ℝ) (s : Finset (Fin (2^k))) :
    MeasurableSet (region k W s) :=
  MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => U25.puncturedCell_measurable k W j

theorem cut_sum (hy : star Y = Y) (k : ℕ) (W : Finset ℝ) (s : Finset (Fin (2^k))) :
    (∑ j ∈ s, F.spectral Y (U25.puncturedCell k W j)) = F.spectral Y (region k W s) := by
  induction s using Finset.induction_on with
  | empty => simp [region,spectral_empty F hy]
  | @insert j s hj ih =>
    have d : Disjoint (U25.puncturedCell k W j) (region k W s) := by
      refine Set.disjoint_left.mpr fun t ht hs => ?_
      obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp hs
      exact Set.disjoint_left.mp (U25.puncturedCell_disjoint k W
        (show j ≠ i by rintro rfl; contradiction)) ht h
    rw [Finset.sum_insert hj,ih,← spectral_union F hy (U25.puncturedCell_measurable _ _ _)
      (region_meas _ _ _) d]
    simp [region]

theorem region_all (k : ℕ) {W : Finset ℝ} (hW : 0 ∈ W) :
    region k W Finset.univ = Icc 0 1 \ (W : Set ℝ) := by
  simp only [region,Finset.mem_univ,iUnion_true,U25.iUnion_puncturedCell]
  exact Subset.antisymm (fun _ h => ⟨⟨h.1.1.le,h.1.2⟩,h.2⟩)
    fun t h => ⟨⟨lt_of_le_of_ne h.1.1 (by rintro rfl; exact h.2 hW),h.1.2⟩,h.2⟩

theorem modulus_cell (hy : star Y = Y) (k : ℕ) (W : Finset ℝ) (j : Fin (2^k)) :
    F.spectral (F.modulus Y) (U25.puncturedCell k W j) =
      F.spectral Y (U25.puncturedCell k W j) +
      F.spectral Y (Neg.neg ⁻¹' U25.puncturedCell k W j) := by
  have hm := U25.puncturedCell_measurable k W j
  have pos {t : ℝ} (ht : t ∈ U25.puncturedCell k W j) : 0 < t :=
    (U25.puncturedCell_subset _ _ _ ht).1
  have dis : Disjoint (U25.puncturedCell k W j) (Neg.neg ⁻¹' U25.puncturedCell k W j) :=
    Set.disjoint_left.mpr fun _ h g => (not_lt.mpr (neg_nonpos.mpr (pos h).le)) (pos g)
  rw [modulus_preimage F hy hm (reflect_cell F hy k W j),
    ← spectral_union F hy hm (hm.preimage measurable_neg) dis]
  congr 1
  ext t
  change |t| ∈ U25.puncturedCell k W j ↔ t ∈ U25.puncturedCell k W j ∨ -t ∈ U25.puncturedCell k W j
  rcases le_total 0 t with ht|ht
  · rw [abs_of_nonneg ht,or_iff_left (fun h => (not_lt.mpr (neg_nonpos.mpr ht)) (pos h))]
  · rw [abs_of_nonpos ht,or_iff_right (fun h => (not_lt.mpr ht) (pos h))]

theorem signed_error (hy : star Y = Y) (k : ℕ) (W : Finset ℝ) (j : Fin (2^k))
    {x : ℝ} (hx : x ∈ Icc (U34.lo k j) (U34.hi k j)) :
    let a := F.spectral Y (U25.puncturedCell k W j)
    let b := F.spectral Y (Neg.neg ⁻¹' U25.puncturedCell k W j)
    ‖Y*(a+b) - x • (a-b)‖ ≤ width k := by
  let I := U25.puncturedCell k W j
  let N := Neg.neg ⁻¹' I
  have hm := U25.puncturedCell_measurable k W j
  have hn : MeasurableSet N := hm.preimage measurable_neg
  let f := fun (z : ℝ) (A : Set ℝ) (t : ℝ) => ((t : ℂ) + (z : ℂ)) * chi A t
  have aux (z : ℝ) {A : Set ℝ} (ha : MeasurableSet A) :
      F.borel.val Y (f z A) = Y * F.spectral Y A + z • F.spectral Y A := by
    have c : ValidBorel Y (fun _ => (z:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
    have d : ValidBorel Y (fun t => (t:ℂ) + z) :=
      ⟨(coord Y).1.add c.1, ‖Y‖+|z|,fun t ht => (norm_add_le _ _).trans (by simpa using ht)⟩
    unfold f
    rw [F.borel.prod hy d (valid Y ha),F.borel.sum hy (coord Y) c,F.borel.coord hy,
      F.borel.scalar hy,Complex.coe_smul,add_mul,smul_mul_assoc,one_mul]
    rfl
  have vf (z : ℝ) {A : Set ℝ} (ha : MeasurableSet A) : ValidBorel Y (f z A) := by
    refine ⟨((coord Y).1.add measurable_const).mul (valid Y ha).1, ‖Y‖+|z|,fun t ht => ?_⟩
    by_cases h : t ∈ A
    · simp only [f,chi,if_pos h,mul_one]
      exact (norm_add_le _ _).trans (by simpa using ht)
    · simp [f,chi,h,add_nonneg (norm_nonneg Y) (abs_nonneg z)]
  have close {t : ℝ} (ht : t ∈ I) : |t-x| ≤ width k := by
    have it : t ∈ Ioc (U34.lo k j) (U34.hi k j) := ht.1
    rw [width,← U34.cell_width,abs_le]
    constructor <;> linarith [it.1,it.2,hx.1,hx.2]
  have bound (t : ℝ) : ‖f (-x) I t + f x N t‖ ≤ width k := by
    by_cases ha : t ∈ I
    · have hb : t ∉ N := fun h => by
        have a := (U25.puncturedCell_subset k W j ha).1
        have b : 0 < -t := (U25.puncturedCell_subset k W j h).1
        linarith
      simpa [f,chi,ha,hb,← Complex.ofReal_add,sub_eq_add_neg] using close ha
    · by_cases hb : t ∈ N
      · have ht : -t ∈ I := hb
        have e := close ht
        rw [neg_sub_left,abs_neg] at e
        simpa [f,chi,ha,hb,← Complex.ofReal_add,add_comm] using e
      · simpa [f,chi,ha,hb] using (width_pos k).le
  have val : ValidBorel Y (fun t => f (-x) I t + f x N t) :=
    ⟨(vf (-x) hm).1.add (vf x hn).1,_,fun t _ => bound t⟩
  have le := F.borel.bound hy val (fun t _ => bound t)
  rw [F.borel.sum hy (vf (-x) hm) (vf x hn),aux _ hm,aux _ hn,neg_smul] at le
  dsimp only
  rw [mul_add,smul_sub]
  convert le using 2
  unfold N I
  abel
end Spectral


section Roots
variable (F : II1 M) {a b Y e V : M}

omit [WStarAlgebra M] in
private theorem sqrt_valid (x : M) : ValidBorel x (fun t => (Real.sqrt t : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable, Real.sqrt ‖x‖,
    fun t ht => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt ((le_abs_self t).trans ht)

include F
private theorem sqrt_move (ha : Library.Pos a) (hb : Library.Pos b) (h : a*V = V*b) :
    CFC.sqrt a * V = V * CFC.sqrt b := by
  have sa {z : M} (hz : Library.Pos z) : star z = z := by
    obtain ⟨x,rfl⟩ := hz
    rw [star_mul,star_star]
  rw [U12.sqrt_fc F ha,U12.sqrt_fc F hb]
  exact F.borel.intertwine (sa ha) (sa hb) h (sqrt_valid _) (sqrt_valid _)

/-- 两个坐标分别交织平方根，无需逆元。 -/
theorem align_G (ha : Piece a e) (hb : Piece b e) (w : EquivBy b a V)
    (ca : a*Y = Y*a) (cb : b*Y = Y*b)
    (he : Library.Pos (e-Y*Y))
    (hp : Library.Pos (a-comp a Y*comp a Y))
    (hn : Library.Pos (a-(V*comp b (-Y)*star V)*(V*comp b (-Y)*star V))) :
    CFC.sqrt (e-Y*Y)*(a+b) =
      U33.G_cell (U34.v_cell a V) a (comp a Y) (V*comp b (-Y)*star V) := by
  have ca' : comp a Y = Y*a := by rw [comp,ca,mul_assoc,ha.proj.sq]
  have cb' : comp b (-Y) = -(Y*b) := by
    rw [comp,mul_neg,neg_mul,cb,mul_assoc,hb.proj.sq]
  have bv : b*star V = star V := by
    simpa only [star_mul,hb.proj.sa] using congrArg star w.onSrc
  have va : star V*a = star V := by
    simpa only [star_mul,ha.proj.sa] using congrArg star w.onDst
  have h₁ : (e-Y*Y)*a = a*(a-comp a Y*comp a Y) := by
    rw [sub_mul,ha.left,mul_sub,ha.proj.sq,ca',← mul_assoc a,← mul_assoc a,ca,
      mul_assoc Y a a,ha.proj.sq,← mul_assoc,mul_assoc Y a,ca,mul_assoc Y (Y*a),mul_assoc Y a,ha.proj.sq,mul_assoc]
  have h₂ : Y*star V = -(star V*(V*comp b (-Y)*star V)) := by
    rw [← mul_assoc,← mul_assoc,w.initial,cb',mul_neg,neg_mul,neg_neg,← mul_assoc,
      cb,mul_assoc Y b b,hb.proj.sq,mul_assoc,bv]
  have h₃ : (e-Y*Y)*star V =
      star V*(a-(V*comp b (-Y)*star V)*(V*comp b (-Y)*star V)) := by
    have ev : e*star V = star V := by rw [← bv,← mul_assoc,hb.left]
    rw [sub_mul,ev,mul_sub,va,mul_assoc,h₂,mul_neg,← mul_assoc,h₂,neg_mul,neg_neg,mul_assoc]
  have g := sqrt_move (F := F) he hp h₁
  have f := sqrt_move (F := F) he hn h₃
  rw [U33.G_eq,mul_add]
  change _ = a * CFC.sqrt _ * star a + star V * CFC.sqrt _ * star (star V)
  rw [← g,← f,ha.proj.sa,star_star,mul_assoc,ha.proj.sq,mul_assoc,w.initial]
end Roots

variable (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
  (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ)
local notation "E" => U11.half F p u cols v
local notation "Y₀" => U34.Yv F X p u cols v
local notation "A" => U34.posProj F X p u cols k W v
local notation "B" => U34.negProj F X p u cols k W v
local notation "P₀" => U34.posAmp F X p u cols k W v
local notation "Z" => U34.Q₀ F X p u cols k W v

def Qj (j : Fin (2^k)) := A j + B j
def Jj (j : Fin (2^k)) := A j - B j
def Q := ∑ j, Qj F X p u cols k W v j
def Pwin (s : Finset (Fin (2^k))) := ∑ j ∈ s, Qj F X p u cols k W v j

structure CellGraphInput where
  V : Fin (2^k) → M
  sgn : Fin (2^k) → Bool
  equiv : ∀ j, EquivBy (B j) (A j) (V j)

variable {F X p u cols k W v}
local notation "q" => Qj F X p u cols k W v
local notation "J" => Jj F X p u cols k W v
local notation "Q₀" => Q F X p u cols k W v
local notation "Pw" => Pwin F X p u cols k W v

namespace CellGraphInput
variable (c : CellGraphInput F X p u cols k W v)

def eps (j : Fin (2^k)) : ℝ := if c.sgn j then 1 else -1
def frame (j : Fin (2^k)) := U34.v_cell (A j) (c.V j)
def neg (j : Fin (2^k)) := Z j (c.V j)
def Rj (j : Fin (2^k)) := U33.R F (c.frame j) (P₀ j) (c.neg j) (c.eps j)
def Lj (j : Fin (2^k)) := U33.L F (c.frame j) (P₀ j) (c.neg j) (c.eps j)
def loss (j : Fin (2^k)) := U34.ρ F X p u cols k W v j (c.V j)
def R := ∑ j, c.Rj j
def L := ∑ j, c.Lj j
def Rwin (s : Finset (Fin (2^k))) := ∑ j ∈ s, c.Rj j

structure Cell (j : Fin (2^k)) : Prop where
  graph : U33.Conclusion F (A j) (c.frame j) (P₀ j) (c.neg j)
    (U34.lo k j) (U34.hi k j) (c.eps j)
  band : U33.Band F (A j) (c.neg j) (U34.lo k j) (U34.hi k j)
  moment : F.tr (P₀ j) = F.tr (c.neg j)
  diff : ‖P₀ j - c.neg j‖ ≤ width k
  right : Piece (c.Rj j) (q j)
  left : Piece (c.Lj j) (q j)
  split : c.Rj j + c.Lj j = q j
  half : F.tr (c.Rj j) = F.tr (q j)/2 ∧ F.tr (c.Lj j) = F.tr (q j)/2
  zero : comp (c.Lj j) Y₀ = 0
  trace : F.tr (comp (c.Rj j) Y₀) = 0
  norm : ‖comp (c.Rj j) Y₀‖ ≤ width k
  rank : F.rk (comp (c.Rj j) Y₀) ≤ c.loss j
  align : CFC.sqrt (E - Y₀*Y₀)*q j = U33.G_cell (c.frame j) (A j) (P₀ j) (c.neg j)
  rankG : F.rk (c.Rj j*CFC.sqrt (E - Y₀*Y₀)*c.Lj j) ≤
    F.rk (U33.G (A j) (P₀ j) - U33.G (A j) (c.neg j))

end CellGraphInput

variable {J₀ U : M} {flag : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)
  (hv : U11.SignFun v) (hex : U25.LayerExact F X p u cols k W v)

include hX h hv in
theorem y_data : InCorner E Y₀ ∧ star Y₀ = Y₀ ∧ ‖Y₀‖ ≤ 1 ∧ Library.Pos (E-Y₀*Y₀) := by
  have he : Projection E := (h.atSign hv).proj
  obtain ⟨sa,sqX,_⟩ := hX 2
  refine ⟨(U05.corner_iff he).mpr ⟨_,rfl⟩,?_,?_,?_⟩
  · rw [U34.Yv,comp,star_mul,star_mul,he.sa,sa,mul_assoc]
  · have nx := CStarRing.norm_star_mul_self (x := X 2)
    rw [sa,sqX] at nx
    have one := proj_norm (show Projection (1:M) from ⟨one_mul _,star_one _⟩)
    exact (mul_right _ (proj_norm he)).trans
      ((mul_left (proj_norm he) _).trans (by nlinarith))
  · exact ⟨star (E*X 2*(1-E)),by rw [star_star]; exact (U12.blockEquations he sa sqX).1.symm⟩

include hX h hv in
theorem cuts (j : Fin (2^k)) :
    A j = F.spectral Y₀ (U25.puncturedCell k W j) ∧
    B j = F.spectral Y₀ (Neg.neg ⁻¹' U25.puncturedCell k W j) ∧
    q j = F.spectral (F.modulus Y₀) (U25.puncturedCell k W j) ∧
    B j*Y₀ = Y₀*B j := by
  have he : Projection E := (h.atSign hv).proj
  obtain ⟨hc,hy,_⟩ := y_data hX h hv
  have hm := U25.puncturedCell_measurable k W j
  have hn := hm.preimage (measurable_neg : Measurable (Neg.neg : ℝ → ℝ))
  have hz : 0 ∉ U25.puncturedCell k W j := fun ht =>
    lt_irrefl _ (U25.puncturedCell_subset _ _ _ ht).1
  have eq : A j = F.spectral Y₀ (U25.puncturedCell k W j) :=
    (F.fc_corner_zero he hc hy (valid _ hm) (by simp [chi,hz])).symm
  have eq' : B j = F.spectral Y₀ (Neg.neg ⁻¹' U25.puncturedCell k W j) :=
    (F.fc_corner_zero he hc hy (valid _ hn) (by simp [chi,hz])).symm
  exact ⟨eq,eq',by rw [Qj,eq,eq',modulus_cell F hy],
    by rw [eq']; exact F.fc_commute hy rfl (valid _ hn)⟩


include hX h hv in
theorem window_cut (s : Finset (Fin (2^k))) :
    Pw s = F.fcCorner E (F.modulus Y₀) (chi (region k W s)) := by
  have he : Projection E := (h.atSign hv).proj
  have e : Pw s = F.spectral (F.modulus Y₀) (region k W s) := by
    rw [← cut_sum F (Y := F.modulus Y₀) (F.pol Y₀).sa]
    exact Finset.sum_congr rfl fun i _ => (cuts hX h hv i).2.2.1
  change Pw s = comp E (F.spectral _ _)
  rw [← e, Pwin,comp,Finset.mul_sum,Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i _ => ?_).symm
  have ca : InCorner E (A i) := U05.fcCorner_mem F he _ _
  have cb : InCorner E (B i) := U05.fcCorner_mem F he _ _
  rw [Qj,mul_add,ca.1,cb.1,add_mul,ca.2,cb.2]

include hX h hv hex in
theorem cell_graph (c : CellGraphInput F X p u cols k W v) (i : Fin (2^k)) : c.Cell i := by
  have d := U34.cell_data i hX h hv hex
  have ha := d.posPiece.proj
  have hb := d.negPiece.proj
  obtain ⟨hl,hu,h1⟩ := U34.endpoints k i
  obtain ⟨hn,hntr⟩ := U34.transport ha hb (c.equiv i) d.negBand
  have hn' : U33.Band F (A i) (c.neg i) (U34.lo k i) (U34.hi k i) := hn
  have tr : F.tr (P₀ i) = F.tr (c.neg i) := d.moment.trans hntr.symm
  obtain ⟨fr,eq,ey⟩ := U34.frame ha hb d.orth d.reduce (c.equiv i)
  have eps : c.eps i = 1 ∨ c.eps i = -1 := by unfold CellGraphInput.eps; split <;> simp
  have g := (U33.result fr hl hu d.posBand hn').2 (c.eps i) eps
  change U33.Q_cell (c.frame i) = q i at eq
  change U33.Y_cell (c.frame i) (P₀ i) (c.neg i) = comp (q i) Y₀ at ey
  have right : Piece (c.Rj i) (q i) := eq ▸ g.right
  have left : Piece (c.Lj i) (q i) := eq ▸ g.left
  have aux {z : M} (hz : Piece z (q i)) :
      z * U33.Y_cell (c.frame i) (P₀ i) (c.neg i) * z = comp z Y₀ := by
    rw [ey,comp,← mul_assoc,← mul_assoc,hz.right,mul_assoc,hz.left]
    rfl
  have align : CFC.sqrt (E-Y₀*Y₀)*q i = U33.G_cell (c.frame i) (A i) (P₀ i) (c.neg i) :=
    align_G (F := F) d.posPiece d.negPiece (c.equiv i) d.reduce (cuts hX h hv i).2.2.2
      (y_data hX h hv).2.2.2 (d.posBand.cosine ha hl h1).1 (hn'.cosine ha hl h1).1
  refine ⟨g,hn',tr,?_,right,left,?_,?_,?_,?_,?_,?_,align,?_⟩
  · rw [width,← U34.cell_width k i]
    exact (U34.width_bounds ha hu d.posBand hn').2.2
  · exact g.total.trans eq
  · rw [← eq]; exact g.half
  · rw [← aux left]; exact g.zero
  · rw [← aux right]; exact (g.traceZero tr).1
  · rw [← aux right,width,← U34.cell_width k i]; exact g.normY
  · rw [← aux right]; exact g.rankY
  · have z : c.Rj i*CFC.sqrt (E-Y₀*Y₀)*c.Lj i =
        c.Rj i*U33.G_cell (c.frame i) (A i) (P₀ i) (c.neg i)*c.Lj i := by
      rw [← align,← mul_assoc,mul_assoc _ (q i),left.left]
    rw [z]
    exact g.rankG h1

include hX h hv hex in
theorem blocks (c : CellGraphInput F X p u cols k W v) :
    Blocks F Y₀ q c.Rj c.Lj J c.loss (width k) := by
  have D := fun i => U34.cell_data i hX h hv hex
  have C := cell_graph hX h hv hex c
  obtain ⟨_,hy,hn,_⟩ := y_data hX h hv
  refine ⟨hy,hn,fun i => merge_proj (D i).posPiece.proj (D i).negPiece.proj (D i).orth,
    ?_,?_,fun i => (C i).right,fun i => (C i).left,fun i => (C i).split,
    fun i => (C i).half.1,fun i => (C i).zero,fun i => (C i).trace,fun i => (C i).norm,
    fun i => (C i).rank,?_⟩
  · intro i j ne
    have sm : star (F.modulus Y₀) = F.modulus Y₀ := (F.pol Y₀).sa
    rw [(cuts hX h hv i).2.2.1,(cuts hX h hv j).2.2.1,← cut_inter F sm
      (U25.puncturedCell_measurable _ _ _) (U25.puncturedCell_measurable _ _ _),
      (U25.puncturedCell_disjoint k W ne).inter_eq,spectral_empty F sm]
  · intro i
    rw [Qj,add_mul,mul_add,(D i).reduce,(cuts hX h hv i).2.2.2]
  · intro i
    have ha := (D i).posPiece.proj
    have hb := (D i).negPiece.proj
    rw [Jj,Qj,star_sub,ha.sa,hb.sa,sub_mul,mul_sub,mul_sub,ha.sq,hb.sq,(D i).orth,
      reverse_zero ha hb (D i).orth,sub_zero,_root_.zero_sub,sub_neg_eq_add]

include hX h hv in
theorem cell_error (i : Fin (2^k)) {x : ℝ} (hx : x ∈ Icc (U34.lo k i) (U34.hi k i)) :
    ‖Y₀*q i - x • J i‖ ≤ width k := by
  obtain ⟨a,b,_⟩ := cuts hX h hv i
  rw [Qj,Jj,a,b]
  exact signed_error F (y_data hX h hv).2.1 k W i hx

theorem unit_label {i : Fin (2^k)} {x : ℝ} (hx : x ∈ Icc (U34.lo k i) (U34.hi k i)) :
    x ∈ Icc (0:ℝ) 1 :=
  ⟨(U34.endpoints k i).1.trans hx.1,hx.2.trans (U34.endpoints k i).2.2⟩


/-- 单层的两排、任意标签及任意整格子窗。 -/
structure Assembly (c : CellGraphInput F X p u cols k W v) : Prop where
  cell : ∀ i, c.Cell i
  block : Blocks F Y₀ q c.Rj c.Lj J c.loss (width k)
  cut : Q₀ = F.fcCorner E (F.modulus Y₀) (chi (Icc 0 1 \ (W : Set ℝ)))
  complement : Q₀ = E - F.fcCorner E (F.modulus Y₀) (chi W)
  rows : Rows F Y₀ Q₀ c.R c.L (width k) (∑ i, c.loss i)
  label : ∀ i, ∀ x ∈ Icc (U34.lo k i) (U34.hi k i),
    ‖S c.R c.L Y₀*c.Rj i - (x^2) • c.Rj i‖ ≤ 2*width k+(width k)^2 ∧
    ‖T c.R c.L Y₀*c.Rj i - x • (J i*c.Rj i)‖ ≤ 2*width k
  window : ∀ s, Window F Y₀ Q₀ c.R c.L (Pw s) (c.Rwin s)
  bound : ∀ s, ∀ d ∈ Icc (0:ℝ) 1, ∀ η : ℝ, 0 ≤ η →
    (∀ i ∈ s, |cellLabel k i - d| ≤ η) →
    ‖(S c.R c.L Y₀ - (d^2) • c.R)*c.Rwin s‖ ≤ 2*width k+(width k)^2+2*η

include hX h hv hex in
theorem assemble (hW : 0 ∈ W) (c : CellGraphInput F X p u cols k W v) : Assembly c := by
  have b := blocks hX h hv hex c
  have hw := (width_pos k).le
  have eq : Q₀ = F.fcCorner E (F.modulus Y₀) (chi (Icc 0 1 \ (W : Set ℝ))) := by
    rw [← region_all k hW]
    exact window_cut hX h hv _
  refine ⟨cell_graph hX h hv hex c,b,eq,eq.trans (complement_cut F b.norm (h.atSign hv).proj W),
    b.rows hw,fun i _ hx => b.label hw i (unit_label hx) (cell_error hX h hv i hx),
    b.window hw,?_⟩
  exact fun s _ hd _ hη hs => b.window_bound hw s (cellLabel k)
    (fun i => unit_label (label_mem k i)) (fun i => cell_error hX h hv i (label_mem k i)) hd hη hs


/-! ### 整格谱窗。帽函数先放在内球上。 -/
open scoped Classical in
def winCells (k : ℕ) (O : Set ℝ) : Finset (Fin (2^k)) :=
  Finset.univ.filter (fun i => cellLabel k i ∈ O)

theorem mem_win {O : Set ℝ} {i : Fin (2^k)} :
    i ∈ winCells k O ↔ cellLabel k i ∈ O := by simp [winCells]

def P_win (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ) (O : Set ℝ) :=
  Pwin F X p u cols k W v (winCells k O)

def CellGraphInput.R_win (c : CellGraphInput F X p u cols k W v) (O : Set ℝ) :=
  c.Rwin (winCells k O)

theorem label_dist {j : Fin (2^k)} {t : ℝ} (ht : t ∈ U25.puncturedCell k W j) :
    dist (cellLabel k j) t ≤ width k := by
  have h : t ∈ Ioc (U34.lo k j) (U34.hi k j) := ht.1
  have l := label_mem k j
  rw [Real.dist_eq,width,← U34.cell_width k j,abs_le]
  constructor <;> linarith [l.1,l.2,h.1,h.2]

theorem hat_region {O : Set ℝ} {χ : ℝ → ℝ} {d r : ℝ}
    (inside : O ⊆ Ioo 0 1 \ (W : Set ℝ)) (ball : Metric.ball d r ⊆ O)
    (hat : U30.Hat (Metric.ball d (r/2)) χ) (fine : width k < r/2) :
    Function.support χ ⊆ region k W (winCells k O) := by
  intro t ht
  have near := Metric.mem_ball.mp (hat.2.2 ht)
  have hh := inside (ball (Metric.mem_ball.mpr (show dist t d < r by linarith [dist_nonneg (x:=t) (y:=d)])))
  have mem : t ∈ ⋃ j, U25.puncturedCell k W j := by
    rw [U25.iUnion_puncturedCell]
    exact ⟨⟨hh.1.1,hh.1.2.le⟩,hh.2⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp mem
  exact mem_iUnion₂.mpr ⟨j,mem_win.mpr (ball (Metric.mem_ball.mpr
    ((dist_triangle _ t _).trans_lt (by linarith [label_dist hj])))),hj⟩

omit [WStarAlgebra M] in
private theorem valid_hat (x : M) {O : Set ℝ} {χ : ℝ → ℝ} (hat : U30.Hat O χ) :
    ValidBorel x (fun t => (χ t : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp hat.1.measurable,1,fun t _ => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hat.2.1 t).1]
  exact (hat.2.1 t).2

theorem trace_hat_le {e z : M} (he : Projection e) (hz : star z = z)
    {O D : Set ℝ} {χ : ℝ → ℝ} (hat : U30.Hat O χ) (hd : MeasurableSet D)
    (sub : Function.support χ ⊆ D) :
    F.tr (F.fcCorner e z (fun t => (χ t : ℂ))) ≤ F.tr (F.fcCorner e z (chi D)) := by
  let f : ℝ → ℂ := fun t => χ t
  let g : ℝ → ℂ := fun t => chi D t - f t
  have vf : ValidBorel z f := valid_hat _ hat
  have vg : ValidBorel z g := by
    obtain ⟨a,ha⟩ := (valid z hd).2
    obtain ⟨b,hb⟩ := vf.2
    exact ⟨(valid z hd).1.sub vf.1,a+b,fun t ht =>
      (norm_sub_le _ _).trans (add_le_add (ha t ht) (hb t ht))⟩
  have pos : Library.Pos (F.fc z g) := by
    apply F.borel.pos hz vg
    intro t _
    by_cases h : t ∈ D
    · simp [g,f,chi,h,sub_nonneg.mpr (hat.2.1 t).2]
    · have eq : χ t = 0 := by by_contra ne; exact h (sub ne)
      simp [g,f,chi,h,eq]
  have eq : F.fc z (chi D) = F.fc z g + F.fc z f := by
    unfold II1.fc
    rw [← F.borel.sum hz vg vf]
    simp [g]
  obtain ⟨a,ha⟩ := pos
  change F.tr (e * F.fc z f * e) ≤ F.tr (e * F.fc z (chi D) * e)
  rw [eq,ha,mul_add,add_mul,map_add,le_add_iff_nonneg_left]
  simpa only [II1.n2sq,star_mul,he.sa,mul_assoc] using F.n2sq_nonneg (a*e)

include hX h hv in
theorem hat_comparison {O : Set ℝ} {χ : ℝ → ℝ} {d r : ℝ}
    (inside : O ⊆ Ioo 0 1 \ (W : Set ℝ)) (ball : Metric.ball d r ⊆ O)
    (hat : U30.Hat (Metric.ball d (r/2)) χ) (fine : width k < r/2) :
    U30.nuSign F X p u cols v χ ≤ 2 * F.tr (P_win F X p u cols k W v O) := by
  rw [P_win,window_cut hX h hv,U30.nuSign_fcCorner hX h hv hat.1.continuousOn (valid_hat _ hat)]
  exact mul_le_mul_of_nonneg_left
    (trace_hat_le (F := F) (h.atSign hv).proj (z := F.modulus Y₀) (F.pol Y₀).sa hat
      (region_meas _ _ _) (hat_region inside ball hat fine)) (by norm_num)

variable {ν : (ℝ → ℝ) → ℝ} {vs : ℕ → ℝ → ℝ}
  (hs : ∀ n, U11.SignFun (vs n) ∧ U25.LayerExact F X p u cols n W (vs n))
  (conv : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    Tendsto (fun n => U30.nuSign F X p u cols (vs n) f) atTop (𝓝 (ν f)))

include hX h hs in
theorem hat_mass {O : Set ℝ} {χ : ℝ → ℝ} {d r : ℝ}
    (inside : O ⊆ Ioo 0 1 \ (W : Set ℝ)) (ball : Metric.ball d r ⊆ O) (hr : 0 < r)
    (hat : U30.Hat (Metric.ball d (r/2)) χ) (hχ : 0 < ν χ)
    (lim : Tendsto (fun n => U30.nuSign F X p u cols (vs n) χ) atTop (𝓝 (ν χ))) :
    ∀ᶠ n in atTop, ν χ/2 < 2 * F.tr (P_win F X p u cols n W (vs n) O) ∧
      ∀ c : CellGraphInput F X p u cols n W (vs n), ν χ/4 < 2 * F.tr (c.R_win O) := by
  filter_upwards [width_zero.eventually (gt_mem_nhds (half_pos hr)),
    lim.eventually_const_lt (half_lt_self hχ)] with n fine low
  have t := low.trans_le (hat_comparison hX h (hs n).1 inside ball hat fine)
  refine ⟨t,fun c => ?_⟩
  have eq : F.tr (c.R_win O) = F.tr (P_win F X p u cols n W (vs n) O)/2 :=
    (blocks hX h (hs n).1 (hs n).2 c).half_sum (winCells n O)
  rw [eq]
  linarith


variable {m : ℕ} {d : Fin m → ℝ} {η : ℝ} {O : Fin m → Set ℝ} {a : ℝ}

/-- 闭包仍避开全部例外值，开窗先于层号选定。 -/
structure Fixed (W : Finset ℝ) (d : Fin m → ℝ) (η : ℝ) (O : Fin m → Set ℝ) : Prop where
  opened : ∀ i, IsOpen (O i)
  center : ∀ i, d i ∈ O i
  near : ∀ i, O i ⊆ Metric.ball (d i) η ∩ Ioo 0 1
  avoid : ∀ i, closure (O i) ⊆ Ioo 0 1 \ (W : Set ℝ)
  disjoint : Pairwise fun i j => Disjoint (O i) (O j)

def Interior (ν : (ℝ → ℝ) → ℝ) (W : Finset ℝ) (d : Fin m → ℝ) :=
  ∀ i, d i ∈ U30.supportSet ν ∧ 0 < d i ∧ d i < 1 ∧ d i ∉ W

theorem fixed_windows (inj : Function.Injective d) (hd : Interior ν W d) (hη : 0 < η) :
    ∃ O, Fixed W d η O := by
  let D := fun i => (Metric.ball (d i) η ∩ (Ioo 0 1 \ (W : Set ℝ))) ∩
    ⋂ j, ⋂ (_ : i ≠ j), {t : ℝ | dist t (d i) < dist t (d j)}
  have op (i) : IsOpen (D i) := by
    refine (Metric.isOpen_ball.inter (isOpen_Ioo.sdiff W.finite_toSet.isClosed)).inter ?_
    exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_id.dist continuous_const) (continuous_id.dist continuous_const)
  have mem (i) : d i ∈ D i := by
    obtain ⟨_,h0,h1,out⟩ := hd i
    refine ⟨⟨Metric.mem_ball_self hη,⟨h0,h1⟩,out⟩,mem_iInter₂.mpr fun j ne => ?_⟩
    exact show dist (d i) (d i) < dist (d i) (d j) by
      rw [dist_self]; exact dist_pos.mpr (inj.ne ne)
  choose r hr sub using fun i => Metric.isOpen_iff.mp (op i) (d i) (mem i)
  let O := fun i => Metric.ball (d i) (r i/2)
  have hc (i) : closure (O i) ⊆ D i :=
    Metric.closure_ball_subset_closedBall.trans
      ((Metric.closedBall_subset_ball (half_lt_self (hr i))).trans (sub i))
  have ho (i) : O i ⊆ D i := subset_closure.trans (hc i)
  refine ⟨O,fun _ => Metric.isOpen_ball,fun i => Metric.mem_ball_self (half_pos (hr i)),
    fun i _ ht => ⟨(ho i ht).1.1,(ho i ht).1.2.1⟩,fun i _ ht => (hc i ht).1.2,?_⟩
  intro i j ne
  refine Set.disjoint_left.mpr fun t hi hj => ?_
  have lt : dist t (d i) < dist t (d j) := mem_iInter₂.mp (ho i hi).2 j ne
  exact lt.asymm (mem_iInter₂.mp (ho j hj).2 i ne.symm)

structure Usable (c : CellGraphInput F X p u cols k W v) (d : Fin m → ℝ)
    (η a : ℝ) (O : Fin m → Set ℝ) : Prop where
  orth : Pairwise fun i j => c.R_win (O i) * c.R_win (O j) = 0
  window : ∀ i, Window F Y₀ Q₀ c.R c.L (P_win F X p u cols k W v (O i)) (c.R_win (O i))
  mass : ∀ i, a < 2 * F.tr (c.R_win (O i))
  estimate : ∀ i, ‖(S c.R c.L Y₀ - (d i ^ 2) • c.R)*c.R_win (O i)‖ ≤
    2 * (2:ℝ)^(-(k:ℤ)) + (2:ℝ)^(-(2 * (k:ℤ))) + 2*η

theorem Assembly.usable {c : CellGraphInput F X p u cols k W v} (ac : Assembly c)
    (fix : Fixed W d η O) (mass : ∀ i, a < 2 * F.tr (c.R_win (O i))) : Usable c d η a O := by
  refine ⟨?_,fun i => ac.window (winCells k (O i)),mass,?_⟩
  · intro i j ne
    unfold CellGraphInput.R_win CellGraphInput.Rwin
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun t ht => Finset.sum_eq_zero fun u' hu => ac.block.orthR ?_
    rintro rfl
    exact Set.disjoint_left.mp (fix.disjoint ne) (mem_win.mp ht) (mem_win.mp hu)
  · intro i
    obtain ⟨hn,hi⟩ := fix.near i (fix.center i)
    have hη := dist_nonneg.trans_lt (Metric.mem_ball.mp hn)
    have pow : (2:ℝ)^(-(2 * (k:ℤ))) = (width k)^2 := by
      rw [width,two_mul,neg_add,zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),sq]
    rw [pow]
    refine ac.bound (winCells k (O i)) (d i) ⟨hi.1.le,hi.2.le⟩ η hη.le fun t ht => ?_
    rw [← Real.dist_eq]
    exact (Metric.mem_ball.mp (fix.near i (mem_win.mp ht)).1).le

include hX h hs conv in
/-- 一切预先固定的有限族开窗均可用。空指标族也有正下界。 -/
theorem fixed_mass (hd : Interior ν W d) (fix : Fixed W d η O) :
    ∃ a > (0:ℝ), ∀ᶠ n in atTop, ∀ c : CellGraphInput F X p u cols n W (vs n),
      ∀ i, a < 2 * F.tr (c.R_win (O i)) := by
  have each (i : Fin m) : ∃ b > (0:ℝ), ∀ᶠ n in atTop,
      ∀ c : CellGraphInput F X p u cols n W (vs n), b < 2 * F.tr (c.R_win (O i)) := by
    obtain ⟨r,hr,hb⟩ := Metric.isOpen_iff.mp (fix.opened i) _ (fix.center i)
    obtain ⟨χ,hat,hχ⟩ := (hd i).1.2 _ Metric.isOpen_ball (Metric.mem_ball_self (half_pos hr))
    exact ⟨ν χ/4,by positivity,(hat_mass hX h hs (subset_closure.trans (fix.avoid i))
      hb hr hat hχ (conv χ hat.1.continuousOn)).mono fun _ h' => h'.2⟩
  choose b hb hlim using each
  have small : ∀ᶠ x in 𝓝[>] (0:ℝ), ∀ i, x < b i :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (hb i))
  obtain ⟨a,ha,lo⟩ := (eventually_mem_nhdsWithin.and small).exists
  refine ⟨a,ha,?_⟩
  filter_upwards [eventually_all.mpr hlim] with n hn c i
  exact (lo i).trans (hn i c)

include hX h hs conv in
theorem usable_windows (hW : 0 ∈ W) (inj : Function.Injective d) (hd : Interior ν W d)
    (hη : 0 < η) :
    ∃ O, Fixed W d η O ∧ ∃ a > (0:ℝ), ∀ᶠ n in atTop,
      ∀ c : CellGraphInput F X p u cols n W (vs n), Usable c d η a O := by
  obtain ⟨O,fix⟩ := fixed_windows inj hd hη
  obtain ⟨a,ha,mass⟩ := fixed_mass hX h hs conv hd fix
  refine ⟨O,fix,a,ha,?_⟩
  filter_upwards [mass] with n hm c
  exact (assemble hX h (hs n).1 (hs n).2 hW c).usable fix (hm c)


/-! ### 实际序列和统一入口 -/

/-- 角内幂，零次幂为该行的单位。 -/
def rowPow (r z : M) (n : ℕ) := r*z^n

omit [WStarAlgebra M] in
@[simp] theorem rowPow_zero (r z : M) : rowPow r z 0 = r := by simp [rowPow]

omit [WStarAlgebra M] in
theorem rowPow_succ {r z : M} (hz : InCorner r z) (n : ℕ) :
    rowPow r z (n+1) = z^(n+1) := by rw [rowPow,pow_succ',← mul_assoc,hz.1]

def CellGraphInput.error (c : CellGraphInput F X p u cols k W v) := H c.R Y₀

structure Vanishing (C : ∀ n, CellGraphInput F X p u cols n W (vs n)) : Prop where
  trace : ∀ n, F.tr (C n).error = 0
  norm : Tendsto (fun n => ‖(C n).error‖) atTop (𝓝 0)
  rank : Tendsto (fun n => 2 * F.rk (C n).error) atTop (𝓝 0)

/-- 对五块的任意识别与取向，只须再给差秩和的收敛。 -/
theorem vanishing {C : ∀ n, CellGraphInput F X p u cols n W (vs n)}
    (ac : ∀ n, Assembly (C n))
    (lim : Tendsto (fun n => ∑ j, (C n).loss j) atTop (𝓝 0)) : Vanishing C := by
  refine ⟨fun n => (ac n).rows.trace,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds width_zero
      (fun n => norm_nonneg _) (fun n => (ac n).rows.norm)
  · have hi : Tendsto (fun n => 2 * ∑ j, (C n).loss j) atTop (𝓝 0) := by
      simpa only [mul_zero] using lim.const_mul 2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
      (fun n => mul_nonneg (by norm_num) (F.rk_nonneg _)) (fun n => (ac n).rows.rank)

def AllWindows (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (W : Finset ℝ) (vs : ℕ → ℝ → ℝ) (ν : (ℝ → ℝ) → ℝ) : Prop :=
  ∀ {m : ℕ} {d : Fin m → ℝ} {η : ℝ}, Function.Injective d → Interior ν W d → 0 < η →
    ∃ O, Fixed W d η O ∧ ∃ a > (0:ℝ), ∀ᶠ n in atTop,
      ∀ c : CellGraphInput F X p u cols n W (vs n), Usable c d η a O

structure Complete (ν : (ℝ → ℝ) → ℝ)
    (C : ∀ n, CellGraphInput F X p u cols n W (vs n)) : Prop where
  exactLayer : ∀ n, U11.SignFun (vs n) ∧ U25.LayerExact F X p u cols n W (vs n)
  readings : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
    Tendsto (fun n => U30.nuSign F X p u cols (vs n) f) atTop (𝓝 (ν f))
  matching : ∀ n, U34.LayerMatch F X p u cols n W (vs n) (U34.cellTol n) (C n).V
  positive : ∀ n i, (C n).eps i = 1
  assembly : ∀ n, Assembly (C n)
  loss : Tendsto (fun n => ∑ j, (C n).loss j) atTop (𝓝 0)
  errors : Vanishing C
  windows : AllWindows F X p u cols W vs ν

theorem Complete.windows_for {C : ∀ n, CellGraphInput F X p u cols n W (vs n)}
    (seq : Complete ν C) (inj : Function.Injective d) (hd : Interior ν W d) (hη : 0 < η) :
    ∃ O, Fixed W d η O ∧ ∃ a > (0:ℝ), ∀ᶠ n in atTop, Usable (C n) d η a O := by
  obtain ⟨O,fix,a,ha,ev⟩ := seq.windows inj hd hη
  exact ⟨O,fix,a,ha,ev.mono fun n hn => hn (C n)⟩

include hX h
theorem complete_sequence (hW : 0 ∈ W) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hν : U30.GridLimit F X p u cols φ ν) :
    ∃ (s : ℕ → ℝ → ℝ) (C : ∀ n, CellGraphInput F X p u cols n W (s n)), Complete ν C := by
  obtain ⟨s,ex,read⟩ := U32.exists_without_extra hX h hφ hν W
  obtain ⟨V,matchV,lim⟩ := U34.total_rank_tendsto_zero hX h s ex
  let C : ∀ n, CellGraphInput F X p u cols n W (s n) :=
    fun n => ⟨V n,fun _ => true,fun i => ((matchV n).cell i).equiv⟩
  have ac : ∀ n, Assembly (C n) := fun n => assemble hX h (ex n).1 (ex n).2 hW (C n)
  refine ⟨s,C,ex,read,matchV,fun n i => ?_,ac,lim,vanishing ac lim,?_⟩
  · simp [C,CellGraphInput.eps]
  · intro m' d' η' inj hd hη
    exact usable_windows hX h ex read hW inj hd hη

/-- U35。单层与固定窗可直接用于变取向，最后一项给出上册全正取向的同一列见证。 -/
theorem result (hW : 0 ∈ W) :
    (∀ k v, U11.SignFun v → U25.LayerExact F X p u cols k W v →
      ∀ c : CellGraphInput F X p u cols k W v, Assembly c) ∧
    (∀ (s : ℕ → ℝ → ℝ) (ν : (ℝ → ℝ) → ℝ),
      (∀ n, U11.SignFun (s n) ∧ U25.LayerExact F X p u cols n W (s n)) →
      (∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
        Tendsto (fun n => U30.nuSign F X p u cols (s n) f) atTop (𝓝 (ν f))) →
      AllWindows F X p u cols W s ν) ∧
    (∀ {φ : ℕ → ℕ} {ν : (ℝ → ℝ) → ℝ}, StrictMono φ → U30.GridLimit F X p u cols φ ν →
      ∃ (s : ℕ → ℝ → ℝ) (C : ∀ n, CellGraphInput F X p u cols n W (s n)), Complete ν C) := by
  refine ⟨fun _ _ hv' ex => assemble hX h hv' ex hW,?_,fun hφ hν =>
    complete_sequence hX h hW hφ hν⟩
  intro s ν' ex read m' d' η' inj hd hη
  exact usable_windows hX h ex read hW inj hd hη

end
end Compression.Work.U35

