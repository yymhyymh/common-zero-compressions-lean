import LowerFive.S3_TensorRank
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open MulOpposite
variable (T : TensorOpData F)

/-- Swapping the two tensor legs in the incidence estimate. -/
theorem rectCrossR {p q r a b : M} {j : T.A} (hq : Projection q) (hr : Projection r)
    (ha : Projection a) (hqr : NoMeet q r)
    (hjoin : ProjSup {rect T a p,rect T b q} j)
    {y : T.A} (hy : j*y=y) (hry : T.R (op r)*y=y) :
    T.L a*y=y := by
  have za : Projection (T.L a) := (leftLeg T).proj ha
  have zq : Projection (T.R (op q)) := (rightLeg T).proj hq
  have flip (s t : M) : (1-T.L s)*T.R (op t) = T.R (op t)*(1-T.L s) := by
    rw [sub_mul,one_mul,T.comm,mul_sub,mul_one]
  have hz := join_kill T.FA hjoin (x := (1-T.R (op q))*(1-T.L a)) (by
    rw [rect,mul_assoc,← mul_assoc (1-T.L _),sub_mul (1:T.A) (T.L a),one_mul,
      za.sq,sub_self,zero_mul,mul_zero]) (by
    rw [rect,T.comm,mul_assoc,← mul_assoc (1-T.L _),flip,← mul_assoc,← mul_assoc,
      sub_mul,one_mul,zq.sq,sub_self,zero_mul,zero_mul])
  have hzy := congrArg (fun v => v*y) hz
  simp only [mul_assoc,hy,zero_mul] at hzy
  rw [sub_mul,one_mul,sub_eq_zero] at hzy
  have he := (rightLeg T).disjoint hq hr hqr hzy.symm (by
    change T.R (op r)*((1-T.L a)*y) = _
    rw [← mul_assoc,← flip,mul_assoc,hry])
  rw [sub_mul,one_mul,sub_eq_zero] at he
  exact he.symm

section Dual
variable {S H : Fin 4 → M} (hs : ∀ i, Projection (S i)) (hh : ∀ i, Projection (H i))
  (ds : ∀ i j, i ≠ j → NoMeet (S i) (S j))
  (dh : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → NoTriple (H i) (H j) (H k))
include hs hh ds dh

theorem three_rectanglesR {z : T.A} (hz : Projection z)
    (upper : ∀ i, Piece (rect T (H i) (S i)) z)
    (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    F.tr (S i)*F.tr (H i)+F.tr (S j)*F.tr (H j)+F.tr (S k)*F.tr (H k) ≤ T.FA.tr z := by
  have h (l) := rectP T (hh l) (hs l)
  obtain ⟨u,hu,htu⟩ := join_add T.FA (h i) (h j) (by
    intro y yi yj
    exact (rightLeg T).disjoint (hs i) (hs j) (ds i j ij)
      (rectFix T (hh i) (hs i) yi.left).2 (rectFix T (hh j) (hs j) yj.left).2)
  have hu' := hu
  rw [Set.pair_comm] at hu'
  obtain ⟨w,hw,htw⟩ := join_add T.FA hu.proj (h k) (by
    intro y yu yk
    obtain ⟨hl,hr⟩ := rectFix T (hh k) (hs k) yk.left
    exact (leftLeg T).triple (hh i) (hh j) (hh k) (dh i j k ij ik jk)
      (rectCrossR T (hq := hs j) (hr := hs k) (hh i) (ds j k jk) hu yu.left hr)
      (rectCrossR T (hq := hs i) (hr := hs k) (hh j) (ds i k ik) hu' yu.left hr) hl)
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
  rw [htw,htu,rectTr T (hh i) (hs i),rectTr T (hh j) (hs j),rectTr T (hh k) (hs k)] at hb
  linarith only [hb]
end Dual

theorem rs_sum_upper (F : II1 M) (p : Fin 4 → M) (hp : ∀ i, Projection (p i)) (i) :
    Piece (p i) (F.rs (∑ j,p j)) := by
  let a := ∑ j,p j
  let y := 1-F.rs a
  have ay : a*y=0 := by rw [show y=1-F.rs a from rfl,mul_sub,mul_one,(F.rs_spec _).fix,sub_self]
  have s : ∑ j,F.tr (star (p j*y)*(p j*y))=0 := by
    rw [← map_sum]
    simp only [star_mul,(hp _).sa,mul_assoc,← mul_assoc (p _) (p _) y,(hp _).sq]
    rw [← Finset.mul_sum,← Finset.sum_mul,show (∑ j,p j)*y=0 from ay,mul_zero,map_zero]
  have t := Finset.single_le_sum (f := fun j => F.tr (star (p j*y)*(p j*y)))
    (fun j _ => F.positive _) (Finset.mem_univ i)
  rw [s] at t
  have u : p i*y=0 := F.faithful _ (le_antisymm t (F.positive _))
  unfold y at u
  rw [mul_sub,mul_one,sub_eq_zero] at u
  exact subOfFix (hp i) (F.rs_spec a).proj
    (by simpa [(hp i).sa,(F.rs_spec a).proj.sa] using congrArg star u.symm)

theorem four_average {s t : Fin 4 → ℝ} {b d : ℝ} (hs : ∀ i, b ≤ s i)
    (ht : ∀ i, 0 ≤ t i)
    (hd : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → s i*t i+s j*t j+s k*t k ≤ d) :
    (3/4)*b*(∑ l,t l) ≤ d := by
  have u : b*(∑ i,t i) ≤ ∑ i,s i*t i := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hs i) (ht i)
  rw [Fin.sum_univ_four,Fin.sum_univ_four] at u
  rw [Fin.sum_univ_four]
  linarith only [u,hd 0 1 2 (by decide) (by decide) (by decide),
    hd 0 1 3 (by decide) (by decide) (by decide),hd 0 2 3 (by decide) (by decide) (by decide),
    hd 1 2 3 (by decide) (by decide) (by decide)]


theorem rank_two_unions {S H : Fin 4 → M} (hs : ∀ i, Projection (S i))
    (hh : ∀ i, Projection (H i)) (ds : ∀ i j, i ≠ j → NoMeet (S i) (S j))
    (dh : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → NoTriple (H i) (H j) (H k))
    {b : ℝ} (ht : ∀ i, b ≤ F.tr (S i)) :
    3/4*b*(∑ l,F.tr (H l)) ≤ T.FA.rk (∑ l,rect T (S l) (H l)) ∧
    3/4*b*(∑ l,F.tr (H l)) ≤ T.FA.rk (∑ l,rect T (H l) (S l)) := by
  rw [T.FA.rk_right,T.FA.rk_right]
  constructor
  · exact four_average ht (fun i => F.traceFacts.nonneg (hh i))
      (three_rectangles T hs hh ds dh (T.FA.rs_spec _).proj
        (rs_sum_upper T.FA _ fun i => rectP T (hs i) (hh i)))
  · exact four_average ht (fun i => F.traceFacts.nonneg (hh i))
      (three_rectanglesR T hs hh ds dh (T.FA.rs_spec _).proj
        (rs_sum_upper T.FA _ fun i => rectP T (hh i) (hs i)))

variable {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)

theorem pay_rectangles {p q : M} (hp : Projection p) (hq : Projection q)
    {x : B.MN} (px : pin B*x=x) (bx : box B p q*x=x)
    {s t : Fin 4 → M} (hs : ∀ i, Piece (s i) p) (ht : ∀ i, Piece (t i) q)
    (zero : ∀ i, box B (s i) (t i)*x=0)
    {b : ℝ} (hr : b ≤ T.FA.rk (∑ i,rect T (s i) (t i))) :
    Pay B (F.tr p*F.tr q-b) (fun y => x*y=0) := by
  have h : (∑ i,rect T (s i) (t i))*rect T p q=∑ i,rect T (s i) (t i) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [rect_mul,(hs i).right,(ht i).left]
  have z : B.ι (∑ i,rect T (s i) (t i))*x=0 := by
    rw [map_sum,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro i _
    rw [rect,map_mul]
    exact zero i
  exact (rs_box T B hp hq h px bx z).mono (sub_le_sub_left hr _) (fun _ h => h)

