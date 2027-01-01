import LowerFive.S3_TensorRank
import LowerFive.S3_Columns
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical
open MulOpposite
variable {a : Fin 3} {U : M}

/-- The sum of a self-adjoint and a commuting skew-adjoint operator
has exactly their common kernel. -/
theorem real_imag_zero (F : II1 M) {x y u : M} (sx : star x=x) (sy : star y= -y)
    (c : x*y=y*x) (h : (x+y)*u=0) : x*u=0 ∧ y*u=0 := by
  have t : star (x*u)*(x*u)+star (y*u)*(y*u)=0 := by
    have k := congrArg (fun z => star z*z) h
    simp only [star_zero,zero_mul,star_mul,star_add,mul_assoc] at k ⊢
    have v : star x*(y*u)+star y*(x*u)=0 := by rw [sx,sy,neg_mul,← mul_assoc,c,mul_assoc,add_neg_cancel]
    have r := congrArg (star u * ·) v
    simp only [mul_add,add_mul,mul_zero] at k r
    linear_combination (norm := abel) k-r
  have h1 := congrArg F.tr t
  rw [map_add,map_zero] at h1
  have p1 : 0 ≤ F.tr (star (x*u)*(x*u)) := F.positive _
  have p2 : 0 ≤ F.tr (star (y*u)*(y*u)) := F.positive _
  exact ⟨F.faithful _ (show F.tr _=0 by linarith),F.faithful _ (show F.tr _=0 by linarith)⟩

/-- The intertwiner Tᵢ + TⱼTₖ is injective on the retained corner, even on
the part where Tᵢ vanishes. This implements the even sign change without
normalizing any unbounded inverse. -/
theorem even_flip (hP : Row W.X 1 P) (hu : CentralCut W P a U) (i : Fin 3) :
    ∃ x : M, F.rs (x*U)=U ∧ x*U=U*x ∧
      ∀ j, x*Tj W P a j = if j=i then Tj W P a j*x else -(Tj W P a j*x) := by
  obtain ⟨j,k,ij,ik,jk⟩ := (show ∀ i : Fin 3, ∃ j k, i≠j ∧ i≠k ∧ j≠k by decide) i
  let t := Tj W P a
  have anti (i j) (h : i≠j) : t i*t j= -(t j*t i) :=
    eq_neg_of_add_eq_zero_left ((clifford hP a).2 i j h)
  have si : star (t i)=t i := Tj_sa hP a i
  have sk : star (t j*t k)= -(t j*t k) := by
    rw [star_mul,show star (t k)=t k from Tj_sa hP _ _,show star (t j)=t j from Tj_sa hP _ _,
      anti k j jk.symm]
  have c : t i*(t j*t k)=t j*t k*t i := by
    rw [← mul_assoc,anti i j ij,neg_mul,mul_assoc,anti i k ik,mul_neg,neg_neg,mul_assoc]
  refine ⟨t i+t j*t k,?_,?_,?_⟩
  · apply (U06.rs_eq_iff F hu.1.proj _).mpr
    intro u h z
    obtain ⟨hi,hjk⟩ := real_imag_zero F si sk c z
    let y := t k*u
    have yg : Piece (F.ls y) (G W P a) := (F.ls_spec y).least _ (G_piece hP a).proj (by
      unfold y t; rw [← mul_assoc,G_comm_T hP,mul_assoc,(h.trans hu.1).left])
    have yi : t i*y=0 := by
      unfold y; rw [← mul_assoc,anti i k ik,neg_mul,mul_assoc,hi,mul_zero,neg_zero]
    rw [mul_assoc] at hjk
    have yz := joint_zero hP a i j ij yg (U12.cancelSupport F (F.ls_spec y) yi)
      (U12.cancelSupport F (F.ls_spec y) hjk)
    exact joint_zero hP a i k ik (h.trans hu.1) hi
      (by simpa only [yz,zero_mul] using (F.ls_spec y).fix.symm)
  · unfold t
    rw [add_mul,mul_add,hu.2,← mul_assoc U,hu.2,mul_assoc _ U,hu.2,← mul_assoc]
  · intro l
    change _ * t l = if l=i then t l * _ else -(t l * _)
    rw [add_mul,mul_add]
    split
    next e => subst l; rw [c]
    next e =>
      rw [anti i l (Ne.symm e),neg_add]
      congr 1
      rcases (show l=j ∨ l=k by omega) with rfl|rfl
      · rw [mul_assoc,anti k _ jk.symm,mul_neg]
      · rw [← mul_assoc (t l),anti l _ jk.symm,neg_mul,neg_neg]

theorem rk_minus (F : II1 M) (x : M) : F.rk (-x)=F.rk x := by
  have t (y : M) : F.rk (-y) ≤ F.rk y := by simpa using F.rk_mul_left y (-1)
  exact le_antisymm (t x) (by simpa using t (-x))

/-- Fourier inversion on the four even signs. -/
theorem four_sign_average (F : II1 M) (a b c d : M) {r : ℝ}
    (h : F.rk (a+b+c+d) ≤ r) (hi : F.rk (a+b-c-d) ≤ r)
    (hj : F.rk (a-b+c-d) ≤ r) (hk : F.rk (a-b-c+d) ≤ r) :
    F.rk a ≤ 4*r ∧ F.rk b ≤ 4*r ∧ F.rk c ≤ 4*r ∧ F.rk d ≤ 4*r := by
  have aux (x y z w p : M) (hx : F.rk x ≤ r) (hy : F.rk y ≤ r) (hz : F.rk z ≤ r)
      (hw : F.rk w ≤ r) (eq : (p+p)+(p+p)=x+y+z+w) : F.rk p ≤ 4*r := by
    have t := F.rk_add (x+y+z) w
    rw [← eq,rk_twice,rk_twice] at t
    linarith only [t,hx,hy,hz,hw,F.rk_add (x+y) z,F.rk_add x y]
  have neg (x : M) (h : F.rk x≤r) : F.rk (-x)≤r := by rw [rk_minus]; exact h
  exact ⟨aux _ _ _ _ _ h hi hj hk (by abel),aux _ _ _ _ _ h hi (neg _ hj) (neg _ hk) (by abel),
    aux _ _ _ _ _ h (neg _ hi) hj (neg _ hk) (by abel),
    aux _ _ _ _ _ h (neg _ hi) (neg _ hj) hk (by abel)⟩


variable (T : TensorOpData F)
theorem flipped_rank (hP : Row W.X 1 P) (hu : ActiveOn W P a U) (h : Fin 4 → M) (i : Fin 3) :
    let A := rect T U (h 0)
    let f := fun j : Fin 3 => rect T (U*Tj W P a j) (h j.succ)
    T.FA.rk (A+∑ j, if j=i then f j else -(f j)) ≤ T.FA.rk (A+∑ j, f j) := by
  intro A f
  obtain ⟨x,hx,xu,tx⟩ := even_flip hP hu.cut i
  have hL : T.FA.rs (T.L x * T.L U) = T.L U := by
    have t := rect_rs T (x*U) 1
    rw [hx,show F.ls 1=1 from by simpa using (F.ls_spec 1).fix] at t
    simpa [rect] using t
  let b (j) := if j=i then f j else -(f j)
  have hv : T.L U*(A+∑ j,b j)=A+∑ j,b j := by
    have h0 : T.L U*A=A := by unfold A; rw [rect_left,hu.cut.1.proj.sq]
    have hs (j) : T.L U*f j=f j := by unfold f; rw [rect_left,← mul_assoc,hu.cut.1.proj.sq]
    rw [mul_add,h0,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    unfold b
    split <;> simp only [mul_neg,hs]
  have eq : T.L x*(A+∑ j,b j)=(A+∑ j,f j)*T.L x := by
    rw [mul_add,add_mul,Finset.mul_sum,Finset.sum_mul]
    congr 1
    · unfold A; rw [rect_left,rect_right,xu]
    · apply Finset.sum_congr rfl
      intro j _
      have t : T.L x*f j=if j=i then f j*T.L x else -(f j*T.L x) := by
        unfold f
        rw [rect_left,rect_right,← mul_assoc x,xu,mul_assoc,mul_assoc,tx]
        split <;> simp [rect]
      unfold b
      split <;> simp_all only [mul_neg,t,if_true,if_false,neg_neg]
  rw [← U06.rk_mul_left_of_rs T.FA hL hv,eq]
  exact T.FA.rk_mul_left _ _

theorem four_flips (hP : Row W.X 1 P) (hu : ActiveOn W P a U) (h : Fin 4 → M) (i : Fin 4) :
    F.rk (U*col W P a i) * F.rk (h i) ≤
      4*T.FA.rk (∑ j, rect T (U*col W P a j) (h j)) := by
  let A := rect T U (h 0)
  let f := fun j : Fin 3 => rect T (U*Tj W P a j) (h j.succ)
  have g := flipped_rank T hP hu h
  let r := T.FA.rk (A+∑ j,f j)
  have e : F.rk (U*col W P a i) * F.rk (h i) ≤ 4*r := by
    have u := four_sign_average T.FA A (f 0) (f 1) (f 2) (r:=r)
      (by unfold r; rw [Fin.sum_univ_three,← add_assoc,← add_assoc])
      (by simpa [r,A,f,Fin.sum_univ_three,sub_eq_add_neg,add_assoc] using g 0)
      (by simpa [r,A,f,Fin.sum_univ_three,sub_eq_add_neg,add_assoc] using g 1)
      (by simpa [r,A,f,Fin.sum_univ_three,sub_eq_add_neg,add_assoc] using g 2)
    rw [← rect_rank T]
    have q := (hu.cut.1.trans (G_piece hP a)).right
    fin_cases i
    · change T.FA.rk (rect T (U*W.Q a) (h 0))≤_
      rw [q]; exact u.1
    · exact u.2.1
    · exact u.2.2.1
    · exact u.2.2.2
  rw [Fin.sum_univ_succ]
  simp only [col,Fin.cons_zero,Fin.cons_succ,(hu.cut.1.trans (G_piece hP a)).right] at e ⊢
  exact e

