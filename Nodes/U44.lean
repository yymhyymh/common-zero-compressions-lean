import Approved
import Nodes.U42
import Nodes.U35
import Nodes.U09

/-! U44 · §12.8–12.11, §12.13. 一轮配对与递推不变量。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U44
noncomputable section
open U07 U41 U43
open U42 (Centered width copy diag4)
open scoped Matrix
set_option autoImplicit false
set_option maxHeartbeats 1200000
universe u
variable {M : Type u} [CStarAlgebra M] {p q v X Y a b c d e : M}
  {l r ε Δ η : ℝ}

/-- 同时记录正交和 X 矩形消失。 -/
structure Apart (X p q : M) : Prop where
  orth : p*q = 0
  cross : p*X*q = 0

theorem Apart.symm (h : Apart X p q) (hx : star X = X) (hp : Projection p)
    (hq : Projection q) : Apart X q p :=
  ⟨rev_prod hp hq h.orth, by
    simpa only [star_mul,hp.sa,hq.sa,hx,mul_assoc,star_zero] using congrArg star h.cross⟩

private theorem sandwich (hx : a*p = a) (hy : q*b = b) (h : p*q = 0) : a*b = 0 := by
  rw [← hx, ← hy, ← mul_assoc, mul_assoc a, h, mul_zero, zero_mul]

theorem Apart.right (h : Apart X p q) (hb : q*b = b) : Apart X p b :=
  ⟨by rw [← hb, ← mul_assoc, h.orth, zero_mul],
   by rw [← hb, ← mul_assoc, h.cross, zero_mul]⟩

theorem Apart.left (h : Apart X p q) (ha : a*p = a) : Apart X a q :=
  ⟨by rw [← ha, mul_assoc, h.orth, mul_zero], by rw [← ha,mul_assoc a p,mul_assoc,h.cross,mul_zero]⟩

theorem Apart.add (h : Apart X p q) (k : Apart X p b) : Apart X p (q+b) :=
  ⟨by rw [mul_add,h.orth,k.orth,add_zero],by rw [mul_add,h.cross,k.cross,add_zero]⟩

theorem Apart.sum {ι : Type*} [Fintype ι] {f : ι → M} (h : ∀ i, Apart X p (f i)) :
    Apart X p (∑ i, f i) :=
  ⟨by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => (h i).orth,
   by rw [Finset.mul_sum]; exact Finset.sum_eq_zero fun i _ => (h i).cross⟩

private theorem adj (hp : Projection p) (h : p*v = v) : star v*p = star v := by
  simpa only [star_mul,hp.sa] using congrArg star h

private theorem mkPiece (ha : Projection a) (hp : Projection p) (h : p*a = a) :
    Piece a p := ⟨ha,by simpa only [ha.sa] using adj hp h,h⟩

private theorem ran (h : v*p = v) (k : star v*v = p) : Projection (v*star v) :=
  ⟨by rw [← mul_assoc,mul_assoc v,k,h], by rw [star_mul,star_star]⟩

private theorem ran_zero (h : star v*X*v = 0) : comp (v*star v) X = 0 := by
  rw [comp, ← mul_assoc, mul_assoc v, mul_assoc v, h, mul_zero, zero_mul]

def vPlus (p v : M) := (Real.sqrt 2)⁻¹ • (p + v)
def vMinus (p v : M) := (Real.sqrt 2)⁻¹ • (p - v)
def EPlus (p v : M) := vPlus p v * star (vPlus p v)
def EMinus (p v : M) := vMinus p v * star (vMinus p v)

structure PairSplit [WStarAlgebra M] (F : II1 M) (X p q v : M) : Prop where
  plus : star (vPlus p v)*vPlus p v = p
  minus : star (vMinus p v)*vMinus p v = p
  gram : star (vPlus p v)*vMinus p v = 0
  projA : Projection (EPlus p v)
  projB : Projection (EMinus p v)
  orth : EPlus p v * EMinus p v = 0
  total : EPlus p v + EMinus p v = p+q
  trA : F.tr (EPlus p v) = F.tr p
  trB : F.tr (EMinus p v) = F.tr p
  zeroA : comp (EPlus p v) X = 0
  zeroB : comp (EMinus p v) X = 0
  external : ∀ Z, Apart X Z (p+q) → Apart X Z (EPlus p v) ∧ Apart X Z (EMinus p v)

private theorem scale_two (x : M) :
    (Real.sqrt 2)⁻¹ • ((Real.sqrt 2)⁻¹ • (x+x)) = x := by
  rw [smul_smul,← mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),
    ← two_smul ℝ x,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]

theorem opposite_pair_split [WStarAlgebra M] (F : II1 M)
    (hp : Projection p) (hq : Projection q) (ho : p*q = 0) (hv : EquivBy p q v)
    (hx : star X = X) (hz : p*X*q = 0) (hn : comp q X = -copy v (comp p X)) :
    PairSplit F X p q v := by
  have hvp : star v*p = 0 := by
    simpa only [star_mul,hp.sa,star_zero] using
      congrArg star (Apart.right (Apart.mk ho hz) hv.onDst).orth
  have h := Apart.right (Apart.mk ho hz) hv.onDst
  have hxp : star v*X*p = 0 := by
    simpa only [star_mul,hp.sa,hx,star_zero,mul_assoc] using congrArg star h.cross
  have hxx : star v*X*v = -(p*X*p) := by
    have k := congrArg (fun t => star v*t*v) hn
    dsimp only [comp,copy] at k
    rw [← mul_assoc,← mul_assoc,adj hq hv.onDst,mul_assoc _ q,hv.onDst,
      mul_neg,neg_mul,← mul_assoc,← mul_assoc,hv.initial,mul_assoc _ (star v),hv.initial,
      ← mul_assoc,← mul_assoc,hp.sq,mul_assoc _ p,hp.sq] at k
    exact k
  have ga : star (vPlus p v)*vPlus p v = p := by
    simp only [vPlus,star_smul,star_trivial,star_add,hp.sa,smul_mul_assoc,mul_smul_comm,← smul_add,← smul_sub,
      add_mul,mul_add,hp.sq,h.orth,hvp,hv.initial,add_zero,zero_add,scale_two]
  have gb : star (vMinus p v)*vMinus p v = p := by
    simp only [vMinus,star_smul,star_trivial,star_sub,hp.sa,smul_mul_assoc,mul_smul_comm,← smul_add,← smul_sub,
      sub_mul,mul_sub,hp.sq,h.orth,hvp,hv.initial,sub_zero,_root_.zero_sub,sub_neg_eq_add,scale_two]
  have gab : star (vPlus p v)*vMinus p v = 0 := by
    simp only [vPlus,vMinus,star_smul,star_trivial,star_add,hp.sa,smul_mul_assoc,mul_smul_comm,← smul_add,← smul_sub,
      add_mul,mul_sub,hp.sq,h.orth,hvp,hv.initial,sub_zero,_root_.zero_sub,add_neg_cancel,smul_zero,sub_mul,mul_add,add_zero,zero_add,sub_self]
  have pa : Projection (EPlus p v) := ran
    (by rw [vPlus,smul_mul_assoc,add_mul,hp.sq,hv.onSrc]) ga
  have pb : Projection (EMinus p v) := ran
    (by rw [vMinus,smul_mul_assoc,sub_mul,hp.sq,hv.onSrc]) gb
  have ab : EPlus p v*EMinus p v = 0 := by
    rw [EPlus,EMinus,← mul_assoc,mul_assoc (vPlus p v),gab,mul_zero,zero_mul]
  have tot : EPlus p v+EMinus p v = p+q := by
    simp only [EPlus,EMinus,vPlus,vMinus,star_smul,star_trivial,star_add,star_sub,hp.sa,
      smul_mul_assoc,mul_smul_comm,← smul_add,← smul_sub,add_mul,mul_add,sub_mul,mul_sub,hp.sq,hv.final]
    convert scale_two (p+q) using 3
    abel
  refine ⟨ga,gb,gab,pa,pb,ab,tot,by rw [EPlus,F.traceFacts.cyclic,ga],
    by rw [EMinus,F.traceFacts.cyclic,gb],?_,?_,?_⟩
  · apply ran_zero
    simp only [vPlus,star_smul,star_trivial,star_add,hp.sa,smul_mul_assoc,mul_smul_comm,← smul_add,← smul_sub,
      add_mul,mul_add,h.cross,hxp,hxx,add_zero,zero_add,add_neg_cancel,smul_zero]
  · apply ran_zero
    simp only [vMinus,star_smul,star_trivial,star_sub,hp.sa,smul_mul_assoc,mul_smul_comm,← smul_add,← smul_sub,
      sub_mul,mul_sub,h.cross,hxp,hxx,sub_zero,_root_.zero_sub,neg_neg,sub_self,smul_zero]
  · intro Z H
    rw [← tot] at H
    exact ⟨H.right (by rw [add_mul,pa.sq,rev_prod pa pb ab,add_zero]),
      H.right (by rw [add_mul,ab,pb.sq,zero_add])⟩


/-- 两个半精度估计使用同一门槛。 -/
structure Threshold (l r ε Δ : ℝ) : Prop where
  pos : 0 < Δ
  gap_le : Δ ≤ gap l r / 2
  arrow : ∀ {M : Type u} [CStarAlgebra M] {e D : M}, Projection e → InCorner e D →
    star D = D → ‖D‖ < Δ → ∀ c : Vec, Weights c →
    OpSpec e (xVec l r) (fun j => yVec l r j • e + c j • D) (U_op l r e D c) ∧
    LastBound e (U_op l r e D c) (ε/2)
  central : ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
    {p q e x y : M}, Projection p → Projection q → Projection e →
    F.tr p = F.tr e → F.tr q = F.tr e → Centered F p x → Centered F q y →
    width p x q y < Δ → ∀ η : ℝ, 0 < η →
    ∃ (V W : M) (U : Mat M) (z : M), U42.Output F l r (ε/2) η 0 2 1 e p x q y V W U z

theorem uniform_threshold (hl : 0 < l) (hr : l < r) (hε : 0 < ε) :
    ∃ Δ, Threshold.{u} l r ε Δ := by
  obtain ⟨d,hd,_,H⟩ := U_op_uniform.{u} hl hr (half_pos hε)
  obtain ⟨t,ht,hg,K⟩ := U42.central.{u} hl hr (half_pos hε)
  exact ⟨min d t,lt_min hd ht,(min_le_right _ _).trans hg,
    fun hp hc hs hn => H hp hc hs (hn.trans_le (min_le_left _ _)),
    fun {_} [_] [_] F {_ _ _ _ _} hp hq he tp tq cx cy hw => K F hp hq he tp tq cx cy
      (hw.trans_le (min_le_right _ _))⟩

private theorem chain (h : EquivBy p q a) (k : EquivBy q e b) : EquivBy p e (b*a) :=
  ⟨by rw [star_mul,mul_assoc,← mul_assoc (star b),k.initial,h.onDst,h.initial],
   by rw [star_mul,← mul_assoc,mul_assoc b,h.final,k.onSrc,k.final],
   by rw [mul_assoc,h.onSrc],by rw [← mul_assoc,k.onDst]⟩

private theorem copy_chain (a b x : M) : copy b (copy a x) = copy (b*a) x := by
  simp only [copy,star_mul,mul_assoc]

private theorem copy_shift (h : EquivBy p q v) (t : ℝ) (x : M) :
    copy v (t • p + x) = t • q + copy v x := by
  rw [copy,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,h.onSrc,h.final]; rfl

private theorem copy_osc (h : EquivBy p q v) (hp : Projection p)
    (hc : InCorner p X) (hx : star X = X) : osc q (copy v X) ≤ osc p X := by
  obtain ⟨i,j,hw,hi⟩ := osc_attained hp hc hx
  have mv {x : M} (k : Library.Pos x) : Library.Pos (copy v x) := by
    obtain ⟨t,rfl⟩ := k
    exact ⟨t*star v, by simp only [copy,star_mul,star_star,mul_assoc]⟩
  have hi' : InInterval q (copy v X) i j := by
    constructor
    · simpa only [copy,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,h.onSrc,h.final]
        using mv hi.1
    · simpa only [copy,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,h.onSrc,h.final]
        using mv hi.2
  exact (hi'.osc_le (by linarith [osc_nonneg p X])).trans_eq hw

private theorem copy_center [WStarAlgebra M] {F : II1 M}
    (h : EquivBy p q v) (hq : Projection q) (hc : Centered F p X) :
    Centered F q (copy v X) :=
  ⟨⟨by rw [copy,← mul_assoc,← mul_assoc,h.onDst],by rw [copy,mul_assoc,adj hq h.onDst]⟩,
   by rw [copy,star_mul,star_star,star_mul,hc.sa,mul_assoc],
   by rw [copy,F.traceFacts.cyclic,← mul_assoc,h.initial,hc.mem.1,hc.tr]⟩

def cut (cols : Fin 4 → M) (p : M) (i : Fin 4) := cols i * p
def block (cols : Fin 4 → M) (p : M) := frameProj (cut cols p)
def total (cols : Fin 4 → M) (s : Fin 3 → M) := ∑ k, block cols (s k)
def row (w : Fin 4 → M) (i : Fin 4) := w i * star (w i)
def err (p x : M) := star x*x - (1/4 : ℝ) • p

variable {cols w : Fin 4 → M} {s : Fin 3 → M}

structure ScalarRows (e X : M) (cols : Fin 4 → M) (l r : ℝ) : Prop where
  frame : ColFrame e cols
  diag : coords cols cols X = diag4 e (xVec l r)

theorem cutFrame (h : ColFrame e cols) (hp : Piece p e) : ColFrame p (cut cols p) := by
  apply ColFrame.of_gram hp.proj
  intro i j
  rw [cut,cut,star_mul,hp.proj.sa,mul_assoc,← mul_assoc (star _),h.gram]
  split <;> simp only [hp.left,hp.proj.sq,zero_mul,mul_zero]

theorem ScalarRows.cut (h : ScalarRows e X cols l r) (hp : Piece p e) :
    ScalarRows p X (U44.cut cols p) l r := by
  refine ⟨cutFrame h.frame hp,?_⟩
  ext i j
  have g := congrFun (congrFun h.diag i) j
  simp only [coords,Matrix.of_apply,diag4,Matrix.diagonal_apply] at g ⊢
  rw [U44.cut,U44.cut,star_mul,hp.proj.sa,mul_assoc p,← mul_assoc,mul_assoc p,g]
  split <;> simp only [mul_smul_comm,smul_mul_assoc,hp.right,hp.proj.sq,zero_mul,mul_zero]

theorem ScalarRows.apart (h : ScalarRows e X cols l r) (hp : Piece p e)
    (hq : Piece q e) (ho : p*q = 0) : Apart X (block cols p) (block cols q) := by
  have z (i j) : Apart X (star (U44.cut cols p i)) (U44.cut cols q j) := by
    have g := congrFun (congrFun h.diag i) j
    simp only [coords,Matrix.of_apply,diag4,Matrix.diagonal_apply] at g
    simp only [U44.cut,star_mul,hp.proj.sa]
    constructor
    · rw [mul_assoc,← mul_assoc (star _),h.frame.gram]
      split <;> simp only [hq.left,ho,zero_mul,mul_zero]
    · rw [mul_assoc p,← mul_assoc,mul_assoc p,g]
      split <;> simp only [mul_smul_comm,smul_mul_assoc,hp.right,ho,smul_zero,zero_mul,mul_zero]
  unfold block frameProj
  constructor <;> simp only [Finset.sum_mul,Finset.mul_sum] <;>
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
  · rw [← mul_assoc,mul_assoc (U44.cut cols p i),(z i j).orth,mul_zero,zero_mul]
  · rw [← mul_assoc,mul_assoc (U44.cut cols p i),mul_assoc (U44.cut cols p i),
      (z i j).cross,mul_zero,zero_mul]

theorem block_piece (h : ColFrame e cols) (hp : Piece p e) :
    Piece (block cols p) (frameProj cols) := by
  apply mkPiece (cutFrame h hp).projection h.projection
  change frameProj cols * (∑ i, cut cols p i * star (cut cols p i)) = ∑ i, cut cols p i * star (cut cols p i)
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← mul_assoc,cut,← mul_assoc,h.fix]


/-- 一套换基，前三格以实际列表示。 -/
structure Kit (cols : Fin 4 → M) (X p : M) (ε : ℝ) (w : Fin 4 → M) : Prop where
  frame : ColFrame p w
  cover : frameProj w = block cols p
  off : ∀ i j : Fin 3, i ≠ j → star (w i.castSucc)*X*w j.castSucc = 0
  last : star (w 3)*X*w 3 = 0
  coord : ∀ i, star (cols i)*w 3 = star (cut cols p i)*w 3
  mem : ∀ i, InCorner p (star (cols i)*w 3)
  small : ∀ i, ‖err p (star (cols i)*w 3)‖ < ε/2

private theorem star_mem (hp : Projection p) (h : InCorner p v) : InCorner p (star v) :=
  ⟨by simpa only [star_mul,hp.sa] using congrArg star h.2,adj hp h.1⟩

private theorem lift_kit (h : ScalarRows e X cols l r) (hp : Piece p e)
    {D : Fin 3 → M} {U : Mat M} (hs : OpSpec p (xVec l r) D U)
    (hb : LastBound p U (ε/2)) :
    ∃ w, Kit cols X p ε w ∧ ∀ i : Fin 3, star (w i.castSucc)*X*w i.castSucc = D i := by
  let f := cut cols p
  have hf : ColFrame p f := cutFrame h.frame hp
  let A := assemble f f U
  let g := fun i => A*f i
  have m := hs.1
  have ms : ∀ a b, InCorner p (Uᴴ a b) := fun i j => star_mem hp.proj (m j i)
  have ca : coords f f A = U := coords_assemble hf hf m
  have ha : InCorner (frameProj f) A := assemble_support hf hf _
  have aa : star A*A = frameProj f := by
    unfold A
    rw [star_assemble,assemble_mul f f hf _ m,hs.2.1,assemble_diagonal hf]
  have bb : A*star A = frameProj f := by
    unfold A
    rw [star_assemble,assemble_mul f f hf _ ms,hs.2.2.1,assemble_diagonal hf]
  have hg : ColFrame p g := by
    apply ColFrame.of_gram hp.proj
    intro i j
    unfold g
    rw [star_mul,mul_assoc,← mul_assoc (star A),aa,hf.fix,hf.gram]
  have tot : frameProj g = frameProj f := by
    calc
      _ = A*frameProj f*star A := by
        simp only [frameProj,g,star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      _ = _ := by rw [ha.2,bb]
  have eq : coords g g X = Uᴴ * diag4 p (xVec l r) * U := by
    have cs : coords f f X = _ := (h.cut hp).diag
    rw [← ca,← cs,← coords_star,← coords_mul,← coords_mul,(star_mem hf.projection ha).2,
      mul_assoc (star A*X),ha.1]
    ext i j
    simp only [coords,Matrix.of_apply,g,star_mul,mul_assoc]
  have hit : (coords g g X).submatrix Fin.castSucc Fin.castSucc = Matrix.diagonal D ∧
      coords g g X 3 3 = 0 := by rw [eq]; exact hs.2.2.2
  have get (i j : Fin 3) : star (g i.castSucc)*X*g j.castSucc =
      if i = j then D i else 0 := by
    simpa only [Matrix.submatrix_apply,coords,Matrix.of_apply,Matrix.diagonal_apply]
      using congrFun (congrFun hit.1 i) j
  have co (i) : star (cut cols p i)*g 3 = U i 3 := by
    unfold g
    rw [← mul_assoc]; exact congrFun (congrFun ca i) 3
  have raw (i) : star (cols i)*g 3 = U i 3 := by
    have z : star (cols i)*frameProj f = star (f i) := by
      rw [frameProj,Finset.mul_sum,Fintype.sum_eq_single i]
      · rw [← mul_assoc,show star (cols i)*f i = p by
              rw [show f i = cols i*p from rfl,← mul_assoc,h.frame.gram,if_pos rfl,hp.left]]
        simpa only [star_mul,hp.proj.sa] using congrArg star (hf.onSrc i)
      · intro j hj
        rw [← mul_assoc,show f j = cols j*p from rfl,← mul_assoc,h.frame.gram,
          if_neg hj.symm,zero_mul,zero_mul]
    rw [← co,← hg.fix 3,tot,← mul_assoc,z,← tot,hg.fix]
  refine ⟨g,⟨hg,tot,fun i j hij => (get i j).trans (if_neg hij),hit.2,
    fun i => (raw i).trans (co i).symm,fun i => ?_,fun i => ?_⟩,
    fun i => (get i i).trans (if_pos rfl)⟩
  · rw [raw]; exact m i 3
  · rw [raw]; exact hb i

theorem Kit.piece (h : Kit cols X p ε w) (i) : Piece (row w i) (block cols p) :=
  (show U42.Partition (block cols p) (row w) from ⟨h.frame.orthogonal,h.cover⟩).sub i

theorem Kit.cross (h : Kit cols X p ε w) (i j : Fin 3) (hij : i ≠ j) :
    Apart X (row w i.castSucc) (row w j.castSucc) := by
  refine ⟨h.frame.orthogonal.sep _ _ (fun he => hij (Fin.castSucc_injective _ he)),?_⟩
  rw [row,row,← mul_assoc,mul_assoc (w i.castSucc),mul_assoc (w i.castSucc),
    h.off i j hij,mul_zero,zero_mul]

section Factor
variable [WStarAlgebra M] {F : II1 M}

structure Slices (F : II1 M) (e : M) (s : Fin 3 → M) (z : ℝ) : Prop where
  sub : ∀ k, Piece (s k) e
  sep : ∀ i j, i ≠ j → s i*s j = 0
  mass : ∀ k, F.tr (s k) = z/2

variable {z : ℝ}
theorem Slices.orth (h : Slices F e s z) : Library.OrthogonalFamily s :=
  ⟨fun i => (h.sub i).proj,h.sep⟩

theorem Slices.blocks (h : Slices F e s z) (hc : ScalarRows e X cols l r) :
    Library.OrthogonalFamily (fun i => block cols (s i)) :=
  ⟨fun i => (cutFrame hc.frame (h.sub i)).projection,
    fun i j ij => (hc.apart (h.sub i) (h.sub j) (h.sep i j ij)).orth⟩

theorem Slices.remaining (h : Slices F e s z) (hc : ScalarRows e X cols l r)
    (hu : Piece a e) (ho : a*(∑ i, s i) = 0) : Apart X (block cols a) (total cols s) := by
  apply Apart.sum
  intro i
  apply hc.apart hu (h.sub i)
  have k := (show U42.Partition (∑ i, s i) s from ⟨h.orth,rfl⟩).sub i
  rw [← k.left,← mul_assoc,ho,zero_mul]




omit [WStarAlgebra M] in
private theorem diag_mul {ι : Type} [Fintype ι] {f g : ι → M}
    (h : ∀ i j, i ≠ j → f i*g j = 0) :
    (∑ i, f i)*(∑ j, g j) = ∑ i, f i*g i := by
  classical
  rw [Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun i _ => Fintype.sum_eq_single i fun j hj => h i j hj.symm

omit [WStarAlgebra M] in
private theorem sum_corner {f : Fin 3 → M} (hs : Library.OrthogonalFamily s)
    (h : ∀ i, InCorner (s i) (f i)) : InCorner (∑ i, s i) (∑ i, f i) := by
  have g := (show U42.Partition (∑ i, s i) s from ⟨hs,rfl⟩).sub
  constructor
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← (h i).1,← mul_assoc,(g i).left]
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by rw [← (h i).2,mul_assoc,(g i).right]

omit [WStarAlgebra M] in
theorem sum_error {f : Fin 3 → M} (hs : Library.OrthogonalFamily s)
    (h : ∀ i, InCorner (s i) (f i)) (hb : ∀ i, ‖err (s i) (f i)‖ < ε/2) :
    InCorner (∑ i, s i) (err (∑ i, s i) (∑ i, f i)) ∧
    ‖err (∑ i, s i) (∑ i, f i)‖ < ε/2 := by
  let g i := err (s i) (f i)
  have hg (i) : InCorner (s i) (g i) := by
    unfold g err
    exact ⟨by rw [mul_sub,← mul_assoc,(star_mem (hs.proj i) (h i)).1,mul_smul_comm,(hs.proj i).sq],
      by rw [sub_mul,mul_assoc,(h i).2,smul_mul_assoc,(hs.proj i).sq]⟩
  have eq : err (∑ i, s i) (∑ i, f i) = ∑ i, g i := by
    simp only [g,err,star_sum,Finset.smul_sum,Finset.sum_sub_distrib]
    rw [diag_mul fun i j ij => sandwich (adj (hs.proj i) (h i).1) (h j).1 (hs.sep i j ij)]
  rw [eq]
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖g j‖) Finset.univ_nonempty
  exact ⟨sum_corner hs hg,(U35.norm_sum_orth_le _ hs.proj (fun i j => hs.sep i j)
    hg (norm_nonneg _) hi).trans_lt (hb i)⟩

abbrev Frames (M : Type u) := Fin 3 → Fin 4 → M
def exitCol (f : Frames M) (k : Fin 3) := f k 3
def combined (f : Frames M) := ∑ k, exitCol f k
def third (f : Frames M) := combined f * star (combined f)
def nextRow (f : Frames M) := row (f 2) 1

structure Exits (F : II1 M) (cols : Fin 4 → M) (X : M) (s : Fin 3 → M)
    (z ε : ℝ) (f : Frames M) : Prop where
  initial : star (combined f)*combined f = ∑ k, s k
  source : combined f*(∑ k, s k) = combined f
  target : total cols s * combined f = combined f
  ranges : third f = ∑ k, row (f k) 3
  proj : Projection (third f)
  mass : F.tr (third f) = 3*(z/2)
  zero : star (combined f)*X*combined f = 0
  kill : comp (third f) X = 0
  split : ∀ i, star (cols i)*combined f = ∑ k, star (cut cols (s k) i)*exitCol f k
  each : ∀ k i, ‖err (s k) (star (cols i)*exitCol f k)‖ < ε/2
  coord : ∀ i, InCorner (∑ k, s k) (star (cols i)*combined f)
  error : ∀ i, InCorner (∑ k, s k) (err (∑ k, s k) (star (cols i)*combined f))
  small : ∀ i, ‖err (∑ k, s k) (star (cols i)*combined f)‖ < ε/2

variable {f : Frames M}

theorem combine_exits (hc : ScalarRows e X cols l r) (hs : Slices F e s z)
    (hk : ∀ k, Kit cols X (s k) ε (f k)) : Exits F cols X s z ε f := by
  have src (i) : exitCol f i * s i = exitCol f i := (hk i).frame.onSrc _
  have dst (i) : block cols (s i)*exitCol f i = exitCol f i := by
    rw [← (hk i).cover]; exact (hk i).frame.fix _
  have sep (i j) (ij : i ≠ j) : Apart X (star (exitCol f i)) (exitCol f j) :=
    ((hc.apart (hs.sub i) (hs.sub j) (hs.sep i j ij)).left
      (adj ((hs.blocks hc).proj i) (dst i))).right (dst j)
  have ini : star (combined f)*combined f = ∑ i, s i := by
    rw [combined,star_sum,diag_mul fun i j ij => (sep i j ij).orth]
    exact Finset.sum_congr rfl fun i _ => ((hk i).frame.equivBy 3).initial
  have so : combined f*(∑ i, s i) = combined f := by
    rw [combined,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [← src i,mul_assoc,((show U42.Partition (∑ i, s i) s from ⟨hs.orth,rfl⟩).sub i).right]
  have zz : star (combined f)*X*combined f = 0 := by
    rw [combined,star_sum,Finset.sum_mul,diag_mul fun i j ij => (sep i j ij).cross]
    exact Finset.sum_eq_zero fun i _ => (hk i).last
  have he (i) : InCorner (∑ k, s k) (err (∑ k, s k) (star (cols i)*combined f)) ∧
      ‖err (∑ k, s k) (star (cols i)*combined f)‖ < ε/2 := by
    rw [combined,Finset.mul_sum]
    exact sum_error hs.orth (fun k => (hk k).mem i) (fun k => (hk k).small i)
  refine ⟨ini,so,?_,?_,ran so ini,?_,zz,ran_zero zz,?_,fun k => (hk k).small,?_,
    fun i => (he i).1,fun i => (he i).2⟩
  · rw [combined,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have sub := (show U42.Partition (total cols s) (fun k => block cols (s k)) from
      ⟨hs.blocks hc,rfl⟩).sub i
    rw [← dst i,← mul_assoc,sub.left]
  · rw [third,combined,star_sum,diag_mul]
    · rfl
    intro i j ij
    exact sandwich (src i) (by simpa only [star_mul,(hs.sub j).proj.sa] using congrArg star (src j)) (hs.sep i j ij)
  · rw [third,F.traceFacts.cyclic,ini,map_sum]
    simp [hs.mass,nsmul_eq_mul]
  · intro i
    rw [combined,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (hk k).coord i
  · intro i
    rw [combined,Finset.mul_sum]
    exact sum_corner hs.orth fun k => (hk k).mem i


/-- 十一条非末列位置，含两个旧片。 -/
abbrev Site := Fin 2 ⊕ (Fin 3 × Fin 3)
def L : Fin 5 → Site :=
  ![.inl 0,.inl 1,.inr (0,2),.inr (1,2),.inr (0,0)]
def R : Fin 5 → Site :=
  ![.inr (0,1),.inr (1,1),.inr (1,0),.inr (2,0),.inr (2,2)]
def N : Site := .inr (2,1)
def site (p a : M) (f : Frames M) : Site → M :=
  Sum.elim ![a,p-a] (fun t => row (f t.1) t.2.castSucc)

def Opposite (X p q : M) : Prop :=
  ∃ v, EquivBy p q v ∧ comp q X = -copy v (comp p X)

omit [WStarAlgebra M] in
private theorem cmp_row (w : Fin 4 → M) (i : Fin 4) (X : M) :
    comp (row w i) X = copy (w i) (star (w i)*X*w i) := by
  simp only [comp,row,copy,mul_assoc]

omit [WStarAlgebra M] in
private theorem match_old (hv : EquivBy p q v) (hw : ColFrame q w) {j : Fin 4}
    (h : star (w j)*X*w j = -copy v (comp p X)) : Opposite X p (row w j) := by
  refine ⟨_,chain hv (hw.equivBy j),?_⟩
  rw [cmp_row,h,← copy_chain]
  simp only [copy,mul_neg,neg_mul]

omit [WStarAlgebra M] in
private theorem match_rows {g : Fin 4 → M} {i j : Fin 4} (hg : ColFrame p g)
    (hw : ColFrame q w) (hv : EquivBy p q v)
    (h : star (w j)*X*w j = -copy v (star (g i)*X*g i)) :
    Opposite X (row g i) (row w j) := by
  have t := hg.equivBy i
  have rt : EquivBy (row g i) p (star (g i)) :=
    ⟨by rw [star_star]; rfl,by rw [star_star,t.initial],
     adj (hg.orthogonal.proj i) t.onDst,
     by simpa only [star_mul,hg.proj.sa] using congrArg star t.onSrc⟩
  apply match_old (chain rt hv) hw
  have eq : copy (star (g i)) (comp (row g i) X) = star (g i)*X*g i := by
    rw [copy,star_star,comp,← mul_assoc,← mul_assoc,rt.onSrc,mul_assoc _ (row g i),show row g i*g i = g i from t.onDst]
  rw [← copy_chain,eq,h]

omit [WStarAlgebra M] in
private theorem cut_comp (h : Piece a p) (k : Piece b p) :
    a * comp p X * b = a*X*b := by
  rw [comp,← mul_assoc,← mul_assoc,h.right,mul_assoc _ p,k.left]

/-- 三套的逐格读数和实际搬运。 -/
structure Layout (F : II1 M) (cols : Fin 4 → M) (X p a : M) (s : Fin 3 → M)
    (l r ε η : ℝ) (f : Frames M) : Prop where
  halves : HalveSplit F p (comp p X) a
  kits : ∀ k, Kit cols X (s k) ε (f k)
  values : ∃ V W T U D, EquivBy a (s 0) V ∧ EquivBy (p-a) (s 1) W ∧
    EquivBy (s 1) (s 2) T ∧ EquivBy (s 0) (s 2) U ∧
    let x := copy V (comp a X)
    let y := copy W (comp (p-a) X)
    (∀ i : Fin 3, star (f 0 i.castSucc)*X*f 0 i.castSucc =
      ![(-aVal l r) • s 0 + x,-x,aVal l r • s 0] i) ∧
    (∀ i : Fin 3, star (f 1 i.castSucc)*X*f 1 i.castSucc =
      ![(-aVal l r) • s 1,-y,aVal l r • s 1 + y] i) ∧
    (∀ i : Fin 3, star (f 2 i.castSucc)*X*f 2 i.castSucc =
      ![(-aVal l r) • s 2 + copy T (-y),D,aVal l r • s 2 + copy U (-x)] i) ∧
    Centered F (s 2) D ∧ osc (s 2) D ≤ osc p (comp p X) + η

private theorem make_layout (ht : Threshold.{u} l r ε Δ) (hc : ScalarRows e X cols l r)
    (hs : Slices F e s (F.tr p)) (hp : Projection p) (hz : Centered F p (comp p X))
    (ho : osc p (comp p X) < Δ) (hη : 0 < η) :
    ∃ a f, Layout F cols X p a s l r ε η f := by
  obtain ⟨a,H⟩ := exists_halveSplit F hp hz.mem hz.sa hz.tr
  have move {b : M} (hb : Piece b p) (tb : F.tr b = F.tr p/2)
      (cb : Centered F b (comp b (comp p X)))
      (ob : osc b (comp b (comp p X)) ≤ osc p (comp p X)) (k : Fin 3) :
      ∃ V, EquivBy b (s k) V ∧ Centered F (s k) (copy V (comp b X)) ∧
        osc (s k) (copy V (comp b X)) ≤ osc p (comp p X) := by
    obtain ⟨V,hv⟩ := F.equivOfTrace hb.proj (hs.sub k).proj (tb.trans (hs.mass k).symm)
    have eq : comp b (comp p X) = comp b X := cut_comp hb hb
    rw [eq] at cb ob
    exact ⟨V,hv,copy_center hv (hs.sub k).proj cb,
      (copy_osc hv hb.proj cb.mem cb.sa).trans ob⟩
  obtain ⟨V,hv,cx,ox⟩ := move H.piece H.trLeft
    ⟨H.cornerLeft,H.saLeft,H.trZeroLeft⟩ H.oscLeft 0
  obtain ⟨W,hw,cy,oy⟩ := move H.complPiece H.trRight
    ⟨H.cornerRight,H.saRight,H.trZeroRight⟩ H.oscRight 1
  let x := copy V (comp a X)
  let y := copy W (comp (p-a) X)
  obtain ⟨m₀,b₀⟩ := ht.arrow (hs.sub 0).proj cx.mem cx.sa
    ((norm_le_osc F (hs.sub 0).proj cx.mem cx.sa cx.tr).trans_lt (ox.trans_lt ho)) _ weights_left
  obtain ⟨m₁,b₁⟩ := ht.arrow (hs.sub 1).proj cy.mem cy.sa
    ((norm_le_osc F (hs.sub 1).proj cy.mem cy.sa cy.tr).trans_lt (oy.trans_lt ho)) _ weights_right
  have wd : width (s 1) (-y) (s 0) (-x) ≤ osc p (comp p X) := by
    rw [width,U42.osc_neg (hs.sub 1).proj cy.mem cy.sa,U42.osc_neg (hs.sub 0).proj cx.mem cx.sa]
    exact max_le oy ox
  obtain ⟨T,U,A,D,J⟩ := ht.central F (hs.sub 1).proj (hs.sub 0).proj (hs.sub 2).proj
    ((hs.mass 1).trans (hs.mass 2).symm) ((hs.mass 0).trans (hs.mass 2).symm)
    cy.neg cx.neg (wd.trans_lt ho) η hη
  obtain ⟨f,hf,df⟩ := lift_kit hc (hs.sub 0) m₀ b₀
  obtain ⟨g,hg,dg⟩ := lift_kit hc (hs.sub 1) m₁ b₁
  obtain ⟨w,hw',dw⟩ := lift_kit hc (hs.sub 2) J.central_spec J.last
  refine ⟨a,![f,g,w],H,?_,V,W,T,U,D,hv,hw,J.first,J.second,?_,?_,dw,J.free,
    J.bound.trans (add_le_add_right wd _)⟩
  · intro i
    fin_cases i
    · exact hf
    · exact hg
    · exact hw'
  · intro i
    refine (df i).trans ?_
    fin_cases i <;> simp [yVec]
  · intro i
    refine (dg i).trans ?_
    fin_cases i <;> simp [yVec]

theorem Layout.opposite (h : Layout F cols X p a s l r ε η f) (hs : Slices F e s z)
    (i : Fin 5) : Opposite X (site p a f (L i)) (site p a f (R i)) := by
  obtain ⟨V,W,T,U,D,hv,hw,ht,hu,df,dg,dw,_,_⟩ := h.values
  have h₀ := (h.kits 0).frame
  have h₁ := (h.kits 1).frame
  have h₂ := (h.kits 2).frame
  fin_cases i
  · exact match_old (j := 1) hv h₀ (df 1)
  · exact match_old (j := 1) hw h₁ (dg 1)
  · obtain ⟨v,hv'⟩ := F.equivOfTrace h₀.proj h₁.proj ((hs.mass 0).trans (hs.mass 1).symm)
    apply match_rows (i := 2) (j := 0) h₀ h₁ hv'
    exact (dg 0).trans (by
      rw [show star (f 0 2)*X*f 0 2 = aVal l r • s 0 from df 2]
      simp [copy,mul_smul_comm,smul_mul_assoc,hv'.onSrc,hv'.final])
  · apply match_rows (i := 2) (j := 0) h₁ h₂ ht
    exact (dw 0).trans (by
      rw [show star (f 1 2)*X*f 1 2 = _ from dg 2]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,copy_shift ht]
      simp [copy,neg_add,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,ht.onSrc,ht.final,add_comm])
  · apply match_rows (i := 0) (j := 2) h₀ h₂ hu
    exact (dw 2).trans (by
      rw [show star (f 0 0)*X*f 0 0 = _ from df 0]
      simp only [Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,copy_shift hu]
      simp [copy,neg_add,add_comm])

theorem Layout.next (h : Layout F cols X p a s l r ε η f) :
    Centered F (nextRow f) (comp (nextRow f) X) ∧
    osc (nextRow f) (comp (nextRow f) X) ≤ osc p (comp p X) + η := by
  obtain ⟨_,_,_,_,D,_,_,_,_,_,_,dw,hD,bD⟩ := h.values
  have k := (h.kits 2).frame
  rw [nextRow,cmp_row,show star (f 2 1)*X*f 2 1 = D from dw 1]
  exact ⟨copy_center (k.equivBy 1) (k.orthogonal.proj 1) hD,
    (copy_osc (k.equivBy 1) k.proj hD.mem hD.sa).trans bD⟩


structure Input (F : II1 M) (l r Δ : ℝ) (e X p : M) (cols : Fin 4 → M)
    (s : Fin 3 → M) : Prop where
  sa : star X = X
  rows : ScalarRows e X cols l r
  slices : Slices F e s (F.tr p)
  proj : Projection p
  disj : ∀ k, Apart X p (block cols (s k))
  center : Centered F p (comp p X)
  bound : osc p (comp p X) < Δ

variable {t : Site → M}

/-- 除末列以外的位置构成 X 的正交直和。 -/
structure Positions (F : II1 M) (X C : M) (z : ℝ) (t : Site → M) : Prop where
  proj : ∀ i, Projection (t i)
  mass : ∀ i, F.tr (t i) = z/2
  apart : ∀ i j, i ≠ j → Apart X (t i) (t j)
  exitOrth : ∀ i, C*t i = 0
  opp : ∀ i, Opposite X (t (L i)) (t (R i))

theorem Layout.positions (h : Layout F cols X p a s l r ε η f)
    (I : Input F l r Δ e X p cols s) (E : Exits F cols X s (F.tr p) ε f) :
    Positions F X (third f) (F.tr p) (site p a f) := by
  have H := h.halves
  have K := h.kits
  have old (i) : Piece (site p a f (.inl i)) p := by
    fin_cases i
    · exact H.piece
    · exact H.complPiece
  have sub (i j : Fin 3) : Piece (site p a f (.inr (i,j))) (block cols (s i)) :=
    (K i).piece _
  have diff (i j) (ij : i ≠ j) : Apart X (block cols (s i)) (block cols (s j)) :=
    I.rows.apart (I.slices.sub i) (I.slices.sub j) (I.slices.sep i j ij)
  have pr (i) : Projection (site p a f i) := by
    rcases i with i | ⟨k,j⟩
    · exact (old i).proj
    · exact (sub k j).proj
  have lr : Apart X a (p-a) :=
    ⟨H.orth,(cut_comp H.piece H.complPiece).symm.trans H.crossLR⟩
  refine ⟨pr,?_,?_,?_,h.opposite I.slices⟩
  · rintro (i|⟨k,j⟩)
    · fin_cases i
      · exact H.trLeft
      · exact H.trRight
    · exact ((K k).frame.tr_row F j.castSucc).trans (I.slices.mass k)
  · rintro (i|⟨k,i⟩) (j|⟨m,j⟩) ne
    · fin_cases i <;> fin_cases j
      · exact (ne rfl).elim
      · exact lr
      · exact lr.symm I.sa H.piece.proj H.complPiece.proj
      · exact (ne rfl).elim
    · exact ((I.disj m).left (old i).right).right (sub m j).left
    · exact (((I.disj k).left (old j).right).right (sub k i).left).symm
        I.sa (old j).proj (sub k i).proj
    · by_cases km : k = m
      · subst m
        exact (K k).cross i j (fun ij => ne (by rw [ij]))
      exact ((diff k m km).left (sub k i).right).right (sub m j).left
  · intro i
    rw [E.ranges,Finset.sum_mul]
    apply Finset.sum_eq_zero
    intro k _
    rcases i with i | ⟨m,j⟩
    · exact (((I.disj k).left (old i).right).right ((K k).piece 3).left).symm
        I.sa (old i).proj ((K k).piece 3).proj |>.orth
    · by_cases km : k = m
      · subst m
        exact (K k).frame.orthogonal.sep 3 j.castSucc (by fin_cases j <;> decide)
      exact (((diff k m km).left ((K k).piece 3).right).right (sub m j).left).orth

def paired (t : Site → M) (i : Fin 5) := t (L i)+t (R i)

theorem Layout.cover (h : Layout F cols X p a s l r ε η f)
    (E : Exits F cols X s (F.tr p) ε f) :
    p + total cols s = (∑ i, paired (site p a f) i) + third f + nextRow f := by
  have g (k) : block cols (s k) = ∑ i, row (f k) i := (h.kits k).cover.symm
  rw [E.ranges,total]
  simp only [g]
  simp [Fin.sum_univ_succ,paired,L,R,site,Sum.elim,nextRow]
  abel

private theorem indices :
    (∀ i, L i ≠ R i ∧ N ≠ L i ∧ N ≠ R i) ∧
    ∀ i j, i ≠ j → L i ≠ L j ∧ L i ≠ R j ∧ R i ≠ L j ∧ R i ≠ R j := by decide

structure Paint (F : II1 M) (X C : M) (z : ℝ) (t : Site → M) (A B : M) : Prop where
  graphs : ∃ v : Fin 5 → M, (∀ i, EquivBy (t (L i)) (t (R i)) (v i) ∧
      comp (t (R i)) X = -copy (v i) (comp (t (L i)) X) ∧
      PairSplit F X (t (L i)) (t (R i)) (v i)) ∧
    A = ∑ i, EPlus (t (L i)) (v i) ∧ B = ∑ i, EMinus (t (L i)) (v i)
  projA : Projection A
  projB : Projection B
  zeroA : comp A X = 0
  zeroB : comp B X = 0
  massA : F.tr A = 5*(z/2)
  massB : F.tr B = 5*(z/2)
  orth : A*B = 0
  ca : C*A = 0
  cb : C*B = 0
  na : Apart X (t N) A
  nb : Apart X (t N) B
  total : A + B = ∑ i, paired t i

private theorem paint (hx : star X = X) (h : Positions F X c z t) :
    ∃ A B, Paint F X c z t A B := by
  have ex (i) : ∃ v, EquivBy (t (L i)) (t (R i)) v ∧
      comp (t (R i)) X = -copy v (comp (t (L i)) X) ∧
      PairSplit F X (t (L i)) (t (R i)) v := by
    obtain ⟨v,hv,eq⟩ := h.opp i
    have d := h.apart _ _ (indices.1 i).1
    exact ⟨v,hv,eq,opposite_pair_split F (h.proj _) (h.proj _) d.orth hv hx d.cross eq⟩
  choose v hv using ex
  let A i := EPlus (t (L i)) (v i)
  let B i := EMinus (t (L i)) (v i)
  have S (i) := (hv i).2.2
  have pa (i) : Projection (paired t i) :=
    merge_proj (h.proj _) (h.proj _) (h.apart _ _ (indices.1 i).1).orth
  have subA (i) : Piece (A i) (paired t i) := by
    apply mkPiece (S i).projA (pa i)
    rw [paired,← (S i).total,add_mul,(S i).projA.sq,
      rev_prod (S i).projA (S i).projB (S i).orth,add_zero]
  have subB (i) : Piece (B i) (paired t i) := by
    apply mkPiece (S i).projB (pa i)
    rw [paired,← (S i).total,add_mul,(S i).orth,(S i).projB.sq,zero_add]
  have sep (i j) (ij : i ≠ j) : Apart X (paired t i) (paired t j) := by
    obtain ⟨ll,lr,rl,rr⟩ := indices.2 i j ij
    have u := (h.apart _ _ ll).add (h.apart _ _ lr)
    have w := (h.apart _ _ rl).add (h.apart _ _ rr)
    exact ⟨by rw [paired,paired,add_mul,u.orth,w.orth,add_zero],
      by rw [paired,paired,add_mul,add_mul,u.cross,w.cross,add_zero]⟩
  have color {g : Fin 5 → M} (sub : ∀ i, Piece (g i) (paired t i))
      (tr : ∀ i, F.tr (g i) = F.tr (t (L i))) (kill : ∀ i, comp (g i) X = 0) :
      Projection (∑ i, g i) ∧ comp (∑ i, g i) X = 0 ∧ F.tr (∑ i, g i) = 5*(z/2) ∧
      c*(∑ i, g i) = 0 ∧ Apart X (t N) (∑ i, g i) := by
    have ap (i j) (ij : i ≠ j) := ((sep i j ij).left (sub i).right).right (sub j).left
    have orth : Library.OrthogonalFamily g := ⟨fun i => (sub i).proj,fun i j ij => (ap i j ij).orth⟩
    refine ⟨(U09.finite_orthogonal_sum orth _).1,?_,?_,?_,Apart.sum fun i => ?_⟩
    · rw [comp,Finset.sum_mul,diag_mul fun i j ij => (ap i j ij).cross]
      exact Finset.sum_eq_zero fun i _ => kill i
    · simp [map_sum,tr,h.mass,nsmul_eq_mul]
    · rw [Finset.mul_sum]
      apply Finset.sum_eq_zero
      intro i _
      rw [← (sub i).left,← mul_assoc,paired,mul_add,h.exitOrth,h.exitOrth,add_zero,zero_mul]
    · exact ((h.apart _ _ (indices.1 i).2.1).add (h.apart _ _ (indices.1 i).2.2)).right
        (sub i).left
  obtain ⟨a₁,a₂,a₃,a₄,a₅⟩ := color subA (fun i => (S i).trA) (fun i => (S i).zeroA)
  obtain ⟨b₁,b₂,b₃,b₄,b₅⟩ := color subB (fun i => (S i).trB) (fun i => (S i).zeroB)
  refine ⟨_,_,⟨v,hv,rfl,rfl⟩,a₁,b₁,a₂,b₂,a₃,b₃,?_,a₄,b₄,a₅,b₅,?_⟩
  · rw [diag_mul fun i j ij => (((sep i j ij).left (subA i).right).right (subB j).left).orth]
    exact Finset.sum_eq_zero fun i _ => (S i).orth
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (S i).total


/-- 三个永久色和当前余行。只有前两色要求与余行没有矩形。 -/
structure Colors (X A B C P : M) : Prop where
  pa : Projection A
  pb : Projection B
  pc : Projection C
  pp : Projection P
  ab : A*B = 0
  ac : A*C = 0
  bc : B*C = 0
  ap : Apart X A P
  bp : Apart X B P
  cp : C*P = 0
  za : comp A X = 0
  zb : comp B X = 0
  zc : comp C X = 0

variable {A B C P D : M}

omit [WStarAlgebra M] in
theorem Colors.support (h : Colors X A B C P) (eq : D = A+B+C+P) :
    D*A = A ∧ D*B = B ∧ D*C = C ∧ D*P = P := by
  rw [eq]
  simp only [add_mul,h.pa.sq,h.pb.sq,h.pc.sq,h.pp.sq,h.ab,h.ac,h.bc,h.ap.orth,h.bp.orth,
    h.cp,rev_prod h.pa h.pb h.ab,rev_prod h.pa h.pc h.ac,rev_prod h.pb h.pc h.bc,
    rev_prod h.pa h.pp h.ap.orth,rev_prod h.pb h.pp h.bp.orth,rev_prod h.pc h.pp h.cp,
    zero_add,add_zero,and_self]

omit [WStarAlgebra M] in
theorem Colors.external (h : Colors X A B C P) (eq : D = A+B+C+P) (k : Apart X Y D) :
    Apart X Y A ∧ Apart X Y B ∧ Apart X Y C ∧ Apart X Y P := by
  obtain ⟨a,b,c,d⟩ := h.support eq
  exact ⟨k.right a,k.right b,k.right c,k.right d⟩

/-- 单轮输出。z 始终取实际全迹 F.tr p，三套共用同一个源分割。 -/
structure RoundOut (F : II1 M) (l r ε Δ η : ℝ) (e X p : M) (cols : Fin 4 → M)
    (s : Fin 3 → M) (f : Frames M) (A B : M) : Prop where
  input : Input F l r Δ e X p cols s
  layout : ∃ a, Layout F cols X p a s l r ε η f ∧
    Positions F X (third f) (F.tr p) (site p a f) ∧
    Paint F X (third f) (F.tr p) (site p a f) A B
  exits : Exits F cols X s (F.tr p) ε f
  colors : Colors X A B (third f) (nextRow f)
  massA : F.tr A = 5*(F.tr p/2)
  massB : F.tr B = 5*(F.tr p/2)
  nextPiece : Piece (nextRow f) (block cols (s 2))
  nextTotal : Piece (nextRow f) (total cols s)
  nextMass : F.tr (nextRow f) = F.tr p/2
  center : Centered F (nextRow f) (comp (nextRow f) X)
  bound : osc (nextRow f) (comp (nextRow f) X) ≤ osc p (comp p X) + η
  cover : p + total cols s = A+B+third f+nextRow f
  nextA : Apart X (nextRow f) A
  nextB : Apart X (nextRow f) B
  external : ∀ Y, Apart X Y (p + total cols s) →
    Apart X Y A ∧ Apart X Y B ∧ Apart X Y (third f) ∧ Apart X Y (nextRow f)
  remaining : ∀ u, Piece u e → u*(∑ i, s i) = 0 →
    Apart X (block cols u) (total cols s) ∧ (Apart X p (block cols u) →
    Apart X A (block cols u) ∧ Apart X B (block cols u) ∧
    Apart X (third f) (block cols u) ∧ Apart X (nextRow f) (block cols u))

theorem one_round (ht : Threshold.{u} l r ε Δ) (I : Input F l r Δ e X p cols s)
    (hη : 0 < η) : ∃ f A B, RoundOut F l r ε Δ η e X p cols s f A B := by
  obtain ⟨a,f,h⟩ := make_layout ht I.rows I.slices I.proj I.center I.bound hη
  have E := combine_exits I.rows I.slices h.kits
  have T := h.positions I E
  obtain ⟨A,B,H⟩ := paint I.sa T
  have np : Piece (nextRow f) (block cols (s 2)) := (h.kits 2).piece 1
  have col : Colors X A B (third f) (nextRow f) :=
    ⟨H.projA,H.projB,E.proj,np.proj,H.orth,rev_prod E.proj H.projA H.ca,
     rev_prod E.proj H.projB H.cb,H.na.symm I.sa np.proj H.projA,
     H.nb.symm I.sa np.proj H.projB,T.exitOrth N,H.zeroA,H.zeroB,E.kill⟩
  have eq : p + total cols s = A+B+third f+nextRow f := by rw [H.total,h.cover E]
  have part : U42.Partition (total cols s) (fun k => block cols (s k)) :=
    ⟨I.slices.blocks I.rows,rfl⟩
  refine ⟨f,A,B,I,⟨a,h,T,H⟩,E,col,H.massA,H.massB,np,np.trans (part.sub 2),T.mass N,
    h.next.1,h.next.2,eq,H.na,H.nb,fun _ => col.external eq,?_⟩
  intro u hu ho
  have g := I.slices.remaining I.rows hu ho
  have pu : Projection (block cols u) := (cutFrame I.rows.frame hu).projection
  refine ⟨g,fun k => ?_⟩
  obtain ⟨a,b,c,d⟩ := col.external eq ((k.symm I.sa I.proj pu).add g)
  exact ⟨a.symm I.sa pu col.pa,b.symm I.sa pu col.pb,c.symm I.sa pu col.pc,
    d.symm I.sa pu col.pp⟩

theorem RoundOut.scalar_support (h : RoundOut F l r ε Δ η e X p cols s f A B) :
    Piece (total cols s) (frameProj cols) ∧ frameProj cols * combined f = combined f ∧
    p * combined f = 0 ∧ p * X * combined f = 0 := by
  have I := h.input
  have t : Piece (total cols s) (frameProj cols) := by
    apply mkPiece (U09.finite_orthogonal_sum (I.slices.blocks I.rows) _).1 I.rows.frame.projection
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (block_piece I.rows.frame (I.slices.sub i)).left
  have k := (Apart.sum I.disj).right h.exits.target
  exact ⟨t,by rw [← h.exits.target,← mul_assoc,t.left],k.orth,k.cross⟩

/-! ### §12.10 递推。各轮源片可按 U45 的统一分割预先给出。 -/

def increment (Δ : ℝ) (j : ℕ) := Δ / 2^(j+3)
def budget (Δ : ℝ) (j : ℕ) := Δ * (3/4 - 1/2^(j+2))
def mass (z : ℝ) (j : ℕ) := z / 2^j

theorem budget_zero (Δ : ℝ) : budget Δ 0 = Δ/2 := by unfold budget; norm_num; ring
theorem budget_succ (Δ : ℝ) (j : ℕ) :
    budget Δ (j+1) = budget Δ j + increment Δ j := by
  unfold budget increment
  rw [show j+1+2 = j+3 by omega,pow_succ (2:ℝ) (j+2)]
  ring

theorem budget_lt (h : 0 < Δ) (j : ℕ) : budget Δ j < Δ := by
  apply mul_lt_of_lt_one_right h
  have H : 0 < 1 / (2:ℝ)^(j+2) := by positivity
  linarith

theorem mass_succ (z : ℝ) (j : ℕ) : mass z (j+1) = mass z j/2 := by
  rw [mass,mass,pow_succ,div_div]

abbrev Plan (M : Type u) := ℕ → Fin 3 → M

structure Schedule (F : II1 M) (e : M) (z : ℝ) (S : Plan M) : Prop where
  slices : ∀ j, Slices F e (S j) (mass z j)
  disjoint : ∀ j k, j < k → ∀ i m, S k i * S j m = 0

variable {S : Plan M} {j : ℕ}

/-- A,B,C 为截至 j 轮之前的累计投影，p 为这一轮的输入。 -/
structure StepState (F : II1 M) (l r Δ z : ℝ) (e X : M) (cols : Fin 4 → M)
    (S : Plan M) (j : ℕ) (p A B C : M) : Prop where
  sa : star X = X
  rows : ScalarRows e X cols l r
  plan : Schedule F e z S
  colors : Colors X A B C p
  center : Centered F p (comp p X)
  bound : osc p (comp p X) < budget Δ j
  traceP : F.tr p = mass z j
  traceA : F.tr A = 5*(z - mass z j)
  traceB : F.tr B = 5*(z - mass z j)
  traceC : F.tr C = 3*(z - mass z j)
  future : ∀ k, j ≤ k → ∀ i, Apart X p (block cols (S k i)) ∧
    Apart X A (block cols (S k i)) ∧ Apart X B (block cols (S k i)) ∧
    Apart X C (block cols (S k i))

theorem start (hx : star X = X) (hc : ScalarRows e X cols l r)
    (hs : Schedule F e (F.tr p) S) (hp : Projection p)
    (hz : Centered F p (comp p X)) (ho : osc p (comp p X) < Δ/2)
    (h : Apart X p (frameProj cols)) :
    StepState F l r Δ (F.tr p) e X cols S 0 p 0 0 0 := by
  have pr : Projection (0:M) := ⟨zero_mul _,star_zero _⟩
  have ap (y : M) : Apart X 0 y := ⟨zero_mul _,by rw [zero_mul,zero_mul]⟩
  have k : comp (0:M) X = 0 := (ap 0).cross
  refine ⟨hx,hc,hs,⟨pr,pr,pr,hp,zero_mul _,zero_mul _,zero_mul _,ap p,ap p,zero_mul _,k,k,k⟩,
    hz,by rwa [budget_zero],?_,?_,?_,?_,?_⟩
  · simp [mass]
  · simp [mass]
  · simp [mass]
  · simp [mass]
  · exact fun n _ i => ⟨h.right (block_piece hc.frame ((hs.slices n).sub i)).left,ap _,ap _,ap _⟩


/-- 上轮累计投影与新批次。旧末列可与旧中央行有交叉，故仅对新末列断言零矩形。 -/
structure Extension (X A B C a b c q : M) : Prop where
  aa : Apart X A a
  ab : Apart X A b
  ac : Apart X A c
  aq : Apart X A q
  ba : Apart X B a
  bb : Apart X B b
  bc : Apart X B c
  bq : Apart X B q
  ca : C*a = 0
  cb : C*b = 0
  cc : Apart X C c
  cq : C*q = 0

omit [WStarAlgebra M] in
theorem Apart.add_left (h : Apart X A p) (k : Apart X B p) : Apart X (A+B) p :=
  ⟨by rw [add_mul,h.orth,k.orth,add_zero],by rw [add_mul,add_mul,h.cross,k.cross,add_zero]⟩

omit [WStarAlgebra M] in
private theorem join_zero (hx : star X = X) (ha : Projection A) (hb : Projection B)
    (h : Apart X A B) (u : comp A X = 0) (v : comp B X = 0) : comp (A+B) X = 0 := by
  unfold comp at *
  rw [add_mul,add_mul,mul_add,mul_add,u,v,h.cross,(h.symm hx ha hb).cross,add_zero,add_zero]

omit [WStarAlgebra M] in
theorem Colors.extend (h : Colors X A B C p) (hx : star X = X) (k : Colors X a b c q)
    (d : Extension X A B C a b c q) : Colors X (A+a) (B+b) (C+c) q := by
  refine ⟨merge_proj h.pa k.pa d.aa.orth,merge_proj h.pb k.pb d.bb.orth,
    merge_proj h.pc k.pc d.cc.orth,k.pp,?_,?_,?_,d.aq.add_left k.ap,d.bq.add_left k.bp,
    by rw [add_mul,d.cq,k.cp,add_zero],
    join_zero hx h.pa k.pa d.aa h.za k.za,join_zero hx h.pb k.pb d.bb h.zb k.zb,
    join_zero hx h.pc k.pc d.cc h.zc k.zc⟩
  · rw [add_mul,mul_add,mul_add,h.ab,k.ab,d.ab.orth,rev_prod h.pb k.pa d.ba.orth,
      add_zero,add_zero]
  · rw [add_mul,mul_add,mul_add,h.ac,k.ac,d.ac.orth,rev_prod h.pc k.pa d.ca,
      add_zero,add_zero]
  · rw [add_mul,mul_add,mul_add,h.bc,k.bc,d.bc.orth,rev_prod h.pc k.pb d.cb,
      add_zero,add_zero]

theorem StepState.input (h : StepState F l r Δ z e X cols S j p A B C)
    (hΔ : 0 < Δ) : Input F l r Δ e X p cols (S j) :=
  ⟨h.sa,h.rows,by rw [h.traceP]; exact h.plan.slices j,h.colors.pp,
    fun i => (h.future j le_rfl i).1,h.center,h.bound.trans (budget_lt hΔ j)⟩

theorem StepState.extension (h : StepState F l r Δ z e X cols S j p A B C)
    (k : RoundOut F l r ε Δ η e X p cols (S j) f a b) :
    Extension X A B C a b (third f) (nextRow f) := by
  have g := h.future j le_rfl
  obtain ⟨aa,ab,ac,aq⟩ := k.external A
    (h.colors.ap.add (Apart.sum fun i => (g i).2.1))
  obtain ⟨ba,bb,bc,bq⟩ := k.external B
    (h.colors.bp.add (Apart.sum fun i => (g i).2.2.1))
  have hc : Apart X C (total cols (S j)) := Apart.sum fun i => (g i).2.2.2
  have co : C*(p + total cols (S j)) = 0 := by rw [mul_add,h.colors.cp,hc.orth,add_zero]
  obtain ⟨u,v,_,w⟩ := k.colors.support k.cover
  have cc : Apart X C (third f) := hc.right (by
    rw [third,← mul_assoc,k.exits.target])
  exact ⟨aa,ab,ac,aq,ba,bb,bc,bq,by rw [← u,← mul_assoc,co,zero_mul],
    by rw [← v,← mul_assoc,co,zero_mul],cc,by rw [← w,← mul_assoc,co,zero_mul]⟩

theorem StepState.advance (h : StepState F l r Δ z e X cols S j p A B C)
    (k : RoundOut F l r ε Δ (increment Δ j) e X p cols (S j) f a b) :
    StepState F l r Δ z e X cols S (j+1) (nextRow f) (A+a) (B+b) (C+third f) := by
  refine ⟨h.sa,h.rows,h.plan,h.colors.extend h.sa k.colors (h.extension k),k.center,?_,
    by rw [k.nextMass,h.traceP,mass_succ],?_,?_,?_,?_⟩
  · rw [budget_succ]
    exact k.bound.trans_lt (add_lt_add_right h.bound _)
  · rw [map_add,h.traceA,k.massA,h.traceP,mass_succ]; ring
  · rw [map_add,h.traceB,k.massB,h.traceP,mass_succ]; ring
  · rw [map_add,h.traceC,k.exits.mass,h.traceP,mass_succ]; ring
  · intro n hn i
    obtain ⟨p₀,a₀,b₀,c₀⟩ := h.future n (Nat.le_of_succ_le hn) i
    have ho : S n i * (∑ m, S j m) = 0 := by
      rw [Finset.mul_sum]
      exact Finset.sum_eq_zero fun m _ => h.plan.disjoint j n hn i m
    obtain ⟨u,v,w,t⟩ := (k.remaining _ ((h.plan.slices n).sub i) ho).2 p₀
    exact ⟨t,a₀.add_left u,b₀.add_left v,c₀.add_left w⟩

theorem step (ht : Threshold.{u} l r ε Δ)
    (h : StepState F l r Δ z e X cols S j p A B C) :
    ∃ f a b, RoundOut F l r ε Δ (increment Δ j) e X p cols (S j) f a b ∧
      Extension X A B C a b (third f) (nextRow f) ∧
      StepState F l r Δ z e X cols S (j+1) (nextRow f) (A+a) (B+b) (C+third f) := by
  have pos : 0 < increment Δ j := div_pos ht.pos (by positivity)
  obtain ⟨f,a,b,k⟩ := one_round ht (h.input ht.pos) pos
  exact ⟨f,a,b,k,h.extension k,h.advance k⟩


/-- 在迹为 3z 的源角使用同一条连续投影链。第 j 轮取区间
[3 zⱼ/2, 3 zⱼ] 的三等分，包含 z=0 的情形。 -/
theorem schedule_exists (he : Projection e) (ht : F.tr e = 3*z) :
    ∃ S, Schedule F e z S := by
  obtain ⟨G⟩ := F.scaleExists he (x := 0) ⟨mul_zero _,zero_mul _⟩ (by simp [NormalElt])
  have hz : 0 ≤ z := by linarith [F.traceFacts.nonneg he]
  have nn (j) : 0 ≤ mass z j := by unfold mass; positivity
  have anti : Antitone (mass z) := antitone_nat_of_succ_le fun j => by
    rw [mass_succ]; linarith [nn j]
  have le (j) : mass z j ≤ z := by simpa [mass] using anti (Nat.zero_le j)
  let lo (j : ℕ) (i : Fin 3) := (3+(i.val:ℝ))*(mass z j/2)
  let hi (j : ℕ) (i : Fin 3) := lo j i + mass z j/2
  have bounds (j) (i : Fin 3) :
      3*mass z j/2 ≤ lo j i ∧ lo j i ≤ hi j i ∧ hi j i ≤ 3*mass z j := by
    fin_cases i <;> norm_num [hi,lo] <;> constructor <;> first
      | linarith [nn j]
      | constructor <;> linarith [nn j]
  have lower (j i) : lo j i ∈ Set.Icc 0 (F.tr e) := by
    obtain ⟨a,b,c⟩ := bounds j i
    constructor <;> linarith [nn j,le j]
  have upper (j i) : hi j i ∈ Set.Icc 0 (F.tr e) := by
    obtain ⟨a,b,c⟩ := bounds j i
    constructor <;> linarith [nn j,le j]
  let S j i := G.e (hi j i) - G.e (lo j i)
  have inc (j i) := G.mono _ (lower j i) _ (upper j i) (bounds j i).2.1
  have sub (j i) : Piece (S j i) e :=
    ((inc j i).compl (G.sub _ (upper j i)).proj).trans (G.sub _ (upper j i))
  have sep (j i k m) (ord : hi j i ≤ lo k m) : S j i * S k m = 0 := by
    have b := G.mono _ (upper j i) _ (lower k m) ord
    have a := (inc j i).trans b
    have c := inc k m
    unfold S
    rw [sub_mul,mul_sub,mul_sub,(b.trans c).right,b.right,(a.trans c).right,a.right,
      sub_self,sub_self,sub_zero]
  have lt (j) (i m : Fin 3) (h : i < m) : S j i*S j m = 0 := by
    apply sep
    have ord : (i.val:ℝ)+1 ≤ m.val := by exact_mod_cast (show i.val+1 ≤ m.val from h)
    unfold hi lo
    linarith only [mul_le_mul_of_nonneg_right ord (nn j)]
  refine ⟨S,fun j => ⟨sub j,?_,?_⟩,?_⟩
  · intro i m ne
    rcases lt_or_gt_of_ne ne with h|h
    · exact lt j i m h
    · exact rev_prod (sub j m).proj (sub j i).proj (lt j m i h)
  · intro i
    unfold S
    rw [map_sub,G.mass _ (upper j i),G.mass _ (lower j i)]
    exact add_sub_cancel_left _ _
  · intro j k h i m
    apply sep
    have hk := anti (show j+1 ≤ k from h)
    rw [mass_succ] at hk
    linarith [(bounds k i).2.2,(bounds j m).1]

theorem initial_state (hx : star X = X) (hc : ScalarRows e X cols l r)
    (he : F.tr e = 3*F.tr p) (hp : Projection p)
    (hz : Centered F p (comp p X)) (ho : osc p (comp p X) < Δ/2)
    (h : Apart X p (frameProj cols)) :
    ∃ S, StepState F l r Δ (F.tr p) e X cols S 0 p 0 0 0 := by
  obtain ⟨S,H⟩ := schedule_exists hc.frame.proj he
  exact ⟨S,start hx hc H hp hz ho h⟩

end Factor


/-- 反号图、统一门槛、任意正增量的单轮、初始化和几何增量下的递推。 -/
theorem result (hl : 0 < l) (hr : l < r) (hε : 0 < ε) :
    (∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) {p q v X : M},
      Projection p → Projection q → p*q = 0 → EquivBy p q v → star X = X →
      p*X*q = 0 → comp q X = -copy v (comp p X) → PairSplit F X p q v) ∧
    ∃ Δ, Threshold.{u} l r ε Δ ∧
      ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M),
        (∀ {e X p : M} {cols : Fin 4 → M} {s : Fin 3 → M} {η : ℝ},
          Input F l r Δ e X p cols s → 0 < η →
          ∃ f A B, RoundOut F l r ε Δ η e X p cols s f A B) ∧
        (∀ {e X p : M} {cols : Fin 4 → M}, star X = X → ScalarRows e X cols l r →
          F.tr e = 3*F.tr p → Projection p → Centered F p (comp p X) →
          osc p (comp p X) < Δ/2 → Apart X p (frameProj cols) →
          ∃ S, StepState F l r Δ (F.tr p) e X cols S 0 p 0 0 0) ∧
        (∀ {z : ℝ} {e X : M} {cols : Fin 4 → M} {S : Plan M} {j : ℕ} {p A B C : M},
          StepState F l r Δ z e X cols S j p A B C →
          ∃ f a b, RoundOut F l r ε Δ (increment Δ j) e X p cols (S j) f a b ∧
            Extension X A B C a b (third f) (nextRow f) ∧
            StepState F l r Δ z e X cols S (j+1) (nextRow f) (A+a) (B+b) (C+third f)) := by
  obtain ⟨δ,H⟩ := uniform_threshold.{u} hl hr hε
  refine ⟨?_,δ,H,?_⟩
  · intro M _ _ F p q v X
    exact opposite_pair_split F
  · intro M _ _ F
    refine ⟨?_,?_,?_⟩
    · intro e X p cols s η
      exact one_round H
    · intro e X p cols
      exact initial_state
    · intro z e X cols S j p A B C
      exact step H

end
end Compression.Work.U44
