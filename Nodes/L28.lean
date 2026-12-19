import Approved
import Nodes.L27
import Nodes.L13
import Nodes.L17
import Nodes.L18
import Nodes.L19
import Nodes.U15

/-! 下册 §7.14。由末列的角内逆恢复第三色，保留第二色的核行。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
open CStarMatrix (ofMatrix)
namespace Compression.Work.L28
open L14 L17 L18 L19 L20 L21 L27
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
universe u
variable {n : ℕ} {m : DiagModel n} {fr : RealFrame m}
  {M : Type u} [CStarAlgebra M] {L : LocalModel m M}
  {α β c₀ C₀ C_W C_inv C_R r C : ℝ} {s : M} {Ω : Block n M}
  {base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R}
  {x : SkewBlock L} {h : CornerSA L}

/-- 在全代数求逆，再截回 e。T 作用在原读数 d 上恰为 a。 -/
theorem inverse_corner {e a d b : M} {B : ℝ} (he : Projection e)
    (ha : InCorner e a) (hd : InCorner e d) (hb : InCorner e b)
    (db : d*b=e) (bd : b*d=e) (bn : ‖b‖ ≤ B) (small : ‖a-d‖ * B < 1/2) :
    ∃ v : M, InCorner e v ∧ a*v=e ∧ v*a=e ∧ ‖v‖ ≤ 2*B := by
  let D := e-a*b
  let T := 1-D
  have gap : ‖D‖ < 1/2 := by
    have eq : D = (d-a)*b := by rw [sub_mul,db]
    rw [eq]
    refine (norm_mul_le _ _).trans_lt ?_
    rw [norm_sub_rev]
    exact (mul_le_mul_of_nonneg_left bn (norm_nonneg _)).trans_lt small
  have g := gap.trans (show (1:ℝ)/2 < 1 by norm_num)
  obtain ⟨hu,hs⟩ := U15.geometric_inverse g
  let R := Ring.inverse T
  have tr : T*R=1 := Ring.mul_inverse_cancel _ hu
  have rt : R*T=1 := Ring.inverse_mul_cancel _ hu
  have rn : ‖R‖ ≤ 2 := by
    change ‖Ring.inverse (1-D)‖ ≤ 2
    rw [hs]
    have k := tsum_geometric_le_of_norm_lt_one D g
    have i := one_div_le_one_div_of_le (show (0:ℝ) < 1-1/2 by norm_num) (sub_le_sub_left gap.le 1)
    rw [one_div,one_div] at i
    have o : ‖(1 : M)‖ ≤ 1 := proj_norm ⟨one_mul _,star_one _⟩
    linarith
  have et : e*T=a*b := by simp [T,D,mul_sub,he.sq,← mul_assoc,ha.1]
  have td : T*d=a := by simp [T,D,sub_mul,hd.1,mul_assoc,bd,ha.2]
  refine ⟨b*R*e,⟨by rw [← mul_assoc,← mul_assoc,hb.1],by rw [mul_assoc,he.sq]⟩,?_,?_,?_⟩
  · rw [← mul_assoc,← mul_assoc,← et,mul_assoc e,tr,mul_one,he.sq]
  · rw [mul_assoc,ha.1,← td,← mul_assoc,mul_assoc b,rt,mul_one,bd]
  have hB := (norm_nonneg _).trans bn
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm he)).trans
    ((norm_mul_le _ _).trans ((mul_le_mul bn rn (norm_nonneg _) hB).trans_eq (mul_comm _ _))))

section Last
variable (fr L α β s Ω)

/-- N₀ 的末列为上排补零的 gOp。 -/
def g₀ : Cols n 1 M := Matrix.of fun i _ => N₀ fr L α β s i (Fin.last 4)
def Nmov_last : Cols n 1 M := Matrix.of fun i _ => Nmov fr L α β s Ω i (Fin.last 4)
def a_q := ((Nmov_last fr L α β s Ω)ᴴ * L19.q_col L) 0 0

theorem Nmov_last_eq : Nmov_last fr L α β s Ω = U Ω * g₀ fr L α β s := by
  ext i j
  simp only [Nmov_last,g₀,Nmov,Matrix.of_apply,Matrix.mul_apply]

theorem base_read :
    ((g₀ fr L α β s)ᴴ * L19.q_col L) 0 0 = qRead fr L α β s := by
  simp only [qRead,g₀,N₀,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Fin.lastCases_last]
  simp [L19.q_col_eq,Fintype.sum_sum_type,
    Fin.sum_univ_succ,L17.q_col]

theorem a_q_zero : a_q fr L α β s 0 = qRead fr L α β s := by
  rw [a_q,Nmov_last_eq,U_zero,Matrix.one_mul,base_read]
end Last

lemma col_norm {Y : Cols n 1 M} (hg : Yᴴ * Y = unitE L (Fin 1)) : opNorm Y ≤ 1 := by
  have a := op_sq Yᴴ
  rw [op_star,Matrix.conjTranspose_conjTranspose,hg] at a
  nlinarith [op_proj (unit_proj L (Fin 1))]

lemma g₀_norm (p : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) :
    opNorm (g₀ fr L α β s) ≤ 1 := by
  apply col_norm (L := L)
  ext i j
  fin_cases i; fin_cases j
  simpa [Matrix.mul_apply,g₀,unitE] using
    congrArg (fun A => A (Fin.last 4) (Fin.last 4)) p.third.gram

lemma q_norm (L : LocalModel m M) : opNorm (L19.q_col L) ≤ 1 := by
  apply col_norm (L := L)
  ext i j
  fin_cases i; fin_cases j
  simpa [Matrix.mul_apply,L19.q_col,unitE] using
    congrArg (fun A => A 0 0) L.Qb_gram

lemma last_support (a : MovingRows fr L α β s Ω) :
    Supported L (Nmov_last fr L α β s Ω) := fun i _ => a.third.corner i (Fin.last 4)

theorem a_q_corner (a : MovingRows fr L α β s Ω) :
    InCorner L.e (a_q fr L α β s Ω) :=
  ((last_support a).adj.mul (q_sup L)) 0 0

theorem read_gap (p : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R) (Ω : Block n M) :
    ‖a_q fr L α β s Ω - qRead fr L α β s‖ ≤ opNorm (U Ω - 1) := by
  have t := mul_bound (le_refl (opNorm (U Ω - 1))) (g₀_norm p)
  rw [Matrix.sub_mul,Matrix.one_mul,mul_one,← Nmov_last_eq] at t
  have b := mul_bound (adj_bound t) (q_norm L)
  rw [mul_one,Matrix.conjTranspose_sub,Matrix.sub_mul] at b
  rw [a_q,← base_read]
  exact (norm_entry _ 0 0).trans b

def HasInverse (fr : RealFrame m) (L : LocalModel m M) (α β : ℝ) (s : M) (Ω : Block n M) :=
  ∃ v : M, InCorner L.e v ∧ a_q fr L α β s Ω * v = L.e ∧
    v * a_q fr L α β s Ω = L.e ∧ ‖v‖ ≤ 2 * invBound fr α β

theorem last_inverse (p : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
    (a : MovingRows fr L α β s Ω) (small : opNorm (U Ω - 1) * invBound fr α β < 1/2) :
    HasInverse fr L α β s Ω := by
  obtain ⟨b,d₁,d₂,pos,bn⟩ := p.base.inverse
  exact inverse_corner L.he (a_q_corner a)
    p.base.readCorner b d₁ d₂ bn ((mul_le_mul_of_nonneg_right (read_gap p Ω) pos.le).trans_lt small)

/- 首列嵌入。J 的源单位是全代数的 1，系数角的单位则是 J [e] Jᴴ。 -/
def J (n : ℕ) (M : Type u) [CStarAlgebra M] : Cols n 1 M :=
  Matrix.of fun i _ => if i = Sum.inl 0 then 1 else 0

def box (a : M) : Matrix (Fin 1) (Fin 1) M := Matrix.of fun _ _ => a

lemma J_cancel_block (A : Matrix (Fin 1) (Idx n) M) :
    (J n M)ᴴ * (J n M * A) = A := by
  have u : (J n M)ᴴ * J n M = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [J,Matrix.mul_apply,Fintype.sum_sum_type]
  rw [← Matrix.mul_assoc,u,Matrix.one_mul]

lemma embed_proj (L : LocalModel m M) :
    Projection (J n M * box L.e * (J n M)ᴴ) := by
  have u : box L.e * box L.e = box L.e := by
    ext i j; simp [box,Matrix.mul_apply,L.he.sq]
  have t : (box L.e)ᴴ = box L.e := by ext i j; simp [box,L.he.sa]
  constructor
  · simp only [Matrix.mul_assoc,J_cancel_block,← Matrix.mul_assoc (box L.e) (box L.e),u]
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,t,Matrix.mul_assoc]

theorem Xq {y : M} (a : L.Input s y) :
    L.Xmat s y * L19.q_col L = p_col L * box s := by
  ext i j
  cases i with
  | inl i =>
    cases i using Fin.cases <;>
      simp [Matrix.mul_apply,L19.q_col_eq,p_col,box,Fintype.sum_sum_type,LocalModel.Xmat,
        LocalModel.D_s,Matrix.diagonal_apply,a.s_corner.1,a.s_corner.2]
  | inr i => simp [Matrix.mul_apply,L19.q_col_eq,p_col,Fintype.sum_sum_type,LocalModel.Xmat]

lemma q_perp (L : LocalModel m M) : (L19.q_col L)ᴴ * p_col L = 0 := by
  ext i j
  simp [Matrix.mul_apply,L19.q_col_eq,p_col,Fintype.sum_sum_type]

lemma exit_q {A : Block n M} (a : A*L.Qb = 0) : A*L19.q_col L = 0 := by
  ext i j
  exact congrArg (fun B => B i 0) a

theorem only_last {X : Block n M}
    (a : OnlyAt (Fin.last 4) (compX (Nmov fr L α β s Ω) X)) :
    let g := Nmov_last fr L α β s Ω
    Pi3mov fr L α β s Ω * X * Pi3mov fr L α β s Ω = g * compX g X * gᴴ := by
  let N := Nmov fr L α β s Ω
  let B := compX N X
  let j := Fin.last 4
  have eq : Pi3mov fr L α β s Ω * X * Pi3mov fr L α β s Ω = N * B * Nᴴ := by
    simp only [Pi3mov,B,compX,N,Matrix.mul_assoc]
  rw [eq]
  ext i l
  have e (k : Fin 5) (hk : k ≠ j) : (N * B) i k = 0 := by
    simp [Matrix.mul_apply,show ∀ t, B t k = 0 from fun t => a t k (.inr hk)]
  rw [Matrix.mul_apply,Fintype.sum_eq_single j (fun k hk => by rw [e k hk,zero_mul]),
    Matrix.mul_apply,Fintype.sum_eq_single j (fun k hk => by
      rw [show B k j = 0 from a k j (.inl hk),mul_zero])]
  simp only [Matrix.mul_apply,Fin.sum_univ_one,Matrix.conjTranspose_apply,Nmov_last,
    Matrix.of_apply,B,N,compX,j]

theorem restore_third (a : Solved base h r C x)
    (inv : HasInverse fr L α β s (raw x)) :
    Pi3mov fr L α β s (raw x) * L.Xmat s h.val * Pi3mov fr L α β s (raw x) = 0 ∧
    compX (Nmov fr L α β s (raw x)) (L.Xmat s h.val) = 0 := by
  let g := Nmov_last fr L α β s (raw x)
  let X := L.Xmat s h.val
  let j := J n M
  let q := L19.q_col L
  let p := p_col L
  obtain ⟨v,_,hv,_,_⟩ := inv
  obtain ⟨out,hp,_,h2,h3⟩ := a.equations
  have b := a.data.rows
  have ce : g * box L.e = g := by
    have eq : box L.e = unitE L (Fin 1) := by
      ext i l; fin_cases i; fin_cases l; simp [box,unitE]
    rw [eq]
    exact (last_support b).right
  have rv : gᴴ * q * box v = box L.e := by
    ext i l
    fin_cases i; fin_cases l
    rw [Matrix.mul_apply,Fin.sum_univ_one]
    exact hv
  have split : (Pi2mov fr L α β s (raw x) + Pi3mov fr L α β s (raw x)) * q = q := by
    have t := congrArg (fun A => A * L19.q_col L) b.total
    dsimp only at t
    rw [Matrix.add_mul,Matrix.add_mul,exit_q out,zero_add,show L.I_e * L19.q_col L = _ from (q_sup L).left] at t
    rw [Matrix.add_mul]
    exact t
  suffices z : Pi3mov fr L α β s (raw x) * X * Pi3mov fr L α β s (raw x) = 0 from
    ⟨z,(comp_zero b.third).mpr z⟩
  refine Compression.Book.restore_diagonal (p := p*jᴴ) (q := q*jᴴ) (s := j*box s*jᴴ)
    (c := g*jᴴ) (a := j*compX g X*jᴴ) (v := j*box v*jᴴ)
    b.second.projection b.third.projection ?_ ?_ ?_ ?_ ?_ h2 ?_ ?_ (embed_proj L) ?_ ?_
  · rw [Matrix.star_eq_conjTranspose]
    exact L.Xmat_sa a.data.input.s_sa a.data.input.h_sa
  · rw [← Matrix.mul_assoc,split]
  · simp only [j,Matrix.mul_assoc,J_cancel_block]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    exact congrArg (fun A => A * (J n M)ᴴ) (Xq a.data.input)
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc qᴴ,show qᴴ * p = 0 from q_perp L,Matrix.zero_mul,Matrix.mul_zero]
  · rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,Matrix.mul_assoc,
      Matrix.mul_assoc,← Matrix.mul_assoc pᴴ,← Matrix.mul_assoc (pᴴ * _)]
    unfold p q
    rw [hp,Matrix.zero_mul,Matrix.mul_zero]
  · rw [← Matrix.mul_assoc,show _ * q = 0 from exit_q a.isolation.2.1,Matrix.zero_mul]
  · unfold comp
    rw [only_last h3]
    simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,j,Matrix.mul_assoc,J_cancel_block,g,X]
  · simp only [j,Matrix.mul_assoc,J_cancel_block]
    rw [← Matrix.mul_assoc,ce]
  · simp only [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,j,Matrix.mul_assoc,J_cancel_block]
    rw [← Matrix.mul_assoc q,← Matrix.mul_assoc gᴴ,← Matrix.mul_assoc gᴴ,rv]

/-- 扰动只在上排首格出现，故不损失维数因子。 -/
theorem X_diff_one (L : LocalModel m M) (s y : M) :
    opNorm (L.Xmat s y - L.Xmat s 0) ≤ ‖y‖ := by
  have entry (i j : Idx n) :
      (L.Xmat s y - L.Xmat s 0) i j =
        if j = Sum.inl 0 then (if i = Sum.inl 0 then y else 0) else 0 := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [LocalModel.Xmat,Matrix.diagonal_apply]
        intro he; exact (Fin.succ_ne_zero _ he.symm).elim
      | inr j => simp [LocalModel.Xmat]
    | inr i => cases j <;> simp [LocalModel.Xmat]
  refine (opNorm_le_sum _).trans ?_
  rw [Fintype.sum_eq_single (Sum.inl 0) (fun j hj => by simp [entry,hj]),
    Fintype.sum_eq_single (Sum.inl 0) (fun i hi => by simp [entry,hi])]
  simp [entry]

lemma range_norm {k : ℕ} {Y : Cols n k M} {P : Block n M} (a : ColorRows L Y P)
    (X : Block n M) : opNorm (P*X*P) ≤ opNorm (compX Y X) := by
  have b := row_norm a
  have t := mul_bound (mul_bound b (le_refl (opNorm (compX Y X)))) (adj_bound b)
  rw [one_mul,mul_one] at t
  convert t using 1
  simp only [← a.range_eq,compX,Matrix.mul_assoc]

theorem second_norm (a : Solved base h r C x) :
    let P := Pi2mov fr L α β s (raw x)
    let Z := Zmov fr L α β s (raw x) h.val
    let X := L.Xmat s h.val
    opNorm (Z*X*Z) ≤ opNorm (P*X*P) ∧
    opNorm (P*X*P) ≤ ‖h‖ + 2 * opNorm (L.Xmat s 0) * opNorm (U (raw x) - 1) := by
  have b := a.data.rows.second
  have t := mul_bound (le_refl (opNorm (U (raw x) - 1))) (row_norm base.second)
  rw [Matrix.sub_mul,Matrix.one_mul,mul_one] at t
  have d := triple_diff (row_norm b) (row_norm b) (row_norm base.second)
    (le_refl (opNorm (L.Xmat s 0))) (X_diff_one L s h.val) t t
  have z := (comp_zero base.second).mpr base.base.colors.zero2
  unfold compX at z
  rw [z,sub_zero] at d
  refine ⟨le_of_eq (congrArg opNorm a.equations.2.2.2.1.symm),
    (range_norm b _).trans (d.trans_eq ?_)⟩
  change ‖h.val‖ + _ + _ = ‖h.val‖ + _
  ring

def K_Z (m : DiagModel n) (C : ℝ) := 1 + 2 * modelBound m * (Real.exp 1 * C)

lemma K_Z_pos (m : DiagModel n) (hc : 0 < C) : 0 < K_Z m C := by
  have b := zero_le_one.trans (entry_one m)
  unfold K_Z modelBound
  positivity

theorem linear_norm (a : Solved base h r C x) :
    let Z := Zmov fr L α β s (raw x) h.val
    opNorm (Z * L.Xmat s h.val * Z) ≤ K_Z m C * ‖h‖ := by
  have d := second_norm a
  refine (d.1.trans d.2).trans ?_
  rw [K_Z,add_mul,one_mul,mul_assoc (2 * modelBound m)]
  exact add_le_add le_rfl (mul_le_mul
    (mul_le_mul_of_nonneg_left (X_bound a.data.input) (by norm_num))
    a.rotation (op_nonneg _) (mul_nonneg (by norm_num)
      ((op_nonneg _).trans (X_bound a.data.input))))

/-- 对角和使用原迹，未按矩阵大小归一。 -/
def matTr (tr : M →ₗ[ℝ] ℝ) (A : Block n M) : ℝ := ∑ i : Idx n, tr (A i i)

theorem matTr_X (tr : M →ₗ[ℝ] ℝ) (L : LocalModel m M) (s y : M) :
    matTr tr (L.Xmat s y) = tr y := blockTrace_Xmat tr L s y

theorem matTr_split (a : MovingRows fr L α β s Ω) (y : M) (hy : InCorner L.e y)
    (tr : M →ₗ[ℝ] ℝ) (cyc : ∀ u v, tr (u*v) = tr (v*u)) :
    let X := L.Xmat s y
    let P := Pi1mov fr L α Ω
    let B := Pi2mov fr L α β s Ω
    let D := Pi3mov fr L α β s Ω
    matTr tr X = matTr tr (P*X*P) + matTr tr (B*X*B) + matTr tr (D*X*D) := by
  let X := L.Xmat s y
  have hc (P : Block n M) (hp : Projection P) : matTr tr (P*X*P) = matTr tr (P*X) := by
    change blockTrace tr _ = blockTrace tr _
    rw [blockTrace_cyclic cyc,← mul_assoc,hp.sq]
  have add (A B : Block n M) : matTr tr (A+B) = matTr tr A + matTr tr B := by
    simp only [matTr,Matrix.add_apply,map_add,Finset.sum_add_distrib]
  dsimp only
  rw [hc _ a.first.projection,hc _ a.second.projection,hc _ a.third.projection,
    ← add,← add,← add_mul,← add_mul,a.total,matTr_X]
  simp [matTr,LocalModel.I_e,Matrix.diagonal_mul,X,LocalModel.Xmat,
    Fintype.sum_sum_type,Fin.sum_univ_succ,hy.1]

theorem color_trace {k : ℕ} {Y : Cols n k M} {P : Block n M} (a : ColorRows L Y P)
    (tr : M →ₗ[ℝ] ℝ) (cyc : ∀ u v, tr (u*v) = tr (v*u)) :
    matTr tr P = (k : ℝ) * tr L.e := by
  rw [matTr,← a.range_eq]
  calc
    _ = ∑ i, tr ((Yᴴ * Y) i i) := by
      simp only [Matrix.mul_apply,map_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => cyc _ _
    _ = _ := by simp [a.gram]

theorem color_traces (a : Solved base h r C x)
    (tr : M →ₗ[ℝ] ℝ) (cyc : ∀ u v, tr (u*v) = tr (v*u)) :
    matTr tr (Pi1mov fr L α (raw x)) = ((n : ℝ) - 3) * tr L.e ∧
    matTr tr (Pi2mov fr L α β s (raw x)) = (n : ℝ) * tr L.e ∧
    matTr tr (Zmov fr L α β s (raw x) h.val) = tr L.e ∧
    matTr tr (Pi3mov fr L α β s (raw x)) = 5 * tr L.e := by
  have b := a.data.rows
  refine ⟨?_,color_trace b.second tr cyc,a.data.automatic.trace tr cyc,?_⟩
  · have hn : 3 ≤ n := le_trans (by decide : 3 ≤ 4) (four_le fr)
    simpa [Nat.cast_sub hn] using color_trace b.first tr cyc
  · simpa using color_trace b.third tr cyc

/-- L27 的解及全部恢复等式。K_Z 只由 m 与位移常数 C 决定。 -/
structure Restored (base : MovingBase fr L α β s c₀ C₀ C_W C_inv C_R)
    (h : CornerSA L) (r C : ℝ) (x : SkewBlock L) : Prop extends Solved base h r C x where
  inverse : HasInverse fr L α β s (raw x)
  zero3 : Pi3mov fr L α β s (raw x) * L.Xmat s h.val * Pi3mov fr L α β s (raw x) = 0
  zeroN : compX (Nmov fr L α β s (raw x)) (L.Xmat s h.val) = 0
  zero1 : Pi1mov fr L α (raw x) * L.Xmat s h.val * Pi1mov fr L α (raw x) = 0
  second_eq : Pi2mov fr L α β s (raw x) * L.Xmat s h.val * Pi2mov fr L α β s (raw x) =
    Zmov fr L α β s (raw x) h.val * L.Xmat s h.val * Zmov fr L α β s (raw x) h.val
  exit1 : Pi1mov fr L α (raw x) * L.Qb = 0
  z_sub : Piece (Zmov fr L α β s (raw x) h.val) (Pi2mov fr L α β s (raw x))
  z_exitQ : Zmov fr L α β s (raw x) h.val * L.Qb = 0
  z_iso1 : Pi1mov fr L α (raw x) * L.Xmat s h.val * Zmov fr L α β s (raw x) h.val = 0
  z_iso1_adj : Zmov fr L α β s (raw x) h.val * L.Xmat s h.val * Pi1mov fr L α (raw x) = 0
  z_norm : let Z := Zmov fr L α β s (raw x) h.val
           opNorm (Z * L.Xmat s h.val * Z) ≤
             ‖h‖ + 2 * opNorm (L.Xmat s 0) * opNorm (U (raw x) - 1)
  z_linear : let Z := Zmov fr L α β s (raw x) h.val
             opNorm (Z * L.Xmat s h.val * Z) ≤ K_Z m C * ‖h‖
  z_trace : ∀ tr : M →ₗ[ℝ] ℝ, (∀ u v, tr (u*v) = tr (v*u)) →
    let Z := Zmov fr L α β s (raw x) h.val
    matTr tr (Z * L.Xmat s h.val * Z) = tr h.val

theorem restore (a : Solved base h r C x)
    (small : opNorm (U (raw x) - 1) * invBound fr α β < 1/2) : Restored base h r C x := by
  have inv := last_inverse base a.data.rows small
  obtain ⟨z3,zN⟩ := restore_third a inv
  obtain ⟨out,_,z1,eq2,_⟩ := a.equations
  obtain ⟨sub,ex,iso⟩ := a.isolation
  have b := second_norm a
  refine ⟨a,inv,z3,zN,z1,eq2,out,sub,ex,iso,?_,b.1.trans b.2,linear_norm a,?_⟩
  · have sa : star (L.Xmat s h.val) = L.Xmat s h.val :=
      L.Xmat_sa a.data.input.s_sa a.data.input.h_sa
    simpa only [star_mul,star_zero,sub.proj.sa,a.data.rows.first.projection.sa,sa,mul_assoc]
      using congrArg star iso
  intro tr cyc
  have t := matTr_split a.data.rows h.val a.data.input.h_corner tr cyc
  have hz : matTr tr (0 : Block n M) = 0 := by simp [matTr]
  dsimp only at t
  rw [matTr_X,z1,z3,eq2,hz,zero_add,add_zero] at t
  exact t.symm

theorem Restored.centered (a : Restored base h r C x)
    (tr : M →ₗ[ℝ] ℝ) (cyc : ∀ u v, tr (u*v) = tr (v*u)) (ht : tr h.val = 0) :
    let Z := Zmov fr L α β s (raw x) h.val
    matTr tr (Z * L.Xmat s h.val * Z) = 0 := (a.z_trace tr cyc).trans ht

theorem Restored.small_Z (a : Restored base h r C x) (hc : 0 < C) {δ_Z : ℝ}
    (hh : ‖h‖ < δ_Z / K_Z m C) :
    let Z := Zmov fr L α β s (raw x) h.val
    opNorm (Z * L.Xmat s h.val * Z) < δ_Z :=
  a.z_linear.trans_lt (by rw [mul_comm]; exact (lt_div_iff₀ (K_Z_pos m hc)).mp hh)

/-- 先缩小逆的半径，最后才使用任意指定的第二色容差。 -/
def invRadius (fr : RealFrame m) (α β C : ℝ) :=
  (1/2) / (Real.exp 1 * C * invBound fr α β)

theorem restore_of_small (a : Solved base h r C x) (hc : 0 < C)
    (hh : ‖h‖ < invRadius fr α β C) : Restored base h r C x := by
  have hi := base.base.inverse.2.2.2.1
  apply restore a
  refine (mul_le_mul_of_nonneg_right a.rotation hi.le).trans_lt ?_
  rw [mul_comm _ ‖h‖,mul_assoc]
  exact (lt_div_iff₀ (by positivity : 0 < Real.exp 1 * C * invBound fr α β)).mp hh

/-- §7.14。保留任意足够小的正 α, β，所有常数在选择角、s 和 h 之前固定。 -/
theorem result (fr : RealFrame m) (good : FrameGood fr) (δ_Z : ℝ) (hz : 0 < δ_Z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ →
      L24.Small fr α β ∧ L26.WLower fr α β ∧
      ∃ c₀ C₀ C_W C_inv C_R r₀ c_inv C c : ℝ, ScalarBase fr α β c₀ C₀ ∧
        0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧ modelBound m ≤ C_W ∧
        0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧ 0 < c_inv ∧ c_inv < radiusH C_W C_R ∧
        0 < C ∧ 0 < K_Z m C ∧ 0 < c ∧ c = min c_inv (δ_Z / K_Z m C) ∧
        ∀ {A : Type u} [CStarAlgebra A] (K : LocalModel m A) (v y : A), K.Input v y →
          ∃ p : MovingBase fr K α β v c₀ C₀ C_W C_inv C_R, CornerTrace K →
            ∀ h : CornerSA K, ‖h‖ < c → ∃ x : SkewBlock K, Restored p h r₀ C x ∧
              let Z := Zmov fr K α β v (raw x) h.val
              opNorm (Z * K.Xmat v h.val * Z) < δ_Z := by
  obtain ⟨δ,hδ,hδ',H⟩ := L27.result.{u} fr good
  refine ⟨δ,hδ,hδ',?_⟩
  intro a b ha ha' hb hb'
  obtain ⟨hs,hl,l,d,w,i,t,r₀,c,C,hbase,h₁,h₂,hw,hi,ht,hm,ho,ho',hc,hc',hC,G⟩ :=
    H a b ha ha' hb hb'
  have hI : 0 < invRadius fr a b C := by
    have k := L17.bound_pos fr a b
    unfold invRadius invBound
    positivity
  have k := K_Z_pos m hC
  have cp := lt_min hc hI
  refine ⟨hs,hl,l,d,w,i,t,r₀,min c (invRadius fr a b C),C,_,hbase,h₁,h₂,hw,hi,ht,hm,
    ho,ho',cp,(min_le_left ..).trans_lt hc',hC,k,lt_min cp (div_pos hz k),rfl,?_⟩
  intro A inst K v y hy
  obtain ⟨p,F⟩ := G K v y hy
  refine ⟨p,?_⟩
  intro tr h hh
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hh
  obtain ⟨h₅,h₆⟩ := lt_min_iff.mp h₃
  obtain ⟨x,sol⟩ := F tr h h₅
  have a' := restore_of_small sol hC h₆
  exact ⟨x,a',a'.small_Z hC h₄⟩

/-- 仅在构造角迹时调用 T01。 -/
theorem result_II1 (fr : RealFrame m) (good : FrameGood fr) (δ_Z : ℝ) (hz : 0 < δ_Z) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ α β : ℝ, 0 < α → α < δ → 0 < β → β < δ →
      L24.Small fr α β ∧ L26.WLower fr α β ∧
      ∃ c₀ C₀ C_W C_inv C_R r₀ c_inv C c : ℝ, ScalarBase fr α β c₀ C₀ ∧
        0 < c₀ ∧ c₀ ≤ C₀ ∧ 0 < C_W ∧ 0 < C_inv ∧ 0 < C_R ∧ modelBound m ≤ C_W ∧
        0 < r₀ ∧ r₀ < radiusΩ C_W C_R ∧ 0 < c_inv ∧ c_inv < radiusH C_W C_R ∧
        0 < C ∧ 0 < K_Z m C ∧ 0 < c ∧ c = min c_inv (δ_Z / K_Z m C) ∧
        ∀ {A : Type u} [CStarAlgebra A] [WStarAlgebra A] (K : LocalModel m A) (v y : A), K.Input v y →
          ∃ p : MovingBase fr K α β v c₀ C₀ C_W C_inv C_R,
            ∀ factor : II1 A, 0 < factor.tr K.e →
            ∀ h : CornerSA K, ‖h‖ < c → ∃ x : SkewBlock K, Restored p h r₀ C x ∧
              let Z := Zmov fr K α β v (raw x) h.val
              opNorm (Z * K.Xmat v h.val * Z) < δ_Z := by
  obtain ⟨δ,hδ,hδ',H⟩ := result.{u} fr good δ_Z hz
  refine ⟨δ,hδ,hδ',?_⟩
  intro a b ha ha' hb hb'
  obtain ⟨hs,hl,l,d,w,i,t,r₀,c₁,C,c,hbase,h₁,h₂,hw,hi,ht,hm,ho,ho',hc,hc',hC,hk,cp,ce,G⟩ :=
    H a b ha ha' hb hb'
  refine ⟨hs,hl,l,d,w,i,t,r₀,c₁,C,c,hbase,h₁,h₂,hw,hi,ht,hm,ho,ho',hc,hc',hC,hk,cp,ce,?_⟩
  intro A inst instW K v y hy
  obtain ⟨p,F⟩ := G K v y hy
  exact ⟨p,fun factor he => F (CornerTrace.ofII1 factor he)⟩

section Lift
open L13 (flat lift orderIdx)
variable {v : Idx n → M} {e : M}

lemma lift_sum (v : Idx n → M) (A : Block n M) :
    lift v A = ∑ i, ∑ j, v i * A i j * star (v j) := by
  rw [← (orderIdx n).sum_comp (fun i => ∑ j, v i * A i j * star (v j))]
  unfold lift U07.assemble
  refine Finset.sum_congr rfl fun i _ => ?_
  exact (orderIdx n).sum_comp (fun j => v (orderIdx n i) * A (orderIdx n i) j * star (v j))

lemma lift_zero (v : Idx n → M) : lift v 0 = 0 := by simp [lift_sum]

lemma lift_add (v : Idx n → M) (A B : Block n M) :
    lift v (A+B) = lift v A + lift v B := by
  simp only [lift_sum,Matrix.add_apply,mul_add,add_mul,Finset.sum_add_distrib]

lemma lift_unit (cf : U07.ColFrame L.e (flat v)) :
    lift v L.I_e = U07.frameProj (flat v) := by
  unfold lift U07.assemble U07.frameProj
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i]
  · simp [L13.flatten,LocalModel.I_e,cf.onSrc]
  · intro j hj
    simp [L13.flatten,LocalModel.I_e,Matrix.diagonal_apply,Ne.symm hj]

lemma lift_trace (cf : U07.ColFrame L.e (flat v)) {A : Block n M} (ha : Supported L A)
    (tr : M →ₗ[ℝ] ℝ) (cyc : ∀ u w, tr (u*w) = tr (w*u)) :
    tr (lift v A) = matTr tr A := by
  rw [matTr,← (orderIdx n).sum_comp (fun i => tr (A i i)),lift,U07.assemble,map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum,Fintype.sum_eq_single i]
  · rw [cyc,← mul_assoc,cf.gram,if_pos rfl]
    exact congrArg tr (ha _ _).1
  · intro j hj
    rw [cyc,← mul_assoc,cf.gram,if_neg hj,zero_mul,map_zero]

/-- 以一行 v 实现 lift，行范数由终投影控制。 -/
theorem lift_norm (cf : U07.ColFrame e (flat v)) (A : Block n M) :
    ‖lift v A‖ ≤ opNorm A := by
  let V : Matrix (Fin 1) (Idx n) M := Matrix.of fun _ i => v i
  have gram : V * Vᴴ = box (U07.frameProj (flat v)) := by
    ext i j
    exact ((orderIdx n).sum_comp (fun l => v l * star (v l))).symm
  have b : opNorm V ≤ 1 := by
    have t := op_sq V
    rw [gram] at t
    have g := (opNorm_le_sum (box (U07.frameProj (flat v))))
    simp only [Fin.sum_univ_one,box,Matrix.of_apply] at g
    nlinarith [t.trans (g.trans (proj_norm cf.projection))]
  have eq : lift v A = (V * A * Vᴴ) 0 0 := by
    rw [lift_sum]
    simp only [Matrix.mul_apply,V,Matrix.of_apply,Matrix.conjTranspose_apply,Finset.sum_mul]
    exact Finset.sum_comm
  rw [eq]
  exact (norm_entry _ 0 0).trans (by
    simpa only [one_mul,mul_one] using
      mul_bound (mul_bound b (le_refl (opNorm A))) (adj_bound b))

lemma color_support {k : ℕ} {Y : Cols n k M} {P : Block n M} (a : ColorRows L Y P) :
    Supported L P := by
  rw [← a.range_eq]
  exact (row_sup a).mul (row_sup a).adj

lemma lift_orth (cf : U07.ColFrame L.e (flat v)) {A B : Block n M}
    (b : Supported L B) (ab : A*B=0) : lift v A * lift v B = 0 := by
  rw [L13.lift_mul cf A B b,ab,lift_zero]

/-- 原代数中的四个投影与残差。B 是矩阵残差的范数。 -/
structure Lifted (tr : M →ₗ[ℝ] ℝ) (Q Y e y P P₁ P₂ d₀ Z : M) (n : ℕ) (B : ℝ) : Prop where
  first : Piece P₁ P
  second : Piece P₂ P
  third : Piece d₀ P
  kernel : Piece Z P
  sub : Piece Z P₂
  total : P₁ + P₂ + d₀ = P
  orth12 : P₁ * P₂ = 0
  orth13 : P₁ * d₀ = 0
  orth23 : P₂ * d₀ = 0
  zero1 : comp P₁ Y = 0
  zeroThird : comp d₀ Y = 0
  second_eq : comp P₂ Y = comp Z Y
  exit1 : (Q-P) * Y * P₁ = 0
  exit : (Q-P) * Y * Z = 0
  iso : P₁ * Y * Z = 0
  iso_adj : Z * Y * P₁ = 0
  traceZ : tr Z = tr e
  traceThird : tr d₀ = 5 * tr e
  traceFirst : tr P₁ = ((n : ℝ) - 3) * tr e
  traceSecond : tr P₂ = (n : ℝ) * tr e
  trace : tr (comp Z Y) = tr y
  centered : tr y = 0 → tr (comp Z Y) = 0
  norm : ‖comp Z Y‖ ≤ B

/-- 坐标提升只需列组、压缩矩阵和原来的两条边界。 -/
theorem lifted_core (a : Restored base h r C x) (cf : U07.ColFrame L.e (flat v))
    (Q Y : M) (matrix : L13.coords v Y = L.Xmat s h.val)
    (out : let P := U07.frameProj (flat v)
           let q := L13.liftCols v L.Qb 0
           let b := L13.liftCols v L.Qb 1
           (Q-P)*Y*P = (Q-P)*Y*(q*star q + b*star b))
    (tr : M →ₗ[ℝ] ℝ) (cyc : ∀ u w, tr (u*w) = tr (w*u)) :
    let Z := Zmov fr L α β s (raw x) h.val
    Lifted tr Q Y L.e h.val (U07.frameProj (flat v))
      (lift v (Pi1mov fr L α (raw x))) (lift v (Pi2mov fr L α β s (raw x)))
      (lift v (Pi3mov fr L α β s (raw x))) (lift v Z) n (opNorm (Z * L.Xmat s h.val * Z)) := by
  let P := U07.frameProj (flat v)
  let Z := Zmov fr L α β s (raw x) h.val
  let X := L.Xmat s h.val
  have sx : Supported L X := by
    unfold X
    rw [← matrix]
    intro i j
    have f := U07.coords_inCorner cf cf Y ((orderIdx n).symm i) ((orderIdx n).symm j)
    simpa only [L13.coords_flat,L13.flatten,Matrix.submatrix_apply,Equiv.apply_symm_apply] using f
  have middle (A B : Block n M) (hb : Supported L B) :
      lift v A * Y * lift v B = lift v (A * X * B) := by
    have left : lift v A * P = lift v A := (U07.assemble_support cf cf (L13.flatten A)).2
    have right : P * lift v B = lift v B := (U07.assemble_support cf cf (L13.flatten B)).1
    have mx : lift v X = comp P Y := (congrArg (lift v) matrix.symm).trans (L13.lift_coords v Y)
    rw [← L13.lift_mul cf _ B hb,← L13.lift_mul cf A X sx,mx,comp,← mul_assoc,
      ← mul_assoc,left,mul_assoc _ P,right]
  have exit (A : Block n M) (pa : Piece (lift v A) P) (u : A*L.Qb = 0) :
      (Q-P)*Y*lift v A = 0 := by
    have block (j : Fin 2) : star (L13.liftCols v L.Qb j) * lift v A = 0 := by
      have t : lift v A * L13.liftCols v L.Qb j = 0 := by
        rw [L13.lift_mul_cols cf A L.Qb (Q_sup L) j,u]
        simp [L13.liftCols]
      simpa only [star_mul,pa.proj.sa,star_zero] using congrArg star t
    dsimp only at out
    rw [← pa.left,← mul_assoc,out,mul_assoc,add_mul,
      mul_assoc (L13.liftCols v L.Qb 0),mul_assoc (L13.liftCols v L.Qb 1),
      block,block,mul_zero,mul_zero,add_zero,mul_zero]
  have b := a.data.rows
  have s₁ := color_support b.first
  have s₂ := color_support b.second
  have s₃ := color_support b.third
  have sz : Supported L Z := color_support a.data.automatic.residual
  have p₁ := L13.lift_projection cf b.first.projection s₁
  have p₂ := L13.lift_projection cf b.second.projection s₂
  have p₃ := L13.lift_projection cf b.third.projection s₃
  have pz := L13.lift_projection cf a.z_sub.proj sz
  have ez : comp (lift v Z) Y = lift v (Z*X*Z) := middle _ _ sz
  have tz : tr (comp (lift v Z) Y) = tr h.val := by
    rw [ez,lift_trace cf ((sz.mul sx).mul sz) tr cyc]
    exact a.z_trace tr cyc
  obtain ⟨t₁,t₂,tz',t₃⟩ := color_traces a.toSolved tr cyc
  refine ⟨p₁,p₂,p₃,pz,⟨pz.proj,?_,?_⟩,?_,lift_orth cf s₂ b.orth12,
    lift_orth cf s₃ b.orth13,lift_orth cf s₃ b.orth23,?_,?_,?_,exit _ p₁ a.exit1,
    exit _ pz a.z_exitQ,?_,?_,(lift_trace cf sz tr cyc).trans tz',
    (lift_trace cf s₃ tr cyc).trans t₃,(lift_trace cf s₁ tr cyc).trans t₁,
    (lift_trace cf s₂ tr cyc).trans t₂,tz,fun ht => tz.trans ht,?_⟩
  · rw [L13.lift_mul cf _ _ s₂,a.z_sub.right]
  · rw [L13.lift_mul cf _ _ sz,a.z_sub.left]
  · rw [← lift_add,← lift_add,b.total,lift_unit (L := L) cf]
  · rw [comp,middle _ _ s₁]
    unfold X
    rw [a.zero1,lift_zero]
  · rw [comp,middle _ _ s₃]
    unfold X
    rw [a.zero3,lift_zero]
  · rw [ez,comp,middle _ _ s₂]
    exact congrArg (lift v) a.second_eq
  · rw [middle _ _ sz]
    exact (congrArg (lift v) a.z_iso1).trans (lift_zero _)
  · rw [middle _ _ s₁]
    exact (congrArg (lift v) a.z_iso1_adj).trans (lift_zero _)
  · rw [ez]
    exact lift_norm cf _

section Main
variable [WStarAlgebra M] {F : II1 M} {w : U37.MomentData n} {d : U37.ScalarModel w}
    {Q R D Y p q z : M}

def mainH (mi : L13.MainInterface F d Q R D Y e p q z) :
    CornerSA (L13.model d mi.colFrame.proj) :=
  ⟨L13.h R Y p,mi.input.h_corner,mi.input.h_sa⟩

/-- L13.s 使用原有的极分解。提升本身只用列组、有限矩阵和边界等式。 -/
theorem lifted_main (mi : L13.MainInterface F d Q R D Y e p q z)
    {f : RealFrame (DiagModel.ofScalarModel d)}
    {b : MovingBase f (L13.model d mi.colFrame.proj) α β (L13.s F R D Y p)
      c₀ C₀ C_W C_inv C_R}
    {t : SkewBlock (L13.model d mi.colFrame.proj)}
    (a : Restored b (mainH mi) r C t) :
    let K := L13.model d mi.colFrame.proj
    let V := L13.frame d R D Y p q z
    let u := L13.s F R D Y p
    let y := L13.h R Y p
    let Z := Zmov f K α β u (raw t) y
    let Z_act := lift V Z
    let d₀_act := lift V (Pi3mov f K α β u (raw t))
    let P1_act := lift V (Pi1mov f K α (raw t))
    let P2_act := lift V (Pi2mov f K α β u (raw t))
    Lifted F.tr Q Y e y (L13.P_main d R D Y p q z) P1_act P2_act d₀_act Z_act n
      (opNorm (Z * K.Xmat u y * Z)) ∧ F.tr (comp Z_act Y) = 0 := by
  have out :
      let K := L13.model d mi.colFrame.proj
      let V := L13.frame d R D Y p q z
      let P := L13.P_main d R D Y p q z
      let q' := L13.liftCols V K.Qb 0
      let b' := L13.liftCols V K.Qb 1
      (Q-P)*Y*P = (Q-P)*Y*(q'*star q' + b'*star b') := by
    dsimp only
    rw [mi.outletQ,mi.outletB]
    exact mi.exit
  have g := lifted_core a mi.colFrame Q Y mi.matrix out F.tr F.traceFacts.cyclic
  exact ⟨g,g.centered mi.trace⟩

end Main
end Lift
end
end Compression.Work.L28
