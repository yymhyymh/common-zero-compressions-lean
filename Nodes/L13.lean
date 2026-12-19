import Approved
import Nodes.U38
import Nodes.L12
import Nodes.L14

/-! 下册 §4.6–4.7。先选活动对及可用投影，矩列只在最后的全称蕴含中出现。
U07 的指标是 Fin，故在此以 finSumFinEquiv 对接 L14 的两排。 -/
open Compression Compression.Book Compression.Library
open scoped Matrix
namespace Compression.Work.L13
open L14 (Idx Block Cols)
open U35 (H T S)
open U37 (MomentData ScalarModel)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M : Type*} [CStarAlgebra M] {n : ℕ} {a : MomentData n}
  {Q R L Y e p q z : M}

/-- 先上排后下排，每排的第 0 个指标留给活动列。 -/
def frame (d : ScalarModel a) (R L Y p q z : M) : Idx n → M :=
  Sum.elim (Fin.cons p (d.upperCols R (T R L Y) z))
    (Fin.cons q (d.lowerCols R (T R L Y) z))

@[simp] theorem frame_p (d : ScalarModel a) :
    frame d R L Y p q z (Sum.inl 0) = p := rfl
@[simp] theorem frame_q (d : ScalarModel a) :
    frame d R L Y p q z (Sum.inr 0) = q := rfl
@[simp] theorem frame_upper (d : ScalarModel a) (i : Fin n) :
    frame d R L Y p q z (Sum.inl i.succ) = d.upperCols R (T R L Y) z i := rfl
@[simp] theorem frame_lower (d : ScalarModel a) (i : Fin n) :
    frame d R L Y p q z (Sum.inr i.succ) = d.lowerCols R (T R L Y) z i := rfl

abbrev orderIdx (n : ℕ) : Fin ((n+1)+(n+1)) ≃ Idx n := finSumFinEquiv.symm
def flat (v : Idx n → M) := v ∘ orderIdx n
def flatten (A : Block n M) := A.submatrix (orderIdx n) (orderIdx n)
def coords (v : Idx n → M) (Y : M) : Block n M :=
  Matrix.of fun i j => star (v i) * Y * v j
def lift (v : Idx n → M) (A : Block n M) : M :=
  U07.assemble (flat v) (flat v) (flatten A)
def liftCols {k : ℕ} (v : Idx n → M) (B : Cols n k M) (j : Fin k) : M :=
  ∑ i, v i * B i j
abbrev P_main (d : ScalarModel a) (R L Y p q z : M) :=
  U07.frameProj (flat (frame d R L Y p q z))

def model (d : ScalarModel a) (he : Projection e) :
    L14.LocalModel (L14.DiagModel.ofScalarModel d) M := ⟨e, he⟩

theorem coords_flat (v : Idx n → M) (Y : M) :
    U07.coords (flat v) (flat v) Y = flatten (coords v Y) := rfl

theorem lift_coords (v : Idx n → M) (Y : M) :
    lift v (coords v Y) = comp (U07.frameProj (flat v)) Y := by
  rw [lift, ← coords_flat]
  simp only [U07.assemble, U07.coords, Matrix.of_apply, comp, U07.frameProj,
    Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem lift_mul {v : Idx n → M} (hv : U07.ColFrame e (flat v)) (A B : Block n M)
    (hb : ∀ i j, InCorner e (B i j)) : lift v A * lift v B = lift v (A * B) := by
  unfold lift flatten
  rw [U07.assemble_mul _ _ hv _ (B := B.submatrix (orderIdx n) (orderIdx n))
    (fun i j => hb _ _), Matrix.submatrix_mul_equiv]

theorem lift_star (v : Idx n → M) (A : Block n M) :
    star (lift v A) = lift v Aᴴ := by
  rw [lift, lift, flatten, U07.star_assemble, Matrix.conjTranspose_submatrix]; rfl

theorem lift_mul_cols {v : Idx n → M} (hv : U07.ColFrame e (flat v))
    {k : ℕ} (A : Block n M) (B : Cols n k M) (hb : ∀ i j, InCorner e (B i j))
    (j : Fin k) : lift v A * liftCols v B j = liftCols v (A * B) j := by
  have comb (C : Cols n k M) :
      liftCols v C j = ∑ i, flat v i * C (orderIdx n i) j :=
    ((orderIdx n).sum_comp (fun i => v i * C i j)).symm
  have row (i) : star (flat v i) * liftCols v B j = B (orderIdx n i) j := by
    rw [comb, Finset.mul_sum, Fintype.sum_eq_single i]
    · rw [← mul_assoc, (hv.equivBy i).initial, (hb _ j).1]
    · intro l hl
      rw [← mul_assoc, hv.gram, if_neg (Ne.symm hl), zero_mul]
  rw [lift, U07.assemble, Finset.sum_mul, comb (A * B)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Matrix.mul_apply, ← (orderIdx n).sum_comp, Finset.mul_sum]
  simp only [mul_assoc, row, flatten, Matrix.submatrix_apply]

theorem frame_sum (d : ScalarModel a) (R L Y p q z : M) :
    P_main d R L Y p q z = U38.P₀ p q + U38.Pz d R (T R L Y) z := by
  let v := frame d R L Y p q z
  change (∑ i, v (orderIdx n i) * star (v (orderIdx n i))) = _
  rw [(orderIdx n).sum_comp (fun i => v i * star (v i)), Fintype.sum_sum_type,
    Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [v, frame, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, Fin.cons_succ,
    U38.P₀, U38.Pz, ScalarModel.R_z, ScalarModel.L_z, U07.frameProj]
  abel

variable [WStarAlgebra M] {F : II1 M} {w loss : ℝ} {d : ScalarModel a}

abbrev h (R Y p : M) := star p * H R Y * p
abbrev s (F : II1 M) (R L Y p : M) := F.modulus (T R L Y * p)

/-- 在半角内 σ = 2 F.tr。若 σ(e) = r，则全迹 F.tr e = r/2。 -/
def σ (F : II1 M) (x : M) : ℝ := 2 * F.tr x

theorem sigma_corner {E : M} (half : F.tr E = 1/2) (x : M) :
    F.cornerTr E x = σ F x := by rw [F.cornerTr_apply, half, σ]; ring

theorem mass_iff {r : ℝ} (hr : σ F e = r) :
    F.tr e = r/2 ∧
    ((F.rk (H R Y) < F.tr e ∧ F.tr e ≤ min (F.tr R) (F.tr L)) ↔
      (2 * F.rk (H R Y) < r ∧ r ≤ min (σ F R) (σ F L))) := by
  simp only [σ, le_min_iff] at *
  constructor
  · linarith
  · constructor <;> rintro ⟨a₁,a₂,a₃⟩ <;> exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 预先避让。禁区是两串左支撑的真正上确界。 -/

abbrev Avoid (n : ℕ) (R L Y p q z : M) :=
  U38.Powers n R (T R L Y) (star p) (star q) z

def excluded (F : II1 M) (n : ℕ) (R L Y p q : M) : Set M :=
  let W := fun j : Fin n => U37.spow R (S R L Y) j.val
  Set.range (fun j => F.ls (W j * p)) ∪
    Set.range (fun j => F.ls (W j * star (T R L Y) * q))

structure Available (F : II1 M) (n : ℕ) (R L Y e p q ok : M) : Prop where
  piece : Piece ok R
  removed : ProjSup (excluded F n R L Y p q) (R - ok)
  lossFull : F.tr R - F.tr ok ≤ 2 * (n : ℝ) * F.tr e
  lossHalf : σ F R - σ F ok ≤ 2 * (n : ℝ) * σ F e
  avoid : ∀ z, ok * z = z → Avoid n R L Y p q z
  iff_input : ∀ {a : MomentData n} {z}, U37.Input a R L (T R L Y) e z →
    (ok * z = z ↔ Avoid n R L Y p q z)

include F in
private theorem finite_join {D : Set M} (fin : D.Finite) (pr : ∀ x ∈ D, Projection x) :
    ∃ J, ProjSup D J := by
  induction D, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨0, ⟨⟨zero_mul _, star_zero _⟩, by simp,
      fun _ _ _ => ⟨⟨zero_mul _, star_zero _⟩, zero_mul _, mul_zero _⟩⟩⟩
  | @insert x D _ _ ih =>
    obtain ⟨B,hB⟩ := ih (fun y hy => pr y (Set.mem_insert_of_mem _ hy))
    obtain ⟨J,hJ,_⟩ := U06.join F (pr x (by simp)) hB.proj
    refine ⟨J,hJ.proj,?_,?_⟩
    · rintro y (rfl|hy)
      · exact hJ.upper _ (by simp)
      · exact (hB.upper y hy).trans (hJ.upper _ (by simp))
    · intro C hc upper
      apply hJ.least _ hc
      rintro y (rfl|hy)
      · exact upper _ (by simp)
      · obtain rfl := Set.mem_singleton_iff.mp hy
        exact hB.least _ hc fun y hy => upper y (Set.mem_insert_of_mem _ hy)

private theorem ls_perp {x u : M} (hu : Projection u) (hz : star x * u = 0) :
    F.ls x * u = 0 := by
  have ux : u * x = 0 := by
    simpa only [star_mul, hu.sa, star_star, star_zero] using congrArg star hz
  have hu' : Piece u 1 := ⟨hu, mul_one _, one_mul _⟩
  have t := ((F.ls_spec x).least _ (hu'.compl ⟨one_mul _,star_one _⟩).proj
    (by rw [sub_mul, one_mul, ux, sub_zero])).right
  rw [mul_sub, mul_one] at t
  exact sub_eq_self.mp t

theorem available (rows : U35.Rows F Y Q R L w loss)
    (pair : U36.ActivePair F R L Y e p q) (n : ℕ) :
    ∃ ok, Available F n R L Y e p q ok := by
  let W := fun j : Fin n => U37.spow R (S R L Y) j.val
  have wr (j : Fin n) : W j * R = W j := by
    have aux (i : ℕ) : U37.spow R (S R L Y) i * R = U37.spow R (S R L Y) i := by
      induction i with
      | zero => exact rows.projR.sq
      | succ i ih => rw [U37.spow, mul_assoc, ih]
    exact aux _
  have sa (j : Fin n) : star (W j) = W j := by
    have a₀ : star (W j) * R = W j := U37.spow_mul rows.projR rows.sourceT j.val 0
    have a₁ : R * W j = W j := by
      simpa only [U37.spow, rows.projR.sa, zero_add] using
        U37.spow_mul rows.projR rows.sourceT 0 j.val
    rwa [show star (W j) * R = star (W j) by
      simpa only [star_mul, rows.projR.sa] using congrArg star a₁] at a₀
  have rng (j : Fin n) : R * W j = W j := by
    simpa only [star_mul, sa, rows.projR.sa] using congrArg star (wr j)
  let D := excluded F n R L Y p q
  have sub : ∀ x ∈ D, Piece x R := by
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact (F.ls_spec (W j * p)).least R rows.projR (by rw [← mul_assoc, rng])
    · exact (F.ls_spec (W j * star (T R L Y) * q)).least R rows.projR
        (by rw [← mul_assoc, ← mul_assoc, rng])
  obtain ⟨J,sup⟩ := finite_join (F := F) (D := D)
    ((Set.finite_range _).union (Set.finite_range _)) (fun x hx => (sub x hx).proj)
  have jr := sup.least R rows.projR sub
  have ok := jr.compl rows.projR
  have eq (j : Fin n) (x : M) :
      (star (W j * p) * x = 0 ∧ star (W j * star (T R L Y) * q) * x = 0) ↔
      (star p * U37.upperPower R (T R L Y) x j.val = 0 ∧
       star q * U37.lowerPower R (T R L Y) x j.val = 0) := by
    simp only [star_mul, star_star, sa, mul_assoc, U37.upperPower, U37.lowerPower]
    rfl
  have kill {u : M} (hu : Projection u) (hz : Avoid n R L Y p q u) : J * u = 0 := by
    apply F.sup_annihilates sup
    rintro _ (⟨j,rfl⟩|⟨j,rfl⟩)
    · exact ls_perp hu ((eq j u).mpr (hz j)).1
    · exact ls_perp hu ((eq j u).mpr (hz j)).2
  have safe (x : M) (hx : (R-J) * x = x) : Avoid n R L Y p q x := by
    have jx : J * x = 0 := by rw [← hx, ← mul_assoc, mul_sub, jr.right, jr.proj.sq, sub_self, zero_mul]
    have aux {v : M} (hv : F.ls v ∈ D) : star v * x = 0 := by
      have fix : J * v = v := by rw [← (F.ls_spec v).fix, ← mul_assoc, (sup.upper _ hv).left]
      rw [← fix, star_mul, jr.proj.sa, mul_assoc, jx, mul_zero]
    exact fun j => (eq j x).mp ⟨aux (Or.inl ⟨j,rfl⟩), aux (Or.inr ⟨j,rfl⟩)⟩
  obtain ⟨u,hu,ht,hz⟩ := U38.avoidActive F n (T R L Y)
    (show Piece R R from ⟨rows.projR,rows.projR.sq,rows.projR.sq⟩) pair
  have ju := kill hu.proj (hz u hu.proj.sq)
  have up : Piece u (R-J) := ⟨hu.proj, by rw [mul_sub, hu.right,
    rev_prod jr.proj hu.proj ju, sub_zero], by rw [sub_mul, hu.left, ju, sub_zero]⟩
  have bound := ht.trans (F.piece_trace up ok.proj)
  refine ⟨R-J,ok,by rw [sub_sub_cancel]; exact sup,by linarith only [bound],
    by unfold σ; linarith only [bound],safe,?_⟩
  intro a z i
  refine ⟨safe z,fun az => ?_⟩
  have fix : z * star z * z = z := by rw [mul_assoc, i.isometry, i.ze]
  have pr : Projection (z * star z) := ⟨by rw [← mul_assoc, fix],by rw [star_mul, star_star]⟩
  have jz : J * z = 0 := by rw [← fix, ← mul_assoc, kill pr (az.mul _), zero_mul]
  rw [sub_mul, i.rz, jz, sub_zero]

/-! ### (4.8) 的实际列与矩阵元 -/

omit [WStarAlgebra M] in
private theorem entry_zero {A B x y : M} (pa : Projection A) (ax : A*x=x)
    (by' : B*y=y) (ab : A*B=0) (cross : A*Y*B=0) :
    star x * y = 0 ∧ star x * Y * y = 0 := by
  have xa : star x * A = star x := by simpa only [star_mul,pa.sa] using congrArg star ax
  constructor
  · rw [← xa, ← by', mul_assoc, ← mul_assoc A, ab, zero_mul, mul_zero]
  · rw [← xa, ← by', mul_assoc, mul_assoc, ← mul_assoc A, ← mul_assoc (A*Y), cross, zero_mul, mul_zero]

private theorem entries (g : U38.MainGroup F d R L Y (T R L Y) e p q e z) :
    U07.ColFrame e (flat (frame d R L Y p q z)) ∧
    coords (frame d R L Y p q z) Y = (model d g.active.frame.proj).Xmat
      (s F R L Y p) (h R Y p) := by
  let t := T R L Y
  let U := d.upperCols R t z
  let V := d.lowerCols R t z
  let A := U38.P₀ p q
  let B := U38.Pz d R t z
  have c := g.active
  have o := g.ordinary
  have r := o.realization
  have ap : Projection A := merge_proj c.pPiece.proj c.qPiece.proj c.projOrth
  have bp : Projection B := o.piece.proj
  have af (i : Fin 2) : A * ![p,q] i = ![p,q] i := by
    rw [show A = _ from c.frameProj.symm, c.frame.fix]
  have fp : A * p = p := af 0
  have fq : A * q = q := af 1
  have fu (i : Fin n) : B * U i = U i := by
    have f : d.R_z R t z * U i = U i := r.upper.fix i
    have k : B * d.R_z R t z = d.R_z R t z := by
      unfold B
      rw [U38.Pz, add_mul, r.pieceR.proj.sq,
        rev_prod r.pieceR.proj r.pieceL.proj r.orthogonal, add_zero]
    rw [← f, ← mul_assoc, k]
  have fv (i : Fin n) : B * V i = V i := by
    have f : d.L_z R t z * V i = V i := r.lower.fix i
    have k : B * d.L_z R t z = d.L_z R t z := by
      unfold B
      rw [U38.Pz, add_mul, r.orthogonal, r.pieceL.proj.sq, zero_add]
    rw [← f, ← mul_assoc, k]
  have pu i := entry_zero ap fp (fu i) g.orth g.cross
  have pv i := entry_zero ap fp (fv i) g.orth g.cross
  have qu i := entry_zero ap fq (fu i) g.orth g.cross
  have qv i := entry_zero ap fq (fv i) g.orth g.cross
  have ba := rev_prod ap bp g.orth
  have up i := entry_zero bp (fu i) fp ba g.crossRev
  have vp i := entry_zero bp (fv i) fp ba g.crossRev
  have uq i := entry_zero bp (fu i) fq ba g.crossRev
  have vq i := entry_zero bp (fv i) fq ba g.crossRev
  have uv (i j : Fin n) : star (U i) * V j = 0 := by
    have l : star (U i) * d.R_z R t z = star (U i) := by
      have f : d.R_z R t z * U i = U i := r.upper.fix i
      have sa : star (d.R_z R t z) = d.R_z R t z := r.pieceR.proj.sa
      simpa only [star_mul,sa] using congrArg star f
    have f : d.L_z R t z * V j = V j := r.lower.fix j
    rw [← l, ← f, mul_assoc, ← mul_assoc (d.R_z R t z), r.orthogonal, zero_mul, mul_zero]
  have vu (i j : Fin n) : star (V i) * U j = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star (uv j i)
  have qp : star q * p = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star c.orth
  have pqY : star p * Y * q = s F R L Y p := congrArg (fun X => X 0 1) g.coords
  have qpY : star q * Y * p = s F R L Y p := congrArg (fun X => X 1 0) g.coords
  have qqY : star q * Y * q = 0 := congrArg (fun X => X 1 1) g.coords
  have ppY : star p * Y * p = h R Y p := c.hEqY.symm
  have uuY (i j : Fin n) : star (U i) * Y * U j = 0 :=
    congrArg (fun X => X i j) o.upperUpper
  have vvY (i j : Fin n) : star (V i) * Y * V j = 0 :=
    congrArg (fun X => X i j) o.lowerLower
  have uvY (i j : Fin n) : star (U i) * Y * V j = if i = j then d.δ i • e else 0 :=
    congrArg (fun X => X i j) o.upperLower
  have vuY (i j : Fin n) : star (V i) * Y * U j = if i = j then d.δ i • e else 0 :=
    congrArg (fun X => X i j) o.lowerUpper
  let v := frame d R L Y p q z
  have gram (i j : Idx n) : star (v i) * v j = if i = j then e else 0 := by
    cases i with | inl i | inr i =>
      cases j with | inl j | inr j =>
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [Ne.symm (Fin.succ_ne_zero _), v, frame, c.pIso, c.qIso, c.orth, qp, pu, pv, qu, qv, up, vp, uq, vq,
            uv, vu, r.upper.gram, r.lower.gram, U, V, t]
  constructor
  · refine U07.ColFrame.of_gram c.frame.proj fun i j => ?_
    simpa only [Equiv.apply_eq_iff_eq] using gram (orderIdx n i) (orderIdx n j)
  · ext i j
    cases i with | inl i | inr i =>
      cases j with | inl j | inr j =>
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp [Ne.symm (Fin.succ_ne_zero _), coords, frame, L14.LocalModel.Xmat, L14.LocalModel.D_s, model,
            L14.DiagModel.ofScalarModel, Matrix.diagonal_apply, ppY, pqY, qpY, qqY,
            pu, pv, qu, qv, up, vp, uq, vq, uuY, vvY, uvY, vuY, U, V, t]

private theorem outlets (g : U38.MainGroup F d R L Y (T R L Y) e p q e z) :
    liftCols (frame d R L Y p q z) (model d g.active.frame.proj).Qb 0 = q ∧
    liftCols (frame d R L Y p q z) (model d g.active.frame.proj).Qb 1 =
      d.b_col R (T R L Y) z := by
  constructor <;>
    simp [liftCols, Fintype.sum_sum_type, Fin.sum_univ_succ, frame, model,
      L14.LocalModel.Qb, L14.DiagModel.ofScalarModel, g.active.qSrc, mul_smul_comm,
      g.ordinary.realization.lower.onSrc, ScalarModel.b_col, U37.combine]

/-- Rows 只保证 Q 内自伴。把 U38 应用到 QY，并在每个受 Q 支撑的
左因子后消去 Q。这样对 Q 外的 Y 无需补充任何假设。 -/
private theorem group_of_rows (rows : U35.Rows F Y Q R L w loss)
    (pair : U36.ActivePair F R L Y e p q) (d : ScalarModel a)
    (i : U37.Input a R L (T R L Y) e z) (az : Avoid n R L Y p q z) :
    U38.MainGroup F d R L Y (T R L Y) e p q e z := by
  have qy : Q*Y*Q = Q*Y := by rw [mul_assoc, ← rows.reduce, ← mul_assoc, rows.projQ.sq]
  have sy : star (Q*Y) = Q*Y := by
    have aux : Q*Y = H R Y + T R L Y + star (T R L Y) := qy.symm.trans rows.matrix
    rw [aux, star_add, star_add, star_star, rows.saH]
    ac_rfl
  have red' : (R+L)*(Q*Y) = Q*Y*(R+L) := by rw [rows.split, qy, ← mul_assoc, rows.projQ.sq]
  have pc := pair.pPiece.trans rows.right
  have qc := pair.qPiece.trans rows.left
  have cc {b : ℕ} {u : Fin b → M} (hu : U07.ColFrame e u)
      (sub : Piece (U07.frameProj u) Q) {l : ℕ} (v : Fin l → M) :
      U07.coords u v (Q*Y) = U07.coords u v Y := by
    ext r j
    have f : Q * u r = u r := by rw [← hu.fix r, ← mul_assoc, sub.left]
    have f' : star (u r) * Q = star (u r) := by
      simpa only [star_mul,rows.projQ.sa] using congrArg star f
    simp only [U07.coords, Matrix.of_apply, ← mul_assoc _ Q Y, f']
  have ca := cc pair.frame (by rw [pair.frameProj]; exact
    ⟨merge_proj pc.proj qc.proj pair.projOrth, by rw [add_mul,pc.right,qc.right],
      by rw [mul_add,pc.left,qc.left]⟩) ![p,q]
  have pp : star p * Q = star p := by
    have f : Q * p = p := by
      have fix : p * star p * p = p := by rw [mul_assoc,pair.pIso,pair.pSrc]
      rw [← fix, ← mul_assoc, pc.left]
    simpa only [star_mul, rows.projQ.sa] using congrArg star f
  have act : Q*Y*p = p * (star p * comp R Y * p) + q * F.modulus (L*Y*R*p) :=
    rows.split ▸ pair.actP
  have pair' : U36.ActivePair F R L (Q*Y) e p q := by
    cases pair
    simp only [comp] at *
    constructor <;>
      (try simp only [comp, ← mul_assoc _ Q Y, add_mul _ _ Q, sub_mul _ _ Q,
        rows.right.right, rows.left.right, pc.right, qc.right, pp, ca]) <;>
      first | assumption | exact fun _ => act
  have tt : L * (Q*Y) * R = T R L Y := by rw [rows.left.cutleft]; rfl
  have lz : comp L (Q*Y) = 0 := by rw [comp,rows.left.cutleft]; exact rows.zero
  have g := U38.mainGroup d pair' (by rw [tt]; exact i) sy red' lz (by rw [tt]; exact az)
  rw [tt] at g
  have r := g.ordinary.realization
  have ur := r.pieceR.trans rows.right
  have vl := r.pieceL.trans rows.left
  have cu := cc r.upper ur (l := n)
  have cv := cc r.lower vl (l := n)
  have bq : Q * U38.Pz d R (T R L Y) z = U38.Pz d R (T R L Y) z := by
    rw [U38.Pz, mul_add, ur.left, vl.left]
  have actB : Q*Y * U38.Pz d R (T R L Y) z = Y * U38.Pz d R (T R L Y) z := by
    rw [rows.reduce,mul_assoc,bq]
  have ordinary : U38.OrdinaryGroup d R L Y (T R L Y) e z := by
    have og := g.ordinary
    cases og
    simp only [actB, cu, cv, comp, ← mul_assoc _ Q Y, U38.Pz, add_mul _ _ Q,
      sub_mul _ _ Q, rows.right.right, rows.left.right, ur.right, vl.right] at *
    constructor <;> assumption
  cases g
  simp only [comp, ← mul_assoc _ Q Y, U38.P₀, U38.Pz, add_mul _ _ Q, sub_mul _ _ Q,
    rows.right.right, rows.left.right, ur.right, vl.right, pc.right, qc.right, ca] at *
  constructor <;> assumption

/-! ### 同源的主组与边界 -/

abbrev R_rem (d : ScalarModel a) (R L Y p z : M) :=
  R - p * star p - d.R_z R (T R L Y) z
abbrev L_rem (d : ScalarModel a) (R L Y q z : M) :=
  L - q * star q - d.L_z R (T R L Y) z

/-- 两排均使用源 e。frame 和 model 是显式函数，无需再选择基或边界向量。 -/
structure MainInterface (F : II1 M) (d : ScalarModel a) (Q R L Y e p q z : M) : Prop where
  right : Piece R Q
  saQ : star (comp Q Y) = comp Q Y
  split : R + L = Q
  group : U38.MainGroup F d R L Y (T R L Y) e p q e z
  colFrame : U07.ColFrame e (flat (frame d R L Y p q z))
  piece : Piece (P_main d R L Y p q z) Q
  sum : P_main d R L Y p q z =
    p * star p + d.R_z R (T R L Y) z + q * star q + d.L_z R (T R L Y) z
  mass : F.tr (P_main d R L Y p q z) = 2 * ((n : ℝ) + 1) * F.tr e
  massHalf : σ F (P_main d R L Y p q z) = 2 * ((n : ℝ) + 1) * σ F e
  input : (model d colFrame.proj).Input (s F R L Y p) (h R Y p)
  trace : F.tr (h R Y p) = 0
  norm : ‖h R Y p‖ ≤ ‖H R Y‖
  actP : Y * p = p * h R Y p + q * s F R L Y p
  matrix : coords (frame d R L Y p q z) Y =
    (model d colFrame.proj).Xmat (s F R L Y p) (h R Y p)
  matrixFin : U07.coords (flat (frame d R L Y p q z)) (flat (frame d R L Y p q z)) Y =
    flatten ((model d colFrame.proj).Xmat (s F R L Y p) (h R Y p))
  compression : lift (frame d R L Y p q z) ((model d colFrame.proj).Xmat (s F R L Y p) (h R Y p)) =
    comp (P_main d R L Y p q z) Y
  outletQ : liftCols (frame d R L Y p q z) (model d colFrame.proj).Qb 0 = q
  outletB : liftCols (frame d R L Y p q z) (model d colFrame.proj).Qb 1 = d.b_col R (T R L Y) z
  /-- 只对压缩断言 Xq = ps，Yq 的外部部分仍然保留。 -/
  actQ : P_main d R L Y p q z * Y * q = p * s F R L Y p
  exit : (Q - P_main d R L Y p q z) * Y * P_main d R L Y p q z =
    (Q - P_main d R L Y p q z) * Y * (q * star q + U38.B d R (T R L Y) z)
  unusedL : L_rem d R L Y q z * Y * P_main d R L Y p q z = 0
  zeroR : comp (R_rem d R L Y p z) Y = 0
  zeroL : comp (L_rem d R L Y q z) Y = 0

theorem main_interface (rows : U35.Rows F Y Q R L w loss)
    (pair : U36.ActivePair F R L Y e p q) (d : ScalarModel a)
    (i : U37.Input a R L (T R L Y) e z) (az : Avoid n R L Y p q z) :
    MainInterface F d Q R L Y e p q z := by
  have g := group_of_rows rows pair d i az
  obtain ⟨cf,mat⟩ := entries g
  have nt : ‖T R L Y‖ ≤ 1 := by
    have ns := rows.normS
    rw [S, CStarRing.norm_star_mul_self] at ns
    nlinarith
  have tr : F.tr (P_main d R L Y p q z) = 2 * ((n : ℝ) + 1) * F.tr e := by
    rw [P_main, cf.tr_frameProj F]
    push_cast
    ring
  refine {
    right := rows.right
    saQ := by rw [rows.matrix, star_add, star_add, star_star, rows.saH]; ac_rfl
    split := rows.split, group := g, colFrame := cf, piece := ?_, sum := ?_, mass := tr, massHalf := ?_
    input := ⟨pair.sCorner,pair.hCorner,pair.sSa,pair.hSa,pair.sPos,pair.sLe nt⟩
    trace := pair.hTrace, norm := pair.hNorm
    actP := pair.actP_of_reduce (by rw [rows.split,rows.reduce])
    matrix := mat, matrixFin := ?_, compression := ?_
    outletQ := (outlets g).1, outletB := (outlets g).2
    actQ := ?_, exit := ?_, unusedL := ?_, zeroR := g.zeroR, zeroL := g.zeroL }
  · rw [frame_sum, ← rows.split]; exact g.piece
  · rw [frame_sum, U38.P₀, U38.Pz]; abel
  · rw [σ, σ, tr]; ring
  · rw [coords_flat, mat]
  · rw [← mat, lift_coords]
  · rw [frame_sum]; exact g.actQ
  · rw [frame_sum, ← rows.split]; exact g.exit
  · rw [frame_sum]; exact g.unusedL

omit [WStarAlgebra M] in
/-- 有源角系数时，矩阵投影提升为主组的子投影。 -/
theorem lift_projection {v : Idx n → M} (cf : U07.ColFrame e (flat v))
    {A : Block n M} (pa : Projection A) (ha : ∀ i j, InCorner e (A i j)) :
    Piece (lift v A) (U07.frameProj (flat v)) := by
  have supp := U07.assemble_support cf cf (flatten A)
  refine ⟨⟨by rw [lift_mul cf A A ha, pa.sq], ?_⟩, supp.2, supp.1⟩
  rw [lift_star, ← Matrix.star_eq_conjTranspose, pa.sa]

namespace MainInterface
variable (m : MainInterface F d Q R L Y e p q z)
include m

theorem gram (i j : Idx n) :
    star (frame d R L Y p q z i) * frame d R L Y p q z j = if i = j then e else 0 := by
  simpa only [flat, Function.comp_apply, Equiv.apply_symm_apply, Equiv.apply_eq_iff_eq]
    using m.colFrame.gram ((orderIdx n).symm i) ((orderIdx n).symm j)

theorem Xq : comp (P_main d R L Y p q z) Y * q = p * s F R L Y p := by
  have fix : P_main d R L Y p q z * q = q := by
    have f := m.colFrame.fix ((orderIdx n).symm (Sum.inr 0))
    simpa only [flat, Function.comp_apply, Equiv.apply_symm_apply, frame,
      Sum.elim_inr, Fin.cons_zero, P_main] using f
  rw [comp, mul_assoc, fix, m.actQ]

/-- 只用自伴性和 A Qb = 0 就能消去出口，无需额外的角条件。 -/
theorem transfer {A : Block n M} (pa : Projection A)
    (out : A * (model d m.colFrame.proj).Qb = 0) :
    (Q - P_main d R L Y p q z) * Y * lift (frame d R L Y p q z) A = 0 := by
  let v := frame d R L Y p q z
  let B := (model d m.colFrame.proj).Qb
  have corner (i j) : InCorner e (B i j) := by
    cases i with | inl i | inr i =>
      cases i using Fin.cases <;> fin_cases j <;>
        simp [B, model, L14.LocalModel.Qb, InCorner, m.colFrame.proj.sq, mul_smul_comm,
          smul_mul_assoc]
  have block (j : Fin 2) : star (liftCols v B j) * lift v A = 0 := by
    have eq : lift v A * liftCols v B j = 0 := by
      rw [lift_mul_cols m.colFrame A B corner, show A * B = 0 from out]
      simp [liftCols]
    have sa : star (lift v A) = lift v A := by
      rw [lift_star, ← Matrix.star_eq_conjTranspose, pa.sa]
    simpa only [star_mul,sa,star_zero] using congrArg star eq
  have q0 : star q * lift v A = 0 := by rw [← m.outletQ]; exact block 0
  have b0 : star (d.b_col R (T R L Y) z) * lift v A = 0 := by rw [← m.outletB]; exact block 1
  have fix : P_main d R L Y p q z * lift v A = lift v A :=
    (U07.assemble_support m.colFrame m.colFrame (flatten A)).1
  change _ * lift v A = 0
  rw [← fix, ← mul_assoc, m.exit, mul_assoc, U38.B, add_mul, mul_assoc q,
    mul_assoc (d.b_col _ _ _), q0, b0, mul_zero, mul_zero, add_zero, mul_zero]

theorem rem_cross {A : Block n M} (pa : Projection A)
    (out : A * (model d m.colFrame.proj).Qb = 0) :
    R_rem d R L Y p z * Y * lift (frame d R L Y p q z) A = 0 := by
  have split : Q - P_main d R L Y p q z = R_rem d R L Y p z + L_rem d R L Y q z := by
    rw [m.sum, R_rem, L_rem, ← m.split]
    abel
  have fix := (U07.assemble_support m.colFrame m.colFrame (flatten A)).1
  have lz : L_rem d R L Y q z * Y * lift (frame d R L Y p q z) A = 0 := by
    unfold lift
    rw [← fix, ← mul_assoc, m.unusedL, zero_mul]
  have all := m.transfer pa out
  rwa [split, add_mul, add_mul, lz, add_zero] at all

/-- (4.8) 可以在任意两个块之间直接使用。 -/
theorem lift_Y (A B : Block n M) (hb : ∀ i j, InCorner e (B i j)) :
    lift (frame d R L Y p q z) A * Y * lift (frame d R L Y p q z) B =
      lift (frame d R L Y p q z)
        (A * (model d m.colFrame.proj).Xmat (s F R L Y p) (h R Y p) * B) := by
  let v := frame d R L Y p q z
  have corner (i j) : InCorner e ((model d m.colFrame.proj).Xmat
      (s F R L Y p) (h R Y p) i j) := by
    rw [← m.matrix]
    have f := U07.coords_inCorner m.colFrame m.colFrame Y
      ((orderIdx n).symm i) ((orderIdx n).symm j)
    simpa only [coords_flat, flatten, Matrix.submatrix_apply, Equiv.apply_symm_apply] using f
  have left : lift v A * P_main d R L Y p q z = lift v A :=
    (U07.assemble_support m.colFrame m.colFrame (flatten A)).2
  have right : P_main d R L Y p q z * lift v B = lift v B :=
    (U07.assemble_support m.colFrame m.colFrame (flatten B)).1
  rw [← lift_mul m.colFrame _ B hb, ← lift_mul m.colFrame A _ corner, m.compression, comp,
    ← mul_assoc, ← mul_assoc, left, mul_assoc _ (P_main _ _ _ _ _ _ _), right]

/-- 可直接传入 L14.LocalColors.first、exit_first、zero_first。
得到实际子投影、内部压零、外部消失和并入未用上排后的压零。 -/
theorem transfer_color {k : ℕ} {C : Cols n k M} {A : Block n M}
    (color : L14.ColorRows (model d m.colFrame.proj) C A)
    (out : A * (model d m.colFrame.proj).Qb = 0)
    (zero : A * (model d m.colFrame.proj).Xmat (s F R L Y p) (h R Y p) * A = 0) :
    let P := lift (frame d R L Y p q z) A
    Piece P (P_main d R L Y p q z) ∧ comp P Y = 0 ∧
      (Q - P_main d R L Y p q z) * Y * P = 0 ∧
      comp (R_rem d R L Y p z + P) Y = 0 := by
  let P := lift (frame d R L Y p q z) A
  let D := R_rem d R L Y p z
  have ha (i j) : InCorner e (A i j) := by
    rw [← color.range_eq, Matrix.mul_apply]
    constructor
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [← mul_assoc, show e * C i l = C i l from (color.corner i l).1]
    · rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      have fix : star (C j l) * e = star (C j l) := by
        have f : e * C j l = C j l := (color.corner j l).1
        simpa only [star_mul, m.colFrame.proj.sa] using congrArg star f
      rw [mul_assoc, Matrix.conjTranspose_apply, fix]
  have sub : Piece P (P_main d R L Y p q z) := lift_projection m.colFrame color.projection ha
  have py : comp P Y = 0 := by
    unfold P comp
    rw [m.lift_Y A A ha, zero]
    simp [lift, flatten, U07.assemble]
  have dp : D * Y * P = 0 := m.rem_cross color.projection out
  have pd : P * Y * D = 0 := by
    have sa := m.saQ
    have dq : Piece D Q := m.group.remR.trans m.right
    have pq := sub.trans m.piece
    have dp' : D * comp Q Y * P = 0 := by
      rw [comp, ← mul_assoc, ← mul_assoc, dq.right, mul_assoc _ Q, pq.left, dp]
    have pd' := congrArg star dp'
    rw [star_mul, star_mul, sub.proj.sa, dq.proj.sa, sa, star_zero, comp, ← mul_assoc,
      ← mul_assoc, ← mul_assoc, pq.right, mul_assoc _ Q, dq.left] at pd'
    exact pd'
  refine ⟨sub,py,m.transfer color.projection out,?_⟩
  change (D + P) * Y * (D + P) = 0
  have dy : D * Y * D = 0 := m.zeroR
  unfold comp at py
  rw [add_mul, add_mul, mul_add, mul_add, dy, dp, pd, py, add_zero, add_zero]

end MainInterface

/-! ### 先固定活动行和预算，再接入任何满足条件的列。 -/

structure Prepared (F : II1 M) (n : ℕ) (R L Y e p q ok : M) (w : ℝ) : Prop where
  active : U36.ActivePair F R L Y e p q
  rowPos : 0 < F.tr e
  halfPos : 0 < σ F e
  actP : Y * p = p * h R Y p + q * s F R L Y p
  nonneg : Library.Pos (s F R L Y p)
  contract : Library.Pos (e - s F R L Y p)
  normH : ‖H R Y‖ ≤ w
  norm : ‖h R Y p‖ ≤ w
  region : Available F n R L Y e p q ok

theorem of_rows (rows : U35.Rows F Y Q R L w loss) (n : ℕ) (he : Projection e)
    (hr : F.rk (H R Y) < F.tr e) (hu : F.tr e ≤ min (F.tr R) (F.tr L)) :
    ∃ p q ok, Prepared F n R L Y e p q ok w ∧
      ∀ {a : MomentData n} (d : ScalarModel a) (z : M),
        U37.Input a R L (T R L Y) e z → Avoid n R L Y p q z →
          MainInterface F d Q R L Y e p q z := by
  obtain ⟨p,q,pair,act,pos,le⟩ := U36.of_rows F rows he hr.le (le_min_iff.mp hu).1
  obtain ⟨ok,reg⟩ := available rows pair n
  have t := (F.rk_nonneg _).trans_lt hr
  exact ⟨p,q,ok,⟨pair,t,mul_pos (by norm_num) t,act,pos,le,rows.norm,
    pair.hNorm.trans rows.norm,reg⟩, fun d _ => main_interface rows pair d⟩

/-- 75 对普通行。150 的损失界在选 z 前即可使用，152 的等式只对完成的主组使用。 -/
theorem budget_75 {ok : M} (reg : Available F 75 R L Y e p q ok) :
    2 * (75 + 1 : ℕ) = 152 ∧
    F.tr R - F.tr ok ≤ 150 * F.tr e ∧ σ F R - σ F ok ≤ 150 * σ F e ∧
    ∀ {a : MomentData 75} {d : ScalarModel a} {Q z : M},
      MainInterface F d Q R L Y e p q z →
        F.tr (P_main d R L Y p q z) = 152 * F.tr e ∧
        σ F (P_main d R L Y p q z) = 152 * σ F e := by
  refine ⟨by decide, ?_, ?_, ?_⟩
  · have ht := reg.lossFull; norm_num at ht ⊢; exact ht
  · have ht := reg.lossHalf; norm_num at ht ⊢; exact ht
  intro a d Q z m
  constructor
  · have ht := m.mass; norm_num at ht ⊢; exact ht
  · have ht := m.massHalf; norm_num at ht ⊢; exact ht

section Layer
variable {X : Fin 3 → M} {P u : M} {cols : Fin 2 → M} {k : ℕ} {W : Finset ℝ}
  {v : ℝ → ℝ} {ζ : Fin (2^k) → ℝ}
local notation "Y₀" => U34.Yv F X P u cols v
local notation "Q₀" => L08.Qcorner F X (U11.half F P u cols v) W

/-- 下册 (4.8)。任意取向。全迹秩与行迹同除以半角质量 1/2 后
即为正文的 σ-秩与 r。活动列、禁区均独立于矩数据和真实首列。 -/
theorem result {m : L11.LayerMatch F X P u cols k W v ζ} (layer : L12.Conclusion m)
    (ori : Fin (2^k) → Bool) (n : ℕ) (he : Projection e)
    (hr : F.rk (H (m.graph ori).R Y₀) < F.tr e)
    (hu : F.tr e ≤ min (F.tr (m.graph ori).R) (F.tr (m.graph ori).L)) :
    let R := (m.graph ori).R
    let L := (m.graph ori).L
    ∃ p q ok, Prepared F n R L Y₀ e p q ok (U35.width k) ∧
      ∀ {a : MomentData n} (d : ScalarModel a) (z : M),
        U37.Input a R L (T R L Y₀) e z → Avoid n R L Y₀ p q z →
          MainInterface F d Q₀ R L Y₀ e p q z :=
  of_rows (layer.rows ori).rows n he hr hu

end Layer

end
end Compression.Work.L13
