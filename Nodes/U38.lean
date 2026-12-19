import Approved
import Nodes.U06
import Nodes.U07
import Nodes.U36
import Nodes.U37

/-! U38 · 上册 §11.6–11.7。先在任意窗内切核，再对满足矩条件的列计算边界。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U38
open U37
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] {n : ℕ} {a : MomentData n}
  {R L T Y e z p q E D P X Z : M}

/-- 普通组、边界行和活动对的像投影。 -/
abbrev Pz (s : ScalarModel a) (R T z : M) := s.R_z R T z + s.L_z R T z
abbrev B (s : ScalarModel a) (R T z : M) := s.b_col R T z * star (s.b_col R T z)
abbrev P₀ (p q : M) := p * star p + q * star q

/-- 两串限制可分别指定左乘子。 -/
def Powers (n : ℕ) (R T X Z z : M) : Prop :=
  ∀ j : Fin n, X * upperPower R T z j.val = 0 ∧ Z * lowerPower R T z j.val = 0

theorem Powers.mul (h : Powers n R T X Z z) (c : M) : Powers n R T X Z (z*c) := by
  intro j
  simpa only [upperPower, lowerPower, ← mul_assoc] using
    And.intro ((congrArg (· * c) (h j).1).trans (zero_mul c))
      ((congrArg (· * c) (h j).2).trans (zero_mul c))

theorem Powers.sum {ι : Type*} (u : Finset ι) {v : ι → M}
    (h : ∀ i ∈ u, Powers n R T X Z (v i)) : Powers n R T X Z (∑ i ∈ u, v i) := by
  intro j
  simp only [upperPower, lowerPower, Finset.mul_sum]
  exact ⟨Finset.sum_eq_zero fun i hi => (h i hi j).1,
    Finset.sum_eq_zero fun i hi => (h i hi j).2⟩

theorem Powers.rows (h : Powers n R T X Z z) (s : ScalarModel a) :
    X * s.R_z R T z = 0 ∧ Z * s.L_z R T z = 0 := by
  constructor
  · apply mul_frame_zero
    intro i
    simp only [ScalarModel.upperCols, transform, combine, Finset.mul_sum, mul_smul_comm,
      fun j => (h j).1, smul_zero, Finset.sum_const_zero]
  · apply mul_frame_zero
    intro i
    simp only [ScalarModel.lowerCols, transform, combine, Finset.mul_sum, mul_smul_comm,
      fun j => (h j).2, smul_zero, Finset.sum_const_zero]

theorem Powers.group (h : Powers n R T P P z) (s : ScalarModel a) :
    P * Pz s R T z = 0 := by
  rw [Pz, mul_add, (h.rows s).1, (h.rows s).2, add_zero]

private theorem restrictZero {A C x : M} (h : A * C = A) (k : C * x = 0) :
    A * x = 0 := by rw [← h, mul_assoc, k, mul_zero]

private theorem crossStar {A C : M} (ha : Projection A) (hc : Projection C)
    (hy : star Y = Y) (hz : A * Y * C = 0) : C * Y * A = 0 := by
  simpa only [star_mul, ha.sa, hc.sa, hy, ← mul_assoc, star_zero] using congrArg star hz

section Avoidance
variable [WStarAlgebra M] (F : II1 M)

/-- 任意矩形的有限族。两种预算对同一个切片成立。 -/
theorem avoidLinear {k : ℕ} (hd : Projection D) (A : Fin k → M) :
    ∃ d, Piece d D ∧ F.tr D - ∑ i, F.rk (A i * D) ≤ F.tr d ∧
      F.tr D - ∑ i, F.rk (A i) ≤ F.tr d ∧ (∀ i, A i * d = 0) ∧
      ∀ z, d * z = z → ∀ c i, A i * (z * c) = 0 := by
  obtain ⟨d, hd', hz, ht⟩ := U06.avoid_operators F hd A
  refine ⟨d, hd', ht, (sub_le_sub_left (Finset.sum_le_sum
    (fun i _ => F.rk_mul_left (A i) D)) _).trans ht, hz, ?_⟩
  intro v hv c i
  rw [← hv, ← mul_assoc, ← mul_assoc, hz, zero_mul, zero_mul]

private theorem avoidString (hd : Projection D) (A : Fin n → M) {r : ℝ}
    (hb : ∀ i, F.rk (A i) ≤ r) :
    ∃ d, Piece d D ∧ F.tr D - (n : ℝ) * r ≤ F.tr d ∧ ∀ j, A j * d = 0 := by
  obtain ⟨d, hh, _, ht, hz, _⟩ := avoidLinear F hd A
  have h : ∑ i, F.rk (A i) ≤ (n : ℝ) * r := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.univ) fun i _ => hb i)
  exact ⟨d, hh, (sub_le_sub_left h _).trans ht, hz⟩

/-- 先后切两个核族。第二次切片保留第一串的全部方程。 -/
theorem avoidPowers (n : ℕ) (R T : M) (hd : Projection D) {r : ℝ}
    (hx : F.rk X ≤ r) (hz : F.rk Z ≤ r) :
    ∃ d, Piece d D ∧ F.tr D - 2 * (n : ℝ) * r ≤ F.tr d ∧
      ∀ z, d * z = z → Powers n R T X Z z := by
  let W := fun j : Fin n => spow R (star T * T) j.val
  obtain ⟨d₁, h₁, t₁, u⟩ := avoidString F hd (fun j => X * W j)
    (fun _ => (F.rk_mul_left _ _).trans hx)
  obtain ⟨d, h₂, t₂, v⟩ := avoidString F h₁.proj (fun j => Z * (T * W j))
    (fun _ => (F.rk_mul_left _ _).trans hz)
  refine ⟨d, h₂.trans h₁, by linarith only [t₁, t₂], ?_⟩
  intro x h j
  have h' : d₁ * x = x := by rw [← h, ← mul_assoc, h₂.left]
  change X * (W j * x) = 0 ∧ Z * (T * W j * x) = 0
  constructor
  · rw [← h', ← mul_assoc, ← mul_assoc, u, zero_mul]
  · rw [← h, ← mul_assoc, ← mul_assoc, v, zero_mul]

/-- (11.5) 在整排或任意窄窗内均可用。消去两排无需先有矩等式。 -/
theorem avoidProjection (n : ℕ) (T : M) (hd : Piece D R) (hp : Projection P) :
    ∃ d, Piece d D ∧ F.tr D - 2 * (n : ℝ) * F.tr P ≤ F.tr d ∧
      ∀ z, d * z = z → Powers n R T P P z ∧ (∀ c, Powers n R T P P (z*c)) ∧
        ∀ {a : MomentData n} (s : ScalarModel a),
          P * s.R_z R T z = 0 ∧ P * s.L_z R T z = 0 ∧ P * Pz s R T z = 0 := by
  obtain ⟨d, h, t, k⟩ := avoidPowers F n R T hd.proj (F.rk_proj hp).le (F.rk_proj hp).le
  refine ⟨d, h, t, fun x hx => ?_⟩
  have w := k x hx
  exact ⟨w, w.mul, fun s => ⟨(w.rows s).1, (w.rows s).2, w.group s⟩⟩

/-- 活动对的两串各只扣一行的迹，普通组的源尚未指定。 -/
theorem avoidActive (n : ℕ) (T : M) (hd : Piece D R)
    (pair : U36.ActivePair F R L Y E p q) :
    ∃ d, Piece d D ∧ F.tr D - 2 * (n : ℝ) * F.tr E ≤ F.tr d ∧
      ∀ z, d * z = z → Powers n R T (star p) (star q) z := by
  have rank {x : M} (h : star x * x = E) (k : x * E = x)
      (pr : Projection (x * star x)) (tr : F.tr (x * star x) = F.tr E) :
      F.rk (star x) ≤ F.tr E := by
    have b := F.rk_mul_left (x * star x) x
    rwa [mul_assoc, h, k, F.rk_proj pr, tr, ← F.rk_star x] at b
  exact avoidPowers F n R T hd.proj
    (rank pair.pIso pair.pSrc pair.pPiece.proj pair.trP)
    (rank pair.qIso pair.qSrc pair.qPiece.proj pair.trQ)

variable {old ext : M}

/-- 两次二元并给出共同禁区，可在不同窗重复使用。 -/
theorem forbidden (Y : M) (ho : Projection old) (he : Projection ext) :
    ∃ J P, ProjSup {old, F.ls (Y * old)} J ∧ ProjSup {J, ext} P ∧
      F.tr P ≤ 2 * F.tr old + F.tr ext := by
  obtain ⟨J, hj, _, tj⟩ := U06.join F ho (F.ls_spec (Y * old)).proj
  obtain ⟨P, hp, _, tp⟩ := U06.join F hj.proj he
  have b : F.tr (F.ls (Y * old)) ≤ F.tr old :=
    (F.rk_mul_right Y old).trans_eq (F.rk_proj ho)
  exact ⟨J, P, hj, hp, by linarith only [tp, tj, b]⟩

/-- 先固定共同禁区，再对各窗切核。最后一项可用于各窗补矩列之和。 -/
theorem avoidWindows (n : ℕ) (R T : M) (ho : Projection old)
    (he : Projection ext) (hy : star Y = Y) :
    ∃ P, Projection P ∧ F.tr P ≤ 2 * F.tr old + F.tr ext ∧
      (∀ {D : M}, Piece D R → ∃ d, Piece d D ∧
        F.tr D - 2 * (n : ℝ) * (2 * F.tr old + F.tr ext) ≤ F.tr d ∧
        ∀ z, d * z = z → Powers n R T P P z) ∧
      ∀ {z : M}, Powers n R T P P z → ∀ {a : MomentData n} (s : ScalarModel a) {L e : M},
        Input a R L T e z →
        ext * Pz s R T z = 0 ∧ old * Pz s R T z = 0 ∧
        Pz s R T z * Y * old = 0 ∧ old * Y * Pz s R T z = 0 := by
  obtain ⟨J, P, hj, hp, ht⟩ := forbidden F Y ho he
  refine ⟨P, hp.proj, ht, ?_, ?_⟩
  · intro D hd
    obtain ⟨d, h, t, k⟩ := avoidProjection F n T hd hp.proj
    exact ⟨d, h, (sub_le_sub_left (mul_le_mul_of_nonneg_left ht (by positivity)) _).trans t,
      fun x hx => (k x hx).1⟩
  intro x hx a s L e i
  have g := hx.group s
  have pr := merge_proj (s.R_piece i).proj (s.L_piece i).proj (s.disjoint i)
  have jp := hp.upper J (by simp)
  have og := restrictZero ((hj.upper old (by simp)).trans jp).right g
  have yg := restrictZero ((hj.upper (F.ls (Y * old)) (by simp)).trans jp).right g
  have out : Pz s R T x * Y * old = 0 := by
    have f := F.ls_spec (Y * old)
    rw [mul_assoc, ← f.fix, ← mul_assoc, rev_prod f.proj pr yg, zero_mul]
  exact ⟨restrictZero (hp.upper ext (by simp)).right g, og, out, crossStar pr ho hy out⟩

theorem avoidOld (n : ℕ) (T : M) (hd : Piece D R) (ho : Projection old)
    (he : Projection ext) (hy : star Y = Y) :
    ∃ d, Piece d D ∧ F.tr D - 2 * (n : ℝ) * (2 * F.tr old + F.tr ext) ≤ F.tr d ∧
      ∀ z, d * z = z → ∀ {a : MomentData n} (s : ScalarModel a) {L e : M},
        Input a R L T e z →
        ext * Pz s R T z = 0 ∧ old * Pz s R T z = 0 ∧
        Pz s R T z * Y * old = 0 ∧ old * Y * Pz s R T z = 0 := by
  obtain ⟨_, _, _, windows, finish⟩ := avoidWindows F n R T ho he hy
  obtain ⟨d, h, t, k⟩ := windows hd
  exact ⟨d, h, t, fun x hx => finish (k x hx)⟩

end Avoidance

section Blocks
variable {A C U V : M}

private theorem perp (h : A * C = 0) (hu : U * A = U) (hv : C * V = V) :
    U * V = 0 := by
  rw [← hu, ← hv, ← mul_assoc, mul_assoc U, h, mul_zero, zero_mul]

private theorem addPiece (hu : Piece U A) (hv : Piece V A) (h : U * V = 0) :
    Piece (U + V) A :=
  ⟨merge_proj hu.proj hv.proj h, by rw [add_mul, hu.right, hv.right],
    by rw [mul_add, hu.left, hv.left]⟩

private theorem sides (hr : Projection R) (hl : Projection L) (h : R * L = 0) :
    Piece R (R + L) ∧ Piece L (R + L) := by
  have k := rev_prod hr hl h
  exact ⟨⟨hr, by rw [mul_add, hr.sq, h, add_zero], by rw [add_mul, hr.sq, k, add_zero]⟩,
    ⟨hl, by rw [mul_add, k, hl.sq, zero_add], by rw [add_mul, h, hl.sq, zero_add]⟩⟩

private theorem cut (hu : U * A = U) (hv : C * V = V) (Y : M) :
    U * (A * Y * C) * V = U * Y * V := by
  rw [← mul_assoc U, ← mul_assoc U, hu, mul_assoc _ C, hv]

private theorem zeroBlock (hu : Piece U A) (hv : Piece V A) (h : comp A Y = 0) :
    U * Y * V = 0 := by
  rw [← cut hu.right hv.left, ← comp, h, mul_zero, zero_mul]

private theorem fullAction (hp : Piece P A) (red : A * Y = Y * A) :
    Y * P = comp P Y + (A - P) * Y * P := by
  rw [comp, sub_mul, sub_mul, red, mul_assoc Y, hp.left, add_sub_cancel]

private theorem coordsCut {v w : Fin n → M}
    (hw : U07.ColFrame e w) (hv : U07.ColFrame e v)
    (ha : Projection A)
    (hw' : Piece (U07.frameProj w) A) (hv' : Piece (U07.frameProj v) C) (Y : M) :
    U07.coords w v (A * Y * C) = U07.coords w v Y := by
  ext i j
  have l : A * w i = w i := by rw [← hw.fix i, ← mul_assoc, hw'.left]
  have r : C * v j = v j := by rw [← hv.fix j, ← mul_assoc, hv'.left]
  exact cut (by simpa only [star_mul, ha.sa] using congrArg star l) r Y

private theorem coordsZero {v : Fin n → M} (hv : U07.ColFrame e v)
    (h : comp (U07.frameProj v) Y = 0) : U07.coords v v Y = 0 := by
  have hp : Piece (U07.frameProj v) (U07.frameProj v) :=
    ⟨hv.projection, hv.projection.sq, hv.projection.sq⟩
  rw [← coordsCut hv hv hp.proj hp hp, ← comp, h]
  ext i j
  change star (v i) * (0 : M) * v j = 0
  rw [mul_zero, zero_mul]

end Blocks

/-- 普通组的四个坐标块和两排未用区的全部出口。 -/
structure OrdinaryGroup (s : ScalarModel a) (R L Y T e z : M) : Prop where
  realization : Realization s R L T e z
  piece : Piece (Pz s R T z) (R + L)
  noH : comp R Y * s.R_z R T z = 0
  zeroR : comp (s.R_z R T z) Y = 0
  zeroL : comp (s.L_z R T z) Y = 0
  compression : comp (Pz s R T z) Y =
    s.L_z R T z * Y * s.R_z R T z + s.R_z R T z * Y * s.L_z R T z
  lowerUpper : U07.coords (s.lowerCols R T z) (s.upperCols R T z) Y =
    Matrix.diagonal (fun r => s.δ r • e)
  upperLower : U07.coords (s.upperCols R T z) (s.lowerCols R T z) Y =
    Matrix.diagonal (fun r => s.δ r • e)
  upperUpper : U07.coords (s.upperCols R T z) (s.upperCols R T z) Y = 0
  lowerLower : U07.coords (s.lowerCols R T z) (s.lowerCols R T z) Y = 0
  unusedL : (L - s.L_z R T z) * Y * Pz s R T z = 0
  exitR : (R - s.R_z R T z) * Y * Pz s R T z =
    (R - s.R_z R T z) * Y * B s R T z
  exit : (R + L - Pz s R T z) * Y * Pz s R T z =
    (R - s.R_z R T z) * Y * B s R T z
  boundary : (R + L - Pz s R T z) * Y * Pz s R T z =
    (R + L - Pz s R T z) * Y * B s R T z
  action : Y * Pz s R T z =
    comp (Pz s R T z) Y + (R - s.R_z R T z) * Y * B s R T z

/-- U46 的独立入口。只要求 H 消去普通上排，源和活动对均无需预选。 -/
theorem ordinaryGroup (s : ScalarModel a) (i : Input a R L (L * Y * R) e z)
    (hy : star Y = Y) (red : (R + L) * Y = Y * (R + L)) (lz : comp L Y = 0)
    (hH : comp R Y * s.R_z R (L * Y * R) z = 0) :
    OrdinaryGroup s R L Y (L * Y * R) e z := by
  let T := L * Y * R
  let U := s.R_z R T z
  let V := s.L_z R T z
  let b := B s R T z
  have w := realize s i
  have u : Piece U R := w.pieceR
  have v : Piece V L := w.pieceL
  have ub := u.compl i.projR
  have vb := v.compl i.projL
  have bl : Piece b L := w.boundaryPiece.trans v
  obtain ⟨rq, lq⟩ := sides i.projR i.projL i.sep
  have g := addPiece (u.trans rq) (v.trans lq) w.orthogonal
  have near {A : M} (h : Piece A R) : A * Y * U = 0 := by
    rw [← cut h.right u.left, ← comp, mul_assoc, hH, mul_zero]
  have rr : comp U Y = 0 := near u
  have ll : comp V Y = 0 := zeroBlock v v lz
  have adj : star T = R * Y * L := by
    rw [show T = L * Y * R from rfl, star_mul, star_mul, i.projR.sa, i.projL.sa, hy, ← mul_assoc]
  have low : (L - V) * Y * (U + V) = 0 := by
    rw [mul_add, zeroBlock vb v lz, add_zero, ← cut vb.right u.left]
    exact w.unused
  have high : (R - U) * Y * (U + V) = (R - U) * Y * b := by
    have hb : (R - U) * star T * V = (R - U) * star T * b := w.exitEq
    rw [adj, cut ub.right v.left, cut ub.right bl.left] at hb
    rw [mul_add, near ub, zero_add, hb]
  have split : R + L - (U + V) = (R - U) + (L - V) := by abel
  have out : (R + L - (U + V)) * Y * (U + V) = (R - U) * Y * b := by
    rw [split, add_mul, add_mul, low, add_zero, high]
  refine {
    realization := w, piece := g, noH := hH, zeroR := rr, zeroL := ll
    compression := ?_, lowerUpper := ?_, upperLower := ?_
    upperUpper := coordsZero w.upper rr, lowerLower := coordsZero w.lower ll
    unusedL := low, exitR := high, exit := out, boundary := ?_, action := ?_ }
  · change (U + V) * Y * (U + V) = V * Y * U + U * Y * V
    unfold comp at rr ll
    rw [mul_add, add_mul, add_mul, add_mul, rr, ll, zero_add, add_zero]
  · exact (coordsCut w.lower w.upper i.projL v u Y).symm.trans w.coords
  · have hc : U07.coords (s.upperCols R T z) (s.lowerCols R T z) (star T) =
        Matrix.diagonal (fun r => s.δ r • e) := w.adjoint
    rw [adj, coordsCut w.upper w.lower i.projR u v] at hc
    exact hc
  · change (R + L - (U + V)) * Y * (U + V) = (R + L - (U + V)) * Y * b
    rw [out, split, add_mul, add_mul, zeroBlock vb bl lz, add_zero]
  · exact (fullAction g red).trans (congrArg (comp (U + V) Y + ·) out)

/-! ### 合并两种源。下列计算只用活动对的性质，不调用活动对的存在定理。 -/

private theorem belowDiff {A C W : M} (h : Piece W A) (hc : Projection C)
    (hw : C * W = 0) : Piece W (A - C) :=
  ⟨h.proj, by rw [mul_sub, h.right, rev_prod hc h.proj hw, sub_zero],
    by rw [sub_mul, h.left, hw, sub_zero]⟩

private theorem remainders {A C W : M} (ha : Projection A)
    (hc : Piece C A) (hw : Piece W A) (h : C * W = 0) :
    Piece (A - C - W) (A - C) ∧ Piece (A - C - W) (A - W) := by
  constructor
  · exact (belowDiff hw hc.proj h).compl (hc.compl ha).proj
  · rw [sub_right_comm]
    exact (belowDiff hc hw.proj (rev_prod hc.proj hw.proj h)).compl (hw.compl ha).proj

private theorem shrink {A C U V : M} (h : Piece C A)
    (eq : A * Y * U = A * Y * V) : C * Y * U = C * Y * V := by
  simpa only [← mul_assoc, h.right] using congrArg (C * ·) eq

private theorem shrinkZero {A C U : M} (h : Piece C A)
    (eq : A * Y * U = 0) : C * Y * U = 0 := by
  simpa only [← mul_assoc, h.right, mul_zero] using congrArg (C * ·) eq

variable [WStarAlgebra M] {F : II1 M}

/-- 由活动上列的封闭性和普通上排的 T 像，分别消去两个交叉矩形。 -/
private theorem noCross {U V : M}
    (pair : U36.ActivePair F R L Y E p q) (hy : star Y = Y) (lz : comp L Y = 0)
    (u : Piece U R) (v : Piece V L) (g : Piece (U + V) (R + L))
    (orth : P₀ p q * (U + V) = 0) (qv : q * star q * V = 0)
    (range : V * (L * Y * R) * U = L * Y * R * U) :
    P₀ p q * Y * (U + V) = 0 := by
  have ap := merge_proj pair.pPiece.proj pair.qPiece.proj pair.projOrth
  have h := shrinkZero (belowDiff g ap orth) pair.externalQ.1
  have hq : q * star q * Y * U = 0 := by
    rw [← cut pair.qPiece.right u.left, mul_assoc (q * star q), ← range,
      ← mul_assoc, ← mul_assoc, qv, zero_mul, zero_mul]
  rw [P₀, add_mul, add_mul, crossStar g.proj pair.pPiece.proj hy h, zero_add,
    mul_add, hq, zeroBlock pair.qPiece v lz, zero_add]

/-- (11.3) 的两个坐标系分别以 E、e 为源。(11.4) 保留两排未用投影。 -/
structure MainGroup (F : II1 M) (s : ScalarModel a) (R L Y T E p q e z : M) : Prop where
  active : U36.ActivePair F R L Y E p q
  ordinary : OrdinaryGroup s R L Y T e z
  orth : P₀ p q * Pz s R T z = 0
  piece : Piece (P₀ p q + Pz s R T z) (R + L)
  noH : comp R Y * s.R_z R T z = 0
  cross : P₀ p q * Y * Pz s R T z = 0
  crossRev : Pz s R T z * Y * P₀ p q = 0
  compression : comp (P₀ p q + Pz s R T z) Y = comp (P₀ p q) Y + comp (Pz s R T z) Y
  coords : U07.coords ![p, q] ![p, q] Y =
    ![![star p * comp R Y * p, F.modulus (T * p)], ![F.modulus (T * p), 0]]
  exit : (R + L - (P₀ p q + Pz s R T z)) * Y * (P₀ p q + Pz s R T z) =
    (R + L - (P₀ p q + Pz s R T z)) * Y * (q * star q + B s R T z)
  unusedL : (L - q * star q - s.L_z R T z) * Y * (P₀ p q + Pz s R T z) = 0
  actQ : (P₀ p q + Pz s R T z) * Y * q = p * F.modulus (T * p)
  remR : Piece (R - p * star p - s.R_z R T z) R
  remL : Piece (L - q * star q - s.L_z R T z) L
  zeroR : comp (R - p * star p - s.R_z R T z) Y = 0
  zeroL : comp (L - q * star q - s.L_z R T z) Y = 0

theorem mainGroup (s : ScalarModel a) (pair : U36.ActivePair F R L Y E p q)
    (i : Input a R L (L * Y * R) e z) (hy : star Y = Y)
    (red : (R + L) * Y = Y * (R + L)) (lz : comp L Y = 0)
    (avoid : Powers n R (L * Y * R) (star p) (star q) z) :
    MainGroup F s R L Y (L * Y * R) E p q e z := by
  let T := L * Y * R
  let U := s.R_z R T z
  let V := s.L_z R T z
  let G := U + V
  let A := P₀ p q
  let W := R + L - (A + G)
  have u : Piece U R := s.R_piece i
  have v : Piece V L := s.L_piece i
  have pr := pair.pPiece
  have ql := pair.qPiece
  obtain ⟨pu, qv⟩ := avoid.rows s
  have pU : p * star p * U = 0 := by rw [mul_assoc, pu, mul_zero]
  have qV : q * star q * V = 0 := by rw [mul_assoc, qv, mul_zero]
  have pV := perp i.sep pr.right v.left
  have qU := perp (rev_prod i.projR i.projL i.sep) ql.right u.left
  have orth : A * G = 0 := by
    change (p * star p + q * star q) * (U + V) = 0
    rw [add_mul, mul_add, mul_add, pU, pV, qU, qV, add_zero, add_zero]
  have noH : comp R Y * U = 0 := by
    rw [pair.recoverH, mul_assoc _ (star p), pu, mul_zero]
  have ordinary := ordinaryGroup s i hy red lz noH
  have g : Piece G (R + L) := ordinary.piece
  obtain ⟨rq, lq⟩ := sides i.projR i.projL i.sep
  have ac : Piece A (R + L) := addPiece (pr.trans rq) (ql.trans lq) pair.projOrth
  have total := addPiece ac g orth
  have cross : A * Y * G = 0 :=
    noCross pair hy lz u v g orth qV ordinary.realization.range
  have back := crossStar ac.proj g.proj hy cross
  have r := (remainders i.projR pr u pU).1
  have l := remainders i.projL ql v qV
  have remL := l.1.trans (ql.compl i.projL)
  have remR := r.trans (pr.compl i.projR)
  have unused : Piece (L - q * star q - V) (R + L - A) := by
    apply belowDiff (remL.trans lq) ac.proj
    have hq : q * star q * (L - q * star q) = 0 := by
      rw [mul_sub, ql.right, ql.proj.sq, sub_self]
    change (p * star p + q * star q) * _ = 0
    rw [add_mul, perp i.sep pr.right remL.left, zero_add]
    rw [← l.1.left, ← mul_assoc, hq, zero_mul]
  have outside : Piece W (R + L - A) ∧ Piece W (R + L - G) := by
    unfold W
    rw [← sub_sub]
    exact remainders (merge_proj i.projR i.projL i.sep) ac g orth
  refine {
    active := pair, ordinary := ordinary, orth := orth, piece := total, noH := noH
    cross := cross, crossRev := back, compression := ?_, coords := pair.coordsY
    exit := ?_, unusedL := ?_, actQ := ?_, remR := remR, remL := remL
    zeroR := ?_, zeroL := zeroBlock remL remL lz }
  · change (A + G) * Y * (A + G) = A * Y * A + G * Y * G
    rw [add_mul, add_mul, mul_add (A * Y) A G, mul_add (G * Y) A G,
      cross, back, add_zero, zero_add]
  · change W * Y * (p * star p + q * star q + G) = W * Y * (q * star q + B s R T z)
    have hp := shrinkZero outside.1 pair.externalQ.1
    have hb : W * Y * G = W * Y * B s R T z := shrink outside.2 ordinary.boundary
    rw [mul_add, mul_add, hp, zero_add, hb, mul_add]
  · change (L - q * star q - V) * Y * (p * star p + q * star q + G) = 0
    rw [mul_add, mul_add, shrinkZero unused pair.externalQ.1,
      zeroBlock remL ql lz, shrinkZero l.2 ordinary.unusedL, zero_add, zero_add]
  · have aq : A * q = q := by
      change (p * star p + q * star q) * q = q
      rw [add_mul, mul_assoc, pair.orth, mul_zero, zero_add, mul_assoc, pair.qIso, pair.qSrc]
    have gq : G * Y * q = 0 := by rw [← aq, ← mul_assoc, back, zero_mul]
    change (A + G) * Y * q = p * F.modulus (T * p)
    rw [add_mul, add_mul, gq, add_zero]
    exact pair.compQ
  · exact zeroBlock r r pair.unusedR

/-- 旧组包含 H 的左支撑时，从组正交直接得到普通组所需的 noH。 -/
theorem ordinaryOfOld {old : M} (s : ScalarModel a) (i : Input a R L (L * Y * R) e z)
    (hy : star Y = Y) (red : (R + L) * Y = Y * (R + L)) (lz : comp L Y = 0)
    (cover : Piece (F.ls (comp R Y)) old) (hz : old * Pz s R (L * Y * R) z = 0) :
    OrdinaryGroup s R L Y (L * Y * R) e z := by
  apply ordinaryGroup s i hy red lz
  let U := s.R_z R (L * Y * R) z
  have u : Projection U := (s.R_piece i).proj
  have fix : Pz s R (L * Y * R) z * U = U := by
    rw [Pz, add_mul, u.sq, rev_prod u (s.L_piece i).proj (s.disjoint i), add_zero]
  have zero : F.ls (comp R Y) * U = 0 := by
    rw [← fix, ← mul_assoc, restrictZero cover.right hz, zero_mul]
  have sa : star (comp R Y) = comp R Y := by
    rw [comp, star_mul, star_mul, i.projR.sa, hy, ← mul_assoc]
  have right : comp R Y * F.ls (comp R Y) = comp R Y := by
    simpa only [star_mul, cover.proj.sa, sa] using congrArg star (F.ls_spec (comp R Y)).fix
  exact restrictZero right zero

/-- (13.1) 取 n = 3。只在补矩后要求 Input，六个窗可先独立取列。 -/
theorem windowsThree (F : II1 M) {old ext : M} (ho : Projection old) (he : Projection ext)
    (hy : star Y = Y) (red : (R + L) * Y = Y * (R + L)) (lz : comp L Y = 0)
    (cover : Piece (F.ls (comp R Y)) old) :
    ∃ P, Projection P ∧ F.tr P ≤ 2 * F.tr old + F.tr ext ∧
      (∀ {D : M} {r : ℝ}, Piece D R → 6 * (2 * F.tr old + F.tr ext) + 3*r < F.tr D →
        ∃ d, Piece d D ∧ 3*r < F.tr d ∧ ∀ z, d * z = z → Powers 3 R (L * Y * R) P P z) ∧
      ∀ {z : M}, Powers 3 R (L * Y * R) P P z →
        ∀ {a : MomentData 3} (s : ScalarModel a) {e : M}, Input a R L (L * Y * R) e z →
        let G := Pz s R (L * Y * R) z
        OrdinaryGroup s R L Y (L * Y * R) e z ∧
        ext * G = 0 ∧ old * G = 0 ∧ G * Y * old = 0 ∧ old * Y * G = 0 := by
  obtain ⟨P, hp, ht, win, finish⟩ := avoidWindows F 3 R (L * Y * R) ho he hy
  refine ⟨P, hp, ht, ?_, ?_⟩
  · intro D r hd bound
    obtain ⟨d, h, t, k⟩ := win hd
    norm_num at t
    exact ⟨d, h, by linarith only [bound, t], k⟩
  · intro z hz a s e i
    have out := finish hz s i
    exact ⟨ordinaryOfOld s i hy red lz cover out.2.1, out⟩

/-- U38 汇总。预算先于列的选择，普通组与主组各有独立入口。 -/
structure FiniteGroups (F : II1 M) : Prop where
  linear : ∀ {k : ℕ} {D : M}, Projection D → ∀ A : Fin k → M,
    ∃ d, Piece d D ∧ F.tr D - ∑ i, F.rk (A i * D) ≤ F.tr d ∧
      F.tr D - ∑ i, F.rk (A i) ≤ F.tr d ∧ (∀ i, A i * d = 0) ∧
      ∀ z, d * z = z → ∀ c i, A i * (z * c) = 0
  projection : ∀ {R D P : M} (n : ℕ) (T : M), Piece D R → Projection P →
    ∃ d, Piece d D ∧ F.tr D - 2 * (n : ℝ) * F.tr P ≤ F.tr d ∧
      ∀ z, d * z = z → Powers n R T P P z ∧ (∀ c, Powers n R T P P (z*c)) ∧
        ∀ {a : MomentData n} (s : ScalarModel a),
          P * s.R_z R T z = 0 ∧ P * s.L_z R T z = 0 ∧ P * Pz s R T z = 0
  oldGroup : ∀ {R Y D old ext : M} (n : ℕ) (T : M),
    Piece D R → Projection old → Projection ext → star Y = Y →
    ∃ d, Piece d D ∧ F.tr D - 2 * (n : ℝ) * (2 * F.tr old + F.tr ext) ≤ F.tr d ∧
      ∀ z, d * z = z → ∀ {a : MomentData n} (s : ScalarModel a) {L e : M},
        Input a R L T e z →
        ext * Pz s R T z = 0 ∧ old * Pz s R T z = 0 ∧
        Pz s R T z * Y * old = 0 ∧ old * Y * Pz s R T z = 0
  active : ∀ {R L Y E p q D : M} (n : ℕ) (T : M),
    Piece D R → U36.ActivePair F R L Y E p q →
    ∃ d, Piece d D ∧ F.tr D - 2 * (n : ℝ) * F.tr E ≤ F.tr d ∧
      ∀ z, d * z = z → Powers n R T (star p) (star q) z
  ordinary : ∀ {n : ℕ} {a : MomentData n} {R L Y e z : M} (s : ScalarModel a),
    Input a R L (L * Y * R) e z → star Y = Y → (R + L) * Y = Y * (R + L) →
    comp L Y = 0 → comp R Y * s.R_z R (L * Y * R) z = 0 →
    OrdinaryGroup s R L Y (L * Y * R) e z
  main : ∀ {n : ℕ} {a : MomentData n} {R L Y E p q e z : M} (s : ScalarModel a),
    U36.ActivePair F R L Y E p q → Input a R L (L * Y * R) e z →
    star Y = Y → (R + L) * Y = Y * (R + L) → comp L Y = 0 →
    Powers n R (L * Y * R) (star p) (star q) z →
    MainGroup F s R L Y (L * Y * R) E p q e z

theorem result (F : II1 M) : FiniteGroups F where
  linear := fun hd => avoidLinear F hd
  projection := fun n T => avoidProjection F n T
  oldGroup := fun n T => avoidOld F n T
  active := fun n T => avoidActive F n T
  ordinary := fun s => ordinaryGroup s
  main := fun s => mainGroup s

end
end Compression.Work.U38
