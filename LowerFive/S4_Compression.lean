import LowerFive.Spec

/-! The two paired rows, the exchange on the common slice and the third compression. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

section
variable {E w S f r u₀ R V g X A B : M}

/-- The two signs of the pair-sum. -/
theorem sign_proj (hR : Projection R) (hs : S = (2 : ℝ) • R - 1) :
    star S = S ∧ S * S = 1 := by
  subst S
  constructor
  · rw [star_sub, star_smul, star_trivial, hR.sa, star_one]
  · rw [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, hR.sq, mul_one, one_mul]
    module

theorem anticomm (hx : X * X = 1) (h : X * S * X = -S) :
    X * S = -S * X := by
  rw [← h, mul_assoc (X * S), hx, mul_one]

theorem paired_comm (hA : A * S = -S * A) (hB : B * S = -S * B) :
    S * (A * B) = A * B * S := by
  rw [mul_assoc A B, hB, neg_mul, mul_neg, ← mul_assoc A S, hA, neg_mul, neg_mul,
    neg_neg, mul_assoc]

theorem w_proj (W : CommonPieceWitness F e) : Projection W.w := by
  rw [W.w_def]
  exact ((show Piece W.E 1 from ⟨W.projE, mul_one _, one_mul _⟩).compl
    ⟨one_mul _,star_one _⟩).proj

theorem piece_orth (W : CommonPieceWitness F e) (hf : Piece f W.w) :
    W.E * f = 0 := by
  have h := hf.left
  rw [W.w_def, sub_mul, one_mul] at h
  exact sub_eq_self.mp h

theorem xE (W : CommonPieceWitness F e) (l : Fin 3) : W.X l * W.E = W.E := by
  rw [W.X_def, W.Q_def, sub_mul, smul_mul_assoc, add_mul, W.projE.sq,
    rev_prod W.projE (W.projq l) (W.orth_Eq l), one_mul]
  module

theorem exchange (W : CommonPieceWitness F e) {i j : Fin 3}
    (hs : star S = S) (hs2 : S * S = 1)
    (hi : W.X i * S = -S * W.X i) (hj : W.X j * S = -S * W.X j)
    (hf : Piece f W.w) (tf : F.tr f = e)
    (hm : ∀ y, Piece y W.w → W.q i * y = 0 → W.q j * y = 0 → Piece y f) :
    S * W.E * S = f := by
  let y := S * W.E * S
  have hy : Projection y := by
    constructor
    · unfold y
      rw [mul_assoc (S * W.E) S, ← mul_assoc S (S * W.E), ← mul_assoc S S,
          hs2, one_mul, ← mul_assoc, mul_assoc S W.E W.E, W.projE.sq]
    · simp only [y, star_mul, hs, W.projE.sa, mul_assoc]
  have zero (l : Fin 3) (hl : W.X l * S = -S * W.X l) : W.Q l * y = 0 := by
    have h : W.X l * y = -y := by
      unfold y
      rw [← mul_assoc, ← mul_assoc, hl, mul_assoc (-S), xE, neg_mul, neg_mul]
    rw [W.X_def, sub_mul, smul_mul_assoc, one_mul] at h
    apply (smul_eq_zero.mp (show (2:ℝ) • (W.Q l * y) = 0 by
      exact sub_eq_iff_eq_add.mp h |>.trans (neg_add_cancel _))).resolve_left
    norm_num
  have Ey : W.E * y = 0 := by
    have h := congrArg (W.E * ·) (zero i hi)
    change W.E * (W.Q i * y) = W.E * 0 at h
    rwa [← mul_assoc W.E (W.Q i) y, W.Q_def, mul_add, W.projE.sq, W.orth_Eq, add_zero, mul_zero] at h
  have wy : Piece y W.w := by
    refine ⟨hy, ?_, ?_⟩
    · rw [W.w_def, mul_sub, mul_one, rev_prod W.projE hy Ey, sub_zero]
    · rw [W.w_def, sub_mul, one_mul, Ey, sub_zero]
  have qy (l : Fin 3) (hl : W.X l * S = -S * W.X l) : W.q l * y = 0 := by
    have h := zero l hl
    rwa [W.Q_def, add_mul, Ey, zero_add] at h
  apply F.piece_eq (hm y wy (qy i hi) (qy j hj)) hf.proj
  unfold y
  rw [F.traceFacts.cyclic, ← mul_assoc, hs2, one_mul, W.trE, tf]

theorem exchange_iso (hE : Projection E) (hs : star S = S) (hs2 : S * S = 1)
    (hf : S * E * S = f) :
    EquivBy f E (E * S) ∧ S * (E + f) = E * S + star (E * S) ∧
    (E + f) * S = E * S + star (E * S) := by
  subst f
  have h : S * (S * E * S) = E * S := by rw [← mul_assoc, ← mul_assoc, hs2, one_mul]
  have k : S * E * S * S = S * E := by rw [mul_assoc, hs2, mul_one]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_⟩
  · rw [star_mul, hs, hE.sa, ← mul_assoc, mul_assoc S E E, hE.sq]
  · rw [star_mul, hs, hE.sa, ← mul_assoc, mul_assoc E S, hs2, mul_one, hE.sq]
  · rw [mul_assoc, h, ← mul_assoc, hE.sq]
  · rw [← mul_assoc, hE.sq]
  · rw [mul_add, h, star_mul, hs, hE.sa, add_comm]
  · rw [add_mul, k, star_mul, hs, hE.sa]

theorem sign_comm (hS : S = (2 : ℝ) • R - 1) (h : S * A = A * S) :
    R * A = A * R := by
  rw [hS, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h
  have he : (2 : ℝ) • (R * A - A * R) = 0 := by rw [smul_sub, sub_left_inj.mp h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left (by norm_num))

theorem reduce_rest (W : CommonPieceWitness F e)
    (hS : S = (2 : ℝ) • R - 1) (hs : S * (W.E + f) = (W.E + f) * S) :
    R * (W.w - f) = (W.w - f) * R := by
  rw [W.w_def, sub_sub, mul_sub, sub_mul, mul_one, one_mul, sign_comm hS hs]

theorem rest_piece (hR : Projection R) (hA : Projection A) (hc : R * A = A * R) :
    Piece (R * A) A := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [mul_assoc, ← mul_assoc A, ← hc, mul_assoc R A, hA.sq, ← mul_assoc, hR.sq]
  · rw [star_mul, hR.sa, hA.sa, hc]
  · rw [mul_assoc, hA.sq]
  · rw [← mul_assoc, ← hc, mul_assoc, hA.sq]

/-- Both the whole remaining corner and its positive part are in the paired algebra. -/
def pairAlg (W : CommonPieceWitness F e) (i j : Fin 3) :=
  StarAlgebra.adjoin ℂ ({W.w, W.q i, W.q j} : Set M)

theorem rest_closure (W : CommonPieceWitness F e) {i j : Fin 3}
    (hij : i ≠ j) (hf : Piece f W.w) (tf : F.tr f = e)
    (qi : W.q i * f = 0) (qj : W.q j * f = 0)
    (hc : R * (W.X i * W.X j) = W.X i * W.X j * R)
    (hr : Piece (R * (W.w - f)) (W.w - f)) :
    InL2Closure F (pairAlg W i j : Set M) (W.w - f) ∧
    InL2Closure F (pairAlg W i j : Set M) (R * (W.w - f)) := by
  let U := W.X i * W.X j
  let d := W.w - f
  have hd : Projection d := (hf.compl (w_proj W)).proj
  have xf (l : Fin 3) (h : W.q l * f = 0) : W.X l * f = -f := by
    rw [W.X_def, W.Q_def, sub_mul, smul_mul_assoc, add_mul, piece_orth W hf, h, one_mul]
    module
  have cd (l : Fin 3) (h : W.q l * f = 0) : d * W.X l = W.X l * d := by
    have fx : f * W.X l = -f := by
      simpa only [star_mul, hf.proj.sa, (W.hX l).1, star_neg] using congrArg star (xf l h)
    have ex : W.E * W.X l = W.E := by
      simpa only [star_mul, W.projE.sa, (W.hX l).1] using congrArg star (xE W l)
    unfold d
    rw [W.w_def, sub_mul, sub_mul, mul_sub, mul_sub, one_mul, mul_one, fx, ex, xf l h, xE]
  have du : d * U = U * d := by
    unfold U
    rw [← mul_assoc, cd i qi, mul_assoc, cd j qj, ← mul_assoc]
  have xu (l : Fin 3) : (2 : ℝ) • W.q l - W.w = W.X l - W.E := by
    rw [W.w_def, W.X_def, W.Q_def, smul_add]
    module
  have val : ((2 : ℝ) • W.q i - W.w) * ((2 : ℝ) • W.q j - W.w) = U - W.E := by
    have ex : W.E * W.X j = W.E := by
      simpa only [star_mul, W.projE.sa, (W.hX j).1] using congrArg star (xE W j)
    rw [xu, xu, sub_mul, mul_sub, mul_sub, xE, ex, W.projE.sq, sub_self, sub_zero]
  have lift (y : M) (hy : InCorner d y) (h : y * U = U * y) :
      InL2Closure F (pairAlg W i j : Set M) y := by
    apply W.pair_commutant_in_subalg i j hij f hf tf qi qj y hy
    have ed := piece_orth W (hf.compl (w_proj W))
    have ye : y * W.E = 0 := by
      rw [← hy.2, mul_assoc, rev_prod W.projE hd ed, mul_zero]
    have ey : W.E * y = 0 := by rw [← hy.1, ← mul_assoc, ed, zero_mul]
    rw [val, mul_sub, sub_mul, ye, ey, h]
  refine ⟨lift d ⟨hd.sq,hd.sq⟩ du, lift (R*d) ⟨hr.left,hr.right⟩ ?_⟩
  change R * U = U * R at hc
  rw [mul_assoc, du, ← mul_assoc, hc, mul_assoc]

def c : ℝ := 1 / Real.sqrt 2

theorem c_sq : c * c = 1 / 2 := by
  unfold c
  rw [div_mul_div_comm, Real.mul_self_sqrt (by norm_num), one_mul]

def weight (f r : M) := r + c • f

def liftV (u₀ f r : M) := c • (u₀ + f) + r

theorem iso_formula (hE : Projection E) (hf : Projection f) (hr : Projection r)
    (ef : E * f = 0) (er : E * r = 0) (fr : f * r = 0)
    (hu : EquivBy f E u₀) :
    star (liftV u₀ f r) * liftV u₀ f r = f + r ∧
    liftV u₀ f r * star (liftV u₀ f r) =
      (1/2 : ℝ) • (E + f + (u₀ + star u₀)) + r := by
  have fu : f * u₀ = 0 := by rw [← hu.onDst, ← mul_assoc, rev_prod hE hf ef, zero_mul]
  have ru : r * u₀ = 0 := by rw [← hu.onDst, ← mul_assoc, rev_prod hE hr er, zero_mul]
  have ur : u₀ * r = 0 := by rw [← hu.onSrc, mul_assoc, fr, mul_zero]
  have sf : star u₀ * f = 0 := by
    simpa only [star_mul, hf.sa, star_zero] using congrArg star fu
  have sr : star u₀ * r = 0 := by
    simpa only [star_mul, hr.sa, star_zero] using congrArg star ru
  have rs : r * star u₀ = 0 := by
    simpa only [star_mul, hr.sa, star_zero] using congrArg star ur
  have fs : f * star u₀ = star u₀ := by
    simpa only [star_mul, hf.sa] using congrArg star hu.onSrc
  constructor <;>
    simp only [liftV, star_add, star_smul, star_trivial, hr.sa, hf.sa, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, hu.initial, hu.final, hu.onSrc, fs, fu, ru, ur, sf,
      sr, rs, fr, rev_prod hf hr fr, hf.sq, hr.sq, smul_add, smul_smul, c_sq] <;> module

theorem range_eq (W : CommonPieceWitness F e) (hS : S = (2 : ℝ) • R - 1)
    (he : S * (W.E + f) = u₀ + star u₀) :
    (1/2 : ℝ) • (W.E + f + (u₀ + star u₀)) + R * (W.w - f) = R := by
  rw [← he, hS, sub_mul, smul_mul_assoc, one_mul, W.w_def, mul_sub, mul_sub, mul_one,
    mul_add]
  module

def third (f r q : M) := (2 : ℝ) • (weight f r * q * weight f r) - r

theorem weight_facts (W : CommonPieceWitness F e)
    (hf : Piece f W.w) (hr : Piece r W.w) (fr : f * r = 0) :
    star (weight f r) = weight f r ∧ W.E * weight f r = 0 ∧
    weight f r * W.w = weight f r ∧ weight f r * weight f r = r + (1/2 : ℝ) • f := by
  unfold weight
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [star_add, hr.proj.sa, star_smul, star_trivial, hf.proj.sa]
  · rw [mul_add, mul_smul_comm, piece_orth W hr, piece_orth W hf, smul_zero, add_zero]
  · rw [add_mul, smul_mul_assoc, hr.right, hf.right]
  · rw [add_mul, mul_add, mul_add, hr.proj.sq, mul_smul_comm,
      rev_prod hf.proj hr.proj fr, smul_zero, add_zero, smul_mul_assoc, fr, smul_zero,
      zero_add, smul_mul_assoc, mul_smul_comm, hf.proj.sq, smul_smul, c_sq]

/-- (12.1). The formula for the pullback has no dependence on the exchange map. -/
theorem exact_cancellation (W : CommonPieceWitness F e) (l : Fin 3)
    (hf : Piece f W.w) (hr : Piece r W.w) (fr : f * r = 0)
    (hu : EquivBy f W.E u₀) :
    let a := weight f r
    let x := (2 : ℝ) • W.q l - W.w
    let v := liftV u₀ f r
    star v * W.X l * v = (1/2 : ℝ) • f + a * x * a ∧
    (1/2 : ℝ) • f + a * x * a = third f r (W.q l) := by
  obtain ⟨sa,ea,aw,aa⟩ := weight_facts W hf hr fr
  let a := weight f r
  let x := (2 : ℝ) • W.q l - W.w
  have ae : a * W.E = 0 := by
    simpa only [star_mul,sa,W.projE.sa, star_zero] using congrArg star ea
  have xu : W.X l * u₀ = u₀ := by rw [← hu.onDst, ← mul_assoc, xE]
  have ux : star u₀ * W.X l = star u₀ := by
    simpa only [star_mul, (W.hX l).1] using congrArg star xu
  have au : a * u₀ = 0 := by rw [← hu.onDst, ← mul_assoc, ae, zero_mul]
  have ua : star u₀ * a = 0 := by
    unfold a at *
    simpa only [star_mul, sa, star_zero] using congrArg star au
  have xa : W.X l * a = x * a := by
    change W.E * a = 0 at ea
    rw [show W.X l = W.E + x by
      unfold x
      rw [W.X_def, W.Q_def, W.w_def, smul_add]
      module, add_mul, ea, zero_add]
  have vv : liftV u₀ f r = c • u₀ + a := by unfold liftV a weight; rw [smul_add]; abel
  change star (liftV u₀ f r) * W.X l * liftV u₀ f r = (1/2 : ℝ) • f + a*x*a ∧
    (1/2 : ℝ) • f + a*x*a = third f r (W.q l)
  constructor
  · change star a = a at sa
    rw [vv, star_add, star_smul, star_trivial, sa, add_mul, smul_mul_assoc, ux,
      add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, hu.initial, smul_smul,
      c_sq, smul_mul_assoc, ua, smul_zero, add_zero, mul_smul_comm, mul_assoc a (W.X l) u₀,
      xu, au, smul_zero, zero_add, mul_assoc a (W.X l), xa, mul_assoc a x]
  · change a * W.w = a at aw
    change a * a = _ at aa
    unfold x
    rw [mul_sub, mul_smul_comm, aw, sub_mul, smul_mul_assoc, aa]
    unfold third a
    module

theorem pull_mul (hV : V * star V = R) (a b : M) :
    (star V * a * V) * (star V * b * V) = star V * (a * R * b) * V := by
  simp only [← mul_assoc]
  rw [mul_assoc (star V * a) V, hV]

theorem pull_anti {p q : M} (hp : Projection p) (hq : Projection q)
    (hpq : p * q = 0) (kp : p * X * p = 0) (kq : q * X * q = 0)
    (hg : star V * V = g) (hV : V * star V = p + q) (vg : V * g = V) :
    let J := star V * (p - q) * V
    let H := star V * X * V
    InCorner g J ∧ star J = J ∧ J * J = g ∧ J * H = -H * J ∧ InCorner g H := by
  have gv : g * star V = star V := by
    have sg : star g = g := by rw [← hg, star_mul, star_star]
    simpa only [star_mul, sg] using congrArg star vg
  have inc (a : M) : InCorner g (star V * a * V) :=
    ⟨by rw [← mul_assoc, ← mul_assoc, gv], by rw [mul_assoc, vg]⟩
  have pr : (p-q) * (p+q) = p-q := by
    rw [sub_mul, mul_add, mul_add, hp.sq, hq.sq, hpq, rev_prod hp hq hpq, zero_add, add_zero]
  have rp : (p+q) * (p-q) = p-q := by
    rw [mul_sub, add_mul, add_mul, hp.sq, hq.sq, hpq, rev_prod hp hq hpq, zero_add, add_zero]
  have left : (p+q) * V = V := by rw [← hV, mul_assoc, hg, vg]
  have right : star V * (p+q) = star V := by rw [← hV, ← mul_assoc, hg, gv]
  refine ⟨inc _, ?_, ?_, ?_, inc _⟩
  · simp only [star_mul, star_sub, star_star, hp.sa, hq.sa, mul_assoc]
  · rw [pull_mul hV, pr, sub_mul, mul_sub p, mul_sub q, hp.sq, hq.sq, hpq, rev_prod hp hq hpq,
      sub_zero, _root_.zero_sub, sub_neg_eq_add, right, hg]
  · have mid : (p-q) * X * (p+q) = -((p+q) * X * (p-q)) := by
      rw [sub_mul, sub_mul, mul_add, mul_add, add_mul, add_mul, mul_sub, mul_sub, kp, kq]
      abel
    rw [neg_mul, pull_mul hV, pull_mul hV, pr, mul_assoc X, rp]
    calc
      _ = star V * ((p-q) * X * (p+q)) * V := by simp only [mul_assoc, left]
      _ = _ := by rw [mid, mul_neg, neg_mul, mul_assoc (p+q), ← mul_assoc (star V), right]

theorem lift_support {p q : M} (hp : Projection p) (hq : Projection q) (hpq : p*q=0)
    (urf : u₀ * p = u₀) (urq : u₀ * q = 0) :
    liftV u₀ p q * (p+q) = liftV u₀ p q := by
  simp only [liftV, add_mul, smul_mul_assoc, mul_add, urf, urq, hp.sq, hq.sq, hpq,
    rev_prod hp hq hpq, add_zero, zero_add, smul_zero]

/-- Output of the paired reduction. All data are constructed from the given flag. -/
structure Pullback (W : CommonPieceWitness F e) where
  i : Fin 3
  j : Fin 3
  l : Fin 3
  ij : i ≠ j
  il : i ≠ l
  jl : j ≠ l
  f : M
  r : M
  J : M
  hf : Piece f W.w
  hr : Piece r (W.w - f)
  tf : F.tr f = e
  tr : F.tr r = 1/2 - e
  rest : InL2Closure F (pairAlg W i j : Set M) (W.w - f)
  pos : InL2Closure F (pairAlg W i j : Set M) r
  inc : InCorner (f + r) (third f r (W.q l))
  inJ : InCorner (f + r) J
  saJ : star J = J
  sqJ : J * J = f + r
  anti : J * third f r (W.q l) = -third f r (W.q l) * J

theorem paired_pullback (W : CommonPieceWitness F e) {P : Fin 4 → M}
    (hP : PairedFlag4 F W.X P) : Nonempty (Pullback W) := by
  obtain ⟨i,j,k,hij,hi,hj⟩ := hP.paired
  obtain ⟨l,il,jl⟩ : ∃ l : Fin 3, i ≠ l ∧ j ≠ l := by
    revert i j
    exact fun i j _ _ _ => by fin_cases i <;> fin_cases j <;> decide
  obtain ⟨f,hf,tf,qi,qj,hm⟩ := W.pair_f i j hij
  let R := P 0 + P k.succ
  let S := (2 : ℝ) • R - 1
  have pq := hP.row.sep 0 k.succ (Fin.succ_ne_zero k).symm
  have hR : Projection R := merge_proj (hP.row.proj 0) (hP.row.proj _) pq
  obtain ⟨hs,hs2⟩ := sign_proj hR (rfl : S = _)
  have ai := anticomm (W.hX i).2.1 hi
  have aj := anticomm (W.hX j).2.1 hj
  have hprod := sign_comm (rfl : S = (2 : ℝ) • R - 1) (paired_comm ai aj)
  have hfS := exchange W hs hs2 ai aj hf tf hm
  let u₀ := W.E * S
  obtain ⟨hu, he, he'⟩ := exchange_iso W.projE hs hs2 hfS
  have hc := reduce_rest W (rfl : S = (2 : ℝ) • R - 1) (he.trans he'.symm)
  let r := R * (W.w - f)
  have hr : Piece r (W.w - f) := rest_piece hR (hf.compl (w_proj W)).proj hc
  have hrw := hr.trans (hf.compl (w_proj W))
  have fr : f * r = 0 := by
    rw [← hr.left, ← mul_assoc, mul_sub, hf.right, hf.proj.sq, sub_self, zero_mul]
  obtain ⟨hd,hrc⟩ := rest_closure W hij hf tf qi qj hprod hr
  let V := liftV u₀ f r
  obtain ⟨hg,hv⟩ := iso_formula W.projE hf.proj hr.proj (piece_orth W hf)
    (piece_orth W hrw) fr hu
  have vv : V * star V = R := hv.trans (range_eq W (rfl : S = (2 : ℝ) • R - 1) he)
  have tr : F.tr r = 1/2 - e := by
    have h : F.tr (f + r) = F.tr R := by rw [← hg, F.traceFacts.cyclic, vv]
    unfold R at h
    rw [map_add, tf, map_add, hP.equi, hP.equi] at h
    linarith
  have vg : V * (f + r) = V := lift_support hf.proj hr.proj fr hu.onSrc
    (by unfold u₀; rw [← hu.onSrc, mul_assoc, fr, mul_zero])
  have hh := exact_cancellation W l hf hrw fr hu
  have h : star V * W.X l * V = third f r (W.q l) := hh.1.trans hh.2
  obtain ⟨inJ,saJ,sqJ,anti,inc⟩ := pull_anti (hP.row.proj 0) (hP.row.proj _) pq
    (hP.row.kill 0 l) (hP.row.kill k.succ l) hg vv vg
  rw [h] at anti inc
  exact ⟨⟨i,j,l,hij,il,jl,f,r,_,hf,hr,tf,tr,hd,hrc,inc,inJ,saJ,sqJ,anti⟩⟩

end

namespace Pullback

variable {W : CommonPieceWitness F e} (T : Pullback W)

def g := T.f + T.r
def H := third T.f T.r (W.q T.l)
theorem piece : Piece T.g W.w := T.hf.grow T.hr (w_proj W)
theorem rw_piece : Piece T.r W.w := T.hr.trans (T.hf.compl (w_proj W))
theorem orth : T.f * T.r = 0 := by
  rw [← T.hr.left, ← mul_assoc, mul_sub, T.hf.right, T.hf.proj.sq, sub_self, zero_mul]
theorem selfadj : star T.H = T.H := by
  have ha := (weight_facts W T.hf T.rw_piece T.orth).1
  simp only [H, third, star_sub, star_smul, star_trivial, star_mul, ha, (W.projq _).sa,
    T.hr.proj.sa, mul_assoc]
theorem traces :
    let s := e / (1 - e)
    let p := (1 - s) / 2
    F.cornerTr W.w T.f = s ∧ F.cornerTr W.w T.r = p ∧
    F.cornerTr W.w (W.w - T.f - T.r) = p := by
  have hw : F.tr W.w = 1-e := by rw [W.w_def, map_sub, F.traceFacts.one, W.trE]
  have ne : 1 - e ≠ 0 := by have := W.he_le; norm_num at this; linarith
  simp only [II1.cornerTr_apply, map_sub, hw, T.tf, T.tr]
  constructor
  · field_simp
  · field_simp
    ring_nf
    simp

end Pullback
end Compression.LowerFive.Ch12_14
