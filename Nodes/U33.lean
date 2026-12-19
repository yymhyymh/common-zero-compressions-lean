import Approved
import Nodes.U06
import Nodes.U07

/-! U33 单格图投影（上册 65、67–68 页）。源和两行都在同一个因子中。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U33
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] {e x y A S P Q : M} {l u ε : ℝ}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

private theorem nn (h : Library.Pos x) : 0 ≤ x := by
  obtain ⟨a,rfl⟩ := h
  exact star_mul_self_nonneg _

private theorem root_sa (x : M) : star (CFC.sqrt x) = CFC.sqrt x :=
  (IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq

private theorem pos (h : 0 ≤ x) : Library.Pos x :=
  ⟨CFC.sqrt x, by rw [root_sa,CFC.sqrt_mul_sqrt_self _ h]⟩

private theorem proj_nn (he : Projection e) : 0 ≤ e :=
  nn ⟨e,by rw [he.sa,he.sq]⟩

private theorem proj_bound (he : Projection e) : ‖e‖ ≤ 1 := by
  have h : ‖star e * e‖ = ‖e‖ * ‖e‖ := CStarRing.norm_star_mul_self
  rw [he.sa,he.sq] at h
  nlinarith

private theorem kill (h : 0 ≤ x) (hz : star y * x * y = 0) : x*y = 0 := by
  obtain ⟨a,rfl⟩ := pos h
  have z : a*y = 0 := (CStarRing.star_mul_self_eq_zero_iff _).mp
    (by simpa only [star_mul,mul_assoc] using hz)
  rw [mul_assoc,z,mul_zero]

private theorem root_corner (he : Projection e) (hx : InCorner e x) (h : 0 ≤ x) :
    InCorner e (CFC.sqrt x) := by
  have hh : CFC.sqrt x * e = CFC.sqrt x := by
    apply sub_eq_zero.mp
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    have z : star (CFC.sqrt x) * (CFC.sqrt x*e - CFC.sqrt x) = 0 := by
      rw [root_sa,mul_sub,← mul_assoc,CFC.sqrt_mul_sqrt_self _ h,hx.2,sub_self]
    rw [star_sub,star_mul,sub_mul,mul_assoc,z,mul_zero,sub_zero]
  exact ⟨by simpa only [star_mul,he.sa,root_sa] using congrArg star hh,hh⟩

private theorem chi_valid (x : M) {s : Set ℝ} (hs : MeasurableSet s) :
    ValidBorel x (chi s) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const,1,fun t _ => ?_⟩
  unfold chi
  split <;> simp

variable [WStarAlgebra M] (F : II1 M)

theorem rs_iff (he : Projection e) (hx : InCorner e x) :
    F.rs x = e ↔ ∀ a, InCorner e a → x*a = 0 → a = 0 := by
  have h := U06.rs_eq_iff F he x
  rw [hx.2] at h
  constructor
  · intro hr a ha hz
    have t := U06.rk_mul_left_of_rs F (b := x) (by rw [hx.2,hr]) ha.1
    rw [hz] at t
    have z : F.ls a = 0 := F.proj_zero (F.ls_spec a).proj (by
      change F.rk a = 0
      rw [← t,F.rk_proj (show Projection (0:M) from ⟨zero_mul _,star_zero _⟩),map_zero])
    simpa only [z,zero_mul] using (F.ls_spec a).fix.symm
  · exact fun H => h.mpr fun a ha => H a ⟨ha.left,ha.right⟩

theorem ls_iff (he : Projection e) (hx : InCorner e x) (hs : star x = x) :
    F.ls x = e ↔ ∀ a, InCorner e a → x*a = 0 → a = 0 := by
  rw [← rs_iff F he hx,← F.ls_star,hs]

theorem rk_dense (he : Projection e) (ha : InCorner e A) (hr : F.rs A = e) :
    (∀ x, e*x = x → F.rk (A*x) = F.rk x) ∧
    (∀ x, x*e = x → F.rk (x*A) = F.rk x) := by
  have h : F.rs (A*e) = e := by rw [ha.2,hr]
  exact ⟨fun _ => U06.rk_mul_left_of_rs F h,fun _ => U06.rk_mul_right_of_rs F he ha h⟩
private theorem neg_spectrum (hs : star S = S) :
    0 ≤ -(S * F.spectral S (Set.Iio 0)) ∧
    0 ≤ S - S * F.spectral S (Set.Iio 0) := by
  let f := chi (Set.Iio 0)
  have c : ValidBorel S (fun t => (t : ℂ)) :=
    ⟨Complex.measurable_ofReal,‖S‖,fun t ht => by simpa using ht⟩
  have b : ValidBorel S f := chi_valid S measurableSet_Iio
  have m : ValidBorel S (fun _ => (-1:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  have p : ValidBorel S (fun t => (t:ℂ)*f t) := by
    refine ⟨c.1.mul b.1,‖S‖,fun t ht => ?_⟩
    by_cases h : t < 0
    · simpa [f,chi,h] using ht
    · simp [f,chi,h]
  have n : ValidBorel S (fun t => (-1:ℂ)*((t:ℂ)*f t)) := by
    obtain ⟨r,hr⟩ := p.2
    exact ⟨m.1.mul p.1,r,fun t ht => by simpa using hr t ht⟩
  have d : ValidBorel S (fun t => (t:ℂ) + (-1:ℂ)*((t:ℂ)*f t)) := by
    obtain ⟨r,hr⟩ := n.2
    refine ⟨c.1.add n.1,‖S‖+r,fun t ht => (norm_add_le _ _).trans ?_⟩
    exact add_le_add (by simpa using ht) (hr t ht)
  have hn := F.borel.pos hs n (by
    intro t _
    by_cases h : t < 0
    · simp [f,chi,h,h.le]
    · simp [f,chi,h])
  have hd := F.borel.pos hs d (by
    intro t _
    by_cases h : t < 0
    · simp [f,chi,h]
    · simp [f,chi,h,le_of_not_gt h])
  rw [F.borel.sum hs c n] at hd
  rw [F.borel.prod hs m p,F.borel.prod hs c b,F.borel.scalar hs,F.borel.coord hs,
    neg_one_smul,neg_mul,one_mul] at hn hd
  rw [sub_eq_add_neg]
  exact ⟨nn hn,nn hd⟩

/-- 负谱投影 q 在 e 内。(e-q)A 的角内核至少有 q 的迹。
在该核上 A 的像落入 q，正性迫使该像为零。无需截断或可逆性。 -/
theorem pos_of_mul_dense_pos (he : Projection e) (ha : InCorner e A)
    (as' : star A = A) (_ap : Library.Pos A) (al : F.ls A = e)
    (sc : InCorner e S) (hs : star S = S) (h : Library.Pos (A*S*A)) :
    Library.Pos S := by
  let q := F.spectral S (Set.Iio 0)
  have annih (z : M) (hz : S*z = 0) : q*z = 0 := by
    have t := F.borel.intertwine hs (star_zero M) (hz.trans (mul_zero z).symm)
      (chi_valid S (s := Set.Iio 0) measurableSet_Iio) (chi_valid 0 measurableSet_Iio)
    change q*z = z*F.fc 0 (chi (Set.Iio 0)) at t
    rw [t,F.fc_zero (chi_valid (0:M) (s := Set.Iio 0) measurableSet_Iio).1]
    simp [chi]
  have qp : Projection q := F.spectral_proj hs measurableSet_Iio
  have qe := annih (1-e) (by rw [mul_sub,mul_one,sc.2,sub_self])
  rw [mul_sub,mul_one,sub_eq_zero] at qe
  have pq : Piece q e := ⟨qp,qe.symm,by
    simpa only [star_mul,he.sa,qp.sa] using congrArg star qe.symm⟩
  have neg : 0 ≤ -(S*q) := (neg_spectrum F hs).1
  obtain ⟨k,hk,hz,ht,_⟩ := U06.kernelIn F he ((e-q)*A)
  have kq : q*(A*k) = A*k := by
    rw [sub_mul,ha.1,sub_mul,mul_assoc q,sub_eq_zero] at hz
    exact hz.symm
  have hp : 0 ≤ star (A*k) * S * (A*k) := by
    simpa only [star_mul,as',mul_assoc] using conjugate_nonneg (nn h) k
  have zn := conjugate_nonneg neg (A*k)
  rw [mul_neg,neg_mul,mul_assoc, mul_assoc S,kq,← mul_assoc,neg_nonneg] at zn
  have z : star (A*k) * -(S*q) * (A*k) = 0 := by
    rw [mul_neg,neg_mul,mul_assoc,mul_assoc S,kq,← mul_assoc,le_antisymm zn hp,neg_zero]
  have sk := kill neg z
  rw [neg_mul,mul_assoc,kq,neg_eq_zero] at sk
  have ak := kq.symm.trans (annih _ sk)
  have kz := (ls_iff F he ha as').mp al k ⟨hk.left,hk.right⟩ ak
  have bound := F.rk_mul_left (e-q) A
  rw [F.rk_proj (pq.compl he).proj,map_sub] at bound
  rw [kz,map_zero,mul_assoc,ha.2] at ht
  have qz := F.proj_zero qp (le_antisymm (by linarith only [ht,bound]) (F.traceFacts.nonneg qp))
  have hpos : 0 ≤ S - S*q := (neg_spectrum F hs).2
  rw [qz,mul_zero,sub_zero] at hpos
  exact pos hpos

/- S01 作用于正因子的实平方根，借交织律将两个交换正因子
的乘积写成正的合同式。这样不必将角单位误作环境单位。 -/
include F in
private theorem root_comm (h : 0 ≤ x) (hc : x*y = y*x) :
    CFC.sqrt x*y = y*CFC.sqrt x := by
  let f : ℝ → ℂ := fun t => Real.sqrt t
  have hf : ValidBorel x f := by
    refine ⟨Complex.measurable_ofReal.comp Real.continuous_sqrt.measurable,
      Real.sqrt ‖x‖,fun t ht => ?_⟩
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt ((le_abs_self t).trans ht)
  have hs := (IsSelfAdjoint.of_nonneg h).star_eq
  have r : CFC.sqrt x = F.fc x f := by
    apply CFC.sqrt_unique
    · have coord : ValidBorel x (fun t => (t : ℂ)) :=
        ⟨Complex.measurable_ofReal,‖x‖,fun t ht => by simpa using ht⟩
      have ff : (fun t => f t * f t) = fun t : ℝ => (t : ℂ) * chi (Set.Ioi 0) t := by
        funext t
        by_cases ht : 0 < t
        · unfold f
          rw [← Complex.ofReal_mul,Real.mul_self_sqrt ht.le]
          simp [chi,ht]
        · simp [f,chi,ht,Real.sqrt_eq_zero_of_nonpos (le_of_not_gt ht)]
      unfold II1.fc
      rw [← F.borel.prod hs hf hf,ff,F.borel.prod hs coord (chi_valid _ measurableSet_Ioi),
        F.borel.coord hs]
      change x * F.spectral x (Set.Ioi 0) = x
      obtain ⟨a,rfl⟩ := pos h
      rw [← U06.rs_spectral,mul_assoc,(F.rs_spec a).fix]
    · exact nn (F.borel.pos hs hf (by intro t _; simp [f,Real.sqrt_nonneg]))
  rw [r]
  exact F.fc_commute hs hc hf

include F in
private theorem prod_nn (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : x*y = y*x) : 0 ≤ x*y := by
  have t := conjugate_nonneg hy (CFC.sqrt x)
  rw [root_sa,mul_assoc,← root_comm F hx hc,← mul_assoc,CFC.sqrt_mul_sqrt_self _ hx] at t
  exact t

/-- 幅值的全部输入。两端都闭，允许 l = 0。 -/
structure Band (F : II1 M) (e x : M) (l u : ℝ) : Prop where
  corner : InCorner e x
  sa : star x = x
  lower : Library.Pos (x - l • e)
  upper : Library.Pos (u • e - x)
  full : F.rs x = e

variable {F} {v : Fin 2 → M}

theorem Band.positive (h : Band F e x l u) (he : Projection e) (hl : 0 ≤ l) :
    Library.Pos x :=
  pos ((smul_nonneg hl (proj_nn he)).trans (sub_nonneg.mp (nn h.lower)))

private theorem Band.poly (h : Band F e x l u) (he : Projection e) (hl : 0 ≤ l)
    (hu : l ≤ u) :
    0 ≤ (u-l) • x + (l*u) • e - x*x ∧ 0 ≤ (u-l) • x - (l*u) • e + x*x := by
  have hx := nn (h.positive he hl)
  have a := add_nonneg hx (smul_nonneg hl (proj_nn he))
  have b := add_nonneg hx (smul_nonneg (hl.trans hu) (proj_nn he))
  have ex := h.corner.1
  have xe := h.corner.2
  have r := prod_nn F (nn h.upper) a (by
    simp only [sub_mul,mul_add,mul_sub,add_mul,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,
      ex,xe,he.sq,smul_comm u l]
    abel)
  have s := prod_nn F (nn h.lower) b (by
    simp only [sub_mul,mul_add,mul_sub,add_mul,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,
      ex,xe,he.sq,smul_comm u l]
    abel)
  simp only [sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,ex,xe,he.sq,
    smul_smul,mul_comm u l] at r s
  rw [sub_smul]
  constructor
  · convert r using 1
    abel
  · convert s using 1
    abel

theorem quadratic_bounds (he : Projection e) (hl : 0 ≤ l) (hu : l ≤ u)
    (hp : Band F e P l u) (hq : Band F e Q l u) :
    Library.Pos ((u-l) • (P+Q) - (P*P-Q*Q)) ∧
    Library.Pos ((u-l) • (P+Q) + (P*P-Q*Q)) := by
  obtain ⟨p,r⟩ := hp.poly he hl hu
  obtain ⟨q,s⟩ := hq.poly he hl hu
  rw [smul_add]
  constructor
  · apply pos
    convert add_nonneg p s using 1
    abel
  · apply pos
    convert add_nonneg q r using 1
    abel

variable (F) in
include F in
private theorem norm_corner {w : ℝ} (he : Projection e) (hw : 0 ≤ w)
    (hc : InCorner e x) (hs : star x = x) (a : Library.Pos (w • e - x))
    (b : Library.Pos (w • e + x)) : ‖x‖ ≤ w := by
  have t := prod_nn F (nn a) (nn b) (by
    simp only [sub_mul,mul_add,mul_sub,add_mul,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,hc.1,hc.2]
    abel)
  have le : star x*x ≤ (w*w) • e := by
    rw [hs,← sub_nonneg]
    simp only [sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_sub,smul_add,
      hc.1,hc.2,he.sq,smul_smul] at t
    convert t using 1
    abel
  have bd := CStarAlgebra.norm_le_norm_of_nonneg_of_le (star_mul_self_nonneg x) le
  rw [CStarRing.norm_star_mul_self,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_self_nonneg w)] at bd
  have h := bd.trans (mul_le_of_le_one_right (mul_self_nonneg w) (proj_bound he))
  nlinarith

/-! ### 两行与极分解 -/

def Q_cell (v : Fin 2 → M) := U07.frameProj v
def Y_cell (v : Fin 2 → M) (P Q : M) :=
  U07.assemble v v (Matrix.diagonal ![P,-Q])
def G (e x : M) := CFC.sqrt (e-x*x)
def G_cell (v : Fin 2 → M) (e P Q : M) :=
  U07.assemble v v (Matrix.diagonal ![G e P,G e Q])
def B (P Q : M) := P+Q
def B_sqrt (P Q : M) := CFC.sqrt (B P Q)
def W (v : Fin 2 → M) (P Q : M) (ε : ℝ) :=
  v 0 * CFC.sqrt P + (ε • v 1) * CFC.sqrt Q

def V (F : II1 M) (v : Fin 2 → M) (P Q : M) (ε : ℝ) := (F.pol (W v P Q ε)).v
def R (F : II1 M) (v : Fin 2 → M) (P Q : M) (ε : ℝ) :=
  V F v P Q ε * star (V F v P Q ε)
def L (F : II1 M) (v : Fin 2 → M) (P Q : M) (ε : ℝ) :=
  Q_cell v - R F v P Q ε

omit [WStarAlgebra M] in
theorem Q_eq (v : Fin 2 → M) : Q_cell v = v 0 * star (v 0) + v 1 * star (v 1) :=
  Fin.sum_univ_two (fun i => v i * star (v i))
omit [WStarAlgebra M] in
theorem Y_eq (v : Fin 2 → M) (P Q : M) :
    Y_cell v P Q = v 0*P*star (v 0) - v 1*Q*star (v 1) := by
  simp [Y_cell,U07.assemble,Fin.sum_univ_two,Matrix.diagonal_apply,sub_eq_add_neg]
omit [WStarAlgebra M] in
theorem G_eq (v : Fin 2 → M) (e P Q : M) :
    G_cell v e P Q = v 0*G e P*star (v 0) + v 1*G e Q*star (v 1) := by
  simp [G_cell,U07.assemble,Fin.sum_univ_two,Matrix.diagonal_apply]

theorem Band.cosine (h : Band F e x l u) (he : Projection e) (hl : 0 ≤ l)
    (hu : u ≤ 1) :
    Library.Pos (e-x*x) ∧ InCorner e (G e x) ∧ star (G e x) = G e x ∧
    G e x * G e x = e-x*x ∧ G e x * x = x * G e x ∧
    CFC.sqrt x * G e x = G e x * CFC.sqrt x := by
  have hx := nn (h.positive he hl)
  have le : x ≤ e := (sub_nonneg.mp (nn h.upper)).trans
    (by simpa only [one_smul] using smul_le_smul_of_nonneg_right hu (proj_nn he))
  have t := prod_nn F (sub_nonneg.mpr le) (add_nonneg (proj_nn he) hx) (by
    simp only [mul_add,sub_mul,mul_sub,add_mul,h.corner.1,h.corner.2]
    abel)
  have d : 0 ≤ e-x*x := by
    simp only [mul_add,sub_mul,he.sq,h.corner.1,h.corner.2] at t
    convert t using 1
    abel
  have c : InCorner e (e-x*x) :=
    ⟨by rw [mul_sub,he.sq,← mul_assoc,h.corner.1],by rw [sub_mul,he.sq,mul_assoc,h.corner.2]⟩
  have g : G e x * x = x * G e x := root_comm F d
    (by rw [sub_mul,mul_sub,h.corner.1,h.corner.2,mul_assoc])
  exact ⟨pos d,root_corner he c d,root_sa _,CFC.sqrt_mul_sqrt_self _ d,g,
    root_comm F hx g.symm⟩

structure Base (F : II1 M) (e P Q : M) : Prop where
  corner : InCorner e (B P Q)
  sa : star (B P Q) = B P Q
  positive : Library.Pos (B P Q)
  ls : F.ls (B P Q) = e
  rs : F.rs (B P Q) = e
  rootCorner : InCorner e (B_sqrt P Q)
  rootSa : star (B_sqrt P Q) = B_sqrt P Q
  rootPos : Library.Pos (B_sqrt P Q)
  square : B_sqrt P Q * B_sqrt P Q = B P Q
  rootLs : F.ls (B_sqrt P Q) = e
  rootRs : F.rs (B_sqrt P Q) = e

theorem base_spec (he : Projection e) (hl : 0 ≤ l) (hp : Band F e P l u)
    (hq : Band F e Q l u) : Base F e P Q := by
  have p := nn (hp.positive he hl)
  have q := nn (hq.positive he hl)
  have b : 0 ≤ B P Q := add_nonneg p q
  have c : InCorner e (B P Q) := ⟨by rw [B,mul_add,hp.corner.1,hq.corner.1],
    by rw [B,add_mul,hp.corner.2,hq.corner.2]⟩
  have s : star (B P Q) = B P Q := by rw [B,star_add,hp.sa,hq.sa]
  have ker : ∀ a, InCorner e a → B P Q * a = 0 → a = 0 := by
    intro a ha hz
    have z : star a * (P+Q) * a = 0 := by rw [mul_assoc,show (P+Q)*a = 0 from hz,mul_zero]
    rw [mul_add,add_mul] at z
    have zp : star a * P * a = 0 := le_antisymm
      ((le_add_of_nonneg_right (conjugate_nonneg q a)).trans_eq z) (conjugate_nonneg p a)
    exact (rs_iff F he hp.corner).mp hp.full a ha (kill p zp)
  have rc : InCorner e (B_sqrt P Q) := root_corner he c b
  have sq : B_sqrt P Q * B_sqrt P Q = B P Q := CFC.sqrt_mul_sqrt_self _ b
  have kr : ∀ a, InCorner e a → B_sqrt P Q * a = 0 → a = 0 := by
    intro a ha hz
    exact ker a ha (by rw [← sq,mul_assoc,hz,mul_zero])
  exact ⟨c,s,pos b,(ls_iff F he c s).mpr ker,(rs_iff F he c).mpr ker,
    rc,root_sa _,pos CFC.sqrt_nonneg,sq,(ls_iff F he rc (root_sa _)).mpr kr,
    (rs_iff F he rc).mpr kr⟩

private theorem sign_sq (hε : ε = 1 ∨ ε = -1) : ε*ε = 1 := by
  rcases hε with rfl|rfl <;> simp

private theorem rows (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (ε : ℝ) :
    star (v 0) * W v P Q ε = CFC.sqrt P ∧
    star (v 1) * W v P Q ε = ε • CFC.sqrt Q := by
  have a := root_corner hv.proj hp.corner (nn (hp.positive hv.proj hl))
  have b := root_corner hv.proj hq.corner (nn (hq.positive hv.proj hl))
  simp [W,mul_add,← mul_assoc,mul_smul_comm,smul_mul_assoc,hv.gram,a.1,b.1]

theorem W_square (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    star (W v P Q ε) * W v P Q ε = B P Q := by
  obtain ⟨a,b⟩ := rows hv hl hp hq ε
  conv_lhs => lhs; unfold W
  simp only [star_add,star_mul,star_smul,star_trivial,root_sa]
  rw [add_mul,
    mul_assoc,a,mul_assoc,smul_mul_assoc,b,smul_smul,sign_sq hε,one_smul,
    CFC.sqrt_mul_sqrt_self _ (nn (hp.positive hv.proj hl)),
    CFC.sqrt_mul_sqrt_self _ (nn (hq.positive hv.proj hl)),B]

theorem rs_gram (F : II1 M) (x : M) : F.rs (star x*x) = F.rs x := by
  have a := F.rs_spec (star x*x)
  have b := F.rs_spec x
  have z : x * F.rs (star x*x) = x := by
    have h : star x * (x * F.rs (star x*x) - x) = 0 := by
      rw [mul_sub,← mul_assoc,a.fix,sub_self]
    apply sub_eq_zero.mp
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_sub,star_mul,sub_mul,mul_assoc,h,mul_zero,sub_zero]
  exact (a.least _ b.proj (by rw [mul_assoc,b.fix])).right.symm.trans
    (b.least _ a.proj z).left

structure Graph (F : II1 M) (e : M) (v : Fin 2 → M) (P Q : M) (ε : ℝ) : Prop where
  gram : star (W v P Q ε)*W v P Q ε = B P Q
  modulus : F.modulus (W v P Q ε) = B_sqrt P Q
  source : F.rs (W v P Q ε) = e
  factor : W v P Q ε = V F v P Q ε * B_sqrt P Q
  initial : star (V F v P Q ε)*V F v P Q ε = e
  onSrc : V F v P Q ε * e = V F v P Q ε
  right : Piece (R F v P Q ε) (Q_cell v)
  left : Piece (L F v P Q ε) (Q_cell v)
  orth : R F v P Q ε * L F v P Q ε = 0
  total : R F v P Q ε + L F v P Q ε = Q_cell v
  trR : F.tr (R F v P Q ε) = F.tr e
  trL : F.tr (L F v P Q ε) = F.tr e
  half : F.tr (R F v P Q ε) = F.tr (Q_cell v)/2 ∧
    F.tr (L F v P Q ε) = F.tr (Q_cell v)/2
  perp : star (V F v P Q ε) * L F v P Q ε = 0
  cancel : star (W v P Q ε) * L F v P Q ε = 0

theorem graph_spec (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    Graph F e v P Q ε := by
  have b := base_spec hv.proj hl hp hq
  have g := W_square hv hl hp hq hε
  let w := W v P Q ε
  let t := V F v P Q ε
  let r := R F v P Q ε
  let d := L F v P Q ε
  have m : F.modulus w = B_sqrt P Q :=
    (CFC.sqrt_unique ((F.pol w).sq.trans g) (nn (F.pol w).pos)).symm
  have f : w = t * B_sqrt P Q := by rw [← m]; exact (F.pol w).fac.symm
  have i : F.rs w = e := by rw [← rs_gram,show star w*w = B P Q from g,b.rs]
  have ini : star t*t = e := i
  have src : t*e = t := by rw [← ini,← mul_assoc]; exact (F.pol w).unit
  have fix : Q_cell v * w = w := by
    unfold Q_cell w W
    rw [mul_add,← mul_assoc,hv.fix,← mul_assoc,mul_smul_comm,hv.fix]
  have pr : Piece r (Q_cell v) := (F.ls_spec w).least _ hv.projection fix
  have pd : Piece d (Q_cell v) := pr.compl hv.projection
  have orth : r*d = 0 := by
    change r*(Q_cell v-r) = 0
    rw [mul_sub,pr.right,pr.proj.sq,sub_self]
  have total : r+d = Q_cell v := add_sub_cancel _ _
  have tr : F.tr r = F.tr e := (F.rk_right w).trans (congrArg F.tr i)
  have cell : F.tr (Q_cell v) = 2*F.tr e := by
    simpa only [Nat.cast_ofNat,Q_cell] using hv.tr_frameProj F
  have td : F.tr d = F.tr e := by
    change F.tr (Q_cell v-r) = _
    rw [map_sub,tr,cell,two_mul,add_sub_cancel_right]
  have z : star t*d = 0 := by
    have h : star t*r = star t := by
      change star t*(t*star t) = _
      rw [← mul_assoc,ini]
      simpa only [star_mul,hv.proj.sa] using congrArg star src
    rw [← h,mul_assoc,orth,mul_zero]
  have zw : star w*d = 0 := by rw [f,star_mul,mul_assoc,z,mul_zero]
  exact ⟨g,m,i,f,ini,src,pr,pd,orth,total,tr,td,⟨by rw [cell]; linarith,
    by rw [cell]; linarith⟩,z,zw⟩

theorem weighted_cancel (g : Graph F e v P Q ε) :
    CFC.sqrt P * (star (v 0) * L F v P Q ε) =
    (-ε) • (CFC.sqrt Q * (star (v 1) * L F v P Q ε)) := by
  have z := g.cancel
  simp only [W,star_add,star_mul,root_sa,star_smul,star_trivial,add_mul,mul_assoc,
    smul_mul_assoc,mul_smul_comm] at z
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left z

omit [WStarAlgebra M] in
private theorem norm_sign (hε : ε = 1 ∨ ε = -1) (x : M) :
    star (ε • x) * (ε • x) = star x*x := by
  rcases hε with rfl|rfl <;> simp

omit [WStarAlgebra M] in
private theorem gram_row {d : M} (hd : star d = d) (hx : 0 ≤ x) (a : M) :
    star (CFC.sqrt x * (star a*d)) * (CFC.sqrt x * (star a*d)) =
    d * (a*x*star a) * d := by
  simp only [star_mul,star_star,root_sa,hd,mul_assoc]
  rw [← mul_assoc (CFC.sqrt x),CFC.sqrt_mul_sqrt_self _ hx]

theorem zero_compression (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    L F v P Q ε * Y_cell v P Q * L F v P Q ε = 0 := by
  have g := graph_spec hv hl hp hq hε
  have z := congrArg (fun a : M => star a*a) (weighted_cancel g)
  dsimp only at z
  rw [neg_smul,star_neg,neg_mul,mul_neg,neg_neg,norm_sign hε,
    gram_row g.left.proj.sa (nn (hp.positive hv.proj hl)),
    gram_row g.left.proj.sa (nn (hq.positive hv.proj hl))] at z
  rw [Y_eq,mul_sub,sub_mul,z,sub_self]

omit [WStarAlgebra M] in
private theorem row_sq {a w : M} (hx : 0 ≤ x)
    (h : star a*w = ε • CFC.sqrt x) (hε : ε = 1 ∨ ε = -1) :
    star w * (a*x*star a) * w = x*x := by
  have hs : star w*a = ε • CFC.sqrt x := by
    simpa only [star_mul,star_star,star_smul,star_trivial,root_sa] using congrArg star h
  have comm : CFC.sqrt x * x = x * CFC.sqrt x := by
    have t := mul_assoc (CFC.sqrt x) (CFC.sqrt x) (CFC.sqrt x)
    rw [CFC.sqrt_mul_sqrt_self _ hx] at t
    exact t.symm
  rw [← mul_assoc,← mul_assoc,hs,mul_assoc _ (star a),h,smul_mul_assoc,
    mul_smul_comm,smul_mul_assoc,smul_smul,sign_sq hε,one_smul,comm,mul_assoc,CFC.sqrt_mul_sqrt_self _ hx]

/-- (10.2) 第一式。 -/
theorem rectangle_Y (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    B_sqrt P Q * (star (V F v P Q ε) * Y_cell v P Q * V F v P Q ε) * B_sqrt P Q =
    P*P-Q*Q := by
  have g := graph_spec hv hl hp hq hε
  obtain ⟨a,b⟩ := rows hv hl hp hq ε
  have t : star (W v P Q ε) * Y_cell v P Q * W v P Q ε = P*P-Q*Q := by
    rw [Y_eq,mul_sub,sub_mul,
      row_sq (nn (hp.positive hv.proj hl)) (a.trans (one_smul ℝ _).symm) (Or.inl rfl),
      row_sq (nn (hq.positive hv.proj hl)) b hε]
  rw [g.factor,star_mul,(base_spec hv.proj hl hp hq).rootSa] at t
  simpa only [mul_assoc] using t

omit [WStarAlgebra M] in
private theorem row_cross {a w z : M} (h : star a*w = ε • CFC.sqrt x)
    (comm : CFC.sqrt x*y = y*CFC.sqrt x) :
    star w * (a*y*star a) * z = y * (ε • (CFC.sqrt x * (star a*z))) := by
  have hs : star w*a = ε • CFC.sqrt x := by
    simpa only [star_mul,star_star,star_smul,star_trivial,root_sa] using congrArg star h
  rw [← mul_assoc,← mul_assoc,hs,smul_mul_assoc,comm]
  simp only [mul_assoc,smul_mul_assoc,mul_smul_comm]

/-- (10.2) 第二式。只交换同一个幅值的函数。 -/
theorem rectangle_G (hv : U07.ColFrame e v) (hl : 0 ≤ l) (hu : u ≤ 1)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    B_sqrt P Q * (star (V F v P Q ε) * G_cell v e P Q * L F v P Q ε) =
    (G e P-G e Q) * CFC.sqrt P * (star (v 0) * L F v P Q ε) := by
  have g := graph_spec hv hl hp hq hε
  obtain ⟨a,b⟩ := rows hv hl hp hq ε
  obtain ⟨_,_,_,_,_,p⟩ := hp.cosine hv.proj hl hu
  obtain ⟨_,_,_,_,_,q⟩ := hq.cosine hv.proj hl hu
  have z := weighted_cancel g
  rw [neg_smul] at z
  have zn := congrArg Neg.neg z
  rw [neg_neg] at zn
  have w : star (W v P Q ε) = B_sqrt P Q * star (V F v P Q ε) := by
    rw [g.factor,star_mul,(base_spec hv.proj hl hp hq).rootSa]
  rw [← mul_assoc,← mul_assoc,← w,G_eq,mul_add,add_mul,
    row_cross (a.trans (one_smul ℝ _).symm) p,one_smul,row_cross b q,← zn,
    mul_neg,← sub_eq_add_neg,← sub_mul,← mul_assoc]

/-! ### 秩、范数和迹 -/
def T (F : II1 M) (v : Fin 2 → M) (P Q : M) (ε : ℝ) :=
  star (V F v P Q ε) * Y_cell v P Q * V F v P Q ε

theorem T_spec (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    InCorner e (T F v P Q ε) ∧ star (T F v P Q ε) = T F v P Q ε ∧
    R F v P Q ε * Y_cell v P Q * R F v P Q ε =
    V F v P Q ε * T F v P Q ε * star (V F v P Q ε) := by
  have g := graph_spec hv hl hp hq hε
  have a : e * star (V F v P Q ε) = star (V F v P Q ε) := by
    simpa only [star_mul,hv.proj.sa] using congrArg star g.onSrc
  have s : star (Y_cell v P Q) = Y_cell v P Q := by
    simp only [Y_eq,star_sub,star_mul,star_star,hp.sa,hq.sa,mul_assoc]
  unfold T R
  exact ⟨⟨by rw [← mul_assoc,← mul_assoc,a],by rw [mul_assoc,g.onSrc]⟩,
    by rw [star_mul,star_mul,star_star,s,mul_assoc],by simp only [mul_assoc]⟩

theorem rank_Y (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    F.rk (R F v P Q ε * Y_cell v P Q * R F v P Q ε) ≤ 2 * F.rk (P-Q) := by
  have b := base_spec hv.proj hl hp hq
  obtain ⟨c,_,eq⟩ := T_spec hv hl hp hq hε
  obtain ⟨a,d⟩ := rk_dense F hv.proj b.rootCorner b.rootRs
  have t := congrArg F.rk (rectangle_Y hv hl hp hq hε)
  change F.rk (B_sqrt P Q * T F v P Q ε * B_sqrt P Q) = _ at t
  rw [d _ (by rw [mul_assoc,c.2]),a _ c.1] at t
  have diff : P*P-Q*Q = P*(P-Q)+(P-Q)*Q := by rw [mul_sub,sub_mul]; abel
  rw [eq]
  refine (F.rk_mul_left _ _).trans ((F.rk_mul_right _ _).trans ?_)
  rw [t,diff,two_mul]
  exact (U06.rk_add F _ _).trans (add_le_add (F.rk_mul_right _ _) (F.rk_mul_left _ _))

theorem rank_G (hv : U07.ColFrame e v) (hl : 0 ≤ l) (hu : u ≤ 1)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    F.rk (R F v P Q ε * G_cell v e P Q * L F v P Q ε) ≤ F.rk (G e P-G e Q) := by
  have b := base_spec hv.proj hl hp hq
  have g := graph_spec hv hl hp hq hε
  have a : e * star (V F v P Q ε) = star (V F v P Q ε) := by
    simpa only [star_mul,hv.proj.sa] using congrArg star g.onSrc
  have t := congrArg F.rk (rectangle_G hv hl hu hp hq hε)
  rw [(rk_dense F hv.proj b.rootCorner b.rootRs).1 _
    (by rw [← mul_assoc,← mul_assoc,a])] at t
  rw [R,mul_assoc,mul_assoc]
  refine (F.rk_mul_right _ _).trans ?_
  rw [← mul_assoc,t]
  exact (F.rk_mul_left _ _).trans (F.rk_mul_left _ _)

theorem norm_Y (hv : U07.ColFrame e v) (hl : 0 ≤ l) (hu : l ≤ u)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    ‖R F v P Q ε * Y_cell v P Q * R F v P Q ε‖ ≤ u-l := by
  have b := base_spec hv.proj hl hp hq
  have g := graph_spec hv hl hp hq hε
  obtain ⟨c,s,eq⟩ := T_spec hv hl hp hq hε
  have rt : B_sqrt P Q * T F v P Q ε * B_sqrt P Q = P*P-Q*Q :=
    rectangle_Y hv hl hp hq hε
  obtain ⟨lo,hi⟩ := quadratic_bounds hv.proj hl hu hp hq
  have tn : ‖T F v P Q ε‖ ≤ u-l := by
    apply norm_corner F hv.proj (sub_nonneg.mpr hu) c s
    · apply pos_of_mul_dense_pos F hv.proj b.rootCorner b.rootSa b.rootPos b.rootLs
      · constructor <;> simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
          hv.proj.sq,c.1,c.2]
      · simp only [star_sub,star_smul,star_trivial,hv.proj.sa,s]
      · rw [mul_sub,sub_mul,mul_smul_comm,b.rootCorner.2,smul_mul_assoc,b.square,rt]
        exact lo
    · apply pos_of_mul_dense_pos F hv.proj b.rootCorner b.rootSa b.rootPos b.rootLs
      · constructor <;> simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,
          hv.proj.sq,c.1,c.2]
      · simp only [star_add,star_smul,star_trivial,hv.proj.sa,s]
      · rw [mul_add,add_mul,mul_smul_comm,b.rootCorner.2,smul_mul_assoc,b.square,rt]
        exact hi
  have vn : ‖V F v P Q ε‖ ≤ 1 := by
    have t := congrArg norm g.initial
    rw [CStarRing.norm_star_mul_self] at t
    nlinarith only [t,proj_bound hv.proj]
  rw [eq]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_star]
  exact (mul_le_of_le_one_right (norm_nonneg _) vn).trans
    ((norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) vn).trans tn))

theorem tau_Y (hv : U07.ColFrame e v) (hp : Band F e P l u) (hq : Band F e Q l u) :
    F.tau (Y_cell v P Q) = F.tau P - F.tau Q := by
  rw [Y_eq,map_sub,F.cyclic,← mul_assoc,(hv.equivBy 0).initial,hp.corner.1,
    F.cyclic (v 1*Q),← mul_assoc,(hv.equivBy 1).initial,hq.corner.1]

theorem tau_RYR (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1) :
    F.tau (R F v P Q ε * Y_cell v P Q * R F v P Q ε) = F.tau P - F.tau Q := by
  have g := graph_spec hv hl hp hq hε
  have z := congrArg F.tau (zero_compression hv hl hp hq hε)
  rw [F.cyclic,← mul_assoc,g.left.proj.sq,map_zero] at z
  have cy : Q_cell v * Y_cell v P Q = Y_cell v P Q :=
    (U07.assemble_support hv hv _).1
  have a := congrArg F.tau cy
  rw [← g.total,add_mul,map_add,z,add_zero] at a
  rw [F.cyclic,← mul_assoc,g.right.proj.sq,a,tau_Y hv hp hq]

theorem trace_zero (hv : U07.ColFrame e v) (hl : 0 ≤ l)
    (hp : Band F e P l u) (hq : Band F e Q l u) (hε : ε = 1 ∨ ε = -1)
    (ht : F.tr P = F.tr Q) :
    F.tr (R F v P Q ε * Y_cell v P Q * R F v P Q ε) = 0 ∧
    F.tau (R F v P Q ε * Y_cell v P Q * R F v P Q ε) = 0 := by
  have real {a : M} (sa : star a = a) : (F.tr a : ℂ) = F.tau a := by
    apply Complex.conj_eq_iff_re.mp
    change star (F.tau a) = F.tau a
    rw [← F.star_eq,sa]
  have t : F.tau P = F.tau Q := by rw [← real hp.sa,← real hq.sa,ht]
  rw [F.tr_eq_re,tau_RYR hv hl hp hq hε,t,sub_self]
  exact ⟨rfl,rfl⟩

/-- 一个取向的全部输出。上端超过 1 时只保留 Y 的结论。 -/
structure Conclusion (F : II1 M) (e : M) (v : Fin 2 → M) (P Q : M)
    (l u ε : ℝ) : Prop extends Graph F e v P Q ε where
  zero : L F v P Q ε * Y_cell v P Q * L F v P Q ε = 0
  rectY : B_sqrt P Q * T F v P Q ε * B_sqrt P Q = P*P-Q*Q
  rectG : u ≤ 1 → B_sqrt P Q * (star (V F v P Q ε) * G_cell v e P Q * L F v P Q ε) =
    (G e P-G e Q) * CFC.sqrt P * (star (v 0) * L F v P Q ε)
  rankY : F.rk (R F v P Q ε * Y_cell v P Q * R F v P Q ε) ≤ 2 * F.rk (P-Q)
  rankG : u ≤ 1 → F.rk (R F v P Q ε * G_cell v e P Q * L F v P Q ε) ≤ F.rk (G e P-G e Q)
  normY : ‖R F v P Q ε * Y_cell v P Q * R F v P Q ε‖ ≤ u-l
  tau : F.tau (R F v P Q ε * Y_cell v P Q * R F v P Q ε) = F.tau P - F.tau Q
  traceZero : F.tr P = F.tr Q →
    F.tr (R F v P Q ε * Y_cell v P Q * R F v P Q ε) = 0 ∧
    F.tau (R F v P Q ε * Y_cell v P Q * R F v P Q ε) = 0

/-- U33。两种符号使用相同的列组和幅值，互补性仅在固定符号内断言。 -/
theorem result (hv : U07.ColFrame e v) (hl : 0 ≤ l) (hu : l ≤ u)
    (hp : Band F e P l u) (hq : Band F e Q l u) :
    Base F e P Q ∧ ∀ ε : ℝ, ε = 1 ∨ ε = -1 → Conclusion F e v P Q l u ε := by
  refine ⟨base_spec hv.proj hl hp hq, fun ε hε => ?_⟩
  exact ⟨graph_spec hv hl hp hq hε,zero_compression hv hl hp hq hε,
    rectangle_Y hv hl hp hq hε,fun h => rectangle_G hv hl h hp hq hε,
    rank_Y hv hl hp hq hε,fun h => rank_G hv hl h hp hq hε,norm_Y hv hl hu hp hq hε,
    tau_RYR hv hl hp hq hε,trace_zero hv hl hp hq hε⟩

end
end Compression.Work.U33
