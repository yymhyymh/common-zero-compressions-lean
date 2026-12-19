import Approved
import Nodes.U08
import Nodes.U12
import Nodes.U29
import Nodes.U30
import Mathlib.LinearAlgebra.Matrix.PosDef

/-! L06，跨侧矩形的共同极限。全迹上的 f 加权源侧，g 加权目标侧。
只对固定的符号使用镜像，网格上的读数均在原代数中定义。 -/
open Compression Compression.Book Compression.Library Filter
open scoped Topology ComplexOrder Matrix
namespace Compression.Work.L06
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "I" => Set.Icc (0 : ℝ) 1
abbrev Test := ℝ → ℝ
abbrev Vec := Fin 3 → ℂ
abbrev Mat := Matrix (Fin 3) (Fin 3) ℂ
def supNorm (f : Test) := sSup ((fun t => |f t|) '' I)
def NonnegOn (f : Test) := ∀ t ∈ I, 0 ≤ f t
def UnitOn (f : Test) := ∀ t ∈ I, f t ∈ I
def even (a : ℕ) : Test := fun t => t ^ (2*a)
def mass (z : Vec) := 3 * ∑ i, ‖z i‖ ^ 2
def quad (A : Mat) (z : Vec) := ∑ i, ∑ j, star (z i) * A i j * z j
def μ_z (μ : Test → Test → Mat) (f g : Test) (z : Vec) := (quad (μ f g) z).re

variable {f g f₀ g₀ : Test}

theorem le_supNorm (hf : ContinuousOn f I) {t : ℝ} (ht : t ∈ I) : |f t| ≤ supNorm f :=
  le_csSup (isCompact_Icc.image_of_continuousOn hf.abs).bddAbove (Set.mem_image_of_mem _ ht)

theorem supNorm_nonneg (hf : ContinuousOn f I) : 0 ≤ supNorm f :=
  (abs_nonneg _).trans (le_supNorm hf (show (0:ℝ) ∈ I from ⟨le_rfl,zero_le_one⟩))

theorem supNorm_le {b : ℝ} (h : ∀ t ∈ I, |f t| ≤ b) : supNorm f ≤ b :=
  csSup_le ((Set.nonempty_Icc.mpr zero_le_one).image _) (by rintro _ ⟨t,ht,rfl⟩; exact h t ht)

theorem even_cont (a : ℕ) : ContinuousOn (even a) I := continuousOn_id.pow _

theorem even_bound (a : ℕ) : supNorm (even a) ≤ 1 := by
  apply supNorm_le
  intro t ht
  rw [even, abs_of_nonneg (pow_nonneg ht.1 _)]
  exact pow_le_one₀ ht.1 ht.2

section Operators
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {F : II1 M} {X : Fin 3 → M} {p J w G x : M}

def D (X : Fin 3 → M) (J : M) := CFC.sqrt (U12.Z_of (X 2) J)
def window (F : II1 M) (x : M) (f : Test) := F.fc x (U30.extend f)
def ν_at (F : II1 M) (X : Fin 3 → M) (J : M) (f : Test) := F.tr (window F (D X J) f)
abbrev T_raw (p : M) (X : Fin 3 → M) := U12.rawCross p X
def T_z (p : M) (X : Fin 3 → M) (z : Vec) := ∑ i, z i • T_raw p X i
def μ_at (F : II1 M) (X : Fin 3 → M) (p J : M) (f g : Test) : Mat :=
  Matrix.of fun i j => 2 * F.tau (window F (D X J) f * star (T_raw p X i) *
    window F (D X J) g * T_raw p X j)
def μ_quad_at (F : II1 M) (X : Fin 3 → M) (p J : M) (f g : Test) :=
  quad (μ_at F X p J f g)

private theorem clamp (t : ℝ) : min |t| 1 ∈ I :=
  ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩

omit [WStarAlgebra M] in
private theorem validReal (x : M) (hf : Continuous f) :
    ValidBorel x (fun t => (f t : ℂ)) := by
  obtain ⟨B,hB⟩ := isCompact_Icc (a := -‖x‖) (b := ‖x‖) |>.exists_bound_of_continuousOn
    hf.continuousOn
  exact ⟨Complex.measurable_ofReal.comp hf.measurable,B,fun t ht => by
    rw [Complex.norm_real]; exact hB _ (abs_le.mp ht)⟩

private theorem fcReal_poly (F : II1 M) (sx : IsSelfAdjoint x) (q : Polynomial ℝ) :
    F.fc x (fun t => ((q.eval t : ℝ) : ℂ)) = cfc q.eval x := by
  have powEq (n : ℕ) : F.fc x (fun t => ((t^n : ℝ) : ℂ)) = x^n := by
    unfold II1.fc
    induction n with
    | zero => simp only [pow_zero,Complex.ofReal_one,F.borel.scalar sx.star_eq,one_smul]
    | succ n ih =>
      simp only [pow_succ,Complex.ofReal_mul]
      rw [F.borel.prod sx.star_eq (validReal x (f := fun t => t^n) (continuous_id.pow n))
        (validReal x (f := fun t => t) continuous_id),ih,F.borel.coord sx.star_eq]
  induction q using Polynomial.induction_on' with
  | add q r hq hr =>
    simp only [Polynomial.eval_add,Complex.ofReal_add]
    rw [cfc_add x q.eval r.eval q.continuous.continuousOn r.continuous.continuousOn,← hq,← hr]
    exact F.borel.sum sx.star_eq (validReal x q.continuous) (validReal x r.continuous)
  | monomial n c =>
    simp only [Polynomial.eval_monomial,Complex.ofReal_mul]
    rw [cfc_const_mul c (fun t : ℝ => t^n) x, cfc_pow_id (R := ℝ) x n sx]
    unfold II1.fc at *
    rw [F.borel.prod sx.star_eq (validReal x (continuous_const (y := c)))
      (validReal x (f := fun t => t^n) (continuous_id.pow n)),F.borel.scalar sx.star_eq,powEq,
      smul_mul_assoc,one_mul,Complex.coe_smul]

/-- S01 的谱演算在连续实函数上与 mathlib 的演算相同。 -/
theorem window_cfc (F : II1 M) (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) (hf : ContinuousOn f I) :
    window F x f = cfc f x := by
  letI : Nontrivial M := ⟨0,1,fun h => zero_ne_one ((map_zero F.tau).symm.trans
    ((congrArg F.tau h).trans F.one))⟩
  let u : Test := fun t => f (min |t| 1)
  have hu : Continuous u := hf.comp_continuous (continuous_id.abs.min continuous_const) clamp
  have sx := IsSelfAdjoint.of_nonneg hx
  have he : cfc f x = cfc u x := by
    apply cfc_congr
    intro t ht
    have h : t ∈ I := ⟨spectrum_nonneg_of_nonneg hx ht,
      (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem ht).trans hn)⟩
    simp only [u,abs_of_nonneg h.1,min_eq_left h.2]
  rw [he, ← sub_eq_zero, ← norm_le_zero_iff]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨q,hq⟩ := exists_polynomial_near_of_continuousOn (-‖x‖) ‖x‖ u hu.continuousOn
    (ε/2) (half_pos hε)
  have h₁ : ‖cfc q.eval x - cfc u x‖ ≤ ε/2 := by
    rw [← cfc_sub _ _ _ q.continuous.continuousOn hu.continuousOn]
    apply norm_cfc_le (half_pos hε).le
    intro t ht
    rw [Real.norm_eq_abs]
    exact (hq _ (abs_le.mp (by simpa using spectrum.norm_le_norm_of_mem ht))).le
  have hc := q.continuous.sub hu
  have eq : F.fc x (fun t => ((q.eval t - u t : ℝ) : ℂ)) + window F x f = cfc q.eval x := by
    rw [← fcReal_poly F sx]
    unfold window II1.fc
    change _ + F.borel.val x (fun t => (u t : ℂ)) = _
    rw [← F.borel.sum sx.star_eq (validReal x hc) (validReal x hu)]
    simp only [Complex.ofReal_sub,sub_add_cancel]
  have h₂ : ‖window F x f - cfc q.eval x‖ ≤ ε/2 := by
    rw [norm_sub_rev,← eq,add_sub_cancel_right]
    apply F.borel.bound sx.star_eq (validReal x hc)
    intro t ht
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (hq _ (abs_le.mp ht)).le
  have ht := dist_triangle (window F x f) (cfc q.eval x) (cfc u x)
  simp only [dist_eq_norm] at ht
  linarith

omit [WStarAlgebra M] in
private theorem D_sa (X : Fin 3 → M) (J : M) : star (D X J) = D X J :=
  (IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq

private theorem win_sa (F : II1 M) (sx : star x = x) (hf : ContinuousOn f I) :
    star (window F x f) = window F x f := by
  unfold window II1.fc
  rw [← F.borel.adj sx (U30.valid_extend x hf)]
  simp only [U30.extend,Complex.star_def,Complex.conj_ofReal]
  rfl

private theorem win_bound (F : II1 M) (sx : star x = x) (hf : ContinuousOn f I)
    {b : ℝ} (hb : ∀ t ∈ I, |f t| ≤ b) : ‖window F x f‖ ≤ b := by
  apply F.borel.bound sx (U30.valid_extend _ hf)
  intro t _
  rw [U30.extend,Complex.norm_real,Real.norm_eq_abs]
  exact hb _ (clamp t)

private theorem win_sqrt (F : II1 M) (sx : star x = x) (hf : ContinuousOn f I)
    (hn : NonnegOn f) :
    window F x (fun t => √(f t)) * window F x (fun t => √(f t)) = window F x f := by
  unfold window II1.fc
  rw [← F.borel.prod sx (U30.valid_extend x hf.sqrt) (U30.valid_extend x hf.sqrt)]
  congr 1
  funext t
  rw [U30.extend,U30.extend,← Complex.ofReal_mul,Real.mul_self_sqrt (hn _ (clamp t))]

private theorem win_lin (F : II1 M) (sx : star x = x) (hf : ContinuousOn f I)
    (hg : ContinuousOn g I) (a b : ℝ) :
    window F x (fun t => a*f t+b*g t) =
      (a : ℂ) • window F x f + (b : ℂ) • window F x g := by
  have sc {u : Test} (hu : ContinuousOn u I) (r : ℝ) :
      window F x (fun t => r*u t) = (r : ℂ) • window F x u := by
    have vr : ValidBorel x (fun _ => (r : ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
    unfold window II1.fc
    rw [show U30.extend (fun t => r*u t) = fun t => (r:ℂ)*U30.extend u t by
          funext t; simp only [U30.extend,Complex.ofReal_mul],
      F.borel.prod sx vr (U30.valid_extend x hu), F.borel.scalar sx,smul_mul_assoc,one_mul]
  rw [← sc hf,← sc hg]
  unfold window II1.fc
  rw [← F.borel.sum sx (U30.valid_extend x ((continuousOn_const (c := a)).mul hf))
    (U30.valid_extend x ((continuousOn_const (c := b)).mul hg))]
  congr 1
  funext t
  simp only [U30.extend,Complex.ofReal_add]

omit [WStarAlgebra M] in
private theorem proj_norm (hp : Projection p) : ‖p‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := p)
  rw [hp.sa,hp.sq] at h
  nlinarith

omit [WStarAlgebra M] in
private theorem sym_norm (hs : star x = x) (he : x*x = 1) : ‖x‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := x)
  rw [hs,he] at h
  nlinarith [proj_norm (p := (1:M)) ⟨one_mul _,star_one _⟩]

omit [WStarAlgebra M] in
private theorem proj_compl (hp : Projection p) : Projection (1-p) :=
  ((show Piece p 1 from ⟨hp,mul_one _,one_mul _⟩).compl ⟨one_mul _,star_one _⟩).proj

omit [WStarAlgebra M] in
private theorem mul_contract {a b : M} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a*b‖ ≤ 1 :=
  (norm_mul_le _ _).trans ((mul_le_mul ha hb (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem raw_norm (hX : SymInput F.tr X) (hp : Projection p) (i : Fin 3) :
    ‖T_raw p X i‖ ≤ 1 :=
  mul_contract (mul_contract (proj_norm (proj_compl hp))
    (sym_norm (hX i).1 (hX i).2.1)) (proj_norm hp)

theorem T_z_bound (hX : SymInput F.tr X) (hp : Projection p) (z : Vec) :
    ‖T_z p X z‖^2 ≤ mass z := by
  have hn : ‖T_z p X z‖ ≤ ∑ i, ‖z i‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (raw_norm hX hp i)
  apply (pow_le_pow_left₀ (norm_nonneg _) hn 2).trans
  simpa [mass] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Fin 3 => (1:ℝ)) (fun i => ‖z i‖)

theorem μ_at_hermitian (F : II1 M) (X : Fin 3 → M) (p J : M)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) : (μ_at F X p J f g).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, μ_at, Matrix.of_apply,star_mul,star_star,
    star_ofNat,← F.star_eq, win_sa F (D_sa X J) hf,win_sa F (D_sa X J) hg]
  simp only [← mul_assoc]
  rw [mul_comm _ (2 : ℂ), F.cyclic _ (window F (D X J) f)]
  simp only [mul_assoc]

theorem μ_quad_trace (F : II1 M) (X : Fin 3 → M) (p J : M) (f g : Test) (z : Vec) :
    μ_quad_at F X p J f g z =
      2 * F.tau (window F (D X J) f * star (T_z p X z) * window F (D X J) g * T_z p X z) := by
  simp only [μ_quad_at,quad,μ_at,Matrix.of_apply,T_z,star_sum,star_smul,
    Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem μ_quad_sq (F : II1 M) (X : Fin 3 → M) (p J : M)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (nf : NonnegOn f) (ng : NonnegOn g)
    (z : Vec) :
    μ_quad_at F X p J f g z = 2 * (F.n2sq
      (window F (D X J) (fun t => √(g t)) * T_z p X z *
        window F (D X J) (fun t => √(f t))) : ℂ) := by
  rw [μ_quad_trace,← (U08.tau_moments F _).2, star_mul,star_mul,
    win_sa F (D_sa X J) hf.sqrt, win_sa F (D_sa X J) hg.sqrt]
  let a := window F (D X J) (fun t => √(f t))
  let b := window F (D X J) (fun t => √(g t))
  rw [← win_sqrt F (D_sa X J) hf nf,← win_sqrt F (D_sa X J) hg ng,
    ← mul_assoc _ (b * T_z p X z) a, F.cyclic _ a]
  simp only [mul_assoc,a,b]

theorem μ_quad_nonneg (F : II1 M) (X : Fin 3 → M) (p J : M)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (nf : NonnegOn f) (ng : NonnegOn g)
    (z : Vec) : (μ_quad_at F X p J f g z).im = 0 ∧ 0 ≤ (μ_quad_at F X p J f g z).re := by
  rw [μ_quad_sq F X p J hf hg nf ng z,two_mul]
  simp only [Complex.add_im,Complex.add_re,Complex.ofReal_im,Complex.ofReal_re,add_zero]
  exact ⟨trivial, add_nonneg (F.n2sq_nonneg _) (F.n2sq_nonneg _)⟩

private theorem pos_of_quad {A : Mat} (hh : A.IsHermitian)
    (hn : ∀ z, (quad A z).im = 0 ∧ 0 ≤ (quad A z).re) : A.PosSemidef := by
  refine ⟨hh,fun z => ?_⟩
  have he : dotProduct (star z) (A *ᵥ z) = quad A z := by
    simp only [dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,mul_assoc,quad]
  rw [he,Complex.nonneg_iff]
  exact ⟨(hn z).2,(hn z).1.symm⟩

theorem μ_at_posSemidef (F : II1 M) (X : Fin 3 → M) (p J : M)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (nf : NonnegOn f) (ng : NonnegOn g) :
    (μ_at F X p J f g).PosSemidef :=
  pos_of_quad (μ_at_hermitian F X p J hf hg) (μ_quad_nonneg F X p J hf hg nf ng)

/-! 镜像只用于单个半角的两条交织等式和两侧等迹。 -/
private theorem abs_corner (F : II1 M) (hp : Projection p) (y : M) :
    InCorner p (F.modulus (comp p y)) := by
  have hy : InCorner p (comp p y) := (U05.corner_iff hp).mpr ⟨y,rfl⟩
  have k := (F.rs_spec _).least _ hp hy.2
  have h : F.rs (comp p y)*F.modulus (comp p y) = F.modulus (comp p y) :=
    (F.pol _).absSupport.fix
  have l : p*F.modulus (comp p y) = F.modulus (comp p y) := by rw [← h,← mul_assoc,k.left]
  have s : star (F.modulus (comp p y)) = F.modulus (comp p y) := (F.pol _).sa
  exact ⟨l,by simpa only [star_mul,hp.sa,s] using congrArg star l⟩

variable (H : U12.MirrorChart F X p J w G)
include H

private theorem mirror_inter :
    let y := F.modulus (comp p (X 2))
    y*p = p*D X J ∧ y*w = w*D X J := by
  let y := F.modulus (comp p (X 2))
  let d := F.modulus (comp (1-p) (X 2))
  have hy : InCorner p y := abs_corner F H.chart.lp _
  have hd : InCorner (1-p) d := abs_corner F H.chart.rp _
  have eq : D X J = y + d := H.dist.sqrt
  have pd : p*d = 0 := by
    rw [← hd.1,← mul_assoc,mul_sub,mul_one,H.chart.lp.sq,sub_self,zero_mul]
  have wy : w*y = 0 := by
    rw [← H.equiv.onSrc,mul_assoc,sub_mul,one_mul,hy.1,sub_self,mul_zero]
  change y*p = _ ∧ y*w = _
  rw [eq,mul_add,hy.1,pd,add_zero,mul_add,wy,zero_add]
  refine ⟨hy.2,?_⟩
  have hm : w*d*star w = y := H.mirrorAbs
  rw [← hm,mul_assoc,H.equiv.initial,mul_assoc,hd.2]

theorem window_inter (hf : ContinuousOn f I) :
    let y := F.modulus (comp p (X 2))
    window F y f * p = p * window F (D X J) f ∧
    window F y f * w = w * window F (D X J) f :=
  ⟨F.borel.intertwine (F.pol _).sa (D_sa X J) (mirror_inter H).1
    (U30.valid_extend _ hf) (U30.valid_extend _ hf),
   F.borel.intertwine (F.pol _).sa (D_sa X J) (mirror_inter H).2
    (U30.valid_extend _ hf) (U30.valid_extend _ hf)⟩

theorem ν_at_corner (hf : ContinuousOn f I) :
    ν_at F X J f = 2*F.tr (F.fcCorner p (F.modulus (comp p (X 2))) (U30.extend f)) := by
  rw [ν_at,window,D,F.tr_eq_re,F.tr_eq_re,H.dist.borel (U30.valid_extend _ hf),
    two_mul,Complex.add_re,two_mul]

theorem μ_at_corner (hf : ContinuousOn f I) (hg : ContinuousOn g I) (i j : Fin 3) :
    μ_at F X p J f g i j = 2 * F.tau
      (window F (F.modulus (comp p (X 2))) f * star (crossOp w p X i) *
        window F (F.modulus (comp p (X 2))) g * crossOp w p X j) := by
  let y := F.modulus (comp p (X 2))
  have h₁ : window F y f * star (T_raw p X i) = window F (D X J) f * star (T_raw p X i) := by
    have hs : p * star (T_raw p X i) = star (T_raw p X i) := by
      simpa only [star_mul,H.chart.lp.sa] using congrArg star
        (show T_raw p X i * p = T_raw p X i by rw [T_raw,U12.rawCross,mul_assoc,H.chart.lp.sq])
    have hp : window F y f * p = window F (D X J) f * p := by
      have e := congrArg star (window_inter H hf).1
      rw [star_mul,star_mul,H.chart.lp.sa,win_sa F (x := y) (F.pol _).sa hf,win_sa F (D_sa X J) hf] at e
      rw [← e]
      exact F.fc_commute (F.pol _).sa ((abs_corner F H.chart.lp _).2.trans
        (abs_corner F H.chart.lp _).1.symm) (U30.valid_extend _ hf)
    rw [← hs,← mul_assoc,hp,mul_assoc]
  have hi : star (T_raw p X i)*(1-p) = star (T_raw p X i) := by
    simpa only [star_mul,H.chart.rp.sa] using congrArg star
      (show (1-p)*T_raw p X i = T_raw p X i by
        rw [T_raw,U12.rawCross,← mul_assoc,← mul_assoc,H.chart.rp.sq])
  simp only [μ_at,Matrix.of_apply,H.raw,star_mul,← mul_assoc]
  rw [mul_assoc _ (window F y g) w,(window_inter H hg).2]
  simp only [← mul_assoc]
  rw [mul_assoc _ (star w) w,H.equiv.initial,mul_assoc _ _ (1-p),hi,h₁]

theorem ν_at_sides (hf : ContinuousOn f I) :
    2*F.tr (p * window F (D X J) f) = ν_at F X J f ∧
    2*F.tr ((1-p) * window F (D X J) f) = ν_at F X J f := by
  let A := window F (D X J) f
  have he : F.tr ((1-p)*A) = F.tr (p*A) := by
    rw [F.tr_eq_re,F.tr_eq_re,← H.equiv.initial,mul_assoc,← (window_inter H hf).2,
      F.cyclic (star w),mul_assoc,H.equiv.final,(window_inter H hf).1]
  change 2*F.tr (p*A) = F.tr A ∧ 2*F.tr ((1-p)*A) = F.tr A
  rw [he]
  rw [sub_mul,one_mul,map_sub] at he
  constructor <;> linarith

omit H

omit [WStarAlgebra M] in
theorem half_difference (he : p = (1/2 : ℝ) • (1+J)) : J = p-(1-p) := by
  rw [U12.halfDifference,he,smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,
    one_smul,add_sub_cancel_left]

/-- 对一般半迹投影，只在第三项上调用 U12 的镜像补齐。
这里没有假设前两项压缩为零。 -/
theorem half_dist (hX : SymInput F.tr X) (hp : Projection p) (ht : F.tr p = 1/2)
    (hj : J = p-(1-p)) :
    U12.Distribution F p (comp p (X 2)) (comp (1-p) (X 2)) (U12.Z_of (X 2) J) := by
  have hq := proj_compl hp
  have eq : F.tr p = F.tr (1-p) := by rw [map_sub,F.traceFacts.one,ht]; norm_num
  obtain ⟨sa,sqC,zero⟩ := hX 2
  have hy : InCorner p (comp p (X 2)) := (U05.corner_iff hp).mpr ⟨_,rfl⟩
  have hd : InCorner (1-p) (comp (1-p) (X 2)) := (U05.corner_iff hq).mpr ⟨_,rfl⟩
  have sy : star (comp p (X 2)) = comp p (X 2) := by
    rw [comp,star_mul,star_mul,hp.sa,sa,mul_assoc]
  have sd : star (comp (1-p) (X 2)) = comp (1-p) (X 2) := by
    rw [comp,star_mul,star_mul,hq.sa,sa,mul_assoc]
  let b := p*X 2*(1-p)
  have lb : p*b = b := by unfold b; rw [← mul_assoc,← mul_assoc,hp.sq]
  have rb : b*(1-p) = b := by unfold b; rw [mul_assoc,hq.sq]
  obtain ⟨hl,hr,off⟩ := U12.blockEquations hp sa sqC
  obtain ⟨_,vp,vm,_,_,hw,_,anti,_⟩ :=
    U12.completeMirror F hp hq hy hd sy sd lb rb hl hr off eq (U12.blockTrace F hp zero)
  rw [hj]
  exact (U12.distribution F hp ht hw hy hd sy sd anti (U12.Z_blocks hp (X 2))).2

theorem ν_half_sides (hX : SymInput F.tr X) (hp : Projection p) (ht : F.tr p = 1/2)
    (hj : J = p-(1-p)) (hf : ContinuousOn f I) :
    2*F.tr (p * window F (D X J) f) = ν_at F X J f ∧
    2*F.tr ((1-p) * window F (D X J) f) = ν_at F X J f := by
  have h := half_dist hX hp ht hj
  let y := F.modulus (comp p (X 2))
  have hy : InCorner p y := abs_corner F hp _
  have hd := abs_corner F (proj_compl hp) (X 2)
  have inter : y*p = p*D X J := by
    have hz : p*F.modulus (comp (1-p) (X 2)) = 0 := by
      rw [← hd.1,← mul_assoc,mul_sub,mul_one,hp.sq,sub_self,zero_mul]
    rw [D,h.sqrt,mul_add,hz,add_zero]
    exact hy.2.trans hy.1.symm
  have he : window F y f * p = p*window F (D X J) f :=
    F.borel.intertwine (F.pol _).sa (D_sa X J) inter
      (U30.valid_extend _ hf) (U30.valid_extend _ hf)
  have cut : F.fcCorner p y (U30.extend f) = p*window F (D X J) f := by
    change p*window F y f*p = _
    rw [mul_assoc,he,← mul_assoc,hp.sq]
  have l : 2*F.tr (p*window F (D X J) f) = ν_at F X J f := by
    rw [← cut,ν_at,window,D,F.tr_eq_re,F.tr_eq_re,h.borel (U30.valid_extend _ hf),
      two_mul,two_mul,Complex.add_re]
  refine ⟨l,?_⟩
  rw [sub_mul,one_mul,map_sub,← show ν_at F X J f = F.tr (window F (D X J) f) from rfl]
  linarith

variable (hp : Projection p) (ht : F.tr p = 1/2) (hj : J = p-(1-p))
include hp ht hj

theorem D_sq (hX : SymInput F.tr X) : D X J * D X J = U12.Z_of (X 2) J := by
  apply CFC.sqrt_mul_sqrt_self
  obtain ⟨a,ha⟩ := (half_dist hX hp ht hj).pos
  rw [ha]
  exact star_mul_self_nonneg _

theorem D_norm (hX : SymInput F.tr X) : ‖D X J‖ ≤ 1 := by
  have hq := proj_compl hp
  have hs : star J = J := by rw [hj,star_sub,hp.sa,hq.sa]
  have he : J*J = 1 := by
    rw [hj,sub_mul,mul_sub p,mul_sub (1-p) p,hp.sq,hq.sq,
      show p*(1-p) = 0 by rw [mul_sub,mul_one,hp.sq,sub_self],
      show (1-p)*p = 0 by rw [sub_mul,one_mul,hp.sq,sub_self]]
    abel
  have hnj := sym_norm hs he
  have hc := sym_norm (hX 2).1 (hX 2).2.1
  have havg : ‖(1/2 : ℝ) • (X 2 * J + J * X 2)‖ ≤ 1 := by
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    linarith [norm_add_le (X 2 * J) (J * X 2),mul_contract hc hnj,mul_contract hnj hc]
  have hz : ‖U12.Z_of (X 2) J‖ ≤ 1 := by rw [U12.Z_of,sq]; exact mul_contract havg havg
  have h := CStarRing.norm_star_mul_self (x := D X J)
  rw [D_sa,D_sq hp ht hj hX] at h
  nlinarith

theorem ν_at_cfc (hX : SymInput F.tr X) (hf : ContinuousOn f I) :
    ν_at F X J f = F.tr (cfc f (D X J)) :=
  congrArg F.tr (window_cfc F (x := D X J) CFC.sqrt_nonneg (D_norm hp ht hj hX) hf)

theorem μ_at_cfc (hX : SymInput F.tr X) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (i j : Fin 3) : μ_at F X p J f g i j =
      2 * F.tau (cfc f (D X J) * star (T_raw p X i) * cfc g (D X J) * T_raw p X j) := by
  simp only [μ_at,Matrix.of_apply,window_cfc F (x := D X J) CFC.sqrt_nonneg (D_norm hp ht hj hX) hf,
    window_cfc F (x := D X J) CFC.sqrt_nonneg (D_norm hp ht hj hX) hg]

omit hp ht hj in
include H in
theorem μ_at_mirror (hX : SymInput F.tr X) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (i j : Fin 3) : μ_at F X p J f g i j =
      2 * F.tau (cfc f (F.modulus (comp p (X 2))) * star (crossOp w p X i) *
        cfc g (F.modulus (comp p (X 2))) * crossOp w p X j) := by
  let y := F.modulus (comp p (X 2))
  have hy : 0 ≤ y := by
    obtain ⟨a,ha⟩ := (F.pol (comp p (X 2))).pos
    change 0 ≤ (F.pol (comp p (X 2))).a
    rw [ha]; exact star_mul_self_nonneg _
  have hn : ‖y‖ ≤ 1 := by
    have he : y = p*D X J := (abs_corner F H.chart.lp _).2.symm.trans (mirror_inter H).1
    rw [he]; exact mul_contract (proj_norm H.chart.lp) (D_norm H.chart.lp H.halfTrace H.difference hX)
  rw [μ_at_corner H hf hg,window_cfc F hy hn hf,window_cfc F hy hn hg]

theorem formula31 (hX : SymInput F.tr X) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (nf : NonnegOn f) (ng : NonnegOn g) (z : Vec) :
    μ_quad_at F X p J f g z = 2 * (F.n2sq
      (cfc (fun t => √(g t)) (D X J) * T_z p X z * cfc (fun t => √(f t)) (D X J)) : ℂ) := by
  rw [μ_quad_sq F X p J hf hg nf ng,window_cfc F (x := D X J) CFC.sqrt_nonneg (D_norm hp ht hj hX) hf.sqrt,
    window_cfc F (x := D X J) CFC.sqrt_nonneg (D_norm hp ht hj hX) hg.sqrt]

theorem μ_at_even (hX : SymInput F.tr X) (a b : ℕ) (i j : Fin 3) :
    μ_at F X p J (even a) (even b) i j =
      2 * F.tau (U12.Z_of (X 2) J ^ a * star (T_raw p X i) *
        U12.Z_of (X 2) J ^ b * T_raw p X j) := by
  have he (n : ℕ) : cfc (even n) (D X J) = U12.Z_of (X 2) J ^ n := by
    unfold even
    rw [cfc_pow_id (R := ℝ) _ _ (show IsSelfAdjoint (D X J) from D_sa X J),
      pow_mul,sq,D_sq hp ht hj hX]
  rw [μ_at_cfc hp ht hj hX (even_cont a) (even_cont b),he,he]
omit hp ht hj

private theorem side_bound {A B T : M} {c : ℝ} (F : II1 M) (hp : Projection p)
    (hs : star A = A) (ht : T*p = T) (hb : ‖B‖ ≤ 1) (hc : ‖T‖^2 ≤ c) :
    2 * F.n2sq (B*T*A) ≤ c * (2 * F.tr (p*(A*A))) := by
  have eq : F.n2sq (p*A) = F.tr (p*(A*A)) := by
    rw [II1.n2sq,star_mul,hs,hp.sa,← mul_assoc,mul_assoc A,hp.sq,F.tr_eq_re,
      mul_assoc A p A,F.cyclic A _,F.tr_eq_re,mul_assoc]
  have hn : ‖B*T‖ ≤ ‖T‖ :=
    (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) hb)
  have le := (U08.n2sq_mul_left F (B*T) (p*A)).trans
    (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hn 2).trans hc)
      (F.n2sq_nonneg _))
  rw [← mul_assoc,mul_assoc B T p,ht,eq] at le
  linarith

include hp ht hj in
theorem μ_at_margin (hX : SymInput F.tr X) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (uf : UnitOn f) (ug : UnitOn g) (z : Vec) :
    0 ≤ (μ_quad_at F X p J f g z).re ∧
    (μ_quad_at F X p J f g z).re ≤ mass z * min (ν_at F X J f) (ν_at F X J g) := by
  have nf : NonnegOn f := fun t ht => (uf t ht).1
  have ng : NonnegOn g := fun t ht => (ug t ht).1
  refine ⟨(μ_quad_nonneg F X p J hf hg nf ng z).2,?_⟩
  let A := window F (D X J) (fun t => √(f t))
  let B := window F (D X J) (fun t => √(g t))
  have sa : star A = A := win_sa F (D_sa X J) hf.sqrt
  have sb : star B = B := win_sa F (D_sa X J) hg.sqrt
  have bd {r : Test} (hr : ContinuousOn r I) (hu : UnitOn r) :
      ‖window F (D X J) (fun t => √(r t))‖ ≤ 1 := by
    apply win_bound F (D_sa X J) hr.sqrt
    intro t ht
    rw [abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_le_one]
    exact (hu t ht).2
  have src : T_z p X z*p = T_z p X z := by
    simp only [T_z,T_raw,U12.rawCross,Finset.sum_mul,smul_mul_assoc,mul_assoc,hp.sq]
  have dst : star (T_z p X z)*(1-p) = star (T_z p X z) := by
    have h : (1-p)*T_z p X z = T_z p X z := by
      simp only [T_z,T_raw,U12.rawCross,Finset.mul_sum,mul_smul_comm,← mul_assoc,(proj_compl hp).sq]
    simpa only [star_mul,(proj_compl hp).sa] using congrArg star h
  have l := side_bound F hp sa src (bd hg ug) (T_z_bound hX hp z)
  have r := side_bound F (proj_compl hp) sb dst (bd hf uf)
    (by rw [norm_star]; exact T_z_bound hX hp z : ‖star (T_z p X z)‖^2 ≤ mass z)
  have swap : A * star (T_z p X z) * B = star (B * T_z p X z * A) := by
    rw [star_mul,star_mul,sa,sb,mul_assoc]
  rw [swap,U08.n2sq_star] at r
  rw [show A*A = _ from win_sqrt F (D_sa X J) hf nf,(ν_half_sides hX hp ht hj hf).1] at l
  rw [show B*B = _ from win_sqrt F (D_sa X J) hg ng,(ν_half_sides hX hp ht hj hg).2] at r
  rw [μ_quad_sq F X p J hf hg nf ng, two_mul,Complex.add_re,Complex.ofReal_re,← two_mul]
  rcases le_total (ν_at F X J f) (ν_at F X J g) with he | he
  · rw [min_eq_left he]; exact l
  · rw [min_eq_right he]; exact r

theorem ν_at_bound (F : II1 M) (X : Fin 3 → M) (J : M) (hf : ContinuousOn f I) :
    |ν_at F X J f| ≤ supNorm f := by
  let x := window F (D X J) f
  exact (Complex.abs_re_le_norm (F.tau x)).trans ((F.tau_rank x).trans
    ((mul_le_of_le_one_right (norm_nonneg _) (F.rk_le_one x)).trans
      (win_bound F (D_sa X J) hf (fun _ ht => le_supNorm hf ht))))

theorem μ_at_bound (hX : SymInput F.tr X) (hp : Projection p) (ht : F.tr p = 1/2) (J : M)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (i j : Fin 3) :
    ‖μ_at F X p J f g i j‖ ≤ supNorm f * supNorm g := by
  let A := window F (D X J) f * star (T_raw p X i)
  let B := window F (D X J) g * T_raw p X j
  have ha : ‖A‖ ≤ supNorm f := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      (win_bound F (D_sa X J) hf (fun _ ht => le_supNorm hf ht)))
    rw [norm_star]; exact raw_norm hX hp i
  have hb : ‖B‖ ≤ supNorm g :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (raw_norm hX hp j)).trans
      (win_bound F (D_sa X J) hg (fun _ ht => le_supNorm hg ht)))
  have hr : F.rk (A*B) ≤ 1/2 := by
    have fix : A*B*p = A*B := by
      simp only [B,T_raw,U12.rawCross,mul_assoc,hp.sq]
    exact (congrArg F.rk fix.symm).trans_le ((F.rk_mul_right _ _).trans_eq
      ((F.rk_proj hp).trans ht))
  have h := (F.tau_rank (A*B)).trans (mul_le_mul ((norm_mul_le A B).trans
    (mul_le_mul ha hb (norm_nonneg _) (supNorm_nonneg hf))) hr (F.rk_nonneg _)
    (mul_nonneg (supNorm_nonneg hf) (supNorm_nonneg hg)))
  simp only [μ_at,Matrix.of_apply,mul_assoc,norm_mul,Complex.norm_two]
  simp only [A,B,mul_assoc] at h
  linarith

end Operators

/-- 对两个实函数分别线性，取值为复数。 -/
structure IsForm (B : Test → Test → ℂ) : Prop where
  left : ∀ {f f₀ g : Test}, ContinuousOn f I → ContinuousOn f₀ I → ContinuousOn g I →
    ∀ a b : ℝ, B (fun t => a*f t+b*f₀ t) g = a * B f g + b * B f₀ g
  right : ∀ {f g g₀ : Test}, ContinuousOn f I → ContinuousOn g I → ContinuousOn g₀ I →
    ∀ a b : ℝ, B f (fun t => a*g t+b*g₀ t) = a * B f g + b * B f g₀
  bound : ∀ {f g : Test}, ContinuousOn f I → ContinuousOn g I → ‖B f g‖ ≤ supNorm f * supNorm g

theorem IsForm.subL {B : Test → Test → ℂ} (h : IsForm B)
    (hf : ContinuousOn f I) (hf₀ : ContinuousOn f₀ I) (hg : ContinuousOn g I) :
    B (fun t => f t - f₀ t) g = B f g - B f₀ g := by
  simpa only [one_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,sub_eq_add_neg]
    using h.left hf hf₀ hg 1 (-1)

theorem IsForm.subR {B : Test → Test → ℂ} (h : IsForm B)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (hg₀ : ContinuousOn g₀ I) :
    B f (fun t => g t - g₀ t) = B f g - B f g₀ := by
  simpa only [one_mul,Complex.ofReal_neg,Complex.ofReal_one,neg_one_mul,sub_eq_add_neg]
    using h.right hf hg hg₀ 1 (-1)

theorem IsForm.lipschitz {B : Test → Test → ℂ} (h : IsForm B)
    (hf : ContinuousOn f I) (hf₀ : ContinuousOn f₀ I)
    (hg : ContinuousOn g I) (hg₀ : ContinuousOn g₀ I) :
    ‖B f g - B f₀ g₀‖ ≤ supNorm (f-f₀) * supNorm g + supNorm f₀ * supNorm (g-g₀) := by
  have ht := dist_triangle (B f g) (B f₀ g) (B f₀ g₀)
  simp only [dist_eq_norm,← h.subL hf hf₀ hg,← h.subR hf₀ hg hg₀] at ht
  exact ht.trans (add_le_add (h.bound (hf.sub hf₀) hg) (h.bound hf₀ (hg.sub hg₀)))

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {p J₀ U u : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}

theorem μ_at_form (hX : SymInput F.tr X) (hp : Projection p) (ht : F.tr p = 1/2) (J : M)
    (i j : Fin 3) : IsForm (fun f g => μ_at F X p J f g i j) := by
  constructor
  · intro f f₀ g hf hf₀ _ a b
    simp only [μ_at,Matrix.of_apply,win_lin F (D_sa X J) hf hf₀,add_mul,smul_mul_assoc,
      map_add,map_smul,smul_eq_mul]
    ring
  · intro f g g₀ _ hg hg₀ a b
    simp only [μ_at,Matrix.of_apply,win_lin F (D_sa X J) hg hg₀,mul_add,add_mul,mul_smul_comm,
      smul_mul_assoc,map_add,map_smul,smul_eq_mul]
    ring
  · exact fun hf hg => μ_at_bound hX hp ht J hf hg i j

theorem μ_at_lipschitz (hX : SymInput F.tr X) (hp : Projection p) (ht : F.tr p = 1/2) (J : M)
    (hf : ContinuousOn f I) (hf₀ : ContinuousOn f₀ I)
    (hg : ContinuousOn g I) (hg₀ : ContinuousOn g₀ I) (i j : Fin 3) :
    ‖μ_at F X p J f g i j - μ_at F X p J f₀ g₀ i j‖ ≤
      supNorm (f-f₀) * supNorm g + supNorm f₀ * supNorm (g-g₀) :=
  (μ_at_form hX hp ht J i j).lipschitz hf hf₀ hg hg₀

/-! §3.2，矩形的算子多项式及其两种实读数。 -/
def μSign (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (v : Test) := μ_at F X (U11.half F p u cols v) (U11.J F p u cols v)

section Poly
open U29 U26
def rectPoly (X : Fin 3 → M) (a b : ℕ) (i j : Fin 3) : OpPoly M :=
  let Q := addPoly (constPoly 1) (smulPoly (-1) halfPoly)
  let L := mulPoly (mulPoly halfPoly (constPoly (X i))) Q
  let R := mulPoly (mulPoly Q (constPoly (X j))) halfPoly
  smulPoly 2 (mulPoly (mulPoly (mulPoly (powPoly (ZPoly (X 2)) a) L)
    (powPoly (ZPoly (X 2)) b)) R)

theorem rectPoly_eval (hX : SymInput F.tr X) {J : M} (hp : Projection (U10.half J))
    (a b : ℕ) (i j : Fin 3) :
    evalPoly (rectPoly X a b i j) J =
      (2 : ℝ) • (U12.Z_of (X 2) J ^ a * star (T_raw (U10.half J) X i) *
        U12.Z_of (X 2) J ^ b * T_raw (U10.half J) X j) := by
  simp only [rectPoly,eval_smulPoly,eval_mulPoly,eval_powPoly,eval_addPoly,eval_halfPoly,
    eval_constPoly,eval_ZPoly,neg_one_smul,← sub_eq_add_neg,T_raw,U12.rawCross,
    star_mul,hp.sa,(proj_compl hp).sa,(hX i).1,mul_assoc]

variable (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
include hX h

theorem μSign_poly {v : Test} (hv : U11.SignFun v) (a b : ℕ) (i j : Fin 3) :
    μSign F X p u cols v (even a) (even b) i j =
      F.tau (evalPoly (rectPoly X a b i j) (U11.J F p u cols v)) := by
  have H := h.atSign hv
  rw [μSign,μ_at_even H.proj H.tr (half_difference H.chart.plus) hX,rectPoly_eval hX (J := U11.J F p u cols v) (h.atSign hv).proj,
    two_smul,map_add,two_mul]
  rfl

/-- 对 L 取 Complex.reLm 或 Complex.imLm。次数与网格大小 N 无关。 -/
theorem μSign_degree (a b : ℕ) (i j : Fin 3) (L : ℂ →ₗ[ℝ] ℝ) (N : ℕ) :
    HasDegreeLe (fun x : Cube N =>
      L (μSign F X p u cols (U11.dyadicSign x) (even a) (even b) i j))
      (maxDeg (rectPoly X a b i j)) := by
  intro S hS
  have hz := degree_gridEval h.base.proj h.coord cols (rectPoly X a b i j) N S hS
  let R := L.comp (F.tau.restrictScalars ℝ)
  have e := congrArg R hz
  simp only [fourierCoeff,expect,map_smul,map_sum,map_zero] at e
  simp only [fourierCoeff,expect,fun x : Cube N => μSign_poly hX h (U11.dyadicSign_sign x) a b i j]
  exact e
end Poly

/-! 复期望以同一个均匀权重定义，实线性映射可逐项穿过求和。 -/
def gridC (l : ℕ) (r : Test → ℂ) :=
  U26.expect (fun x : U26.Cube (2^l) => r (U30.gridSign l x))

theorem gridC_map (l : ℕ) (r : Test → ℂ) (L : ℂ →ₗ[ℝ] ℝ) :
    L (gridC l r) = U30.gridAvg l (fun v => L (r v)) := by
  simp only [gridC,U26.expect,map_smul,map_sum,smul_eq_mul,U30.gridAvg]

private theorem gridC_lin (l : ℕ) (r t : Test → ℂ) (a b : ℂ) :
    gridC l (fun v => a*r v + b*t v) = a*gridC l r + b*gridC l t := by
  simp only [gridC,U26.expect,Complex.real_smul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

private theorem gridC_bound (l : ℕ) {r : Test → ℂ} {c : ℝ}
    (hb : ∀ v, U11.SignFun v → ‖r v‖ ≤ c) : ‖gridC l r‖ ≤ c := by
  rw [gridC,U26.expect,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun x _ => hb _ (U30.gridSign_sign l x))) (by positivity)).trans_eq ?_
  exact U30.gridAvg_const l c

def μAvg (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (l : ℕ) (f g : Test) : Mat := Matrix.of fun i j =>
  gridC l (fun v => μSign F X p u cols v f g i j)

theorem quad_grid (l : ℕ) (r : Test → Mat) (z : Vec) :
    quad (Matrix.of fun i j => gridC l (fun v => r v i j)) z =
      gridC l (fun v => quad (r v) z) := by
  simp only [quad,Matrix.of_apply,gridC,U26.expect,Complex.real_smul,Finset.mul_sum,Finset.sum_mul]
  conv_rhs =>
    rw [Finset.sum_comm]
    arg 2; ext i
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem quad_avg (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (l : ℕ) (f g : Test) (z : Vec) :
    quad (μAvg F X p u cols l f g) z =
      gridC l (fun v => quad (μSign F X p u cols v f g) z) :=
  quad_grid l (fun v => μSign F X p u cols v f g) z

theorem μAvg_hermitian (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (l : ℕ) (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    (μAvg F X p u cols l f g).IsHermitian := by
  ext i j
  have he (v : Test) : star (μSign F X p u cols v f g j i) = μSign F X p u cols v f g i j :=
    (μ_at_hermitian F X (U11.half F p u cols v) (U11.J F p u cols v) hf hg).apply i j
  simp only [Matrix.conjTranspose_apply,μAvg,Matrix.of_apply,gridC,U26.expect,
    star_smul,star_trivial,star_sum,he]

theorem quad_avg_nonneg (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (l : ℕ) (hf : ContinuousOn f I) (hg : ContinuousOn g I) (nf : NonnegOn f)
    (ng : NonnegOn g) (z : Vec) :
    (quad (μAvg F X p u cols l f g) z).im = 0 ∧ 0 ≤ (quad (μAvg F X p u cols l f g) z).re := by
  let r := fun v => quad (μSign F X p u cols v f g) z
  have he (v : Test) : (r v).im = 0 ∧ 0 ≤ (r v).re :=
    μ_quad_nonneg F X _ _ hf hg nf ng z
  rw [quad_avg]
  change Complex.imLm (gridC l r) = 0 ∧ 0 ≤ Complex.reLm (gridC l r)
  rw [gridC_map,gridC_map]
  constructor
  · change U30.gridAvg l (fun v => (r v).im) = 0
    simp only [fun v => (he v).1,U30.gridAvg_const]
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (he _).2)

section Grid
variable (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
include hX h

theorem μAvg_form (l : ℕ) (i j : Fin 3) :
    IsForm (fun f g => μAvg F X p u cols l f g i j) := by
  have form (v : Test) (hv : U11.SignFun v) :
      IsForm (fun f g => μSign F X p u cols v f g i j) :=
    μ_at_form hX (h.atSign hv).proj (h.atSign hv).tr _ i j
  constructor
  · intro f f₀ g hf hf₀ hg a b
    simp only [μAvg,Matrix.of_apply,← gridC_lin]
    unfold gridC
    exact congrArg U26.expect (funext fun x => (form _ (U30.gridSign_sign l x)).left hf hf₀ hg a b)
  · intro f g g₀ hf hg hg₀ a b
    simp only [μAvg,Matrix.of_apply,← gridC_lin]
    unfold gridC
    exact congrArg U26.expect (funext fun x => (form _ (U30.gridSign_sign l x)).right hf hg hg₀ a b)
  · intro f g hf hg
    exact gridC_bound l (r := fun v => μSign F X p u cols v f g i j)
      (fun v hv => (form v hv).bound hf hg)

theorem μAvg_margin (l : ℕ) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (uf : UnitOn f) (ug : UnitOn g) (z : Vec) :
    (quad (μAvg F X p u cols l f g) z).re ≤ mass z * U30.avg F X p u cols l f ∧
    (quad (μAvg F X p u cols l f g) z).re ≤ mass z * U30.avg F X p u cols l g := by
  let r := fun v => quad (μSign F X p u cols v f g) z
  have hn : 0 ≤ mass z := by unfold mass; positivity
  have point (v : Test) (hv : U11.SignFun v) :
      (r v).re ≤ mass z * min (U30.nuSign F X p u cols v f) (U30.nuSign F X p u cols v g) := by
    have H := h.atSign hv
    exact (μ_at_margin H.proj H.tr (half_difference H.chart.plus) hX hf hg uf ug z).2
  have lift (t : Test) (ht : ∀ v, U11.SignFun v →
      (r v).re ≤ mass z * U30.nuSign F X p u cols v t) :
      (gridC l r).re ≤ mass z * U30.avg F X p u cols l t := by
    change Complex.reLm (gridC l r) ≤ _
    rw [gridC_map,U30.avg,U30.gridAvg,U30.gridAvg,mul_left_comm (mass z),Finset.mul_sum _ _ (mass z)]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun x _ => ht _ (U30.gridSign_sign l x)) (by positivity)
  rw [quad_avg]
  exact ⟨lift f (fun v hv => (point v hv).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hn)),
    lift g (fun v hv => (point v hv).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hn))⟩
end Grid

/-! 先固定一端，把另一端的偶矩收敛延拓到所有连续函数。两次使用同一引理，
第二次不再取子列。 -/
def Converges (a : ℕ → ℂ) := ∃ b, Tendsto a atTop (𝓝 b)

private theorem extend_moments (A : ℕ → Test → ℂ) (c : ℝ) (hc : 0 ≤ c)
    (lin : ∀ n, ∀ {f g : Test}, ContinuousOn f I → ContinuousOn g I → ∀ a b : ℝ,
      A n (fun t => a*f t+b*g t) = a*A n f + b*A n g)
    (bd : ∀ n, ∀ {f : Test}, ContinuousOn f I → ‖A n f‖ ≤ c * supNorm f)
    (mom : ∀ a, Converges (fun n => A n (even a))) (hf : ContinuousOn f I) :
    Converges (fun n => A n f) := by
  have poly (q : Polynomial ℝ) : Converges (fun n => A n (fun t => q.eval (t^2))) := by
    induction q using Polynomial.induction_on' with
    | add q r hq hr =>
      obtain ⟨x,hx⟩ := hq
      obtain ⟨y,hy⟩ := hr
      have cq : ContinuousOn (fun t : ℝ => q.eval (t^2)) I :=
        (q.continuous.comp (continuous_id.pow 2)).continuousOn
      have cr : ContinuousOn (fun t : ℝ => r.eval (t^2)) I :=
        (r.continuous.comp (continuous_id.pow 2)).continuousOn
      refine ⟨x+y,(hx.add hy).congr' (Eventually.of_forall fun n => ?_)⟩
      simpa only [Polynomial.eval_add,Complex.ofReal_one,one_mul] using (lin n cq cr 1 1).symm
    | monomial a b =>
      obtain ⟨x,hx⟩ := mom a
      refine ⟨b*x,(hx.const_mul (b:ℂ)).congr' (Eventually.of_forall fun n => ?_)⟩
      simpa only [Polynomial.eval_monomial,← pow_mul,even,Complex.ofReal_zero,zero_mul,add_zero]
        using (lin n (even_cont a) (even_cont a) b 0).symm
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  let δ := ε/3/(c+1)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨q,hq⟩ := U30.exists_even_poly hf hd
  let g := fun t : ℝ => q.eval (t^2)
  have hg : ContinuousOn g I := (q.continuous.comp (continuous_id.pow 2)).continuousOn
  have near (n : ℕ) : dist (A n f) (A n g) ≤ ε/3 := by
    have eq : A n (fun t => f t - g t) = A n f - A n g := by
      simpa only [one_mul,Complex.ofReal_one,Complex.ofReal_neg,neg_one_mul,sub_eq_add_neg]
        using lin n hf hg 1 (-1)
    rw [dist_eq_norm,← eq]
    refine (bd n (hf.sub hg)).trans ((mul_le_mul_of_nonneg_left
      (supNorm_le (fun t ht => (hq t ht).le)) hc).trans ?_)
    have hδ : δ * (c+1) = ε/3 := div_mul_cancel₀ _ (by positivity)
    nlinarith
  obtain ⟨x,hx⟩ := poly q
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε/3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  have mid : dist (A m g) (A n g) < ε/3 := hN m hm n hn
  have ht := dist_triangle (A m g) (A n g) (A n f)
  rw [dist_comm (A n g)] at ht
  linarith [near m,near n,dist_triangle (A m f) (A m g) (A n f)]

theorem continuous_limits (B : ℕ → Test → Test → ℂ) (h : ∀ n, IsForm (B n))
    (mom : ∀ a b, Converges (fun n => B n (even a) (even b)))
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    Converges (fun n => B n f g) := by
  refine extend_moments (fun n t => B n t g) (supNorm g) (supNorm_nonneg hg)
    (fun n {_ _} h₁ h₂ => (h n).left h₁ h₂ hg)
    (fun n {_} ht => ((h n).bound ht hg).trans_eq (mul_comm _ _)) ?_ hf
  intro a
  exact extend_moments (fun n t => B n (even a) t) _ (supNorm_nonneg (even_cont a))
    (fun n {_ _} h₁ h₂ => (h n).right (even_cont a) h₁ h₂)
    (fun n {_} ht => (h n).bound (even_cont a) ht) (mom a) hg

private theorem limit_form {B : ℕ → Test → Test → ℂ} {L : Test → Test → ℂ}
    (h : ∀ n, IsForm (B n)) (ht : ∀ {f g}, ContinuousOn f I → ContinuousOn g I →
      Tendsto (fun n => B n f g) atTop (𝓝 (L f g))) : IsForm L := by
  constructor
  · intro f f₀ g hf hf₀ hg a b
    apply tendsto_nhds_unique (ht (((continuousOn_const (c := a)).mul hf).add
      ((continuousOn_const (c := b)).mul hf₀)) hg)
    exact (((ht hf hg).const_mul (a:ℂ)).add ((ht hf₀ hg).const_mul (b:ℂ))).congr'
      (Eventually.of_forall fun n => ((h n).left hf hf₀ hg a b).symm)
  · intro f g g₀ hf hg hg₀ a b
    apply tendsto_nhds_unique (ht hf (((continuousOn_const (c := a)).mul hg).add
      ((continuousOn_const (c := b)).mul hg₀)))
    exact (((ht hf hg).const_mul (a:ℂ)).add ((ht hf hg₀).const_mul (b:ℂ))).congr'
      (Eventually.of_forall fun n => ((h n).right hf hg hg₀ a b).symm)
  · intro f g hf hg
    exact le_of_tendsto (ht hf hg).norm (Eventually.of_forall fun n => (h n).bound hf hg)

private theorem complex_limit {a : ℕ → ℂ}
    (hr : ∃ x, Tendsto (fun n => (a n).re) atTop (𝓝 x))
    (hi : ∃ y, Tendsto (fun n => (a n).im) atTop (𝓝 y)) : Converges a := by
  obtain ⟨x,hx⟩ := hr
  obtain ⟨y,hy⟩ := hi
  exact ⟨(x:ℂ) + y*Complex.I, (hx.ofReal.add (hy.ofReal.mul_const Complex.I)).congr'
    (Eventually.of_forall fun n => Complex.re_add_im _)⟩

/-- 左支是使用者预列的读数，右支同时枚举所有复矩形的两分量。
标量偶矩由 U30.result 自动加入。 -/
abbrev Index := ℕ ⊕ (ℕ × ℕ × Fin 3 × Fin 3 × Bool)

def readings (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (extra : ℕ → ℕ → ℝ) : Index → ℕ → ℝ
  | .inl k => extra k
  | .inr (a,b,i,j,d) => fun l =>
    let r := μAvg F X p u cols l (even a) (even b) i j
    if d then r.re else r.im

theorem readings_bounded (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    {extra : ℕ → ℕ → ℝ} (hb : ∀ k, ∃ B, ∀ l, |extra k l| ≤ B) :
    ∀ k, ∃ B, ∀ l, |readings F X p u cols extra k l| ≤ B := by
  rintro (k | ⟨a,b,i,j,d⟩)
  · exact hb k
  refine ⟨1,fun l => ?_⟩
  have bd := ((μAvg_form hX h l i j).bound (even_cont a) (even_cont b)).trans
    ((mul_le_mul (even_bound a) (even_bound b) (supNorm_nonneg (even_cont b))
      zero_le_one).trans_eq (one_mul _))
  cases d
  · exact (Complex.abs_im_le_norm _).trans bd
  · exact (Complex.abs_re_le_norm _).trans bd

def MatrixLimit (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (sub : ℕ → ℕ) (μ : Test → Test → Mat) : Prop :=
  ∀ {f g : Test}, ContinuousOn f I → ContinuousOn g I → ∀ i j,
    Tendsto (fun n => μAvg F X p u cols (sub n) f g i j) atTop (𝓝 (μ f g i j))

variable {sub : ℕ → ℕ} {ν : Test → ℝ} {μ : Test → Test → Mat}

theorem MatrixLimit.quad_tendsto (ht : MatrixLimit F X p u cols sub μ)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (z : Vec) :
    Tendsto (fun n => quad (μAvg F X p u cols (sub n) f g) z) atTop (𝓝 (quad (μ f g) z)) := by
  unfold quad
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    ((ht hf hg i j).const_mul (star (z i))).mul_const (z j)

theorem MatrixLimit.hermitian (ht : MatrixLimit F X p u cols sub μ)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) : (μ f g).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  exact tendsto_nhds_unique (ht hf hg j i).star ((ht hf hg i j).congr'
    (Eventually.of_forall fun n =>
      ((μAvg_hermitian F X p u cols (sub n) hf hg).apply i j).symm))

theorem MatrixLimit.positive (ht : MatrixLimit F X p u cols sub μ)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (nf : NonnegOn f) (ng : NonnegOn g)
    (z : Vec) : (quad (μ f g) z).im = 0 ∧ 0 ≤ μ_z μ f g z := by
  have hq := ht.quad_tendsto hf hg z
  have hn (n : ℕ) := quad_avg_nonneg F X p u cols (sub n) hf hg nf ng z
  exact ⟨tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp hq)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (hn n).1.symm)),
    ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hq)
      (Eventually.of_forall fun n => (hn n).2)⟩

theorem MatrixLimit.margin (ht : MatrixLimit F X p u cols sub μ)
    (hv : U30.GridLimit F X p u cols sub ν) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (uf : UnitOn f) (ug : UnitOn g) (z : Vec) :
    0 ≤ μ_z μ f g z ∧ μ_z μ f g z ≤ mass z * min (ν f) (ν g) := by
  refine ⟨(ht.positive hf hg (fun t ht => (uf t ht).1) (fun t ht => (ug t ht).1) z).2,?_⟩
  have hq := (Complex.continuous_re.tendsto _).comp (ht.quad_tendsto hf hg z)
  have hn (n : ℕ) := μAvg_margin hX h (sub n) hf hg uf ug z
  rcases le_total (ν f) (ν g) with he | he
  · rw [min_eq_left he]
    exact le_of_tendsto_of_tendsto hq ((hv hf).const_mul (mass z))
      (Eventually.of_forall fun n => (hn n).1)
  · rw [min_eq_right he]
    exact le_of_tendsto_of_tendsto hq ((hv hg).const_mul (mass z))
      (Eventually.of_forall fun n => (hn n).2)

/-- 共同子列及其读数。form、margin 由下方 result 逐项从网格估计传递，
其余矩阵性质直接由收敛推出。 -/
structure JointLimit (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) where
  sub : ℕ → ℕ
  ν : Test → ℝ
  μ : Test → Test → Mat
  strictMono : StrictMono sub
  scalar : U30.GridLimit F X p u cols sub ν
  matrix : MatrixLimit F X p u cols sub μ
  moment : ∀ a : ℕ, Tendsto (fun n => U30.gridAvg (sub n) (fun v =>
    F.tr ((U12.Z_of (X 2) (U11.J F p u cols v)) ^ a))) atTop (𝓝 (ν (even a)))
  form : ∀ i j, IsForm (fun f g => μ f g i j)
  margin : ∀ {f g : Test}, ContinuousOn f I → ContinuousOn g I → UnitOn f → UnitOn g →
    ∀ z : Vec, 0 ≤ μ_z μ f g z ∧ μ_z μ f g z ≤ mass z * min (ν f) (ν g)

namespace JointLimit
variable (L : JointLimit F X p u cols)
abbrev μ_z (f g : Test) (z : Vec) := L06.μ_z L.μ f g z

theorem state : U30.IsState L.ν := U30.GridLimit.state L.scalar
theorem support : U30.Dichotomy L.ν := U30.support_dichotomy L.state
theorem hermitian (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    (L.μ f g)ᴴ = L.μ f g := MatrixLimit.hermitian L.matrix hf hg
theorem positive (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (nf : NonnegOn f) (ng : NonnegOn g) (z : Vec) :
    (quad (L.μ f g) z).im = 0 ∧ 0 ≤ L.μ_z f g z :=
  MatrixLimit.positive L.matrix hf hg nf ng z
theorem posSemidef (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (nf : NonnegOn f) (ng : NonnegOn g) : (L.μ f g).PosSemidef :=
  pos_of_quad (L.hermitian hf hg) (L.positive hf hg nf ng)

theorem bound (hf : ContinuousOn f I) (hg : ContinuousOn g I) (i j : Fin 3) :
    ‖L.μ f g i j‖ ≤ supNorm f * supNorm g := (L.form i j).bound hf hg

theorem quad_tendsto (hf : ContinuousOn f I) (hg : ContinuousOn g I) (z : Vec) :
    Tendsto (fun n => U30.gridAvg (L.sub n) (fun v =>
      (quad (μSign F X p u cols v f g) z).re)) atTop (𝓝 (L.μ_z f g z)) := by
  apply ((Complex.continuous_re.tendsto _).comp (MatrixLimit.quad_tendsto L.matrix hf hg z)).congr'
  refine Eventually.of_forall fun n => ?_
  rw [Function.comp_apply,quad_avg]
  exact gridC_map (L.sub n) (fun v => quad (μSign F X p u cols v f g) z) Complex.reLm

theorem poly_tendsto (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (a b : ℕ) (i j : Fin 3) :
    Tendsto (fun n => gridC (L.sub n) (fun v =>
      F.tau (U29.evalPoly (rectPoly X a b i j) (U11.J F p u cols v))))
      atTop (𝓝 (L.μ (even a) (even b) i j)) := by
  apply (L.matrix (even_cont a) (even_cont b) i j).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [μAvg,Matrix.of_apply,gridC]
  exact congrArg U26.expect (funext fun x =>
    μSign_poly hX h (U30.gridSign_sign (L.sub n) x) a b i j)

/-- 式 (3.1) 在同一子列上的极限，使用原空间的二范数。 -/
theorem n2sq_tendsto (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (nf : NonnegOn f) (ng : NonnegOn g)
    (z : Vec) :
    Tendsto (fun n => U30.gridAvg (L.sub n) (fun v =>
      2 * F.n2sq (cfc (fun t => √(g t)) (U30.D F X p u cols v) *
        T_z (U11.half F p u cols v) X z * cfc (fun t => √(f t)) (U30.D F X p u cols v))))
      atTop (𝓝 (L.μ_z f g z)) := by
  apply (L.quad_tendsto hf hg z).congr'
  refine Eventually.of_forall fun n => ?_
  simp only [U30.gridAvg]
  apply congrArg (fun t : ℝ => ((2:ℝ)^(2^(L.sub n) : ℕ))⁻¹ * t)
  refine Finset.sum_congr rfl fun x _ => ?_
  have H := h.atSign (U30.gridSign_sign (L.sub n) x)
  have eq := congrArg Complex.re (formula31 H.proj H.tr (half_difference H.chart.plus)
    hX hf hg nf ng z)
  rw [two_mul,Complex.add_re,Complex.ofReal_re,← two_mul] at eq
  exact eq

private theorem quad_diff {A B C : Mat} (z : Vec) (he : ∀ i j, C i j = A i j - B i j) :
    (quad C z).re = (quad A z).re - (quad B z).re := by
  simp only [quad,he,mul_sub,sub_mul,Finset.sum_sub_distrib,Complex.sub_re]

theorem mono (hf₀ : ContinuousOn f₀ I) (hf : ContinuousOn f I)
    (hg₀ : ContinuousOn g₀ I) (hg : ContinuousOn g I)
    (nf : NonnegOn f₀) (lf : ∀ t ∈ I, f₀ t ≤ f t)
    (ng : NonnegOn g₀) (lg : ∀ t ∈ I, g₀ t ≤ g t) (z : Vec) :
    L.μ_z f₀ g₀ z ≤ L.μ_z f g z := by
  have hl := (L.positive (hf.sub hf₀) hg₀ (fun t ht => sub_nonneg.mpr (lf t ht)) ng z).2
  have hr := (L.positive hf (hg.sub hg₀) (fun t ht => (nf t ht).trans (lf t ht))
    (fun t ht => sub_nonneg.mpr (lg t ht)) z).2
  unfold μ_z L06.μ_z at hl hr ⊢
  rw [quad_diff (A := L.μ f g₀) (B := L.μ f₀ g₀) z
    (fun i j => (L.form i j).subL hf hf₀ hg₀)] at hl
  rw [quad_diff (A := L.μ f g) (B := L.μ f g₀) z
    (fun i j => (L.form i j).subR hf hg hg₀)] at hr
  exact (sub_nonneg.mp hl).trans (sub_nonneg.mp hr)
end JointLimit

/-- 把所有复矩的两分量和外部清单一起交给 U30。只有这一步选取子列。 -/
theorem result (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (extra : ℕ → ℕ → ℝ) (hb : ∀ k, ∃ B, ∀ l, |extra k l| ≤ B) :
    ∃ L : JointLimit F X p u cols, ∃ E : ℕ → ℝ,
      ∀ k, Tendsto (fun n => extra k (L.sub n)) atTop (𝓝 (E k)) := by
  obtain ⟨e,he⟩ := exists_surjective_nat Index
  let r := readings F X p u cols extra
  obtain ⟨φ,E,ν,hφ,hE,hm,hν,_⟩ := U30.result hX h (r ∘ e)
    (fun k => readings_bounded hX h hb (e k))
  have limits (k : Index) : ∃ x, Tendsto (fun n => r k (φ n)) atTop (𝓝 x) := by
    obtain ⟨m,rfl⟩ := he k
    exact ⟨E m,hE m⟩
  have mom (i j : Fin 3) (a b : ℕ) :
      Converges (fun n => μAvg F X p u cols (φ n) (even a) (even b) i j) :=
    complex_limit (limits (.inr (a,b,i,j,true))) (limits (.inr (a,b,i,j,false)))
  have conv (f g : Test) (i j : Fin 3) : ∃ x, ContinuousOn f I → ContinuousOn g I →
      Tendsto (fun n => μAvg F X p u cols (φ n) f g i j) atTop (𝓝 x) := by
    by_cases hc : ContinuousOn f I ∧ ContinuousOn g I
    · obtain ⟨x,hx⟩ := continuous_limits
        (fun n f g => μAvg F X p u cols (φ n) f g i j)
        (fun n => μAvg_form hX h (φ n) i j) (mom i j) hc.1 hc.2
      exact ⟨x,fun _ _ => hx⟩
    exact ⟨0,fun hf hg => (hc ⟨hf,hg⟩).elim⟩
  choose m tm using conv
  let μ := fun f g => Matrix.of (m f g)
  have ht : MatrixLimit F X p u cols φ μ := fun {f g} hf hg i j => tm f g i j hf hg
  have forms (i j : Fin 3) : IsForm (fun f g => μ f g i j) :=
    limit_form (B := fun n f g => μAvg F X p u cols (φ n) f g i j)
      (fun n => μAvg_form hX h (φ n) i j) (fun hf hg => ht hf hg i j)
  choose ext text using fun k : ℕ => limits (.inl k)
  exact ⟨⟨φ,ν,μ,hφ,hν,ht,hm,forms,MatrixLimit.margin ht hν hX h⟩,ext,text⟩

theorem exists_joint (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) :
    Nonempty (JointLimit F X p u cols) := by
  obtain ⟨L,_⟩ := result hX h (fun _ _ => 0) (fun _ => ⟨0,fun _ => (abs_zero).le⟩)
  exact ⟨L⟩

end
end Compression.Work.L06
