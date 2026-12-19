import Approved
import Nodes.L30

/-! 下册 §§8.3–8.4。所有连续测试均在实际层取极限之前固定。 -/
open Compression Compression.Book Compression.Library Filter
open scoped Topology ComplexOrder Matrix
namespace Compression.Work.L31
noncomputable section
open L06
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "I" => Set.Icc (0 : ℝ) 1

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : JointLimit F X p u cols} {W : Finset ℝ}
  {f g f₀ g₀ : Test}

def AvoidsW (W : Finset ℝ) (f : Test) : Prop :=
  ∃ δ > 0, ∀ t ∈ I, (∃ a ∈ W, |t - a| < δ) → f t = 0

abbrev Idx (L : JointLimit F X p u cols) := Fin (L07.s₀ L)
abbrev Sq (L : JointLimit F X p u cols) := Matrix (Idx L) (Idx L) ℂ
abbrev rootTest (f : Test) : Test := fun t => √(f t)

/-- 同一层两种取向共用镜像和逐格识别。 -/
structure Layers (L : JointLimit F X p u cols) (W : Finset ℝ) where
  sel : L09.JointSelection L W
  w : ℕ → M
  G : ℕ → M
  chart : ∀ k, U12.MirrorChart F X (U11.half F p u cols (sel.v k))
    (U11.J F p u cols (sel.v k)) (w k) (G k)
  m : ∀ k, L11.LayerMatch F X p u cols k W (sel.v k) (U34.cellTol k)

variable (d : Layers L W)

def Y (k : ℕ) := U34.Yv F X p u cols (d.sel.v k)
def T (k : ℕ) := L10.Tcr L (d.w k) (U11.half F p u cols (d.sel.v k)) X
def q (k : ℕ) := U35.Qj F X p u cols k W (d.sel.v k)
def graph (k : ℕ) (ε : Bool) := (d.m k).graph (fun _ => ε)
def R (k : ℕ) (ε : Bool) := (graph d k ε).R
def layerData (k : ℕ) : L30.LayerData M (L07.s₀ L) k :=
  ⟨Y d k, T d k, q d k, fun ε => (graph d k ε).Rj, fun ε => (graph d k ε).Lj⟩

def stepOp (k : ℕ) (f : Test) := ∑ i, f (U35.cellLabel k i) • q d k i
def oriented (k : ℕ) (ε : Bool) (f : Test) := stepOp d k f * R d k ε
def read (k : ℕ) (A B : M) : Sq L := Matrix.of fun a b =>
  2 * F.tau (A * star (T d k a) * B * T d k b)
def M_at (k : ℕ) (ε η : Bool) (f g : Test) :=
  read d k (oriented d k ε f) (oriented d k η g)

variable (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)

theorem stepOp_lin (k : ℕ) (f g : Test) (a b : ℝ) :
    stepOp d k (fun t => a*f t+b*g t) = a • stepOp d k f + b • stepOp d k g := by
  simp only [stepOp,add_smul,mul_smul,Finset.sum_add_distrib,Finset.smul_sum]

include hX in
theorem T_bound (k : ℕ) (a : Idx L) : ‖T d k a‖ ≤ √3 := by
  have c := d.chart k
  have nw : ‖d.w k‖ ≤ 1 := by
    have e := CStarRing.norm_star_mul_self (x := d.w k)
    rw [c.equiv.initial] at e
    nlinarith [U35.proj_norm c.chart.rp]
  let z : Vec := L07.basis₁ L a
  have eq : ∑ i, ‖z i‖ ^ 2 = 1 := by
    have e : dotProduct (star z) z = 1 := by
      simpa only [if_true] using L07.basis₁_orthonormal L a a
    simpa only [dotProduct,Pi.star_apply,Complex.star_def,Complex.conj_mul',
      Complex.re_sum,← Complex.ofReal_pow,Complex.ofReal_re,Complex.one_re,Complex.normSq_eq_norm_sq]
      using congrArg Complex.re e
  rw [T,L10.Tcr,L08.Tcorner_eq c]
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) nw).trans ?_)
  apply Real.le_sqrt_of_sq_le
  simpa only [mass,eq,mul_one] using T_z_bound hX c.chart.lp z

section Cells
include hX h

private theorem blocks (k : ℕ) (ε : Bool) :
    U35.Blocks F (Y d k) (q d k) (graph d k ε).Rj (graph d k ε).Lj
      (U35.Jj F X p u cols k W (d.sel.v k)) (graph d k ε).loss (U35.width k) :=
  U35.blocks hX h (d.sel.sign k) (d.sel.exact k) _

theorem R_proj (k : ℕ) (ε : Bool) : Projection (R d k ε) :=
  ((blocks d hX h k ε).rows (U35.width_pos k).le).projR

theorem stepOp_sa (k : ℕ) (f : Test) : star (stepOp d k f) = stepOp d k f := by
  simp only [stepOp,star_sum,star_smul,star_trivial,(blocks d hX h k true).proj _ |>.sa]

theorem stepOp_cell (k : ℕ) (f : Test) (i : Fin (2^k)) :
    stepOp d k f * q d k i = f (U35.cellLabel k i) • q d k i := by
  have b := blocks d hX h k true
  rw [stepOp,Finset.sum_mul,Finset.sum_eq_single i,smul_mul_assoc,(b.proj i).sq]
  · intro j _ ne
    rw [smul_mul_assoc,b.orth ne,smul_zero]
  · simp

theorem stepOp_commute_cell (k : ℕ) (f : Test) (i : Fin (2^k)) :
    Commute (stepOp d k f) (q d k i) := by
  have e := congrArg star (stepOp_cell d hX h k f i)
  rw [star_mul,stepOp_sa d hX h,( (blocks d hX h k true).proj i).sa,
    star_smul,star_trivial,((blocks d hX h k true).proj i).sa] at e
  exact (stepOp_cell d hX h k f i).trans e.symm

theorem stepOp_commute (k : ℕ) (f : Test) (ε : Bool) :
    Commute (stepOp d k f) (R d k ε) := by
  have b := blocks d hX h k ε
  show stepOp d k f * R d k ε = R d k ε * stepOp d k f
  rw [stepOp,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_mul_assoc,mul_smul_comm,R,U35.CellGraphInput.R,(b.fixR i).1,(b.fixR i).2]

theorem stepOp_sq (k : ℕ) (nf : NonnegOn f) :
    stepOp d k f = stepOp d k (rootTest f) ^ 2 := by
  rw [sq]
  conv => rhs; arg 2; unfold stepOp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_smul_comm,stepOp_cell d hX h,smul_smul,rootTest,← sq,
    Real.sq_sqrt (nf _ (U35.unit_label (U35.label_mem k i)))]

theorem stepOp_bound (k : ℕ) {B : ℝ} (hb : ∀ t ∈ I, |f t| ≤ B) : ‖stepOp d k f‖ ≤ B := by
  have b := blocks d hX h k true
  refine U35.norm_sum_orth_le _ b.proj b.orth (fun i => ?_)
    ((abs_nonneg _).trans (hb 0 ⟨le_rfl,zero_le_one⟩)) (fun i _ => ?_)
  · constructor <;> simp only [mul_smul_comm,smul_mul_assoc,(b.proj i).sq]
  · rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (U35.proj_norm (b.proj i))).trans
      (hb _ (U35.unit_label (U35.label_mem k i)))

theorem stepOp_norm (k : ℕ) (hf : ContinuousOn f I) : ‖stepOp d k f‖ ≤ supNorm f :=
  stepOp_bound d hX h k (fun _ ht => le_supNorm hf ht)

theorem oriented_sa (k : ℕ) (ε : Bool) (f : Test) :
    star (oriented d k ε f) = oriented d k ε f := by
  rw [oriented,star_mul,stepOp_sa d hX h,(R_proj d hX h k ε).sa,(stepOp_commute d hX h k f ε).eq]

theorem oriented_sq (k : ℕ) (ε : Bool) (nf : NonnegOn f) :
    oriented d k ε f = oriented d k ε (rootTest f) * oriented d k ε (rootTest f) := by
  rw [oriented,oriented,stepOp_sq d hX h k nf,sq,mul_assoc,mul_assoc,
    ← mul_assoc (R d k ε),← (stepOp_commute d hX h k _ ε).eq,mul_assoc,(R_proj d hX h k ε).sq]

end Cells

/-! 先对任意两个端点算子证明迹公式和范数界。 -/
theorem read_sq (F : II1 M) {A B : M} (sa : star A = A) (sb : star B = B) (x : M) :
    2 * F.tau (A*A * star x * (B*B) * x) = ((2 * F.n2sq (B*x*A) : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul,Complex.ofReal_ofNat,← (U08.tau_moments F _).2,
    star_mul,star_mul,sa,sb,← mul_assoc _ (B*x) A,F.cyclic _ A]
  simp only [mul_assoc]

include hX in
theorem read_bound (k : ℕ) (A B : M) (a b : Idx L) :
    ‖read d k A B a b‖ ≤ 6 * ‖A‖ * ‖B‖ := by
  have ht := T_bound d hX k
  have aux (x y : M) (hy : ‖y‖ ≤ √3) : ‖x*y‖ ≤ ‖x‖ * √3 :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _))
  let x := A * star (T d k a)
  let y := B * T d k b
  have hx : ‖x‖ ≤ ‖A‖ * √3 := aux _ _ (by rw [norm_star]; exact ht a)
  have hy : ‖y‖ ≤ ‖B‖ * √3 := aux _ _ (ht b)
  have hn := (F.tau_rank (x*y)).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (F.rk_le_one _)).trans ((norm_mul_le x y).trans (mul_le_mul hx hy (norm_nonneg _) (by positivity))))
  rw [read,Matrix.of_apply,mul_assoc _ B,norm_mul,Complex.norm_two]
  refine (mul_le_mul_of_nonneg_left hn (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  calc
    _ = 2 * ‖A‖ * ‖B‖ * (√3)^2 := by ring
    _ = _ := by rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]; ring

theorem read_quad (k : ℕ) (A B : M) (θ : Idx L → ℂ) :
    dotProduct (star θ) (read d k A B *ᵥ θ) =
      2 * F.tau (A * star (∑ a, θ a • T d k a) * B * (∑ a, θ a • T d k a)) := by
  simp only [dotProduct,Matrix.mulVec,Pi.star_apply,read,Matrix.of_apply,star_sum,star_smul,
    Finset.sum_mul,Finset.mul_sum,mul_smul_comm,smul_mul_assoc,map_sum,map_smul,smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

section Oriented
include hX h

theorem M_at_quad (k : ℕ) (ε η : Bool) (nf : NonnegOn f) (ng : NonnegOn g)
    (θ : Idx L → ℂ) :
    dotProduct (star θ) (M_at d k ε η f g *ᵥ θ) =
      ((2 * F.n2sq (stepOp d k (rootTest g) * R d k η * (∑ a, θ a • T d k a) *
        R d k ε * stepOp d k (rootTest f)) : ℝ) : ℂ) := by
  rw [M_at,read_quad,oriented_sq d hX h k ε nf,oriented_sq d hX h k η ng,
    read_sq F (oriented_sa d hX h k ε _) (oriented_sa d hX h k η _),
    mul_assoc _ (R d k ε),← (stepOp_commute d hX h k _ ε).eq]
  rfl

theorem M_at_psd (k : ℕ) (ε η : Bool) (nf : NonnegOn f) (ng : NonnegOn g) :
    (M_at d k ε η f g).PosSemidef := by
  constructor
  · ext i j
    simp only [Matrix.conjTranspose_apply,M_at,read,Matrix.of_apply,star_mul,star_star,
      star_ofNat,← F.star_eq,oriented_sa d hX h,← mul_assoc]
    rw [mul_comm _ (2:ℂ),F.cyclic _ (oriented d k ε f)]
    simp only [mul_assoc]
  · intro θ
    rw [M_at_quad d hX h k ε η nf ng,Complex.nonneg_iff]
    exact ⟨mul_nonneg (by norm_num) (F.n2sq_nonneg _),rfl⟩

theorem M_at_quad_le (k : ℕ) (ε η : Bool) (nf : NonnegOn f) (ng : NonnegOn g)
    (θ : Idx L → ℂ) :
    (dotProduct (star θ) (M_at d k ε η f g *ᵥ θ)).re ≤
      2 * F.n2sq (stepOp d k (rootTest g) * (∑ a, θ a • T d k a) * stepOp d k (rootTest f)) := by
  let x := stepOp d k (rootTest g) * (∑ a, θ a • T d k a) * stepOp d k (rootTest f)
  have hr := U35.proj_norm (R_proj d hX h k ε)
  have hl := U35.proj_norm (R_proj d hX h k η)
  have hx : 0 ≤ F.n2 x := Real.sqrt_nonneg _
  have he := (U08.n2_mul_two_sided F (R d k η) x (R d k ε)).trans
    ((mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hx) hr).trans
      (mul_le_of_le_one_left hx hl))
  have hs := pow_le_pow_left₀ (show 0 ≤ F.n2 _ from Real.sqrt_nonneg _) he 2
  simp only [II1.n2,Real.sq_sqrt (F.n2sq_nonneg _)] at hs
  rw [M_at_quad d hX h k ε η nf ng,Complex.ofReal_re,
    (stepOp_commute d hX h k _ η).eq,mul_assoc _ (R d k ε),
    ← (stepOp_commute d hX h k _ ε).eq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  simpa only [x,mul_assoc] using hs

theorem M_at_bound_of_bounds (k : ℕ) (ε η : Bool) {r t : ℝ}
    (hf : ∀ x ∈ I, |f x| ≤ r) (hg : ∀ x ∈ I, |g x| ≤ t) (a b : Idx L) :
    ‖M_at d k ε η f g a b‖ ≤ 6 * r * t := by
  have bd (e : Bool) {u : Test} {c : ℝ} (hu : ∀ x ∈ I, |u x| ≤ c) :
      ‖oriented d k e u‖ ≤ c :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (U35.proj_norm (R_proj d hX h k e))).trans (stepOp_bound d hX h k hu))
  exact (read_bound d hX k _ _ a b).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (bd ε hf) (by norm_num)) (bd η hg) (norm_nonneg _)
    (mul_nonneg (by norm_num) ((norm_nonneg _).trans (bd ε hf))))

theorem M_at_lipschitz_of_bounds (k : ℕ) (ε η : Bool) {r t u v : ℝ}
    (hd : ∀ x ∈ I, |f x - f₀ x| ≤ r) (hg : ∀ x ∈ I, |g x| ≤ t)
    (hf₀ : ∀ x ∈ I, |f₀ x| ≤ u) (he : ∀ x ∈ I, |g x - g₀ x| ≤ v) (a b : Idx L) :
    ‖M_at d k ε η f g a b - M_at d k ε η f₀ g₀ a b‖ ≤ 6 * (r*t + u*v) := by
  have sub (x y : Test) : stepOp d k (x-y) = stepOp d k x - stepOp d k y := by
    simp only [stepOp,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  have eq : M_at d k ε η f g a b - M_at d k ε η f₀ g₀ a b =
      M_at d k ε η (f-f₀) g a b + M_at d k ε η f₀ (g-g₀) a b := by
    simp only [M_at,read,Matrix.of_apply,oriented,sub,sub_mul,mul_sub,map_sub]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans ((add_le_add
    (M_at_bound_of_bounds d hX h k ε η (f := f-f₀) hd hg a b)
    (M_at_bound_of_bounds d hX h k ε η (g := g-g₀) hf₀ he a b)).trans_eq ?_)
  ring

theorem oriented_norm (k : ℕ) (ε : Bool) (hf : ContinuousOn f I) :
    ‖oriented d k ε f‖ ≤ supNorm f :=
  (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (U35.proj_norm (R_proj d hX h k ε))).trans (stepOp_norm d hX h k hf))

theorem M_at_bound (k : ℕ) (ε η : Bool) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (a b : Idx L) : ‖M_at d k ε η f g a b‖ ≤ 6 * supNorm f * supNorm g :=
  M_at_bound_of_bounds d hX h k ε η (fun _ ht => le_supNorm hf ht) (fun _ ht => le_supNorm hg ht) a b

theorem M_at_form (k : ℕ) (ε η : Bool) (i j : Idx L) :
    IsForm (fun f g => M_at d k ε η f g i j / 6) := by
  constructor
  · intro f f' g _ _ _ a b
    simp only [M_at,read,Matrix.of_apply,oriented,stepOp_lin,add_mul,smul_mul_assoc,
      map_add,map_smul,smul_eq_mul,← Complex.coe_smul]
    ring
  · intro f g g' _ _ _ a b
    simp only [M_at,read,Matrix.of_apply,oriented,stepOp_lin,add_mul,mul_add,mul_smul_comm,
      smul_mul_assoc,map_add,map_smul,smul_eq_mul,← Complex.coe_smul]
    ring
  · intro f g hf hg
    rw [norm_div,show ‖(6:ℂ)‖ = 6 by norm_num]
    linarith [M_at_bound d hX h k ε η hf hg i j]

theorem M_at_lipschitz (k : ℕ) (ε η : Bool) (hf : ContinuousOn f I) (hf₀ : ContinuousOn f₀ I)
    (hg : ContinuousOn g I) (hg₀ : ContinuousOn g₀ I) (a b : Idx L) :
    ‖M_at d k ε η f g a b - M_at d k ε η f₀ g₀ a b‖ ≤
      6 * (supNorm (f-f₀) * supNorm g + supNorm f₀ * supNorm (g-g₀)) := by
  have e := (M_at_form d hX h k ε η a b).lipschitz hf hf₀ hg hg₀
  rw [← sub_div,norm_div,show ‖(6:ℂ)‖ = 6 by norm_num] at e
  linarith

end Oriented

/-! 可数抽取。用 Option 包含空指标情形。 -/
private theorem diagonal_subseq {ι : Type} [Countable ι] (z : ι → ℕ → ℂ)
    (hz : ∀ i n, ‖z i n‖ ≤ 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, Converges (fun n => z i (φ n)) := by
  let x : Option ι → ℕ → ℂ := fun i => i.elim 0 z
  let r : Option ι × Bool → ℕ → ℝ :=
    fun i n => if i.2 then (x i.1 n).re else (x i.1 n).im
  have bd (i : Option ι × Bool) (n : ℕ) : |r i n| ≤ 1 := by
    have xn : ‖x i.1 n‖ ≤ 1 := by
      cases i.1 with
      | none => simp [x]
      | some j => exact hz j n
    unfold r
    split
    · exact (Complex.abs_re_le_norm _).trans xn
    · exact (Complex.abs_im_le_norm _).trans xn
  obtain ⟨e,he⟩ := exists_surjective_nat (Option ι × Bool)
  obtain ⟨φ,l,hm,ht⟩ := U30.exists_common_subseq (r ∘ e) (fun i => ⟨1,bd (e i)⟩)
  have lim (i : Option ι × Bool) : ∃ a, Tendsto (fun n => r i (φ n)) atTop (𝓝 a) := by
    obtain ⟨m,rfl⟩ := he i
    exact ⟨_,ht m⟩
  refine ⟨φ,hm,fun i => ?_⟩
  obtain ⟨a,ha⟩ := lim (some i,true)
  obtain ⟨b,hb⟩ := lim (some i,false)
  exact ⟨(a:ℂ) + b*Complex.I,(ha.ofReal.add (hb.ofReal.mul_const Complex.I)).congr'
    (Eventually.of_forall fun n => Complex.re_add_im (z i (φ n)))⟩

theorem psd_limit {n : ℕ} {A : ℕ → Matrix (Fin n) (Fin n) ℂ} {B : Matrix (Fin n) (Fin n) ℂ}
    (ht : Tendsto A atTop (𝓝 B)) (hp : ∀ k, (A k).PosSemidef) : B.PosSemidef := by
  have ent (i j : Fin n) : Tendsto (fun k => A k i j) atTop (𝓝 (B i j)) :=
    ((continuous_apply_apply i j).tendsto _).comp ht
  constructor
  · apply Matrix.IsHermitian.ext
    intro i j
    exact tendsto_nhds_unique (ent j i).star ((ent i j).congr'
      (Eventually.of_forall fun k => ((hp k).1.apply i j).symm))
  · intro z
    let v := fun C : Matrix (Fin n) (Fin n) ℂ => dotProduct (star z) (C *ᵥ z)
    have hv : Tendsto (fun k => v (A k)) atTop (𝓝 (v B)) := by
      simp only [v,Matrix.mulVec,dotProduct,Finset.mul_sum]
      exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
        ((ent i j).mul_const (z j)).const_mul (star z i)
    have hn (k : ℕ) := Complex.nonneg_iff.mp ((hp k).2 z)
    exact Complex.nonneg_iff.mpr
      ⟨ge_of_tendsto ((Complex.continuous_re.tendsto _).comp hv)
        (Eventually.of_forall fun k => (hn k).1),
       tendsto_nhds_unique tendsto_const_nhds (((Complex.continuous_im.tendsto _).comp hv).congr'
        (Eventually.of_forall fun k => (hn k).2.symm))⟩

private theorem form_limit {B : ℕ → Test → Test → ℂ} {Z : Test → Test → ℂ}
    (hb : ∀ n, IsForm (B n)) (ht : ∀ {f g}, ContinuousOn f I → ContinuousOn g I →
      Tendsto (fun n => B n f g) atTop (𝓝 (Z f g))) : IsForm Z := by
  constructor
  · intro f f' g hf hf' hg a b
    apply tendsto_nhds_unique (ht (((continuousOn_const (c := a)).mul hf).add
      ((continuousOn_const (c := b)).mul hf')) hg)
    exact (((ht hf hg).const_mul (a:ℂ)).add ((ht hf' hg).const_mul (b:ℂ))).congr'
      (Eventually.of_forall fun n => ((hb n).left hf hf' hg a b).symm)
  · intro f g g' hf hg hg' a b
    apply tendsto_nhds_unique (ht hf (((continuousOn_const (c := a)).mul hg).add
      ((continuousOn_const (c := b)).mul hg')))
    exact (((ht hf hg).const_mul (a:ℂ)).add ((ht hf hg').const_mul (b:ℂ))).congr'
      (Eventually.of_forall fun n => ((hb n).right hf hg hg' a b).symm)
  · intro f g hf hg
    exact le_of_tendsto (ht hf hg).norm (Eventually.of_forall fun n => (hb n).bound hf hg)

abbrev Family (L : JointLimit F X p u cols) := Bool → Bool → Test → Test → Sq L

include hX h in
theorem common_limit :
    ∃ (φ : ℕ → ℕ) (Z : Family L), StrictMono φ ∧
      ∀ ε η {f g}, ContinuousOn f I → ContinuousOn g I →
        Tendsto (fun n => M_at d (φ n) ε η f g) atTop (𝓝 (Z ε η f g)) := by
  let B := fun ε η a b k f g => M_at d k ε η f g a b / 6
  let z := fun i : Bool × Bool × Idx L × Idx L × ℕ × ℕ =>
    fun k => B i.1 i.2.1 i.2.2.1 i.2.2.2.1 k (even i.2.2.2.2.1) (even i.2.2.2.2.2)
  have bd : ∀ i k, ‖z i k‖ ≤ 1 := by
    rintro ⟨ε,η,a,b,r,t⟩ k
    exact ((M_at_form d hX h k ε η a b).bound (even_cont r) (even_cont t)).trans
      (mul_le_one₀ (even_bound r) (supNorm_nonneg (even_cont t)) (even_bound t))
  obtain ⟨φ,hφ,hm⟩ := diagonal_subseq z bd
  have conv (ε η : Bool) (f g : Test) (a b : Idx L) : ∃ l, ContinuousOn f I → ContinuousOn g I →
      Tendsto (fun n => M_at d (φ n) ε η f g a b) atTop (𝓝 l) := by
    by_cases hc : ContinuousOn f I ∧ ContinuousOn g I
    · obtain ⟨x,hx⟩ := continuous_limits (fun n => B ε η a b (φ n))
        (fun n => M_at_form d hX h (φ n) ε η a b)
        (fun r t => hm (ε,η,a,b,r,t)) hc.1 hc.2
      exact ⟨x*6,fun _ _ => (hx.mul_const 6).congr'
        (Eventually.of_forall fun _ => div_mul_cancel₀ _ (by norm_num : (6:ℂ) ≠ 0))⟩
    exact ⟨0,fun hf hg => (hc ⟨hf,hg⟩).elim⟩
  choose z' hz' using conv
  exact ⟨φ,fun ε η f g => Matrix.of (z' ε η f g),hφ,fun ε η {f g} hf hg =>
    tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => hz' ε η f g a b hf hg⟩


/-! §8.4。先在模算子的每个谱格上比较，再用正交直和取一致界。 -/
def win (k : ℕ) (f : Test) := window F (F.modulus (Y d k)) f
def combined (k : ℕ) (f : Test) := stepOp d k f * (R d k true + R d k false)

omit [WStarAlgebra M] in
private theorem validChi (x : M) {S : Set ℝ} (hs : MeasurableSet S) :
    ValidBorel x (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const,1,fun t _ => ?_⟩
  unfold chi
  split <;> simp

private theorem spectral_error (F : II1 M) {x : M} (hx : star x = x) (hf : ContinuousOn f I)
    {S : Set ℝ} (hs : MeasurableSet S) (hi : S ⊆ I) (c : ℝ) {r : ℝ} (hr : 0 ≤ r)
    (near : ∀ t ∈ S, |f t - c| ≤ r) :
    ‖window F x f * F.spectral x S - c • F.spectral x S‖ ≤ r := by
  have va := U30.valid_extend x hf
  have vb : ValidBorel x (fun _ => ((-c:ℝ):ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  let u := fun t => U30.extend f t + ((-c:ℝ):ℂ)
  have vu : ValidBorel x u := by
    obtain ⟨B,hb⟩ := va.2
    exact ⟨va.1.add vb.1,B+‖((-c:ℝ):ℂ)‖,fun t ht =>
      (norm_add_le _ _).trans (add_le_add_right (hb t ht) _)⟩
  have bound (t : ℝ) (_ : |t| ≤ ‖x‖) : ‖u t * chi S t‖ ≤ r := by
    by_cases ht : t ∈ S
    · rw [chi,if_pos ht,mul_one]
      unfold u
      rw [U30.extend_eq f (hi ht),← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,
        ← sub_eq_add_neg]
      exact near t ht
    · simpa [chi,ht] using hr
  have e := F.borel.bound hx (show ValidBorel x (fun t => u t * chi S t) from
    ⟨vu.1.mul (validChi x hs).1,r,bound⟩) bound
  rw [F.borel.prod hx vu (validChi x hs)] at e
  unfold u at e
  rw [F.borel.sum hx va vb,F.borel.scalar hx,Complex.coe_smul,neg_smul,add_mul,
    neg_mul,smul_mul_assoc,one_mul,← sub_eq_add_neg] at e
  exact e

theorem win_bound (k : ℕ) (hf : ContinuousOn f I) : ‖win d k f‖ ≤ supNorm f := by
  apply F.borel.bound (F.pol (Y d k)).sa (U30.valid_extend _ hf)
  intro t _
  rw [U30.extend,Complex.norm_real,Real.norm_eq_abs]
  exact le_supNorm hf ⟨le_min (abs_nonneg _) zero_le_one,min_le_right _ _⟩

variable (H : L07.ExceptionalData L W)

section Approx
include hX h
private theorem cut (k : ℕ) (i : Fin (2^k)) :
    q d k i = F.spectral (F.modulus (Y d k)) (U25.puncturedCell k W i) :=
  (U35.cuts (W := W) hX h (d.sel.sign k) i).2.2.1

private theorem win_commute (k : ℕ) (hf : ContinuousOn f I) (i : Fin (2^k)) :
    q d k i * win d k f = win d k f * q d k i := by
  rw [cut d hX h]
  have hx : star (F.modulus (Y d k)) = F.modulus (Y d k) := (F.pol (Y d k)).sa
  exact (F.fc_commute hx (F.fc_commute hx rfl
    (validChi _ (U25.puncturedCell_measurable k W i))).symm (U30.valid_extend _ hf)).symm

include H
private theorem win_full (k : ℕ) (hf : ContinuousOn f I) (af : AvoidsW W f) :
    win d k f * (∑ i, q d k i) = win d k f := by
  have hx : star (F.modulus (Y d k)) = F.modulus (Y d k) := (F.pol (Y d k)).sa
  have hn : ‖Y d k‖ ≤ 1 := (U35.y_data hX h (d.sel.sign k)).2.2.1
  have eq := U35.complement_cut F hn (show Projection (1:M) from ⟨one_mul _,star_one _⟩) W
  simp only [II1.fcCorner,comp,one_mul,mul_one] at eq
  have e : (∑ i, q d k i) = 1 - F.spectral (F.modulus (Y d k)) W := by
    simp only [cut d hX h,U35.cut_sum F hx,U35.region_all k H.zero_mem]
    exact eq
  obtain ⟨δ,hδ,hf₀⟩ := af
  have ez := spectral_error F hx hf W.measurableSet (fun _ ht => H.inUnit _ ht)
    0 le_rfl (fun t ht => by
      have hz := hf₀ t (H.inUnit t ht) ⟨t,ht,by simpa using hδ⟩
      simp [hz])
  rw [zero_smul,sub_zero,norm_le_zero_iff] at ez
  rw [e,mul_sub,mul_one,win,ez,sub_zero]

theorem step_window (hf : ContinuousOn f I) (af : AvoidsW W f) :
    Tendsto (fun k => ‖stepOp d k f - win d k f‖) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun r hr => ?_
  obtain ⟨δ,hδ,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf) (r/2) (half_pos hr)
  filter_upwards [U35.width_zero.eventually (gt_mem_nhds hδ)] with k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg _),norm_sub_rev]
  have b := blocks d hX h k true
  conv => lhs; arg 1; lhs; rw [← win_full d hX h H k hf af,Finset.mul_sum]
  rw [stepOp,← Finset.sum_sub_distrib]
  refine lt_of_le_of_lt (U35.norm_sum_orth_le _ b.proj b.orth (fun i => ?_)
    (half_pos hr).le (fun i _ => ?_)) (half_lt_self hr)
  · constructor
    · rw [mul_sub,← mul_assoc,win_commute d hX h k hf,mul_assoc,(b.proj i).sq,
        mul_smul_comm,(b.proj i).sq]
    · rw [sub_mul,mul_assoc,(b.proj i).sq,smul_mul_assoc,(b.proj i).sq]
  · have hi : U25.puncturedCell k W i ⊆ I := fun _ ht =>
      Set.Ioc_subset_Icc_self (U25.puncturedCell_subset k W i ht)
    rw [cut d hX h]
    refine spectral_error F (F.pol (Y d k)).sa hf (U25.puncturedCell_measurable k W i)
      hi _ (half_pos hr).le fun t ht => ?_
    rw [← Real.dist_eq,dist_comm]
    exact (hu _ (U35.unit_label (U35.label_mem k i)) _ (hi ht)
      ((U35.label_dist ht).trans_lt hk)).le

end Approx

section Gaps
include hX h H

theorem combined_gap (hf : ContinuousOn f I) (af : AvoidsW W f) :
    Tendsto (fun k => ‖combined d k f - stepOp d k f‖) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,hf₀⟩ := af
  let far := fun k => L12.farCells k (δ/2)
  have lim := L12.gap_sum_tendsto hX h d.m (fun k => ⟨d.sel.sign k,d.sel.exact k⟩)
    (half_pos hδ) far (fun _ _ hi => (Finset.mem_filter.mp hi).2)
  have lim' := lim.const_mul (supNorm f)
  rw [mul_zero] at lim'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [U35.width_zero.eventually (gt_mem_nhds (half_pos hδ))] with k hk
  have bp := blocks d hX h k true
  have bm := blocks d hX h k false
  have eq : combined d k f - stepOp d k f =
      ∑ i, f (U35.cellLabel k i) • L12.gap (d.m k) i := by
    unfold combined
    rw [stepOp,Finset.sum_mul,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc,mul_add,R,R,U35.CellGraphInput.R,U35.CellGraphInput.R,
      (bp.fixR i).1,(bm.fixR i).1,← smul_sub]
    rfl
  have crop : (∑ i, f (U35.cellLabel k i) • L12.gap (d.m k) i) =
      ∑ i ∈ far k, f (U35.cellLabel k i) • L12.gap (d.m k) i := by
    refine (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro i _ hi
    have hl : U34.lo k i < δ/2 := lt_of_not_ge fun hle =>
      hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hle⟩)
    have hm := U35.label_mem k i
    have hu := U35.unit_label hm
    have hw : U34.hi k i - U34.lo k i < δ/2 := by rw [U34.cell_width]; exact hk
    rw [hf₀ _ hu ⟨0,H.zero_mem,by rw [sub_zero,abs_of_nonneg hu.1]; linarith [hm.2]⟩,zero_smul]
  have prod : stepOp d k f * (∑ i ∈ far k, L12.gap (d.m k) i) =
      ∑ i ∈ far k, f (U35.cellLabel k i) • L12.gap (d.m k) i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have fix : q d k i * L12.gap (d.m k) i = L12.gap (d.m k) i := by
      change q d k i * ((graph d k true).Rj i + (graph d k false).Rj i - q d k i) = _
      rw [mul_sub,mul_add,(bp.right i).left,(bm.right i).left,(bp.proj i).sq]
      rfl
    rw [← fix,← mul_assoc,stepOp_cell d hX h,smul_mul_assoc]
  rw [eq,crop,← prod]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (stepOp_norm d hX h k hf) (norm_nonneg _))

theorem combined_window (hf : ContinuousOn f I) (af : AvoidsW W f) :
    Tendsto (fun k => ‖stepOp d k f * (R d k true + R d k false) - win d k f‖)
      atTop (𝓝 0) := by
  have ht := (combined_gap d hX h H hf af).add (step_window d hX h H hf af)
  rw [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => norm_nonneg _)
    (fun k => norm_sub_le_norm_sub_add_norm_sub _ (stepOp d k f) _)
end Gaps


/-! 压缩到 V₁。矩阵的两指标分别与左右两组基向量配对。 -/
section Compression
variable (L)

def basisMat : Matrix (Fin 3) (Idx L) ℂ :=
  Matrix.of fun i a => (L07.basis₁ L a : Vec) i

def compress (A : Mat) : Sq L := Matrix.of fun a b =>
  dotProduct (star (L07.basis₁ L a : Vec)) (A *ᵥ (L07.basis₁ L b : Vec))

def μ₁ (f g : Test) := compress L (L.μ f g)
def Λ (f g : Test) := (μ₁ L f g).trace.re

theorem compress_eq (A : Mat) : compress L A = (basisMat L)ᴴ * A * basisMat L := by
  rw [Matrix.mul_assoc]
  ext a b
  simp only [compress,basisMat,Matrix.of_apply,dotProduct,Matrix.mulVec,Pi.star_apply,
    Matrix.mul_apply,Matrix.conjTranspose_apply]

theorem mu1_quad (f g : Test) (θ : Idx L → ℂ) :
    dotProduct (star θ) (μ₁ L f g *ᵥ θ) =
      quad (L.μ f g) (∑ a, θ a • (L07.basis₁ L a : Vec)) := by
  have e : basisMat L *ᵥ θ = ∑ a, θ a • (L07.basis₁ L a : Vec) := by
    funext i
    simp only [Matrix.mulVec,dotProduct,basisMat,Matrix.of_apply,Finset.sum_apply,Pi.smul_apply,
      smul_eq_mul,mul_comm]
  rw [μ₁,compress_eq,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec,← Matrix.star_mulVec,e]
  simp only [quad,dotProduct,Matrix.mulVec,Pi.star_apply,Finset.mul_sum,mul_assoc]

theorem mu1_psd (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (nf : NonnegOn f) (ng : NonnegOn g) : (μ₁ L f g).PosSemidef := by
  rw [μ₁,compress_eq]
  exact (L.posSemidef hf hg nf ng).conjTranspose_mul_mul_same _

theorem mu1_strict {D : Finset ℝ} (hD : L07.InUnit D) {θ : Idx L → ℂ} (hne : θ ≠ 0) :
    0 < (dotProduct (star θ) (μ₁ L (L07.hFun D) (L07.hFun D) *ᵥ θ)).re := by
  rw [mu1_quad]
  apply L07.μ_z_pos L hD
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (L07.basis₁ L i).property
  · have hi := (L07.basis₁ L).linearIndependent.map' (L07.V₁ L).subtype
      (LinearMap.ker_eq_bot.mpr (L07.V₁ L).subtype_injective)
    exact fun he => hne (funext (Fintype.linearIndependent_iff.mp hi θ he))

end Compression

theorem read_window (k : ℕ) (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    read d k (win d k f) (win d k g) =
      compress L (μSign F X p u cols (d.sel.v k) f g) := by
  ext a b
  simp only [read,Matrix.of_apply,compress,dotProduct,Matrix.mulVec,Pi.star_apply,μSign,
    μ_at_corner (d.chart k) hf hg,T,L10.Tcr,L08.Tcorner,star_sum,star_smul,Finset.sum_mul,
    Finset.mul_sum,mul_smul_comm,smul_mul_assoc,map_sum,map_smul,smul_eq_mul,win,Y,U34.Yv]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem read_window_tendsto (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    Tendsto (fun k => read d k (win d k f) (win d k g)) atTop (𝓝 (μ₁ L f g)) := by
  simp only [read_window d _ hf hg,μ₁,compress,Matrix.of_apply]
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  simp only [Matrix.of_apply,Matrix.mulVec,dotProduct,Finset.mul_sum]
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    ((d.sel.mu_entry_tendsto hf hg i j).mul_const ((L07.basis₁ L b : Vec) j)).const_mul
      (star (L07.basis₁ L a : Vec) i)

include hX in
theorem read_tendsto (hf : ContinuousOn f I) (hg : ContinuousOn g I) {A B : ℕ → M}
    (ha : Tendsto (fun k => ‖A k - win d k f‖) atTop (𝓝 0))
    (hb : Tendsto (fun k => ‖B k - win d k g‖) atTop (𝓝 0)) :
    Tendsto (fun k => read d k (A k) (B k)) atTop (𝓝 (μ₁ L f g)) := by
  refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
  have ht : Tendsto (fun k => read d k (win d k f) (win d k g) a b) atTop
      (𝓝 (μ₁ L f g a b)) :=
    ((continuous_apply_apply a b).tendsto _).comp (read_window_tendsto d hf hg)
  have lim := (((ha.const_mul 6).mul (hb.add_const (supNorm g))).add
    (hb.const_mul (6 * supNorm f)))
  simp only [mul_zero,zero_mul,add_zero] at lim
  apply ht.congr_dist
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => dist_nonneg) fun k => ?_
  have nb : ‖B k‖ ≤ ‖B k - win d k g‖ + supNorm g :=
    by
      simpa only [sub_add_cancel] using (norm_add_le (B k - win d k g) (win d k g)).trans
        (add_le_add_left (win_bound d k hg) _)
  rw [dist_comm,dist_eq_norm]
  have e : read d k (A k) (B k) a b - read d k (win d k f) (win d k g) a b =
      read d k (A k - win d k f) (B k) a b + read d k (win d k f) (B k - win d k g) a b := by
    simp only [read,Matrix.of_apply,sub_mul,mul_sub,map_sub]
    ring
  rw [e]
  exact (norm_add_le _ _).trans (add_le_add
    ((read_bound d hX k _ _ a b).trans (mul_le_mul_of_nonneg_left nb (by positivity)))
    ((read_bound d hX k _ _ a b).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (win_bound d k hf) (by norm_num)) (norm_nonneg _))))

theorem sum_at (k : ℕ) (f g : Test) :
    (∑ ε : Bool, ∑ η : Bool, M_at d k ε η f g) = read d k (combined d k f) (combined d k g) := by
  ext a b
  simp only [Fintype.sum_bool,Matrix.add_apply,M_at,read,Matrix.of_apply,oriented,combined,
    add_mul,mul_add,map_add]
  ring

section Trace
open Matrix
variable {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}

theorem diag_nonneg (ha : A.PosSemidef) (i : Fin n) : 0 ≤ A i i := by
  have e := ha.2 (Pi.single i 1)
  simpa only [mulVec_single_one,← Pi.single_star,star_one,single_dotProduct,one_mul,
    transpose_apply] using e

theorem trace_nonneg (ha : A.PosSemidef) : 0 ≤ A.trace :=
  Finset.sum_nonneg fun i _ => diag_nonneg ha i

theorem diag_le_trace (ha : A.PosSemidef) (i : Fin n) : (A i i).re ≤ A.trace.re := by
  rw [trace,Complex.re_sum]
  exact Finset.single_le_sum (f := fun j => (A j j).re)
    (fun j _ => (Complex.nonneg_iff.mp (diag_nonneg ha j)).1) (Finset.mem_univ i)

/-- 对角化后，每个非负特征值都不超过其总和。 -/
theorem trace_upper (ha : A.PosSemidef) :
    ((A.trace.re : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A).PosSemidef := by
  let V := ha.1.eigenvectorUnitary
  let C : Matrix (Fin n) (Fin n) ℂ := V
  let t := ha.1.eigenvalues
  let E : Matrix (Fin n) (Fin n) ℂ := diagonal fun i => (t i : ℂ)
  have eq : A = C * E * Cᴴ := ha.1.spectral_theorem
  have h₁ : Cᴴ * C = 1 := V.property.1
  have h₂ : C * Cᴴ = 1 := V.property.2
  have ht : A.trace.re = ∑ i, t i := by
    rw [eq,trace_mul_cycle,h₁,Matrix.one_mul]
    simp only [E,trace_diagonal,Complex.re_sum,Complex.ofReal_re]
  have hp : ((A.trace.re : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - E).PosSemidef := by
    rw [smul_one_eq_diagonal,show E = diagonal (fun i => (t i : ℂ)) from rfl,diagonal_sub]
    refine posSemidef_diagonal_iff.mpr fun i => Complex.nonneg_iff.mpr ?_
    simp only [Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_self,ht]
    exact ⟨sub_nonneg.mpr (Finset.single_le_sum (f := t)
      (fun j _ => ha.eigenvalues_nonneg j) (Finset.mem_univ i)),trivial⟩
  have e := hp.mul_mul_conjTranspose_same C
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_one,Matrix.smul_mul,h₂,← eq] at e
  exact e

theorem psd_smul {r : ℝ} (hr : 0 ≤ r) (ha : A.PosSemidef) : ((r:ℂ) • A).PosSemidef := by
  constructor
  · rw [IsHermitian,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,ha.1]
  · intro z
    rw [smul_mulVec_assoc,dotProduct_smul,smul_eq_mul]
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hr,rfl⟩) (ha.2 z)

theorem normalize_psd {r : ℝ} (hr : 0 < r) (ha : A.PosSemidef)
    (hu : ((r:ℂ) • 1 - A).PosSemidef) :
    ((r:ℂ)⁻¹ • A).PosSemidef ∧ (1 - (r:ℂ)⁻¹ • A).PosSemidef := by
  have hl := psd_smul (inv_nonneg.mpr hr.le) ha
  have hh := psd_smul (inv_nonneg.mpr hr.le) hu
  rw [Complex.ofReal_inv] at hl hh
  rw [smul_sub,inv_smul_smul₀ (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0)] at hh
  exact ⟨hl,hh⟩

end Trace

theorem mu1_trace (L : JointLimit F X p u cols) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (nf : NonnegOn f) (ng : NonnegOn g) :
    (μ₁ L f g).trace = (Λ L f g : ℂ) ∧ 0 ≤ Λ L f g := by
  have ht := Complex.nonneg_iff.mp (trace_nonneg (mu1_psd L hf hg nf ng))
  exact ⟨Complex.ext rfl ht.2.symm,ht.1⟩

include hX h H in
theorem unprojected_tendsto (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (nf : NonnegOn f) (ng : NonnegOn g) (af : AvoidsW W f) (ag : AvoidsW W g) (a : Idx L) :
    Tendsto (fun k => 2 * F.n2sq (stepOp d k (rootTest g) * T d k a * stepOp d k (rootTest f)))
      atTop (𝓝 (μ₁ L f g a a).re) ∧ (μ₁ L f g a a).re ≤ Λ L f g := by
  refine ⟨?_,diag_le_trace (mu1_psd L hf hg nf ng) a⟩
  have ht := read_tendsto d hX hf hg (A := fun k => stepOp d k f) (B := fun k => stepOp d k g)
    (step_window d hX h H hf af) (step_window d hX h H hg ag)
  have he : Tendsto (fun k => read d k (stepOp d k f) (stepOp d k g) a a)
      atTop (𝓝 (μ₁ L f g a a)) := ((continuous_apply_apply a a).tendsto _).comp ht
  apply ((Complex.continuous_re.tendsto _).comp he).congr'
  refine Eventually.of_forall fun k => ?_
  simp only [Function.comp_apply,read,Matrix.of_apply]
  rw [stepOp_sq d hX h k nf,stepOp_sq d hX h k ng,sq,sq,
    read_sq F (stepOp_sa d hX h k _) (stepOp_sa d hX h k _),Complex.ofReal_re]

/- (8.2) 中先在每一实际层求和，再沿同一个 φ 取极限。 -/
include hX h H in
theorem sum_limit {φ : ℕ → ℕ} {Z : Family L} (hm : StrictMono φ)
    (ht : ∀ ε η {f g}, ContinuousOn f I → ContinuousOn g I →
      Tendsto (fun n => M_at d (φ n) ε η f g) atTop (𝓝 (Z ε η f g)))
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (af : AvoidsW W f) (ag : AvoidsW W g) :
    (∑ ε : Bool, ∑ η : Bool, Z ε η f g) = μ₁ L f g := by
  have hz : Tendsto (fun n => ∑ ε : Bool, ∑ η : Bool, M_at d (φ n) ε η f g)
      atTop (𝓝 (∑ ε : Bool, ∑ η : Bool, Z ε η f g)) :=
    tendsto_finset_sum _ fun ε _ => tendsto_finset_sum _ fun η _ => ht ε η hf hg
  simp only [sum_at] at hz
  exact tendsto_nhds_unique hz ((read_tendsto d hX hf hg
    (A := fun k => combined d k f) (B := fun k => combined d k g)
    (combined_window d hX h H hf af) (combined_window d hX h H hg ag)).comp hm.tendsto_atTop)

private theorem four_upper {Z : Bool → Bool → Sq L} {A : Sq L}
    (hp : ∀ ε η, (Z ε η).PosSemidef) (hs : (∑ ε, ∑ η, Z ε η) = A)
    (ha : A.PosSemidef) (ε η : Bool) :
    ((A.trace.re : ℂ) • 1 - Z ε η).PosSemidef := by
  have rem : (A - Z ε η).PosSemidef := by
    have e : A - Z ε η = Z ε (!η) + Z (!ε) η + Z (!ε) (!η) := by
      rw [← hs]
      cases ε <;> cases η <;> simp only [Fintype.sum_bool,Bool.not_true,Bool.not_false] <;> abel
    rw [e]
    exact ((hp _ _).add (hp _ _)).add (hp _ _)
  simpa only [sub_add_sub_cancel] using (trace_upper ha).add rem

/-- 对所有固定连续窗共用一条子列。上界与归一化商都用半正定差表示。 -/
structure OrientationLimits (d : Layers L W) where
  φ : ℕ → ℕ
  Mlim : Family L
  strictMono : StrictMono φ
  tendsto : ∀ ε η {f g}, ContinuousOn f I → ContinuousOn g I →
    Tendsto (fun n => M_at d (φ n) ε η f g) atTop (𝓝 (Mlim ε η f g))
  form : ∀ ε η a b, IsForm (fun f g => Mlim ε η f g a b / 6)
  psd : ∀ ε η {f g}, ContinuousOn f I → ContinuousOn g I → NonnegOn f → NonnegOn g →
    (Mlim ε η f g).PosSemidef
  sum : ∀ {f g}, ContinuousOn f I → ContinuousOn g I → AvoidsW W f → AvoidsW W g →
    (∑ ε, ∑ η, Mlim ε η f g) = μ₁ L f g
  upper : ∀ ε η {f g}, ContinuousOn f I → ContinuousOn g I → NonnegOn f → NonnegOn g →
    AvoidsW W f → AvoidsW W g → ((Λ L f g : ℂ) • 1 - Mlim ε η f g).PosSemidef
  normalized : ∀ ε η {f g}, ContinuousOn f I → ContinuousOn g I → NonnegOn f → NonnegOn g →
    AvoidsW W f → AvoidsW W g → 0 < Λ L f g →
    (((Λ L f g : ℂ)⁻¹) • Mlim ε η f g).PosSemidef ∧
    (1 - ((Λ L f g : ℂ)⁻¹) • Mlim ε η f g).PosSemidef
  unprojected : ∀ {f g}, ContinuousOn f I → ContinuousOn g I → NonnegOn f → NonnegOn g →
    AvoidsW W f → AvoidsW W g → ∀ a : Idx L,
    Tendsto (fun n => 2 * F.n2sq (stepOp d (φ n) (rootTest g) * T d (φ n) a *
      stepOp d (φ n) (rootTest f))) atTop (𝓝 (μ₁ L f g a a).re) ∧ (μ₁ L f g a a).re ≤ Λ L f g

namespace OrientationLimits
variable {d} (O : OrientationLimits d)

theorem exact (n : ℕ) :
    U25.LayerExact F X p u cols (O.φ n) W (d.sel.v (O.φ n)) := d.sel.exact _

theorem nu_tendsto (hf : ContinuousOn f I) :
    Tendsto (fun n => U30.nuSign F X p u cols (d.sel.v (O.φ n)) f) atTop (𝓝 (L.ν f)) :=
  (d.sel.nu_tendsto f hf).comp O.strictMono.tendsto_atTop

theorem mu_tendsto (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    Tendsto (fun n => μSign F X p u cols (d.sel.v (O.φ n)) f g) atTop (𝓝 (L.μ f g)) :=
  (d.sel.mu_tendsto f g hf hg).comp O.strictMono.tendsto_atTop

theorem left (ε η : Bool) (hf : ContinuousOn f I) (hf₀ : ContinuousOn f₀ I)
    (hg : ContinuousOn g I) (x y : ℝ) :
    O.Mlim ε η (fun t => x*f t+y*f₀ t) g =
      (x:ℂ) • O.Mlim ε η f g + (y:ℂ) • O.Mlim ε η f₀ g := by
  ext i j
  have e := (O.form ε η i j).left hf hf₀ hg x y
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div] at e
  exact (div_left_inj' (by norm_num : (6:ℂ) ≠ 0)).mp e

theorem right (ε η : Bool) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (hg₀ : ContinuousOn g₀ I) (x y : ℝ) :
    O.Mlim ε η f (fun t => x*g t+y*g₀ t) =
      (x:ℂ) • O.Mlim ε η f g + (y:ℂ) • O.Mlim ε η f g₀ := by
  ext i j
  have e := (O.form ε η i j).right hf hg hg₀ x y
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div] at e
  exact (div_left_inj' (by norm_num : (6:ℂ) ≠ 0)).mp e

end OrientationLimits

include hX h H in
theorem exists_limits : Nonempty (OrientationLimits d) := by
  obtain ⟨φ,Z,hm,ht⟩ := common_limit d hX h
  have hp (ε η : Bool) {f g : Test} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
      (nf : NonnegOn f) (ng : NonnegOn g) : (Z ε η f g).PosSemidef :=
    psd_limit (ht ε η hf hg) (fun n => M_at_psd d hX h (φ n) ε η nf ng)
  have hs {f g : Test} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
      (af : AvoidsW W f) (ag : AvoidsW W g) := sum_limit d hX h H hm ht hf hg af ag
  have hu (ε η : Bool) {f g : Test} (hf : ContinuousOn f I) (hg : ContinuousOn g I)
      (nf : NonnegOn f) (ng : NonnegOn g) (af : AvoidsW W f) (ag : AvoidsW W g) :
      ((Λ L f g : ℂ) • 1 - Z ε η f g).PosSemidef :=
    four_upper (Z := fun e r => Z e r f g) (fun e r => hp e r hf hg nf ng)
      (hs hf hg af ag) (mu1_psd L hf hg nf ng) ε η
  refine ⟨⟨φ,Z,hm,ht,?_,hp,hs,hu,?_,?_⟩⟩
  · intro ε η a b
    refine form_limit (B := fun n f g => M_at d (φ n) ε η f g a b / 6)
      (fun n => M_at_form d hX h (φ n) ε η a b) ?_
    intro f g hf hg
    have he : Tendsto (fun n => M_at d (φ n) ε η f g a b) atTop (𝓝 (Z ε η f g a b)) :=
      ((continuous_apply_apply a b).tendsto _).comp (ht ε η hf hg)
    exact he.div_const _
  · intro ε η f g hf hg nf ng af ag hr
    exact normalize_psd hr (hp ε η hf hg nf ng) (hu ε η hf hg nf ng af ag)
  · intro f g hf hg nf ng af ag a
    have he := unprojected_tendsto d hX h H hf hg nf ng af ag a
    exact ⟨he.1.comp hm.tendsto_atTop,he.2⟩

/-- L32 可直接取 O := result hX h H sel C m，再使用 O.sum、O.normalized 等。 -/
def result (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (H : L07.ExceptionalData L W) (sel : L09.JointSelection L W) {w G : ℕ → M}
    (C : ∀ k, U12.MirrorChart F X (U11.half F p u cols (sel.v k))
      (U11.J F p u cols (sel.v k)) (w k) (G k))
    (m : ∀ k, L11.LayerMatch F X p u cols k W (sel.v k) (U34.cellTol k)) :
    OrientationLimits (L := L) (W := W) ⟨sel,w,G,C,m⟩ :=
  Classical.choice (exists_limits _ hX h H)

/-- 固定两个窗口，直接同时读取 (8.2) 与 (8.3)。 -/
theorem result_spec (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (H : L07.ExceptionalData L W) (sel : L09.JointSelection L W) {w G : ℕ → M}
    (C : ∀ k, U12.MirrorChart F X (U11.half F p u cols (sel.v k))
      (U11.J F p u cols (sel.v k)) (w k) (G k))
    (m : ∀ k, L11.LayerMatch F X p u cols k W (sel.v k) (U34.cellTol k))
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (nf : NonnegOn f) (ng : NonnegOn g)
    (af : AvoidsW W f) (ag : AvoidsW W g) :
    let Z := (result hX h H sel C m).Mlim
    (∑ ε, ∑ η, Z ε η f g) = μ₁ L f g ∧
      ∀ ε η, (Z ε η f g).PosSemidef ∧ ((Λ L f g : ℂ) • 1 - Z ε η f g).PosSemidef ∧
        (0 < Λ L f g → (((Λ L f g : ℂ)⁻¹) • Z ε η f g).PosSemidef ∧
          (1 - ((Λ L f g : ℂ)⁻¹) • Z ε η f g).PosSemidef) := by
  let O := result hX h H sel C m
  exact ⟨O.sum hf hg af ag,fun ε η => ⟨O.psd ε η hf hg nf ng,O.upper ε η hf hg nf ng af ag,
    O.normalized ε η hf hg nf ng af ag⟩⟩

end
end Compression.Work.L31
