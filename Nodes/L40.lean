import Approved
import Nodes.L10
import Nodes.L11
import Nodes.L12
import Nodes.L13
import Nodes.L29
import Nodes.L31
import Nodes.L34
import Nodes.L35
import Nodes.L36
import Nodes.L37
import Nodes.L38
import Nodes.L39
import Nodes.L41
import Nodes.L43
import Nodes.U46
import Nodes.U47

/-! 下册 §§10.1–10.4。固定模型、窗、求解器，再取全迹 r，最后只取一次子列指标。
主窗、辅助窗和秩的共同界按全迹记录。列选择与补矩使用半角迹 2*r。 -/
open Compression Compression.Book Compression.Library Filter
open scoped Topology Matrix
namespace Compression.Work.L40
noncomputable section
open L31
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe v

variable {M : Type v} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : L06.JointLimit F X p u cols} {W : Finset ℝ}
  {hX : SymInput F.tr X} {h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u}
  {H : L07.ExceptionalData L W} {d : Layers L W} {O : OrientationLimits d} {tol : ℝ}
  (Z : L34.SamplingSetup hX h H d O tol)

abbrev n : ℕ := 75
abbrev m (L : L06.JointLimit F X p u cols) := 25 * L07.s₀ L

include Z in
theorem s_pos : 0 < L07.s₀ L := by
  let t := Z.ref.A.group (0,0)
  exact t.pos.trans_le t.bound

/-! ### 第七步。每侧复用本侧前六个支撑点，组内分离。 -/

def firstSix (i : Fin 6) : L34.Node := ⟨i.val, by unfold L33.n_ref; omega⟩
def auxPts (b : L34.Plan) (i : Fin 6) := b.data.d (firstSix i)
theorem aux_inj (b : L34.Plan) : Function.Injective (auxPts b) :=
  fun _ _ e => Fin.ext (congrArg (fun j : L34.Node => j.val) (b.data.inj e))
theorem aux_bounds (b : L34.Plan) (i : Fin 6) : 0 < auxPts b i ∧ auxPts b i < 1 :=
  b.data.bounds (firstSix i)
def auxData (b : L34.Plan) := U46.equalMomentData (auxPts b) (aux_inj b) (aux_bounds b)

def auxWin (d : Layers L W) (b : L34.Plan) (I : Fin 6 → Set ℝ) (k : ℕ) (i : Fin 6) :=
  ((d.m k).graph (b.ori k)).R_win (I i)

structure AuxWindows (d : Layers L W) (b : L34.Plan) (I : Fin 6 → Set ℝ)
    (ε a : ℝ) (k : ℕ) : Prop where
  window : ∀ i, Piece (auxWin d b I k i) ((layerData d k).R b)
  disjoint : Pairwise fun i j => auxWin d b I k i * auxWin d b I k j = 0
  reducing : ∀ i, (layerData d k).S b * auxWin d b I k i =
    auxWin d b I k i * (layerData d k).S b
  narrow : ∀ i, ‖((layerData d k).S b - (auxData b).d i ^ 2 • (layerData d k).R b) *
    auxWin d b I k i‖ ≤ ε
  mass : ∀ i, a < F.tr (auxWin d b I k i)

structure AuxPlan (d : Layers L W) (b : L34.Plan) (ε : ℝ) where
  radius : ℝ
  pos : 0 < radius
  small : radius < min (ε/2) 1
  I : Fin 6 → Set ℝ
  fixed : U35.Fixed W (auxPts b) radius I
  a : ℝ
  positive : 0 < a
  ready : ∀ᶠ k in atTop, AuxWindows d b I ε a k

theorem aux_plan (d : Layers L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (H : L07.ExceptionalData L W) {b : L34.Plan} (hb : b.Valid L.ν W)
    {ε : ℝ} (he : 0 < ε) : Nonempty (AuxPlan d b ε) := by
  let t := min (ε/2) 1
  have ht : 0 < t := lt_min (half_pos he) zero_lt_one
  have inside : U35.Interior L.ν W (auxPts b) := fun i => hb.nodes (firstSix i)
  have hs := fun k => And.intro (d.sel.sign k) (d.sel.exact k)
  obtain ⟨I,fix,a,ha,ready⟩ := L12.usable_windows hX h hs d.sel.nu_tendsto H.zero_mem
    (aux_inj b) inside (half_pos ht)
  refine ⟨⟨t/2,half_pos ht,half_lt_self ht,I,fix,a/2,half_pos ha,?_⟩⟩
  have small : 2 * (t/2) < ε := by
    have : t ≤ ε/2 := min_le_left _ _
    linarith only [this,he]
  have ctr : Continuous (fun w : ℝ => 2*w+w^2+2*(t/2)) := by fun_prop
  have fine : ∀ᶠ k in atTop, 2*U35.width k + U35.width k^2 + 2*(t/2) < ε :=
    ((ctr.tendsto 0).comp U35.width_zero).eventually (gt_mem_nhds (by simpa using small))
  filter_upwards [ready,fine] with k hk hk'
  obtain ⟨use,label⟩ := hk (d.m k) (b.ori k)
  refine ⟨fun i => (use.window i).pieceR,use.orth,fun i => (use.window i).commS.symm,
    fun i => (label i).square.trans hk'.le,fun i => ?_⟩
  exact (div_lt_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by rw [mul_comm]; exact use.mass i)

structure Auxiliary (Z : L34.SamplingSetup hX h H d O tol) where
  δL : ℝ
  εL : ℝ
  δR : ℝ
  εR : ℝ
  δL_pos : 0 < δL
  εL_pos : 0 < εL
  δR_pos : 0 < δR
  εR_pos : 0 < εR
  tolL : U40.windowError 3 εL ≤ U40.tolEps (auxData Z.left)
  tolR : U40.windowError 3 εR ≤ U40.tolEps (auxData Z.right)
  land : ∀ {r : ℝ} (l : L41.FrozenMain F (auxData Z.left) r δL εL)
    (b : L41.FrozenMain F (auxData Z.right) r δR εR) (T : Fin 3 → M),
    (∀ i, b.d₀*T i*l.d₀ = 0) →
    Nonempty (L41.BothAuxOut (U37.model (auxData Z.left)) (U37.model (auxData Z.right)) l b T)
  left : AuxPlan d Z.left εL
  right : AuxPlan d Z.right εR

theorem auxiliary_exists : Nonempty (Auxiliary Z) := by
  obtain ⟨dl,el,dr,er,hdl,hel,hdr,her,tl,tr,run⟩ :=
    L41.thresholds_and_land.{v} _ _ (aux_inj Z.left) (aux_inj Z.right)
      (aux_bounds Z.left) (aux_bounds Z.right)
  obtain ⟨l⟩ := aux_plan d hX h H Z.outer.left.valid hel
  obtain ⟨b⟩ := aux_plan d hX h H Z.outer.right.valid her
  exact ⟨⟨dl,el,dr,er,hdl,hel,hdr,her,tl,tr,run F,l,b⟩⟩


/-! ### 第八步。两侧的局部常数及其对所有活动对一致的求解器。 -/
section LocalSolver
open L14 L17 L18 L19 L20 L21 L27

structure Solver (b : L34.Plan) (κ δ_Z : ℝ) where
  α : ℝ
  β : ℝ
  c₀ : ℝ
  C₀ : ℝ
  C_W : ℝ
  C_inv : ℝ
  C_R : ℝ
  r₀ : ℝ
  c_h : ℝ
  C : ℝ
  α_pos : 0 < α
  α_lt : α < 1
  β_pos : 0 < β
  β_lt : β < 1
  small : L24.Small b.frame α β
  lower : L26.WLower b.frame α β
  base : ScalarBase b.frame α β c₀ C₀
  c_pos : 0 < c₀
  c_le : c₀ ≤ C₀
  W_pos : 0 < C_W
  inv_pos : 0 < C_inv
  R_pos : 0 < C_R
  bound : modelBound (DiagModel.ofScalarModel b.model) ≤ C_W
  r_pos : 0 < r₀
  r_lt : r₀ < radiusΩ C_W C_R
  h_pos : 0 < c_h
  h_lt : c_h < radiusH C_W C_R
  C_pos : 0 < C
  solve : ∀ {A : Type v} [CStarAlgebra A] [WStarAlgebra A] {F : II1 A}
        {Q R L Y e p q ok : A} {width loss w : ℝ},
        U35.Rows F Y Q R L width loss →
        ∀ prep : L13.Prepared F n R L Y e p q ok w, ‖L13.h R Y p‖ < c_h →
        let K := L13.model b.model prep.active.frame.proj
        let v := L13.s F R L Y p
        let y := L13.h R Y p
        let h : CornerSA K := ⟨y,prep.active.hCorner,prep.active.hSa⟩
        ∃ (base : MovingBase b.frame K α β v c₀ C₀ C_W C_inv C_R) (x : SkewBlock K)
          (f : L38.AffineCols n R (U35.S R L Y) (U35.T R L Y) e),
          let N := Nmov b.frame K α β v (raw x)
          let P₃ := Pi3mov b.frame K α β v (raw x)
          let Z := Zmov b.frame K α β v (raw x) y
          let B := opNorm (Z * K.Xmat v y * Z)
          L28.Restored base h r₀ C x ∧ B < δ_Z ∧
          f.p = p ∧ f.q = q ∧ f.Close κ ∧ (∃ η < κ, f.Close η) ∧
          f.refOp = L30.B_u R (U35.T R L Y) (U35.S R L Y) (L30.framePolys b.model b.frame) ∧
          L39.modelCols b.model f = N ∧ ColorRows K (L39.modelCols b.model f) P₃ ∧
          ∀ z : A, U37.Input b.data R L (U35.T R L Y) e z → L13.Avoid n R L Y p q z →
            let V := L13.frame b.model R L Y p q z
            let P₁ := L13.lift V (Pi1mov b.frame K α (raw x))
            let P₂ := L13.lift V (Pi2mov b.frame K α β v (raw x))
            let d₀ := L13.lift V P₃
            let Z' := L13.lift V Z
            L13.MainInterface F b.model Q R L Y e p q z ∧
            (∀ i, f.fullCol i z = L13.liftCols V N i) ∧
            U07.frameProj (fun i => f.fullCol i z) = d₀ ∧
            U07.ColFrame e (fun i => f.fullCol i z) ∧ Piece d₀ Q ∧
            L28.Lifted F.tr Q Y e y (L13.P_main b.model R L Y p q z) P₁ P₂ d₀ Z' n B ∧
            F.tr (comp Z' Y) = 0 ∧ ‖comp Z' Y‖ < δ_Z

theorem solver_exists (b : L34.Plan) (good : FrameGood b.frame)
    {κ δ : ℝ} (hk : 0 < κ) (hd : 0 < δ) : Nonempty (Solver.{v} b κ δ) := by
  obtain ⟨a,t,l,b₀,w,i,j,r,c,C,ha,ha',ht,ht',hs,hl,hb,h₃,h₄,hw,hi,hj,hm,hr,hr',
    hc,hc',hC,G⟩ := L29.of_prepared.{v} b.model b.frame good κ δ hk hd
  exact ⟨⟨a,t,l,b₀,w,i,j,r,c,C,ha,ha',ht,ht',hs,hl,hb,h₃,h₄,hw,hi,hj,hm,hr,hr',
    hc,hc',hC,G⟩⟩
end LocalSolver

def K₂ := max (max 1 (√3)) (max (L34.polyBound (L34.pol Z.left)) (L34.polyBound (L34.pol Z.right)))
theorem K₂_one : 1 ≤ K₂ Z := le_max_of_le_left (le_max_left _ _)

theorem K₂_bounds (k : ℕ) :
    (∀ i, ‖(layerData d k).B Z.left i‖ ≤ K₂ Z) ∧
    (∀ i, ‖(layerData d k).B Z.right i‖ ≤ K₂ Z) ∧
    (∀ i, ‖T d k i‖ ≤ K₂ Z) :=
  ⟨fun i => (L34.col_norm d hX h H k (Z.oriL k) (L34.pol Z.left) i).trans
      (le_max_of_le_right (le_max_left _ _)),
   fun i => (L34.col_norm d hX h H k (Z.oriR k) (L34.pol Z.right) i).trans
      (le_max_of_le_right (le_max_right _ _)),
   fun i => (T_bound d hX k i).trans (le_max_of_le_left (le_max_right _ _))⟩

/-- L35 已将 K₁ 取得至少为 1，谱网使用同一参数。 -/
theorem max_K₁ : max 1 Z.K₁ = Z.K₁ := max_eq_right (L35.setup_K_one Z)

def eta (c : ℝ) (N m : ℕ) := c / (8 * N * (m : ℝ))
def gramFloor (lam c : ℝ) (N : ℕ) := lam^2 * c / (8 * (N : ℝ))

theorem eta_bound (c : ℝ) (N m : ℕ) (hm : 0 < m) :
    (m : ℝ) * eta c N m ≤ c / (8 * (N : ℝ)) := by
  have h : (m : ℝ) ≠ 0 := by positivity
  unfold eta
  rw [← div_div, mul_div_cancel₀ _ h]

/-- L38 给出闭界。再在零的右邻域内取值，以保留严格的扰动余量。 -/
theorem strict_kappa (n s₀ : ℕ) {K c₀ t : ℝ} (hK : 1 ≤ K) (hc : 0 < c₀)
    (ht : 0 < t) : ∃ κ : ℝ, 0 < κ ∧ L38.bErr n K κ < 1 / 2 ∧
      √(25 * (s₀ : ℝ)) * L38.bErr n K κ / √c₀ < 1 / 2 ∧
      4 * √(25 * (s₀ : ℝ)) * K * κ / √c₀ ≤ t := by
  obtain ⟨a,ha,hb⟩ := L38.kappa_threshold n s₀ hK hc ht
  have h₁ : Continuous (L38.bErr n K) := by unfold L38.bErr; fun_prop
  have h₂ : Continuous (fun x => √(25 * (s₀ : ℝ)) * L38.bErr n K x / √c₀) := by fun_prop
  have hz : L38.bErr n K 0 = 0 := by simp [L38.bErr]
  have ev : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < a ∧ L38.bErr n K x < 1/2 ∧
      √(25 * (s₀ : ℝ)) * L38.bErr n K x / √c₀ < 1 / 2 := by
    have e₁ : ∀ᶠ x in 𝓝 (0:ℝ), L38.bErr n K x < 1/2 :=
      (h₁.tendsto 0).eventually (gt_mem_nhds (by rw [hz]; norm_num))
    have e₂ : ∀ᶠ x in 𝓝 (0:ℝ), √(25 * (s₀ : ℝ)) * L38.bErr n K x / √c₀ < 1/2 :=
      (h₂.tendsto 0).eventually (gt_mem_nhds (by rw [hz]; norm_num))
    have ea : ∀ᶠ x in 𝓝 (0:ℝ), x < a := gt_mem_nhds ha
    exact Eventually.and self_mem_nhdsWithin
      ((ea.and (e₁.and e₂)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨x,hx,hxa,h₃,h₄⟩ := ev.exists
  exact ⟨x,hx,h₃,h₄,(hb x hx.le hxa.le).2⟩


/-- 所有字段均在规定行迹和具体层号之前构造。 -/
structure FixedConstants (Z : L34.SamplingSetup hX h H d O tol) where
  aux : Auxiliary Z
  m_pos : 0 < m L
  m_le : m L ≤ n
  lam : ℝ
  lam_pos : 0 < lam
  lam_le : lam ≤ U40.tolZc Z.left.data
  net : L35.ScalarNet (m L) Z.c Z.K₁
  rho_pos : 0 < L35.ρ (m L) Z.c Z.K₁
  eta_pos : 0 < eta Z.c net.N (m L)
  eta_le : (m L : ℝ) * eta Z.c net.N (m L) ≤ Z.c / (8 * net.N)
  bound_pos : 0 < L36.rBound (m L) n Z.c Z.K₁ net.N (eta Z.c net.N (m L))
  gram_pos : 0 < gramFloor lam Z.c net.N
  κ : ℝ
  κ_pos : 0 < κ
  error : L38.bErr n (K₂ Z) κ < 1/2
  perturb : √(25 * (L07.s₀ L : ℝ)) * L38.bErr n (K₂ Z) κ / √(gramFloor lam Z.c net.N) < 1/2
  particular : 4 * √(25 * (L07.s₀ L : ℝ)) * K₂ Z * κ / √(gramFloor lam Z.c net.N) ≤
    U40.tolZc Z.right.data
  left : Solver.{v} Z.left κ aux.δL
  right : Solver.{v} Z.right κ aux.δR

theorem fix_constants : Nonempty (FixedConstants Z) := by
  obtain ⟨A⟩ := auxiliary_exists Z
  have hm : 0 < m L := Nat.mul_pos (by decide) (s_pos Z)
  let lam := U40.tolZc Z.left.data / 2
  have hl : 0 < lam := half_pos (U40.tolZc_pos _)
  obtain ⟨net⟩ := L35.scalarNet_exists hm Z.c_pos (L35.setup_K_one Z)
  have hr := L35.ρ_pos hm Z.c_pos (L35.setup_K_one Z)
  have hn := net.N_pos
  have hc := Z.c_pos
  have he : 0 < eta Z.c net.N (m L) := by unfold eta; positivity
  have hb := L36.rBound_pos n net.N (eta Z.c net.N (m L)) hr
  have hg : 0 < gramFloor lam Z.c net.N := by unfold gramFloor; positivity
  obtain ⟨κ,hκ,err,pert,part⟩ := strict_kappa n (L07.s₀ L) (K₂_one Z) hg
    (U40.tolZc_pos Z.right.data)
  obtain ⟨l⟩ := solver_exists.{v} Z.left Z.outer.left.valid.good hκ A.δL_pos
  obtain ⟨b⟩ := solver_exists.{v} Z.right Z.outer.right.valid.good hκ A.δR_pos
  exact ⟨⟨A,hm,Z.ref.A.budget.2,lam,hl,(half_lt_self (U40.tolZc_pos _)).le,net,hr,
    he,eta_bound _ _ _ hm,hb,hg,κ,hκ,err,pert,part,l,b⟩⟩

variable {Z} (C : FixedConstants Z)
namespace FixedConstants
abbrev aStar := min Z.aStar (min C.aux.left.a C.aux.right.a)
abbrev c_H := min C.left.c_h C.right.c_h
abbrev N := C.net.N
abbrev η := eta Z.c C.N (m L)
abbrev c₀ := gramFloor C.lam Z.c C.N
abbrev J := L36.J₀ Z.K₁ C.η
abbrev bound := L36.rBound (m L) n Z.c Z.K₁ C.N C.η

theorem a_pos : 0 < C.aStar :=
  lt_min Z.a_pos (lt_min C.aux.left.positive C.aux.right.positive)
theorem H_pos : 0 < C.c_H := lt_min C.left.h_pos C.right.h_pos
theorem J_pos : 0 < C.J := L36.J₀_pos _ _

theorem zc_small {R S T e P : M} {D : L38.CrossData n (L07.s₀ L) R S T e}
    (part : L38.SmallParticular D P (K₂ Z) C.κ C.c₀) :
    ‖part.z_c‖ ≤ U40.tolZc Z.right.data := part.bound.trans C.particular
end FixedConstants

/-! ### 第九步。先在零点右邻域内同时满足严格预算。 -/

def leftCost (m : ℕ) : ℝ := 4 * (n : ℝ) + (m : ℝ)^2 + 1
def rightCost (s₀ : ℕ) : ℝ := 4 * (n : ℝ) + 2 * n * (25 * (s₀ : ℝ)) + 1

structure RowBudget (C : FixedConstants Z) (δ_used δ_small r : ℝ) : Prop where
  pos : 0 < r
  column : 2*r ≤ C.bound
  loss : L36.loss (m L) n C.N * (2*r) < L35.ρ (m L) Z.c Z.K₁ / 2
  split : (2*r) * (C.J : ℝ) ^ (2 * m L * m L) < L35.ρ (m L) Z.c Z.K₁ / 2
  left : leftCost (m L) * (2*r) < 2*C.aStar
  right : rightCost (L07.s₀ L) * (2*r) < 2*C.aStar
  aux : 2241*r < C.aStar
  used : 170*r < δ_used
  small : 11*r < δ_small
  room : r < C.aStar

variable {δ_rk δ_used δ_small r : ℝ}

private theorem tiny (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), x*t < y :=
  ((continuous_const.mul continuous_id).continuousWithinAt :
    ContinuousWithinAt (fun t : ℝ => x*t) (Set.Ioi 0) 0).eventually
    (gt_mem_nhds (by simpa using hy))

theorem choose_trace (hu : 0 < δ_used) (hs : 0 < δ_small) :
    ∃ r, RowBudget C δ_used δ_small r := by
  have ha := C.a_pos
  have hr := half_pos C.rho_pos
  have ev : ∀ᶠ r in 𝓝[>] (0:ℝ), RowBudget C δ_used δ_small r := by
    filter_upwards [self_mem_nhdsWithin, tiny 2 C.bound_pos,
      tiny (L36.loss (m L) n C.N * 2) hr, tiny ((C.J : ℝ)^(2*m L*m L) * 2) hr,
      tiny (leftCost (m L) * 2) (show 0 < 2*C.aStar by positivity),
      tiny (rightCost (L07.s₀ L) * 2) (show 0 < 2*C.aStar by positivity),
      tiny 2241 ha, tiny 170 hu, tiny 11 hs] with t ht hb hl hj h₁ h₂ hw h₃ h₄
    refine ⟨ht,hb.le,?_,?_,?_,?_,hw,h₃,h₄,?_⟩
    · rwa [← mul_assoc]
    · rw [mul_comm, ← mul_assoc]; exact hj
    · rwa [← mul_assoc]
    · rwa [← mul_assoc]
    · change 0 < t at ht
      linarith only [ht,hw]
  exact ev.exists

namespace RowBudget
variable {C} (B : RowBudget C δ_used δ_small r)
include B
theorem half_pos : 0 < 2*r := mul_pos (by norm_num) B.pos
theorem aux_half : 2241*(2*r) < 2*C.aStar := (L41.window_mass_iff rfl).mp B.aux
theorem used_half : 170*(2*r) < 2*δ_used := by linarith only [B.used]
theorem small_half : 11*(2*r) < 2*δ_small := by linarith only [B.small]
theorem right_cast : (4 * (n : ℝ) + 2*n*(m L : ℝ) + 1) * (2*r) < 2*C.aStar := by
  simpa only [rightCost,m,Nat.cast_mul,Nat.cast_ofNat] using B.right
end RowBudget


/-! ### 第十步。各侧的实际行和辅助投影，以及仅在同向格成立的秩界。 -/

structure Side (d : Layers L W) (b : L34.Plan) (k : ℕ) (a r c_H : ℝ) : Prop where
  rows : U35.Rows F (Y d k) (∑ i, (layerData d k).Qj i)
    ((layerData d k).R b) ((layerData d k).L b) (U35.width k) (6*(d.m k).sumRank)
  rich : L34.Rich d b a k
  norm : ‖U35.H ((layerData d k).R b) (Y d k)‖ < c_H
  rank : F.rk (U35.H ((layerData d k).R b) (Y d k)) < r
  room : r ≤ min (F.tr ((layerData d k).R b)) (F.tr ((layerData d k).L b))
  mass : ∀ i, 2*a < 2*F.tr ((layerData d k).Rwin b (b.outer i))

theorem side_of_good {k : ℕ} {b : L34.Plan} {a c_H : ℝ}
    (layer : L12.Conclusion (d.m k)) (hw : U35.width k < c_H)
    (hr : 6*(d.m k).sumRank < r) (ha : r < a) (rich : L34.Rich d b a k) :
    Side d b k a r c_H := by
  have dec := layer.rows (b.ori k)
  have rows := dec.rows
  rw [← dec.corner] at rows
  have room := (ha.trans (rich.2 0)).le.trans
    (F.piece_trace (rich.1.window 0).pieceR rows.projR)
  exact ⟨rows,rich,rows.norm.trans_lt hw,dec.rankH.trans_lt hr,
    le_min room (room.trans_eq rows.equal),fun i => mul_lt_mul_of_pos_left (rich.2 i) (by norm_num)⟩

variable (Z)
abbrev same (k : ℕ) := L12.sameCells (Z.oriL k) (Z.oriR k)
def L_same (k : ℕ) := L12.Lwin ((d.m k).graph (Z.oriL k)) (same Z k)
def R_same (k : ℕ) := ((d.m k).graph (Z.oriR k)).Rwin (same Z k)
abbrev diffProjection (k : ℕ) := (layerData d k).diffProjection Z.left Z.right

structure SameRows (Z : L34.SamplingSetup hX h H d O tol) (k : ℕ) (δ_rk : ℝ) : Prop where
  left : Piece (L_same Z k) ((layerData d k).L Z.left)
  right : Piece (R_same Z k) ((layerData d k).R Z.right)
  rank : F.rk (R_same Z k * d.G k * L_same Z k) < δ_rk
  diff : F.tr (diffProjection Z k) < 1/100
  eqL : F.tr ((layerData d k).L Z.left - L_same Z k) = F.tr (diffProjection Z k) / 2
  eqR : F.tr ((layerData d k).R Z.right - R_same Z k) = F.tr (diffProjection Z k) / 2
  lossL : F.tr ((layerData d k).L Z.left - L_same Z k) < 1/200
  lossR : F.tr ((layerData d k).R Z.right - R_same Z k) < 1/200

theorem same_rows {k : ℕ} (layer : L12.Conclusion (d.m k))
    (hr : 2*(d.m k).sumRank < δ_rk) (hd : F.tr (diffProjection Z k) < 1/100) :
    SameRows Z k δ_rk := by
  let l := Z.oriL k
  let b := Z.oriR k
  have bl := (layer.rows l).assembly.block
  have br := (layer.rows b).assembly.block
  obtain ⟨pr,pl,rk⟩ := layer.same l b
  have el : F.tr ((layerData d k).L Z.left - L_same Z k) = F.tr (diffProjection Z k)/2 := by
    refine L43.orientation_loss F l b ((d.m k).graph l).Lj (q d k) (fun i => ?_)
    have e := congrArg F.tr (bl.split i)
    rw [map_add] at e
    change F.tr (((d.m k).graph l).Lj i) = F.tr (U35.Qj F X p u cols k W (d.sel.v k) i) / 2
    linarith only [e,bl.half i]
  have er : F.tr ((layerData d k).R Z.right - R_same Z k) = F.tr (diffProjection Z k)/2 :=
    L43.orientation_loss F l b ((d.m k).graph b).Rj (q d k) br.half
  have loss : F.tr (diffProjection Z k)/2 < 1/200 := by linarith only [hd]
  refine ⟨pl,pr,?_,hd,el,er,el.trans_lt loss,er.trans_lt loss⟩
  rw [(d.chart k).root.sqrt]
  exact rk.trans_lt hr

variable {Z}

theorem AuxWindows.mono {b : L34.Plan} {I : Fin 6 → Set ℝ} {ε a a' : ℝ} {k : ℕ}
    (w : AuxWindows d b I ε a k) (h : a' ≤ a) : AuxWindows d b I ε a' k :=
  ⟨w.window,w.disjoint,w.reducing,w.narrow,fun i => h.trans_lt (w.mass i)⟩

structure AtLayer (C : FixedConstants Z) (δ_rk r : ℝ) (k : ℕ) : Prop where
  layer : L12.Conclusion (d.m k)
  main : (layerData d k).OnLayer F Z.left Z.right Z.aStar Z.c Z.K₁
  spectral : L35.SpectralNet F ((layerData d k).R Z.left) ((layerData d k).R Z.right)
    (L35.flatten ((layerData d k).rectangles Z.left Z.right)) Z.c Z.K₁ C.net
  width : U35.width k < C.c_H
  sumH : 6*(d.m k).sumRank < r
  sumG : 2*(d.m k).sumRank < δ_rk
  left : Side d Z.left k C.aStar r C.c_H
  right : Side d Z.right k C.aStar r C.c_H
  auxL : AuxWindows d Z.left C.aux.left.I C.aux.εL C.aStar k
  auxR : AuxWindows d Z.right C.aux.right.I C.aux.εR C.aStar k
  sameRows : SameRows Z k δ_rk

theorem eventually_layer (hr : 0 < r) (ha : r < C.aStar) (hk : 0 < δ_rk) :
    ∀ᶠ i in atTop, AtLayer C δ_rk r (O.φ i) := by
  have tail := O.strictMono.tendsto_atTop
  have ht := (L11.sumRank_tendsto d.m).comp tail
  have t₁ : ∀ᶠ i in atTop, 6*(d.m (O.φ i)).sumRank < r :=
    (ht.const_mul 6).eventually (gt_mem_nhds (by simpa using hr))
  have t₂ : ∀ᶠ i in atTop, 2*(d.m (O.φ i)).sumRank < δ_rk :=
    (ht.const_mul 2).eventually (gt_mem_nhds (by simpa using hk))
  filter_upwards [Z.eventually_good, L35.of_samplingSetup Z (s_pos Z) C.net,
    tail.eventually C.aux.left.ready, tail.eventually C.aux.right.ready,
    (U35.width_zero.comp tail).eventually (gt_mem_nhds C.H_pos), t₁, t₂]
    with i good spec wl wr hw h₁ h₂
  let k := O.φ i
  have layer := L12.result hX h (d.sel.sign k) (d.sel.exact k) H.zero_mem (d.m k)
  obtain ⟨main,ml,mr,hd⟩ := good
  have rl : L34.Rich d Z.left Z.aStar k := ⟨main.leftWindows,ml⟩
  have rr : L34.Rich d Z.right Z.aStar k := ⟨main.rightWindows,mr⟩
  have le : C.aStar ≤ Z.aStar := min_le_left _ _
  exact ⟨layer,main,spec,hw,h₁,h₂,side_of_good layer hw h₁ ha (rl.mono le),
    side_of_good layer hw h₁ ha (rr.mono le),
    wl.mono ((min_le_right _ _).trans (min_le_left _ _)),
    wr.mono ((min_le_right _ _).trans (min_le_right _ _)),same_rows Z layer h₂ hd⟩


/-- 只有这里引入子列下标。k 由 n₀ 定义，不能独立更换。 -/
structure SelectedLayer (Z : L34.SamplingSetup hX h H d O tol) (δ_rk δ_used δ_small : ℝ) where
  constants : FixedConstants Z
  r : ℝ
  budget : RowBudget constants δ_used δ_small r
  n₀ : ℕ
  actual : AtLayer constants δ_rk r (O.φ n₀)

namespace SelectedLayer
variable (S : SelectedLayer Z δ_rk δ_used δ_small)
abbrev k := O.φ S.n₀
abbrev r_h := 2*S.r
abbrev W_auxL := auxWin d Z.left S.constants.aux.left.I S.k
abbrev W_auxR := auxWin d Z.right S.constants.aux.right.I S.k

theorem auxL_mass (i : Fin 6) : 2241*S.r < F.tr (S.W_auxL i) :=
  S.budget.aux.trans (S.actual.auxL.mass i)
theorem auxR_mass (i : Fin 6) : 2241*S.r < F.tr (S.W_auxR i) :=
  S.budget.aux.trans (S.actual.auxR.mass i)

theorem left_mass (i : L34.Node) :
    (4 * (n : ℝ) + (m L : ℝ)^2 + 1) * S.r_h ≤
      2 * F.tr ((layerData d S.k).Rwin Z.left (Z.left.outer i)) :=
  (S.budget.left.trans (S.actual.left.mass i)).le
theorem right_mass (i : L34.Node) :
    (4 * (n : ℝ) + 2*n*(25 * (L07.s₀ L : ℝ)) + 1) * S.r_h ≤
      2 * F.tr ((layerData d S.k).Rwin Z.right (Z.right.outer i)) :=
  (S.budget.right.trans (S.actual.right.mass i)).le

theorem widthL : U35.width S.k < S.constants.left.c_h :=
  S.actual.width.trans_le (min_le_left _ _)
theorem widthR : U35.width S.k < S.constants.right.c_h :=
  S.actual.width.trans_le (min_le_right _ _)

theorem half_trace {e : M} (he : F.tr e = S.r) : L13.σ F e = S.r_h :=
  congrArg (fun x : ℝ => 2*x) he

theorem K_bounds :
    (∀ i, ‖(layerData d S.k).B Z.left i‖ ≤ K₂ Z) ∧
    (∀ i, ‖(layerData d S.k).B Z.right i‖ ≤ K₂ Z) ∧
    (∀ i, ‖T d S.k i‖ ≤ K₂ Z) := K₂_bounds Z S.k

theorem standard_half (A : SelectedLayer Z (1/200) (1/200) (1/2000)) :
    170*A.r_h < 1/100 ∧ 11*A.r_h < 1/1000 := by
  unfold r_h
  constructor <;> linarith only [A.budget.used,A.budget.small]

end SelectedLayer

/-- 参数版。从任一已经固定的取样方案开始，三项预算独立给定。 -/
theorem of_setup (Z : L34.SamplingSetup hX h H d O tol)
    (hk : 0 < δ_rk) (hu : 0 < δ_used) (hs : 0 < δ_small) :
    Nonempty (SelectedLayer Z δ_rk δ_used δ_small) := by
  obtain ⟨C⟩ := fix_constants Z
  obtain ⟨r,B⟩ := choose_trace C hu hs
  obtain ⟨i,hi⟩ := (eventually_layer C B.pos B.room hk).exists
  exact ⟨⟨C,r,B,i,hi⟩⟩

/-- 标准五等块版。逐层镜像与识别都沿给定的 sel，主窗的初始半径上限取 1。 -/
theorem result (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (H : L07.ExceptionalData L W) (sel : L09.JointSelection L W) (hs₀ : 0 < L07.s₀ L) :
    ∃ d : Layers L W, d.sel = sel ∧ ∃ (O : OrientationLimits d)
      (Z : L34.SamplingSetup hX h H d O 1),
      Nonempty (SelectedLayer Z (1/200) (1/200) (1/2000)) := by
  have ordinary := ((L10.result hX h H sel).resolve_left
    (fun hz => hs₀.ne' hz.1)).2
  have charts (k : ℕ) : ∃ w G, U12.MirrorChart F X (U11.half F p u cols (sel.v k))
      (U11.J F p u cols (sel.v k)) w G := by
    obtain ⟨w,G,_,_,chart,_⟩ := ordinary.layer k
    exact ⟨w,G,chart⟩
  choose w G chart using charts
  obtain ⟨ms,_,_⟩ := L11.result hX h H.zero_mem sel
  let d : Layers L W := ⟨sel,w,G,chart,ms⟩
  let O : OrientationLimits d := L31.result hX h H sel chart ms
  obtain ⟨Z⟩ := L34.result hX h H d O hs₀ 1 zero_lt_one
  exact ⟨d,rfl,O,Z,of_setup Z (by norm_num) (by norm_num) (by norm_num)⟩

end
end Compression.Work.L40
