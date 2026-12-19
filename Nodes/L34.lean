import Approved
import Nodes.L33
import Nodes.L16

/-! L34, §§8.9–8.12. All window masses use the ambient trace, and the
normalized trace on the half corner is written explicitly as twice that trace. -/
open Compression Compression.Book Compression.Library Filter
open scoped Topology Matrix ComplexOrder
namespace Compression.Work.L34
noncomputable section
open L06 L31 L32 L33 L30
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
local notation "I" => Set.Icc (0 : ℝ) 1

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : JointLimit F X p u cols} {W : Finset ℝ} {d : Layers L W}
  {O : OrientationLimits d}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
  (H : L07.ExceptionalData L W)


abbrev Node := Fin (2*n_ref)
abbrev Plan := SidePlan n_ref
abbrev Polys := Fin 5 → Polynomial ℝ
def pol (b : Plan) := framePolys b.model b.frame

/-! Step 0. Leave room for a strict, uniform estimate before choosing weights. -/
structure Budget (R : ReferenceModel O) where
  V : ℝ
  one : 1 ≤ V
  left : ∀ t j, |R.grid.φL j (R.A.x t)| ≤ V
  right : ∀ t i, |R.grid.φR i (R.A.y t)| ≤ V
  δ : ℝ
  pos : 0 < δ
  small : δ < 1
  slack : √((R.A.N_tot : ℝ) * Fintype.card (TripleIdx (L07.s₀ L))) *
    (2*V+1)*δ < R.b/8

theorem budget_exists (R : ReferenceModel O) : Nonempty (Budget R) := by
  have hl : ∀ᶠ v : ℝ in atTop, ∀ t j, |R.grid.φL j (R.A.x t)| ≤ v :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  have hr : ∀ᶠ v : ℝ in atTop, ∀ t i, |R.grid.φR i (R.A.y t)| ≤ v :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨v,hv,l,r⟩ := ((eventually_ge_atTop 1).and (hl.and hr)).exists
  let C := √((R.A.N_tot : ℝ) * Fintype.card (TripleIdx (L07.s₀ L))) * (2*v+1)
  have e : ∀ᶠ x in 𝓝[>] (0:ℝ), C*x < R.b/8 :=
    ((continuous_const.mul continuous_id).continuousWithinAt.tendsto).eventually
      (gt_mem_nhds (show C * (0:ℝ) < R.b/8 by rw [mul_zero]; exact div_pos R.b_pos (by norm_num)))
  obtain ⟨x,hx,h1,hb⟩ := (eventually_mem_nhdsWithin.and
    ((show ∀ᶠ x in 𝓝[>] (0:ℝ), x < 1 from
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)).and e)).exists
  exact ⟨⟨v,hv,l,r,x,hx,h1,hb⟩⟩

/-! Step 1. The two perturbations are performed on a finite set of evaluations. -/
section Perturb
abbrev MatN (n : ℕ) := Matrix (Fin n) (Fin n) ℝ
abbrev TopN (n : ℕ) := Matrix (Fin n) (Fin 4) ℝ
abbrev BottomN (n : ℕ) := Fin n → ℝ
variable {n : ℕ}

def value (i : Fin 5) (x : ℝ) (C D : MatN n) (V : TopN n) (g : BottomN n) : ℝ :=
  phi (fun j => if hj : j.val < 4 then coeffPoly (C *ᵥ fun r => V r ⟨j.val,hj⟩)
    else coeffPoly (D *ᵥ g)) i x

theorem value_cont (i : Fin 5) (x : ℝ) :
    Continuous fun z : (MatN n × MatN n) × TopN n × BottomN n =>
      value i x z.1.1 z.1.2 z.2.1 z.2.2 := by
  unfold value phi
  dsimp only
  split <;> split <;> simp only [coeffPoly_eval, Matrix.mulVec, dotProduct] <;> fun_prop

variable (S : Side L W) (V : Sparse)
def tailModel (t : U39.Time) := U39.pertModel S.data weight_tail (U39.equalTail S.data) t

structure Actual (δ : ℝ) where
  data : U37.MomentData n_ref
  nodes : data.d = S.node
  tail : ∃ t : U39.Time, 0 < t.val ∧ data = U39.aPert S.data weight_tail (U39.equalTail S.data) t
  positive : U37.IsAllPos data.w
  model : U37.ScalarModel data
  frame : L14.RealFrame (L14.DiagModel.ofScalarModel model)
  good : L14.FrameGood frame
  near : ∀ r i, |phi (framePolys model frame) i (S.node r) -
    phi (S.polys V) i (S.node r)| < δ/2

theorem positive_time {P : U39.Time → Prop} (hp : ∀ᶠ t in 𝓝 U39.origin, P t) :
    ∃ t : U39.Time, 0 < t.val ∧ P t := by
  obtain ⟨r,hr,hp⟩ := Metric.mem_nhds_iff.mp hp
  obtain ⟨x,hx,hx'⟩ := exists_between (lt_min hr zero_lt_one)
  refine ⟨⟨x,hx.le,(lt_min_iff.mp hx').2⟩,hx,hp ?_⟩
  change dist x (0:ℝ) < r
  rw [Real.dist_eq, sub_zero, abs_of_pos hx]
  exact (lt_min_iff.mp hx').1



theorem perturb_finite {a : U37.MomentData n} {f : U39.Time → U37.MomentData n}
    {q₀ : U37.ScalarModel a} {m : ∀ t, U37.ScalarModel (f t)}
    (lim : U39.ModelLimits m U39.origin q₀) (hn : 8 ≤ n)
    (fr : L14.RealFrame (L14.DiagModel.ofScalarModel q₀)) (x : Fin (2*n) → ℝ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : U39.Time, 0 < t.val ∧ ∃ fr' : L14.RealFrame (L14.DiagModel.ofScalarModel (m t)),
      L14.FrameGood fr' ∧ ∀ r i, |phi (framePolys (m t) fr') i (x r) -
        phi (framePolys q₀ fr) i (x r)| < δ/2 := by
  let z := (fr.V,fr.g')
  let E (r : Fin (2*n)) (i : Fin 5) (w : TopN n × BottomN n) :=
    value i (x r) q₀.C_R q₀.C_L w.1 w.2
  have he : ∀ᶠ w in 𝓝 z, ∀ r i, |E r i w - E r i z| < δ/4 := by
    refine eventually_all.mpr fun r => eventually_all.mpr fun i => ?_
    have hc : Continuous (E r i) := (value_cont (n := n) i (x r)).comp
      (f := fun w : TopN n × BottomN n => ((q₀.C_R,q₀.C_L),w))
      (continuous_const.prodMk continuous_id)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hc.tendsto z) (δ/4) (by positivity)
  have heps : ∀ k : ℕ, 0 < 1/((k:ℝ)+1) := fun _ => by positivity
  choose frs hgs hvs hws using fun k => L16.exists_near_of_scalarModel hn q₀ fr _ (heps k)
  have conv {y : ℝ} {g : ℕ → ℝ} (hg : ∀ k, |g k - y| < 1/((k:ℝ)+1)) :
      Tendsto g atTop (𝓝 y) := by
    refine Metric.tendsto_nhds.mpr fun r hr => ?_
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hr)] with k hk
    rw [Real.dist_eq]
    exact (hg k).trans hk
  have cv : Tendsto (fun k => (frs k).V) atTop (𝓝 fr.V) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => conv fun k => hvs k i j
  have cw : Tendsto (fun k => (frs k).g') atTop (𝓝 fr.g') :=
    tendsto_pi_nhds.mpr fun i => conv fun k => hws k i
  obtain ⟨k,first⟩ := ((cv.prodMk_nhds cw).eventually he).exists
  let fr₁ := frs k
  have hg := hgs k
  obtain ⟨hm,hex⟩ := L16.of_modelLimits lim fr₁ hg
  let w (t : U39.Time) := L16.moved fr₁ (L14.DiagModel.ofScalarModel (m t))
  have next : ∀ᶠ t in 𝓝 U39.origin, ∀ r i,
      |value i (x r) (m t).C_R (m t).C_L fr₁.V (w t) -
        E r i (fr₁.V,fr₁.g')| < δ/4 := by
    refine eventually_all.mpr fun r => eventually_all.mpr fun i => ?_
    have ht := ((value_cont (n := n) i (x r)).tendsto _).comp
      ((lim.coeffR.prodMk_nhds lim.coeffL).prodMk_nhds
        ((tendsto_const_nhds (x := fr₁.V)).prodMk_nhds hm))
    simpa only [Real.dist_eq,Function.comp_apply] using
      Metric.tendsto_nhds.mp ht (δ/4) (by positivity)
  obtain ⟨t,ht,⟨fr₂,hv₂,hw₂,hg₂⟩,he₂⟩ := positive_time (hex.and next)
  refine ⟨t,ht,fr₂,hg₂,fun r i => ?_⟩
  change |value i (x r) (m t).C_R (m t).C_L fr₂.V fr₂.g' -
    E r i z| < δ/2
  rw [hv₂,hw₂]
  exact (abs_sub_le _ (E r i (fr₁.V,fr₁.g')) _).trans_lt
    ((add_lt_add (he₂ r i) (first r i)).trans_le (by linarith))

theorem actual_exists {δ : ℝ} (hδ : 0 < δ) : Nonempty (Actual S V δ) := by
  obtain ⟨t,ht,fr,hg,hn⟩ := perturb_finite (Side.perturb.{_,0} S).limits (by decide) (S.frame V) S.node hδ
  exact ⟨⟨_,rfl,⟨t,ht,rfl⟩,(Side.perturb.{_,0} S).positive t ht,tailModel S t,fr,hg,hn⟩⟩

end Perturb

/-! Step 2. The extra bound at width zero allows (4.5) to be applied on
the entire outer window. Its width error then tends to zero before normalization. -/
def polyLoss (P : Polynomial ℝ) (x ρ w : ℝ) :=
  (2*w+w^2+2*ρ)*L12.weight P + (2*w+ρ)*|P.eval (x^2)|

def onSlots {A : Allocation O} (sign : Node → Bool) (r : Node) : Bool := by
  classical
  exact if r ∈ Set.range A.slot then sign r else true

def plan {S : Side L W} {V : Sparse} {δ : ℝ} (a : Actual S V δ)
    (sign : Node → Bool) (ρ : ℝ) : Plan :=
  ⟨a.data,a.model,a.frame,ρ,fun r => Metric.ball (a.data.d r) ρ,
    fun r => Metric.ball (a.data.d r) (ρ/2),sign⟩

structure Ready (L : JointLimit F X p u cols) (W : Finset ℝ) (b : Plan) (δ : ℝ) : Prop where
  valid : b.Valid L.ν W
  outer : ∀ r, b.outer r = Metric.ball (b.data.d r) b.η
  apart : Pairwise fun i j => Disjoint (Metric.closedBall (b.data.d i) b.η)
    (Metric.closedBall (b.data.d j) b.η)
  inside : ∀ r, Metric.closedBall (b.data.d r) b.η ⊆ Set.Ioo 0 1
  gap : ∀ r x, x ∈ Metric.closedBall (b.data.d r) b.η → ∀ y ∈ W, b.η ≤ |x-y|
  osc : ∀ r j x y, x ∈ Metric.closedBall (b.data.d r) b.η →
    y ∈ Metric.closedBall (b.data.d r) b.η → |phi (pol b) j x - phi (pol b) j y| < δ/2
  loss : ∀ r j, polyLoss (pol b j) (b.data.d r) b.η 0 < δ/2

theorem small_radius {α : Type*} [Finite α] (x : α → ℝ) (P : α → ℝ → Prop)
    (hP : ∀ i, ∀ᶠ u in 𝓝 (x i), P i u) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ i, ∀ u ∈ Metric.closedBall (x i) (2*ρ), P i u := by
  refine eventually_all.mpr fun i => ?_
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hP i)
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hr))] with ρ hρ u hu
  exact sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hu).trans_lt
    (by change ρ < r/2 at hρ; linarith)))

theorem ready_small {S : Side L W} {V : Sparse} {δ : ℝ} (hδ : 0 < δ)
    (a : Actual S V δ) (sign : Node → Bool) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Ready L W (plan a sign ρ) δ := by
  have hi₀ : U35.Interior L.ν W a.data.d := a.nodes.symm ▸ S.interior
  obtain ⟨D,hD⟩ := U35.fixed_windows a.data.inj hi₀ zero_lt_one
  let P := framePolys a.model a.frame
  have ho := small_radius a.data.d (fun r u => u ∈ D r ∧ ∀ j,
    |phi P j u - phi P j (a.data.d r)| < δ/4) (by
      intro r
      refine Filter.Eventually.and ((hD.opened r).mem_nhds (hD.center r))
        (eventually_all.mpr fun j => ?_)
      have hc : Continuous (phi P j) := by
        unfold phi
        by_cases he : j = Fin.last 4 <;> simp only [he,↓reduceIte] <;> fun_prop
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (hc.tendsto (a.data.d r))
        (δ/4) (by positivity))
  have hl : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ∀ r j, polyLoss (P j) (a.data.d r) ρ 0 < δ/2 := by
    refine eventually_all.mpr fun r => eventually_all.mpr fun j => ?_
    have hc : Continuous fun ρ => polyLoss (P j) (a.data.d r) ρ 0 := by unfold polyLoss; fun_prop
    exact (hc.continuousWithinAt.tendsto).eventually (gt_mem_nhds (by
      simp [polyLoss,hδ]))
  have ht : ∀ᶠ ρ in 𝓝[>] (0:ℝ), U40.windowError n_ref (2*ρ) <
      U40.tolEps a.data := by
    have hc : Continuous fun ρ : ℝ => U40.windowError n_ref (2*ρ) := by
      unfold U40.windowError; fun_prop
    exact hc.continuousWithinAt.tendsto.eventually (gt_mem_nhds (by
      simp only [U40.windowError,mul_zero]; exact U40.tolEps_pos _))
  filter_upwards [self_mem_nhdsWithin,ho,hl,ht] with ρ hp hρ hL hT
  change 0 < ρ at hp
  have sub (r) : Metric.closedBall (a.data.d r) ρ ⊆ Metric.closedBall (a.data.d r) (2*ρ) :=
    Metric.closedBall_subset_closedBall (by linarith)
  have hd (r) : Metric.closedBall (a.data.d r) ρ ⊆ D r := fun u hu => (hρ r u (sub r hu)).1
  have hi (r) := (hd r).trans (subset_closure.trans (hD.avoid r))
  have fix (e : ℝ) (he : 0 < e) (le : e ≤ ρ) :
      U35.Fixed W a.data.d ρ (fun r => Metric.ball (a.data.d r) e) := by
    have hb (r) : closure (Metric.ball (a.data.d r) e) ⊆ Metric.closedBall (a.data.d r) ρ :=
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall le)
    exact ⟨fun _ => Metric.isOpen_ball,fun _ => Metric.mem_ball_self he,
      fun r _ hu => ⟨Metric.ball_subset_ball le hu,(hi r (hb r (subset_closure hu))).1⟩,
      fun r => (hb r).trans (hi r),fun i j ne => (hD.disjoint ne).mono
        (subset_closure.trans ((hb i).trans (hd i))) (subset_closure.trans ((hb j).trans (hd j)))⟩
  refine ⟨⟨hi₀,a.positive,a.good,hp,hT,fix ρ hp le_rfl,
    fix _ (half_pos hp) (half_lt_self hp).le,fun _ =>
      Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (half_lt_self hp))⟩,
    fun _ => rfl,fun i j ne => (hD.disjoint ne).mono (hd i) (hd j),
    fun r _ hu => (hi r hu).1,?_,?_,hL⟩
  · intro r x hx y hy
    change ρ ≤ |x-y|
    by_contra! lt
    have mem : y ∈ Metric.closedBall (a.data.d r) (2*ρ) := by
      rw [Metric.mem_closedBall]
      refine (dist_triangle _ x _).trans ?_
      rw [dist_comm y,Real.dist_eq]
      linarith [show dist x (a.data.d r) ≤ ρ from hx]
    exact (hD.avoid r (subset_closure (hρ r y mem).1)).2 hy
  · intro r j x y hx hy
    exact (abs_sub_le _ (phi P j (a.data.d r)) _).trans_lt
      ((add_lt_add ((hρ r x (sub r hx)).2 j) (by
        rw [abs_sub_comm]; exact (hρ r y (sub r hy)).2 j :
          |phi P j (a.data.d r) - phi P j y| < δ/4)).trans_le (by linarith))

section Mass
variable (d)
include hX h H

theorem assembly (k : ℕ) (o : Fin (2^k) → Bool) :
    U35.Assembly ((d.m k).graph o) :=
  U35.assemble hX h (d.sel.sign k) (d.sel.exact k) H.zero_mem _

theorem trace_step (O : OrientationLimits d) {f : Test} (hf : Window W f) :
    Tendsto (fun n => 2 * F.tr (stepOp d (O.φ n) f)) atTop (𝓝 (L.ν f)) := by
  have eq (k : ℕ) : U30.nuSign F X p u cols (d.sel.v k) f = 2 * F.tr (win d k f) := by
    have hp := (h.atSign (d.sel.sign k)).proj
    have hc := (U35.y_data hX h (d.sel.sign k)).1
    have hr := (F.rs_spec _).least _ hp hc.2
    have fix : F.rs (Y d k) * F.modulus (Y d k) = F.modulus (Y d k) :=
      (F.pol _).absSupport.fix
    have hl : U11.half F p u cols (d.sel.v k) * F.modulus (Y d k) = F.modulus (Y d k) := by
      rw [← fix,← mul_assoc]; exact congrArg (· * F.modulus (Y d k)) hr.left
    have sa : star (F.modulus (Y d k)) = F.modulus (Y d k) := (F.pol _).sa
    have co : InCorner (U11.half F p u cols (d.sel.v k)) (F.modulus (Y d k)) :=
      ⟨hl,by simpa only [star_mul,hp.sa,sa] using congrArg star hl⟩
    obtain ⟨r,hr',hz⟩ := hf.avoids
    have zero := hz 0 ⟨le_rfl,zero_le_one⟩ ⟨0,H.zero_mem,by simpa using hr'⟩
    rw [U30.nuSign_corner hX h (d.sel.sign k) hf.cont,win,window,
      F.fc_corner_zero hp co sa (U30.valid_extend _ hf.cont) (by simp [U30.extend,zero])]
    rfl
  have ht : Tendsto (fun n => 2 * F.tr (win d (O.φ n) f)) atTop (𝓝 (L.ν f)) :=
    (O.nu_tendsto hf.cont).congr' (Eventually.of_forall fun n => eq (O.φ n))
  refine ht.congr_dist ?_
  have hm := (step_window d hX h H hf.cont hf.avoids).comp O.strictMono.tendsto_atTop
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_)
    (show Tendsto (fun n => 2 * ‖stepOp d (O.φ n) f - win d (O.φ n) f‖) atTop (𝓝 0)
      by simpa only [Function.comp_def,mul_zero] using hm.const_mul 2)
  rw [Real.dist_eq,← mul_sub,← map_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr
  rw [F.tr_eq_re,norm_sub_rev]
  exact (Complex.abs_re_le_norm _).trans ((F.tau_rank _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (F.rk_le_one _)))

theorem small_window (O : OrientationLimits d) {b : Plan} {δ : ℝ} (hb : Ready L W b δ)
    (r : Node) {φ : Test} (hc : ControlAt (b.data.d r) φ) (hs : L.ν φ < atomLimit)
    (he : ∀ x ∈ b.outer r, φ x = 1) :
    ∀ᶠ n in atTop, 2 * F.tr (∑ i ∈ U35.winCells (O.φ n) (b.outer r), q d (O.φ n) i)
      < 2*atomLimit := by
  classical
  let f : Test := fun x => min (φ x) (max 0 (2 * Metric.infDist x (W : Set ℝ) / b.η - 1))
  have hp := hb.valid.radius
  have hw : Window W f := by
    refine ⟨(by
      have cc : Continuous (fun x => max 0 (2 * Metric.infDist x (W : Set ℝ) / b.η - 1)) := by
        have := Metric.continuous_infDist_pt (W : Set ℝ)
        fun_prop
      exact continuous_min.comp_continuousOn (hc.1.prodMk cc.continuousOn)),fun t ht =>
      ⟨le_min (hc.2.1 t ht).1 (le_max_left _ _),(min_le_left _ _).trans (hc.2.1 t ht).2⟩,
      b.η/2,half_pos hp,?_⟩
    rintro t ht ⟨y,hy,hy'⟩
    have e := Metric.infDist_le_dist_of_mem (x := t) (s := (W : Set ℝ)) (y := y) hy
    rw [Real.dist_eq] at e
    have le : 2 * Metric.infDist t (W : Set ℝ) / b.η - 1 ≤ 0 :=
      sub_nonpos.mpr ((div_le_iff₀ hp).mpr (by linarith))
    unfold f
    rw [max_eq_left le,min_eq_right (hc.2.1 t ht).1]
  have sub := L.state.mono hw.cont hc.1 (fun t _ => min_le_left _ _)
  filter_upwards [(trace_step d hX h H O hw).eventually
    (gt_mem_nhds (sub.trans_lt (hs.trans (by linarith [atomLimit_pos] : atomLimit < 2*atomLimit))))]
    with n hn
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by norm_num : (0:ℝ) ≤ 2)) hn
  let k := O.φ n
  have nn (i) := F.traceFacts.nonneg ((assembly d hX h H k (fun _ => true)).block.proj i)
  rw [stepOp,map_sum,map_sum]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (U35.winCells k (b.outer r))) (fun i _ _ => ?_))
  · apply Finset.sum_le_sum
    intro i hi
    have mem := U35.mem_win.mp hi
    have lo : b.η ≤ Metric.infDist (U35.cellLabel k i) (W : Set ℝ) := by
      refine le_of_not_gt fun lt => ?_
      obtain ⟨y,hy,lt⟩ := (Metric.infDist_lt_iff (show (W : Set ℝ).Nonempty from
        ⟨0,H.zero_mem⟩)).mp lt
      rw [Real.dist_eq] at lt
      exact (not_le_of_gt lt) (hb.gap r _ (Metric.ball_subset_closedBall (by rwa [← hb.outer])) y hy)
    have one : f (U35.cellLabel k i) = 1 := by
      unfold f
      rw [he _ mem,min_eq_left]
      exact le_max_of_le_right (le_sub_iff_add_le.mpr ((le_div_iff₀ hp).mpr (by linarith)))
    rw [one,one_smul]
  · rw [map_smul,smul_eq_mul]
    exact mul_nonneg (hw.nn _ (U35.unit_label (U35.label_mem _ _))) (nn i)

/-- Uniform in all nodes, including the auxiliary half. Both trace conventions
and the smaller open windows of L30 are retained. -/
def Rich (b : Plan) (a : ℝ) (k : ℕ) : Prop :=
  (layerData d k).Windows b F a ∧ ∀ r, a < F.tr ((layerData d k).Rwin b (b.outer r))

theorem mass_lower (O : OrientationLimits d) {b : Plan} (hb : b.Valid L.ν W) :
    ∃ a > 0, ∀ᶠ n in atTop, Rich d b a (O.φ n) := by
  have hs := fun k => And.intro (d.sel.sign k) (d.sel.exact k)
  obtain ⟨a,ha,ho⟩ := U35.fixed_mass hX h hs d.sel.nu_tendsto hb.nodes hb.outerFixed
  obtain ⟨e,he,hi⟩ := U35.fixed_mass hX h hs d.sel.nu_tendsto hb.nodes hb.innerFixed
  let z := min (a/2) e
  have hz : 0 < z := lt_min (half_pos ha) he
  have ht : ∀ᶠ k in atTop, U40.windowError n_ref
      (2 * U35.width k + U35.width k ^ 2 + 2 * b.η) < U40.tolEps b.data := by
    have hc : Continuous fun w : ℝ => U40.windowError n_ref (2*w+w^2+2*b.η) := by
      unfold U40.windowError; fun_prop
    exact ((hc.tendsto 0).comp U35.width_zero).eventually
      (gt_mem_nhds (by simpa using hb.narrow))
  refine ⟨z,hz,O.strictMono.tendsto_atTop.eventually ?_⟩
  filter_upwards [ho,hi,ht] with k h₁ h₂ h₃
  let g := (d.m k).graph (b.ori k)
  have ac := assembly d hX h H k (b.ori k)
  have huse := ac.usable hb.outerFixed (h₁ g)
  have bound (r) : z < F.tr ((layerData d k).Rwin b (b.outer r)) := by
    change z < F.tr (g.R_win (b.outer r))
    exact (min_le_left _ _).trans_lt (by linarith only [h₁ g r])
  refine ⟨⟨fun r => by linarith only [bound r,hz],fun r => (min_le_right _ _).trans_lt (h₂ g r),
    huse.orth,huse.window,?_,h₃.le⟩,bound⟩
  intro r
  refine ac.bound _ (b.data.d r) ⟨(b.data.bounds r).1.le,(b.data.bounds r).2.le⟩
    b.η hb.radius.le fun i hmem => ?_
  rw [← Real.dist_eq]
  exact (Metric.mem_ball.mp (hb.outerFixed.near r (U35.mem_win.mp hmem)).1).le

end Mass

theorem union_bound {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (s : Finset ι) (v : κ → Finset ι)
    (cov : ∀ i ∈ s, ∃ t, i ∈ v t) {e : ℝ} (hv : ∀ t, ∑ i ∈ v t, x i ≤ e) :
    ∑ i ∈ s, x i ≤ Fintype.card κ * e := by
  classical
  let f (t : κ) (i : ι) := if i ∈ v t then x i else 0
  have nn (t i) : 0 ≤ f t i := by unfold f; split <;> simp [hx]
  calc
    _ ≤ ∑ i ∈ s, ∑ t, f t i := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨t,ht⟩ := cov i hi
      exact (show x i = f t i from (if_pos ht).symm).le.trans
        (Finset.single_le_sum (fun t _ => nn t i) (Finset.mem_univ t))
    _ ≤ ∑ t, e := by
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun t _ => (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ s) (fun i _ _ => nn t i)).trans ?_
      simpa [f,← Finset.sum_filter] using hv t
    _ = _ := by simp

def Controlled (A : Allocation O) (b : Plan) : Prop :=
  (∀ r, b.sign r = false → ∃ t, A.slot t = r) ∧
    ∀ t, ∃ φ, ControlAt (b.data.d (A.slot t)) φ ∧ L.ν φ < atomLimit ∧
      ∀ x ∈ b.outer (A.slot t), φ x = 1

theorem off_default {A : Allocation O} {b : Plan} (hc : Controlled A b)
    {k : ℕ} {i : Fin (2^k)} (hi : b.ori k i = false) :
    ∃ t, i ∈ U35.winCells k (b.outer (A.slot t)) := by
  unfold SidePlan.ori at hi
  split at hi
  · rename_i hex
    obtain ⟨r,hr,hs⟩ := hex
    obtain ⟨t,rfl⟩ := hc.1 r hs
    exact ⟨t,U35.mem_win.mpr hr⟩
  · contradiction

include hX h H in
theorem diff_mass {A : Allocation O} {l r : Plan} {δ : ℝ} (hl : Ready L W l δ)
    (hr : Ready L W r δ) (cl : Controlled A l) (cr : Controlled A r) :
    ∀ᶠ n in atTop, 2 * F.tr ((layerData d (O.φ n)).diffProjection l r) < 1/100 ∧
      F.tr ((layerData d (O.φ n)).diffProjection l r) < 1/100 := by
  let B : Bool → Plan := fun e => if e then l else r
  have lim : ∀ᶠ n in atTop, ∀ t : Bool × A.SampleIdx,
      2 * F.tr (∑ i ∈ U35.winCells (O.φ n) ((B t.1).outer (A.slot t.2)), q d (O.φ n) i)
        < 2 * atomLimit := by
    refine eventually_all.mpr fun t => ?_
    have hb : Ready L W (B t.1) δ ∧ Controlled A (B t.1) := by
      unfold B; split; exact ⟨hl,cl⟩; exact ⟨hr,cr⟩
    obtain ⟨φ,hc,hs,he⟩ := hb.2.2 t.2
    exact small_window d hX h H O hb.1 _ hc hs he
  filter_upwards [lim] with n hn
  let k := O.φ n
  let v (t : Bool × A.SampleIdx) := U35.winCells k ((B t.1).outer (A.slot t.2))
  let s' := L12.diffCells (l.ori k) (r.ori k)
  have cov (i) (hi : i ∈ s') : ∃ t, i ∈ v t := by
    have ne : l.ori k i ≠ r.ori k i := (Finset.mem_filter.mp hi).2
    by_cases e : l.ori k i = false
    · obtain ⟨t,ht⟩ := off_default cl e
      exact ⟨(true,t),ht⟩
    · obtain ⟨t,ht⟩ := off_default cr (show r.ori k i = false by
        cases el : l.ori k i <;> cases er : r.ori k i <;> simp_all only [ne_eq,not_true_eq_false])
      exact ⟨(false,t),ht⟩
  have ub := union_bound (fun i => 2 * F.tr (q d k i))
    (fun i => mul_nonneg (by norm_num) (F.traceFacts.nonneg
      ((assembly d hX h H k (fun _ => true)).block.proj i))) s' v cov
    (e := 2 * atomLimit) (fun t => by rw [← Finset.mul_sum,← map_sum]; exact (hn t).le)
  rw [← Finset.mul_sum,← map_sum,Fintype.card_prod,Fintype.card_bool,A.card] at ub
  have card : (↑(2*A.N_tot) : ℝ) ≤ 150 := by
    exact_mod_cast (show 2*A.N_tot ≤ 150 by
      have := A.budget.1.trans A.budget.2
      unfold n_ref at this
      omega)
  have small : 2 * F.tr ((layerData d (O.φ n)).diffProjection l r) < 1/100 :=
    ub.trans_lt (by unfold atomLimit; linarith only [card])
  exact ⟨small,by linarith only [small]⟩

/-! Step 3. A tube around the compact coefficient sphere gives both finite
matrix passages with the same quantifier over all complex coefficients. -/
def sizeSq {ι : Type} [Fintype ι] (γ : ι → ℂ) := ∑ l, ‖γ l‖ ^ 2

variable (R₀ : ReferenceModel O)
abbrev Samples := R₀.A.SampleIdx
abbrev FamilyM := Samples R₀ → Sq L
def energy (Q : FamilyM R₀) (γ : Coeff L) :=
  ∑ t, |R₀.grid.a t|^2 * reading (block γ t.1.1 t.1.2) (Q t)

theorem stable {E Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [TopologicalSpace Z] {z : Z} {u : ℕ → Z} (lim : Tendsto u atTop (𝓝 z))
    (f : Z → E → ℝ) (g : E → ℝ)
    (cf : Continuous fun v : Z × E => f v.1 v.2) (cg : Continuous g)
    (sf : ∀ z (r : ℝ) x, f z (r • x) = r^2 * f z x)
    (sg : ∀ (r : ℝ) x, g (r • x) = r^2 * g x)
    (pg : ∀ x, x ≠ 0 → 0 < g x) {c e : ℝ} (lt : e < c)
    (low : ∀ x, c * g x ≤ f z x) :
    ∀ᶠ n in atTop, ∀ x, e * g x ≤ f (u n) x := by
  let S := Metric.sphere (0 : E) 1
  let D := {v : Z × E | e * g v.2 < f v.1 v.2}
  have op : IsOpen D := isOpen_lt (continuous_const.mul (cg.comp continuous_snd)) cf
  have inc : ({z} : Set Z) ×ˢ S ⊆ D := by
    rintro ⟨w,x⟩ ⟨(rfl : w = z),hx⟩
    exact (mul_lt_mul_of_pos_right lt (pg x (by intro eq; simp [S,eq] at hx))).trans_le (low x)
  obtain ⟨a,v,ha,_,hz,hS,hd⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere (0 : E) 1) op inc
  filter_upwards [lim.eventually (ha.mem_nhds (hz (Set.mem_singleton z)))] with n hn x
  by_cases hx : x = 0
  · simpa [hx] using (show e * g ((0:ℝ) • x) ≤ f (u n) ((0:ℝ) • x) by rw [sf,sg]; simp)
  have hp := norm_pos_iff.mpr hx
  have mem : ‖x‖⁻¹ • x ∈ S := by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hp.ne']
  have h' : e * g (‖x‖⁻¹ • x) < f (u n) (‖x‖⁻¹ • x) := hd (Set.mk_mem_prod hn (hS mem))
  rw [sg,sf,mul_left_comm] at h'
  exact le_of_mul_le_mul_left h'.le (by positivity)

theorem stable_energy {Q : FamilyM R₀} {Qn : ℕ → FamilyM R₀}
    (lim : Tendsto Qn atTop (𝓝 Q)) {c e : ℝ} (lt : e < c)
    (low : ∀ γ, c * sizeSq γ ≤ energy R₀ Q γ) :
    ∀ᶠ n in atTop, ∀ γ, e * sizeSq γ ≤ energy R₀ (Qn n) γ := by
  refine stable lim (energy R₀) sizeSq ?_ ?_ ?_ ?_ ?_ lt low
  · unfold energy reading block
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply]
    fun_prop
  · unfold sizeSq; fun_prop
  · intro Q' r γ
    rw [energy,energy,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    have eq (i j) : block (r • γ) i j = r • block γ i j := rfl
    rw [eq,reading,reading,star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,
      dotProduct_smul,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul]
    rw [← mul_assoc r r,← sq r,mul_left_comm]
  · intro r γ
    simp only [sizeSq,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]
  · intro γ ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i,Finset.mem_univ _,sq_pos_of_pos (norm_pos_iff.mpr hi)⟩

abbrev pt (t : Samples R₀) := (R₀.A.sample t).P
def ft (j : ℕ) (t : Samples R₀) := (pt R₀ t).f j
def gt (j : ℕ) (t : Samples R₀) := (pt R₀ t).g j
def lam (j : ℕ) (t : Samples R₀) := Λ L (ft R₀ j t) (gt R₀ j t)
def Qlim (j : ℕ) : FamilyM R₀ := fun t =>
  quotientMat O (pt R₀ t).ε (pt R₀ t).η (ft R₀ j t) (gt R₀ j t)
def Qat (j k : ℕ) : FamilyM R₀ := fun t =>
  (lam R₀ j t : ℂ)⁻¹ • M_at d k (pt R₀ t).ε (pt R₀ t).η (ft R₀ j t) (gt R₀ j t)

theorem tests (j : ℕ) (t : Samples R₀) :
    Window W (ft R₀ j t) ∧ Window W (gt R₀ j t) ∧ 0 < lam R₀ j t := by
  have sub : W ⊆ (R₀.A.sample t).step :=
    fun _ hi => (R₀.A.sample t).base (Finset.mem_union_left _ hi)
  exact ⟨((pt R₀ t).hf j).subset sub,((pt R₀ t).hg j).subset sub,(pt R₀ t).lambda_pos j⟩

def InWin (b : Plan) (r : Node) (f : Test) :=
  tsupport f ⊆ b.outer r

structure Inner (l r : Plan) (j : ℕ) : Prop where
  left : ∀ t, InWin l (R₀.A.slot t) (ft R₀ j t)
  right : ∀ t, InWin r (R₀.A.slot t) (gt R₀ j t)
  low : ∀ γ, (7*R₀.b/8)^2 * sizeSq γ ≤ energy R₀ (Qlim R₀ j) γ

theorem inner_exists {l r : Plan} (hl : l.Valid L.ν W) (hr : r.Valid L.ν W)
    (xl : ∀ t, l.data.d (R₀.A.slot t) = R₀.A.x t)
    (yr : ∀ t, r.data.d (R₀.A.slot t) = R₀.A.y t) :
    ∃ j, Inner R₀ l r j := by
  have shrink {b : Plan} {i : Node} {x : ℝ} {v : ℕ → Test} (hv : ∃ c, Localized v c ∧ Tendsto c atTop (𝓝 x))
      (hb : b.Valid L.ν W) (hx : b.data.d i = x) :
      ∀ᶠ j in atTop, InWin b i (v j) := by
    obtain ⟨a,ha,sub⟩ := Metric.isOpen_iff.mp (hb.outerFixed.opened i) x
      (hx ▸ hb.outerFixed.center i)
    obtain ⟨c,loc,lim⟩ := hv
    filter_upwards [lim.eventually (Metric.ball_mem_nhds x (half_pos ha)),
      L32.width_zero.eventually (gt_mem_nhds (half_pos ha))] with j hj hwidth
    have inc : Function.support (v j) ⊆ Metric.ball (c j) (L32.width j) := by
      intro y hy
      rw [Metric.mem_ball,Real.dist_eq]
      exact lt_of_not_ge fun he => hy (loc j y he)
    refine (closure_mono inc).trans (Metric.closure_ball_subset_closedBall.trans ?_)
    intro y hy
    apply sub
    rw [Metric.mem_ball]
    exact (dist_triangle y (c j) x).trans_lt
      ((add_lt_add ((Metric.mem_closedBall.mp hy).trans_lt hwidth)
        (Metric.mem_ball.mp hj)).trans_le (by linarith))
  have ht : Tendsto (Qlim R₀) atTop (𝓝 (fun t => (pt R₀ t).mat)) :=
    tendsto_pi_nhds.mpr fun t => (pt R₀ t).tendsto
  have hp := R₀.b_pos
  have he := stable_energy R₀ ht (show (7*R₀.b/8)^2 < R₀.b^2 by nlinarith) R₀.eq85_flat
  refine Eventually.exists ?_ (f := atTop)
  filter_upwards [he,eventually_all.mpr (fun t => shrink (pt R₀ t).centers_f hl (xl t)),
    eventually_all.mpr (fun t => shrink (pt R₀ t).centers_g hr (yr t))] with j hj h₁ h₂
  exact ⟨h₁,h₂,hj⟩

theorem ideal_lower {l r : Plan} {j : ℕ} (hj : Inner R₀ l r j) :
    ∀ᶠ n in atTop, ∀ γ, (3*R₀.b/4)^2 * sizeSq γ ≤ energy R₀ (Qat R₀ j (O.φ n)) γ := by
  have ht : Tendsto (fun n => Qat R₀ j (O.φ n)) atTop (𝓝 (Qlim R₀ j)) :=
    tendsto_pi_nhds.mpr fun t => tendsto_const_nhds.smul
      (O.tendsto _ _ (tests R₀ j t).1.cont (tests R₀ j t).2.1.cont)
  have hp := R₀.b_pos
  exact stable_energy R₀ ht (by nlinarith : (3*R₀.b/4)^2 < (7*R₀.b/8)^2) hj.low

/-! Uniform norm bounds use only the chosen polynomials. -/
def polyBound (P : Polys) := ∑ i, ∑ n ∈ (P i).support, |(P i).coeff n|
def K₁ (P Q : Polys) := 1 + polyBound Q * √3 * polyBound P

theorem pb_nonneg (P : Polys) : 0 ≤ polyBound P := by unfold polyBound; positivity
theorem K_pos (P Q : Polys) : 0 < K₁ P Q := by
  have := pb_nonneg P
  have := pb_nonneg Q
  unfold K₁; positivity

section Columns
variable (d)
abbrev gr (k : ℕ) (o : Fin (2^k) → Bool) := (d.m k).graph o
def col (k : ℕ) (o : Fin (2^k) → Bool) (P : Polys) := B_u (gr d k o).R
  (U35.T (gr d k o).R (gr d k o).L (Y d k))
  (U35.S (gr d k o).R (gr d k o).L (Y d k)) P

include hX h H
theorem col_norm (k : ℕ) (o : Fin (2^k) → Bool) (P : Polys) (i : Fin 5) :
    ‖col d k o P i‖ ≤ polyBound P := by
  haveI : Nontrivial M := ⟨0,1,fun eq => zero_ne_one (by
    simpa only [map_zero,F.one] using congrArg F.tau eq : (0:ℂ) = 1)⟩
  have ac := assembly d hX h H k o
  have nt : ‖U35.T (gr d k o).R (gr d k o).L (Y d k)‖ ≤ 1 := by
    unfold U35.T
    exact (norm_mul_le _ _).trans (mul_le_one₀
      ((norm_mul_le _ _).trans (mul_le_one₀ (U35.proj_norm ac.rows.projL) (norm_nonneg _)
        ac.block.norm)) (norm_nonneg _) (U35.proj_norm ac.rows.projR))
  have ne : ‖L12.evalCorner (gr d k o).R
      (U35.S (gr d k o).R (gr d k o).L (Y d k)) (P i)‖ ≤ polyBound P := by
    unfold L12.evalCorner
    refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum (g := fun n => |(P i).coeff n|)
      (fun n _ => ?_)) (Finset.single_le_sum (f := fun j => ∑ n ∈ (P j).support,
        |(P j).coeff n|) (fun _ _ => by positivity) (Finset.mem_univ i)))
    rw [norm_smul,Real.norm_eq_abs]
    apply mul_le_of_le_one_right (abs_nonneg _)
    exact (norm_mul_le _ _).trans (mul_le_one₀ (U35.proj_norm ac.rows.projR) (norm_nonneg _)
      ((norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) ac.rows.normS)))
  unfold col B_u
  split
  · exact ne
  · exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) nt).trans ne)

theorem all_orientations (P Q : Polys) (k : ℕ) (o v : Fin (2^k) → Bool)
    (l : TripleIdx (L07.s₀ L)) :
    ‖U_rect (T d k) (col d k o P) (col d k v Q) l‖ ≤ K₁ P Q := by
  refine (norm_mul_le _ _).trans (le_trans (mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul ?_ (T_bound d hX k l.1)
      (norm_nonneg _) (pb_nonneg Q))) (col_norm d hX h H k o P _)
        (norm_nonneg _) (by have := pb_nonneg Q; positivity)) (le_add_of_nonneg_left zero_le_one))
  rw [norm_star]
  exact col_norm d hX h H k v Q _
end Columns

section Algebra
variable {ι : Type} {q₀ : ι → M}

theorem diag_mul (s : Finset ι) (ho : Pairwise fun i j => q₀ i*q₀ j = 0)
    {a b : ι → M} (ha : ∀ i, a i * q₀ i = a i) (hb : ∀ i, q₀ i * b i = b i) :
    (∑ i ∈ s, a i) * (∑ j ∈ s, b j) = ∑ i ∈ s, a i * b i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_single_of_mem i hi fun j _ ne => ?_
  rw [← ha i,← hb j,mul_assoc,← mul_assoc (q₀ i),ho ne.symm,zero_mul,mul_zero]

theorem diag_rest [Fintype ι] (s : Finset ι) (ho : Pairwise fun i j => q₀ i*q₀ j = 0)
    (hp : ∀ i, Projection (q₀ i)) (x : ι → ℝ) (hx : ∀ i, i ∉ s → x i = 0) :
    (∑ i, x i • q₀ i) * (∑ i ∈ s, q₀ i) = ∑ i, x i • q₀ i := by
  have cut : (∑ i ∈ s, x i • q₀ i) = ∑ i, x i • q₀ i :=
    Finset.sum_subset (Finset.subset_univ s) fun i _ hi => by rw [hx i hi,zero_smul]
  rw [← cut,diag_mul s ho (fun i => by rw [smul_mul_assoc,(hp i).sq]) (fun i => (hp i).sq)]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc,(hp i).sq]

theorem commute_B {a b y z : M} (ha : Commute z a) (hb : Commute z b) (hy : Commute z y)
    (cs : Commute z (U35.S a b y)) (P : Polys) (i : Fin 5) :
    Commute z (B_u a (U35.T a b y) (U35.S a b y) P i) := by
  have ct : Commute z (U35.T a b y) := (hb.mul_right hy).mul_right ha
  have ce : Commute z (L12.evalCorner a (U35.S a b y) (P i)) :=
    Commute.sum_right _ _ _ fun n _ => (ha.mul_right (cs.pow_right n)).smul_right _
  unfold B_u
  split
  · exact ce
  · exact ct.mul_right ce

end Algebra

section Slice
variable (d) (k : ℕ) (b : Plan) (r : Node)
def cells := U35.winCells k (b.outer r)
def rwProj := (layerData d k).Rwin b (b.outer r)
def jw := L12.Jwin F X p u cols k W (d.sel.v k) (cells k b r)
def bare (i : Fin 5) := if i = Fin.last 4 then jw d k b r * rwProj d k b r else rwProj d k b r
def slice (i : Fin 5) := (layerData d k).B b i * rwProj d k b r
def carrierOp (i : Fin 5) (f : Test) := stepOp d k (rootTest f) * bare d k b r i

include hX h H

theorem supported_step {f : Test} (hf : InWin b r f) :
    stepOp d k (rootTest f) * (∑ i ∈ cells k b r, q d k i) = stepOp d k (rootTest f) := by
  have ac := assembly d hX h H k (b.ori k)
  refine diag_rest _ ac.block.orth ac.block.proj _ fun i hi => ?_
  have hz : f (U35.cellLabel k i) = 0 := by
    by_contra ne
    exact hi (U35.mem_win.mpr (hf (subset_closure (show U35.cellLabel k i ∈ Function.support f from ne))))
  simp [rootTest,hz]

theorem step_slice {f : Test} (hf : InWin b r f) (i : Fin 5) :
    stepOp d k (rootTest f) * slice d k b r i =
    (layerData d k).B b i * stepOp d k (rootTest f) := by
  have ac := assembly d hX h H k (b.ori k)
  have z := ac.block
  have hc : Commute (stepOp d k (rootTest f)) ((layerData d k).B b i) := by
    apply Commute.sum_left
    intro j _
    apply Commute.smul_left
    exact commute_B ((z.fixR j).1.trans (z.fixR j).2.symm)
      ((z.fixL j).1.trans (z.fixL j).2.symm) (z.reduce j) (z.commuteS j) _ _
  have src : (layerData d k).B b i * (layerData d k).R b = (layerData d k).B b i :=
    B_source ac.rows.projR ac.rows.cornerS _ _ i
  have hw : rwProj d k b r = (∑ i ∈ cells k b r, q d k i) * (layerData d k).R b :=
    (ac.window _).mul.symm
  rw [slice,hw,← mul_assoc,hc.eq,← mul_assoc,mul_assoc _ (stepOp _ _ _),
    supported_step d hX h H k b r hf,← hc.eq,mul_assoc,src,hc.eq]

theorem bare_norm (i : Fin 5) : ‖bare d k b r i‖ ≤ 1 := by
  have ac := assembly d hX h H k (b.ori k)
  have hr : ‖rwProj d k b r‖ ≤ 1 := U35.proj_norm (ac.window (cells k b r)).pieceR.proj
  unfold bare
  split
  · refine (norm_mul_le _ _).trans (mul_le_one₀ ?_ (norm_nonneg _) hr)
    refine U35.norm_sum_orth_le (cells k b r) ac.block.proj ac.block.orth
      (fun j => (L12.exchange (d.m k) j).sign.corner) zero_le_one (fun j _ => ?_)
    have eq := CStarRing.norm_star_mul_self (x := U35.Jj F X p u cols k W (d.sel.v k) j)
    rw [ac.block.signSq] at eq
    nlinarith [U35.proj_norm (ac.block.proj j)]
  · exact hr

theorem bare_range (hb : b.Valid L.ν W) (i : Fin 5) (ε : Bool)
    (hs : b.sign r = actualLeftSign i ε) :
    bare d k b r i * star (bare d k b r i) = ∑ j ∈ cells k b r, (graph d k ε).Rj j := by
  have ac := assembly d hX h H k (b.ori k)
  have hp : Projection (rwProj d k b r) := (ac.window (cells k b r)).pieceR.proj
  have id (e : Bool) (he : b.sign r = e) :
      rwProj d k b r = ∑ j ∈ cells k b r, (graph d k e).Rj j := by
    unfold rwProj LayerData.Rwin
    refine Finset.sum_congr rfl ?_
    intro j hj
    change (graph d k (b.ori k j)).Rj j = _
    rw [b.ori_on hb hj,he]
  unfold actualLeftSign at hs
  unfold bare
  split
  · rename_i hi
    rw [if_pos hi] at hs
    have z := (assembly d hX h H k (fun _ => !ε)).block
    have sj := fun j => (L12.exchange (d.m k) j).sign
    rw [star_mul,hp.sa,← mul_assoc,mul_assoc (jw _ _ _ _) (rwProj _ _ _ _),hp.sq,id _ hs,
      jw,L12.Jwin,star_sum]
    erw [diag_mul (cells k b r) z.orth (fun j => (sj j).corner.2) (fun j => (z.right j).left)]
    erw [diag_mul (cells k b r) z.orth (fun j => by rw [mul_assoc]; exact congrArg (_ * ·) (z.right j).right)
      (fun j => by rw [(sj j).sa]; exact (sj j).corner.1)]
    apply Finset.sum_congr rfl
    intro j _
    rw [(sj j).sa]
    simpa only [Bool.not_not] using (L12.exchange (d.m k) j).flipR (!ε)
  · rename_i hi
    rw [if_neg hi] at hs
    rw [hp.sa,hp.sq,id _ hs]

theorem carrier_range (hb : b.Valid L.ν W) (i : Fin 5) (ε : Bool)
    (hs : b.sign r = actualLeftSign i ε) {f : Test} (hf : InWin b r f) (nf : NonnegOn f) :
    carrierOp d k b r i f * star (carrierOp d k b r i f) = oriented d k ε f := by
  have ac := assembly d hX h H k (fun _ => ε)
  have hw : (∑ j ∈ cells k b r, (graph d k ε).Rj j) =
      (∑ j ∈ cells k b r, q d k j) * R d k ε := (ac.window _).mul.symm
  rw [carrierOp,star_mul,stepOp_sa d hX h,← mul_assoc,mul_assoc _ (bare _ _ _ _ _),
    bare_range d hX h H k b r hb i ε hs,hw,← mul_assoc,
    supported_step d hX h H k b r hf,mul_assoc,← (stepOp_commute d hX h k _ ε).eq,
    ← mul_assoc,← sq,← stepOp_sq d hX h k nf,oriented]
end Slice

section Approx
variable (d)
include hX h H

theorem polynomial_slice {b : Plan} {δ : ℝ} (hb : Ready L W b δ) (r : Node) (i : Fin 5)
    (k : ℕ) :
    ‖slice d k b r i - phi (pol b) i (b.data.d r) • bare d k b r i‖ ≤
      polyLoss (pol b i) (b.data.d r) b.η (U35.width k) := by
  have ac := assembly d hX h H k (b.ori k)
  have hr : (layerData d k).R b * rwProj d k b r = rwProj d k b r :=
    (ac.window (cells k b r)).pieceR.left
  have hw := (L12.window_label (d.m k) hX h (d.sel.sign k) ac (cells k b r)
    (U35.cellLabel k) (U35.label_mem k)
    (x := b.data.d r) ⟨(b.data.bounds r).1.le,(b.data.bounds r).2.le⟩
    hb.valid.radius.le (fun j hj => by rw [← Real.dist_eq]; exact
      (Metric.mem_ball.mp (hb.valid.outerFixed.near r (U35.mem_win.mp hj)).1).le)).poly (pol b i)
  let D := layerData d k
  let e := L12.evalCorner (D.R b) (D.S b) (pol b i)
  let x := b.data.d r
  have h₁ : ‖(e - (pol b i).eval (x^2) • D.R b) * rwProj d k b r‖ ≤
      (2*U35.width k+U35.width k^2+2*b.η)*L12.weight (pol b i) := hw.1
  have h₂ : ‖(D.T b * e - (x * (pol b i).eval (x^2)) • (jw d k b r * D.R b)) *
      rwProj d k b r‖ ≤ polyLoss (pol b i) x b.η (U35.width k) := hw.2
  change ‖B_u (D.R b) (D.T b) (D.S b) (pol b) i * rwProj d k b r -
    phi (pol b) i x • bare d k b r i‖ ≤ _
  change D.R b * rwProj d k b r = _ at hr
  unfold B_u phi bare
  by_cases hi : i = Fin.last 4
  · rw [if_neg (show ¬ i.val < 4 by rw [hi]; decide),if_pos hi,if_pos hi]
    rw [sub_mul,smul_mul_assoc,mul_assoc (jw _ _ _ _),hr] at h₂
    exact h₂
  · rw [if_pos (show i.val < 4 by have : (Fin.last 4).val = 4 := rfl; omega),if_neg hi,if_neg hi]
    rw [sub_mul,smul_mul_assoc,hr] at h₁
    have := U35.width_pos k
    have := hb.valid.radius
    exact h₁.trans (le_add_of_nonneg_right (by positivity))

theorem slice_approx {b : Plan} {δ : ℝ} (hb : Ready L W b δ) (r : Node) (i : Fin 5)
    {v : ℝ} (hv : |phi (pol b) i (b.data.d r) - v| < δ/2) :
    ∀ᶠ k in atTop, ‖slice d k b r i - v • bare d k b r i‖ ≤ δ := by
  have hc : Continuous (polyLoss (pol b i) (b.data.d r) b.η) := by unfold polyLoss; fun_prop
  filter_upwards [((hc.tendsto 0).comp U35.width_zero).eventually
    (gt_mem_nhds (hb.loss r i))] with k hk
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (phi (pol b) i (b.data.d r) • bare d k b r i) _).trans ?_
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  exact (add_le_add ((polynomial_slice d hX h H hb r i k).trans hk.le)
    ((mul_le_of_le_one_right (abs_nonneg _) (bare_norm d hX h H k b r i)).trans hv.le)).trans
      (by linarith)

end Approx

/-! Normalized local two-norm. The whole error multiplies the same
unprojected rectangle, even the width error in the polynomial columns. -/
section Norm
variable (F)
def localNorm (a : ℝ) (x : M) := √(2/a) * F.n2 x

theorem local_sq {a : ℝ} (ha : 0 < a) (x : M) :
    localNorm F a x ^ 2 = (2 * F.n2sq x) / a := by
  rw [localNorm,mul_pow,Real.sq_sqrt (by positivity),F.n2_sq]
  ring

theorem n2_pos (x : M) : 0 ≤ F.n2 x := Real.sqrt_nonneg _

theorem n2_add (x y : M) : F.n2 (x+y) ≤ F.n2 x + F.n2 y := by
  simpa only [add_sub_cancel_right] using U29.n2_le_sub_add F (x+y) y

theorem n2_smul (z : ℂ) (x : M) : F.n2 (z • x) = ‖z‖ * F.n2 x := by
  have sqeq : F.n2sq (z • x) = ‖z‖^2 * F.n2sq x := by
    apply Complex.ofReal_injective
    rw [← (U08.tau_moments F _).2,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,
      Complex.star_def,Complex.conj_mul',map_smul,smul_eq_mul,(U08.tau_moments F _).2,
      Complex.ofReal_mul,Complex.ofReal_pow]
  rw [II1.n2,sqeq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  rfl

theorem n2_sum {ι : Type} (s : Finset ι) (x : ι → M) :
    F.n2 (∑ i ∈ s, x i) ≤ ∑ i ∈ s, F.n2 (x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [II1.n2,II1.n2sq]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (n2_add F _ _).trans (add_le_add le_rfl ih)

theorem swap_error {V δ : ℝ} (hv : 1 ≤ V) (hd : 0 < δ) (hs : δ < 1)
    {a b c e : M} (x : M) (ha : ‖a-c‖ ≤ δ) (hb : ‖b-e‖ ≤ δ)
    (hc : ‖c‖ ≤ V) (he : ‖e‖ ≤ V) :
    F.n2 (star b * x * a - star e * x * c) ≤ ((2*V+1)*δ) * F.n2 x := by
  have hA : ‖a‖ ≤ V+1 := by linarith only [norm_sub_norm_le a c,ha,hs,hc]
  have hn := n2_pos F x
  have hp : 0 ≤ V := by linarith
  have eq : star b*x*a - star e*x*c =
      star (b-e)*x*a + star e*x*(a-c) := by
    rw [star_sub,sub_mul,sub_mul,mul_sub,sub_add_sub_cancel]
  rw [eq]
  refine (n2_add F _ _).trans ((add_le_add (U08.n2_mul_two_sided F _ _ _)
    (U08.n2_mul_two_sided F _ _ _)).trans ?_)
  rw [norm_star,norm_star]
  calc
    _ ≤ δ * F.n2 x * (V+1) + V * F.n2 x * δ := by gcongr
    _ = _ := by ring

theorem local_error {ι : Type} [Fintype ι] (a : ℝ) (γ : ι → ℂ) (x y : ι → M)
    {e : ℝ} (he : ∀ i, localNorm F a (x i - y i) ≤ e) :
    |localNorm F a (∑ i, γ i • x i) - localNorm F a (∑ i, γ i • y i)| ≤
      (∑ i, ‖γ i‖) * e := by
  have est (u v : ι → M) (hu : ∀ i, localNorm F a (u i - v i) ≤ e) :
      localNorm F a (∑ i, γ i • u i) - localNorm F a (∑ i, γ i • v i) ≤
      (∑ i, ‖γ i‖) * e := by
    unfold localNorm
    rw [← mul_sub,Finset.sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_left
      (sub_le_iff_le_add.mpr (U29.n2_le_sub_add F _ _)) (Real.sqrt_nonneg _)) ?_
    rw [← Finset.sum_sub_distrib]
    refine le_trans (mul_le_mul_of_nonneg_left (n2_sum F _ _) (Real.sqrt_nonneg _)) ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← smul_sub,n2_smul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
  refine abs_sub_le_iff.mpr ⟨est x y he,est y x fun i => ?_⟩
  have neg : F.n2 (y i - x i) = F.n2 (x i - y i) := by
    rw [← neg_sub,II1.n2,II1.n2,II1.n2sq,II1.n2sq,star_neg,neg_mul_neg]
  rw [localNorm,neg]
  exact he i

theorem range_read (a b x : M) :
    F.n2sq (star b*x*a) = F.tr (a*star a * star x * (b*star b) * x) := by
  rw [II1.n2sq,star_mul,star_mul,star_star,← mul_assoc _ (star b*x) a,F.traceFacts.cyclic _ a]
  simp only [mul_assoc]

theorem n2_real (r : ℝ) (x : M) : F.n2sq (r • x) = r^2 * F.n2sq x := by
  rw [II1.n2sq,star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,
    map_smul,smul_eq_mul,sq,II1.n2sq]

end Norm

structure Outer (B : Budget R₀) (l r : Plan) : Prop where
  left : Ready L W l B.δ
  right : Ready L W r B.δ
  ctrlL : Controlled R₀.A l
  ctrlR : Controlled R₀.A r
  capL : ∀ t x, x ∈ Metric.closedBall (l.data.d (R₀.A.slot t)) l.η → (R₀.A.sample t).φx x = 1
  capR : ∀ t x, x ∈ Metric.closedBall (r.data.d (R₀.A.slot t)) r.η → (R₀.A.sample t).φy x = 1
  nodesL : l.data.d = R₀.grid.dL
  nodesR : r.data.d = R₀.grid.dR
  signL : ∀ t, l.sign (R₀.A.slot t) = R₀.grid.signL (R₀.A.slot t)
  signR : ∀ t, r.sign (R₀.A.slot t) = R₀.grid.signR (R₀.A.slot t)
  nearL : ∀ t j, |phi (pol l) j (l.data.d (R₀.A.slot t)) - R₀.grid.φL j (R₀.A.x t)| < B.δ/2
  nearR : ∀ t i, |phi (pol r) i (r.data.d (R₀.A.slot t)) - R₀.grid.φR i (R₀.A.y t)| < B.δ/2

variable {R₀} {B : Budget R₀} {l r : Plan} {j : ℕ}
def weighted (d : Layers L W) (k : ℕ) (f g : Test) (x : M) :=
  stepOp d k (rootTest g) * x * stepOp d k (rootTest f)
def actualTerm (R₀ : ReferenceModel O) (l r : Plan) (j k : ℕ) (t : Samples R₀)
    (u : TripleIdx (L07.s₀ L)) :=
  weighted d k (ft R₀ j t) (gt R₀ j t) ((layerData d k).rectangles l r u)
def idealTerm (R₀ : ReferenceModel O) (l r : Plan) (j k : ℕ) (t : Samples R₀)
    (u : TripleIdx (L07.s₀ L)) :=
  (R₀.grid.φL u.2.2 (R₀.A.x t) * R₀.grid.φR u.2.1 (R₀.A.y t)) •
    (star (carrierOp d k r (R₀.A.slot t) u.2.1 (gt R₀ j t)) * T d k u.1 *
      carrierOp d k l (R₀.A.slot t) u.2.2 (ft R₀ j t))
def measured (R₀ : ReferenceModel O) (l r : Plan) (j k : ℕ) (γ : Coeff L) (t : Samples R₀) :=
  localNorm F (lam R₀ j t) (∑ u, γ u • actualTerm R₀ l r j k t u)
def ideal (R₀ : ReferenceModel O) (l r : Plan) (j k : ℕ) (γ : Coeff L) (t : Samples R₀) :=
  localNorm F (lam R₀ j t) (∑ u, γ u • idealTerm R₀ l r j k t u)

theorem ideal_sum (l r : Plan) (j k : ℕ) (γ : Coeff L) (t : Samples R₀) :
    (∑ u, γ u • idealTerm R₀ l r j k t u) =
    R₀.grid.a t • (star (carrierOp d k r (R₀.A.slot t) t.1.1 (gt R₀ j t)) *
      (∑ a, block γ t.1.1 t.1.2 a • T d k a) *
      carrierOp d k l (R₀.A.slot t) t.1.2 (ft R₀ j t)) := by
  rw [Fintype.sum_prod_type,Finset.mul_sum,Finset.sum_mul,Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single t.1]
  · simp only [idealTerm,Grid.a,block,mul_smul_comm,smul_mul_assoc]
    rw [smul_comm]
  · intro v _ ne
    rw [idealTerm,(R₀.grid.sparse_interpolation t).2.2 v.1 v.2 ne,zero_smul,smul_zero]
  · simp

include hX h H in
theorem ideal_sq (ho : Outer R₀ B l r) (hi : Inner R₀ l r j) (k : ℕ) (γ : Coeff L) :
    ∑ t, ideal R₀ l r j k γ t ^ 2 = energy R₀ (Qat R₀ j k) γ := by
  refine Finset.sum_congr rfl fun t _ => ?_
  have hf := tests R₀ j t
  have hl := carrier_range d hX h H k l (R₀.A.slot t) ho.left.valid t.1.2 (pt R₀ t).ε
    ((ho.signL t).trans (R₀.grid.oriL t)) (hi.left t) hf.1.nn
  have hr := carrier_range d hX h H k r (R₀.A.slot t) ho.right.valid t.1.1 (pt R₀ t).η
    ((ho.signR t).trans (R₀.grid.oriR t)) (hi.right t) hf.2.1.nn
  rw [ideal,local_sq F hf.2.2,ideal_sum,n2_real,range_read,hl,hr,Qat,reading,
    Matrix.smul_mulVec_assoc,dotProduct_smul,smul_eq_mul,M_at,read_quad,← Complex.ofReal_inv,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.mul_re,
    Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,sq_abs,F.tr_eq_re]
  ring

def deltaLoss (B : Budget R₀) := (2*B.V+1)*B.δ

theorem delta_pos (B : Budget R₀) : 0 < deltaLoss B :=
  mul_pos (by linarith [B.one]) B.pos

theorem delta_slack (B : Budget R₀) :
    ∃ e, deltaLoss B < e ∧
      (R₀.A.N_tot : ℝ) * Fintype.card (TripleIdx (L07.s₀ L)) * e^2 < (R₀.b/8)^2 := by
  let A := (R₀.A.N_tot : ℝ) * Fintype.card (TripleIdx (L07.s₀ L))
  have ht : √A * deltaLoss B < R₀.b/8 := by rw [deltaLoss,← mul_assoc]; exact B.slack
  have hw : ∀ᶠ e in 𝓝[>] (deltaLoss B), √A * e < R₀.b/8 :=
    (continuous_const.mul continuous_id).continuousWithinAt.tendsto.eventually (gt_mem_nhds ht)
  obtain ⟨e,he,hle⟩ := (eventually_mem_nhdsWithin.and hw).exists
  have hp := (delta_pos B).trans he
  have hs := pow_lt_pow_left₀ hle (by positivity) (by decide : (2:ℕ) ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by unfold A; positivity)] at hs
  exact ⟨e,he,hs⟩

/-- The upper limit is independent of Λ. The factor 2 in the numerator
belongs to the normalized trace of the half corner. -/
theorem unprojected_error (B : Budget R₀) (j : ℕ) (t : Samples R₀) (a : Idx L)
    {e : ℝ} (he : deltaLoss B < e) :
    ∀ᶠ n in atTop, deltaLoss B * localNorm F (lam R₀ j t)
      (weighted d (O.φ n) (ft R₀ j t) (gt R₀ j t) (T d (O.φ n) a)) < e := by
  obtain ⟨hf,hg,hp⟩ := tests R₀ j t
  obtain ⟨ht,hb⟩ := O.unprojected hf.cont hg.cont hf.nn hg.nn hf.avoids hg.avoids a
  have bound : (μ₁ L (ft R₀ j t) (gt R₀ j t) a a).re / lam R₀ j t ≤ 1 :=
    (div_le_one hp).mpr hb
  have lim := ((ht.div_const (lam R₀ j t)).sqrt).const_mul (deltaLoss B)
  have ult := (mul_le_of_le_one_right (delta_pos B).le
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using bound⟩)).trans_lt he
  filter_upwards [lim.eventually (gt_mem_nhds ult)] with n hn
  have eq (x : M) : localNorm F (lam R₀ j t) x = √(2 * F.n2sq x / lam R₀ j t) := by
    rw [← local_sq F hp,localNorm,Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (n2_pos F _))]
  rw [eq]
  exact hn

include hX h H in
theorem term_error (ho : Outer R₀ B l r) (hi : Inner R₀ l r j)
    (t : Samples R₀) (u : TripleIdx (L07.s₀ L)) {e : ℝ} (he : deltaLoss B < e) :
    ∀ᶠ n in atTop, localNorm F (lam R₀ j t)
      (actualTerm R₀ l r j (O.φ n) t u - idealTerm R₀ l r j (O.φ n) t u) < e := by
  have h₁ := slice_approx d hX h H ho.left _ _ (ho.nearL t u.2.2)
  have h₂ := slice_approx d hX h H ho.right _ _ (ho.nearR t u.2.1)
  filter_upwards [O.strictMono.tendsto_atTop.eventually h₁,
    O.strictMono.tendsto_atTop.eventually h₂,unprojected_error B j t u.1 he] with n ha hb hlim
  let k := O.φ n
  let f := ft R₀ j t
  let g := gt R₀ j t
  let x := weighted d k f g (T d k u.1)
  let w := R₀.A.slot t
  let a := slice d k l w u.2.2
  let b := slice d k r w u.2.1
  let c := R₀.grid.φL u.2.2 (R₀.A.x t) • bare d k l w u.2.2
  let z := R₀.grid.φR u.2.1 (R₀.A.y t) • bare d k r w u.2.1
  have hc : ‖c‖ ≤ B.V := by
    unfold c
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bare_norm d hX h H k l w _)).trans (B.left t _)
  have hz : ‖z‖ ≤ B.V := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (bare_norm d hX h H k r w _)).trans (B.right t _)
  have aa : star b * x * a = actualTerm R₀ l r j k t u := by
    have aux := congrArg star (step_slice d hX h H k r w (hi.right t) u.2.1)
    rw [star_mul,star_mul,stepOp_sa d hX h] at aux
    change star b * (stepOp d k (rootTest g) * T d k u.1 * stepOp d k (rootTest f)) * a = _
    rw [← mul_assoc (star b),← mul_assoc (star b),mul_assoc _ (stepOp d k (rootTest f)) a]
    unfold a b
    rw [aux,step_slice d hX h H k l w (hi.left t)]
    unfold actualTerm weighted LayerData.rectangles U_rect
    simp only [mul_assoc]
    rfl
  have zz : star z * x * c = idealTerm R₀ l r j k t u := by
    unfold z c x weighted idealTerm carrierOp
    rw [star_smul,star_trivial,star_mul,stepOp_sa d hX h,smul_mul_assoc,smul_mul_assoc,
      mul_smul_comm,smul_smul,mul_comm (R₀.grid.φR _ _)]
    simp only [mul_assoc]
    rfl
  rw [← aa,← zz]
  refine lt_of_le_of_lt ?_ hlim
  change √(2/lam R₀ j t) * F.n2 _ ≤ deltaLoss B * (√(2/lam R₀ j t) * F.n2 x)
  rw [mul_left_comm (deltaLoss B)]
  exact mul_le_mul_of_nonneg_left (swap_error F B.one B.pos B.small x ha hb hc hz)
    (Real.sqrt_nonneg _)

/-- Cauchy–Schwarz for the coefficient sum, followed by the finite sum of
squared window errors. No mixed term has been discarded. -/
theorem combine_errors {ι κ : Type} [Fintype ι] [Fintype κ] (γ : ι → ℂ)
    (x y : κ → ℝ) {b e : ℝ} (hp : 0 < b) (h : ∀ t, |x t - y t| ≤ (∑ i, ‖γ i‖) * e)
    (he : (Fintype.card κ : ℝ) * Fintype.card ι * e^2 < (b/8)^2) :
    (∑ t, (x t - y t)^2) ≤ (b/8)^2 * sizeSq γ ∧
      (sizeSq γ = 1 → √(∑ t, (x t - y t)^2) < b/8) := by
  have cs : (∑ i, ‖γ i‖)^2 ≤ (Fintype.card ι : ℝ) * sizeSq γ := by
    simpa [sizeSq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : ι => (1:ℝ)) (fun i => ‖γ i‖)
  have ub : ∑ t, (x t - y t)^2 ≤
      (Fintype.card κ : ℝ) * Fintype.card ι * e^2 * sizeSq γ := by
    calc
      _ ≤ ∑ _ : κ, ((∑ i, ‖γ i‖)*e)^2 := Finset.sum_le_sum fun t _ =>
        by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h t) _
      _ = (Fintype.card κ : ℝ) * ((∑ i, ‖γ i‖)^2 * e^2) := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_pow]
      _ ≤ (Fintype.card κ : ℝ) * ((Fintype.card ι * sizeSq γ) * e^2) := by gcongr
      _ = _ := by ring
  refine ⟨ub.trans (mul_le_mul_of_nonneg_right he.le (by unfold sizeSq; positivity)),fun hγ => ?_⟩
  rw [hγ,mul_one] at ub
  exact (Real.sqrt_lt (by positivity) (by positivity)).mpr (ub.trans_lt he)

include hX h H in
theorem normalized_error (ho : Outer R₀ B l r) (hi : Inner R₀ l r j) :
    ∀ᶠ n in atTop, ∀ γ : Coeff L,
    (∑ t, (measured R₀ l r j (O.φ n) γ t - ideal R₀ l r j (O.φ n) γ t)^2) ≤
        (R₀.b/8)^2 * sizeSq γ ∧
    (sizeSq γ = 1 → √(∑ t, (measured R₀ l r j (O.φ n) γ t -
        ideal R₀ l r j (O.φ n) γ t)^2) < R₀.b/8) := by
  obtain ⟨e,he,hs⟩ := delta_slack B
  rw [← R₀.A.card] at hs
  filter_upwards [eventually_all.mpr fun t => eventually_all.mpr fun u =>
    term_error hX h H ho hi t u he] with n hn γ
  have hu := combine_errors γ (measured R₀ l r j (O.φ n) γ) (ideal R₀ l r j (O.φ n) γ)
    R₀.b_pos (fun t => local_error F _ γ _ _ (fun u => (hn t u).le)) hs
  exact hu

def invSum (R₀ : ReferenceModel O) (j : ℕ) := ∑ t, (lam R₀ j t)⁻¹
def gramConstant (R₀ : ReferenceModel O) (j : ℕ) := R₀.b^2 / (4 * invSum R₀ j)

theorem inv_pos_sum (R₀ : ReferenceModel O) (j : ℕ) : 0 < invSum R₀ j := by
  let t : Samples R₀ := ⟨(0,0),⟨0,(R₀.A.group (0,0)).pos⟩⟩
  exact Finset.sum_pos' (fun u _ => (inv_pos.mpr (tests R₀ j u).2.2).le)
    ⟨t,Finset.mem_univ t,inv_pos.mpr (tests R₀ j t).2.2⟩

theorem gram_pos (R₀ : ReferenceModel O) (j : ℕ) : 0 < gramConstant R₀ j :=
  div_pos (pow_pos R₀.b_pos _) (mul_pos (by norm_num) (inv_pos_sum R₀ j))

theorem measured_eq (l r : Plan) (j k : ℕ) (γ : Coeff L) (t : Samples R₀) :
    measured R₀ l r j k γ t = localNorm F (lam R₀ j t)
      (weighted d k (ft R₀ j t) (gt R₀ j t) (∑ u, γ u • (layerData d k).rectangles l r u)) := by
  simp only [measured,actualTerm,weighted,Finset.mul_sum,Finset.sum_mul,
    mul_smul_comm,smul_mul_assoc]

include hX h in
theorem contraction (d : Layers L W) (k : ℕ) {f : Test} (hf : Window W f) :
    ‖stepOp d k (rootTest f)‖ ≤ 1 := by
  refine stepOp_bound d hX h k fun x hx => ?_
  rw [rootTest,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_iff.mpr ⟨zero_le_one,by simpa using (hf.unit x hx).2⟩

include hX h in
theorem measured_upper (R₀ : ReferenceModel O) (l r : Plan) (j k : ℕ) (γ : Coeff L) :
    (∑ t, measured R₀ l r j k γ t ^ 2) ≤
    invSum R₀ j * (2 * F.n2sq (∑ u, γ u • (layerData d k).rectangles l r u)) := by
  let x := ∑ u, γ u • (layerData d k).rectangles l r u
  rw [invSum,Finset.sum_mul]
  refine Finset.sum_le_sum fun t _ => ?_
  obtain ⟨hf,hg,hp⟩ := tests R₀ j t
  have hb : F.n2 (weighted d k (ft R₀ j t) (gt R₀ j t) x) ≤ F.n2 x := by
    refine (U08.n2_mul_two_sided F _ _ _).trans ?_
    exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (n2_pos F x))
      (contraction hX h d k hf)).trans
        (mul_le_of_le_one_left (n2_pos F x) (contraction hX h d k hg))
  have hs := pow_le_pow_left₀ (n2_pos F _) hb 2
  rw [F.n2_sq,F.n2_sq] at hs
  rw [measured_eq,local_sq F hp,div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs (by norm_num)) (inv_pos.mpr hp).le

theorem transfer {ι : Type} [Fintype ι] {b z : ℝ} (hz : 0 ≤ z) (x y : ι → ℝ)
    (he : ∑ t, (x t - y t)^2 ≤ (b/8)^2 * z)
    (hy : (3*b/4)^2 * z ≤ ∑ t, y t ^ 2) :
    (b/2)^2 * z ≤ ∑ t, x t ^ 2 := by
  have h : (∑ t, y t^2) ≤ 2 * (∑ t, x t^2) + 2 * ∑ t, (x t-y t)^2 := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => by nlinarith only [sq_nonneg (2*x t - y t)]
  linarith only [he,hy,h,mul_nonneg (sq_nonneg b) hz]

include hX h H in
theorem measured_lower (ho : Outer R₀ B l r) (hi : Inner R₀ l r j) :
    ∀ᶠ n in atTop, ∀ γ : Coeff L, (R₀.b/2)^2 * sizeSq γ ≤
      ∑ t, measured R₀ l r j (O.φ n) γ t ^ 2 := by
  filter_upwards [normalized_error hX h H ho hi,ideal_lower R₀ hi] with n he hl γ
  exact transfer (by unfold sizeSq; positivity) _ _ (he γ).1
    ((hl γ).trans_eq (ideal_sq hX h H ho hi _ γ).symm)

include hX h H in
theorem sampling_good (ho : Outer R₀ B l r) (hi : Inner R₀ l r j) :
    ∀ᶠ n in atTop, SamplingGood F ((layerData d (O.φ n)).rectangles l r)
      (gramConstant R₀ j) (K₁ (pol l) (pol r)) := by
  filter_upwards [measured_lower hX h H ho hi] with n hn
  refine ⟨gram_pos R₀ j,K_pos _ _,all_orientations d hX h H (pol l) (pol r)
    (O.φ n) (l.ori _) (r.ori _),fun γ => ?_⟩
  have hl := (hn γ).trans (measured_upper hX h R₀ l r j (O.φ n) γ)
  rw [gramConstant,div_mul_eq_mul_div]
  apply (div_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4) (inv_pos_sum R₀ j))).mpr
  unfold sizeSq at hl
  linarith only [hl]

/-! Assembling the choices in order. The sign on an unused node is true
even if an arbitrary reference grid supplied a different unused sign. -/
theorem slot_eq (A : Allocation O) (sign : Node → Bool) (t : A.SampleIdx) :
    onSlots (A := A) sign (A.slot t) = sign (A.slot t) := by
  unfold onSlots
  exact if_pos ⟨t,rfl⟩

theorem controlled_small (A : Allocation O) {S : Side L W} {V : Sparse} {δ : ℝ}
    (hδ : 0 < δ) (a : Actual S V δ) (sign : Node → Bool)
    (φ : A.SampleIdx → Test) (hc : ∀ t, ControlAt (S.node (A.slot t)) (φ t) ∧
      L.ν (φ t) < atomLimit) :
    ∀ᶠ ρ in 𝓝[>] (0:ℝ), Ready L W (plan a (onSlots (A := A) sign) ρ) δ ∧
      Controlled A (plan a (onSlots (A := A) sign) ρ) ∧
      ∀ t x, x ∈ Metric.closedBall (a.data.d (A.slot t)) ρ → φ t x = 1 := by
  have h' : ∀ t, ControlAt (a.data.d (A.slot t)) (φ t) ∧ L.ν (φ t) < atomLimit := by
    rw [a.nodes]; exact hc
  have sm := small_radius (fun t => a.data.d (A.slot t)) (fun t x => x ∈ I → φ t x = 1) (by
    intro t
    obtain ⟨u,hu,he⟩ := (h' t).1.2.2
    filter_upwards [Metric.ball_mem_nhds (a.data.d (A.slot t)) hu] with x hx hi
    exact he _ hi (by rw [← Real.dist_eq]; exact Metric.mem_ball.mp hx))
  filter_upwards [ready_small hδ a (onSlots (A := A) sign),sm] with ρ hr hs
  have cap (t x) (hx : x ∈ Metric.closedBall (a.data.d (A.slot t)) ρ) : φ t x = 1 := by
    have hp : 0 < ρ := hr.valid.radius
    have hl := hr.inside (A.slot t) hx
    exact hs t x (Metric.closedBall_subset_closedBall (by linarith : ρ ≤ 2*ρ) hx)
      ⟨hl.1.le,hl.2.le⟩
  refine ⟨hr,⟨?_,fun t => ⟨φ t,(h' t).1,(h' t).2,
    fun x hx => cap t x (Metric.ball_subset_closedBall hx)⟩⟩,cap⟩
  intro i hi
  change onSlots (A := A) sign i = false at hi
  unfold onSlots at hi
  split at hi
  · assumption
  · contradiction

abbrev leftPlan {R₀ : ReferenceModel O} {B : Budget R₀}
    (a : Actual R₀.grid.left R₀.A.left B.δ) (ρ : ℝ) :=
  plan a (onSlots (A := R₀.A) R₀.grid.signL) ρ
abbrev rightPlan {R₀ : ReferenceModel O} {B : Budget R₀}
    (a : Actual R₀.grid.right R₀.A.right B.δ) (ρ : ℝ) :=
  plan a (onSlots (A := R₀.A) R₀.grid.signR) ρ

theorem outer_exists (B : Budget R₀)
    (a : Actual R₀.grid.left R₀.A.left B.δ) (b : Actual R₀.grid.right R₀.A.right B.δ)
    {tol : ℝ} (ht : 0 < tol) :
    ∃ ρ, 0 < ρ ∧ ρ ≤ tol ∧ Outer R₀ B (leftPlan (B := B) a ρ) (rightPlan (B := B) b ρ) := by
  have hl := controlled_small R₀.A B.pos a R₀.grid.signL (fun t => (R₀.A.sample t).φx)
    (fun t => by rw [R₀.grid.hitL]; exact (R₀.A.sample t).ctrlX)
  have hr := controlled_small R₀.A B.pos b R₀.grid.signR (fun t => (R₀.A.sample t).φy)
    (fun t => by rw [R₀.grid.hitR]; exact (R₀.A.sample t).ctrlY)
  have small : ∀ᶠ ρ in 𝓝[>] (0:ℝ), ρ < tol :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)
  obtain ⟨ρ,hρ,⟨vl,cl,fl⟩,vr,cr,fr⟩ := (small.and (hl.and hr)).exists
  refine ⟨ρ,vl.valid.radius,hρ.le,vl,vr,cl,cr,fl,fr,a.nodes,b.nodes,slot_eq _ _,slot_eq _ _,?_,?_⟩
  · intro t i
    change |phi (framePolys a.model a.frame) i (a.data.d (R₀.A.slot t)) - _| < _
    rw [a.nodes,← R₀.grid.hitL t]
    exact a.near _ i
  · intro t i
    change |phi (framePolys b.model b.frame) i (b.data.d (R₀.A.slot t)) - _| < _
    rw [b.nodes,← R₀.grid.hitR t]
    exact b.near _ i

theorem Rich.mono {k : ℕ} {b : Plan} {a a' : ℝ} (hr : Rich d b a k) (ha : a' ≤ a) :
    Rich d b a' k :=
  ⟨⟨fun i => ha.trans_lt (hr.1.mass i),fun i => ha.trans_lt (hr.1.innerMass i),
    hr.1.orth,hr.1.window,hr.1.estimate,hr.1.tolerance⟩,fun i => ha.trans_lt (hr.2 i)⟩

/-- The common outer radius is chosen after both scalar models and can be
restricted by any positive external tolerance. The index j selects the
inner tests, distinct from the auxiliary inner balls in SidePlan. -/
structure SamplingSetup (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (H : L07.ExceptionalData L W) (d : Layers L W) (O : OrientationLimits d) (tol : ℝ) where
  ref : ReferenceModel O
  budget : Budget ref
  left : Plan
  right : Plan
  ρ : ℝ
  radius : 0 < ρ
  narrow : ρ ≤ tol
  radiusL : left.η = ρ
  radiusR : right.η = ρ
  tailL : ∃ t : U39.Time, 0 < t.val ∧ left.data =
    U39.aPert ref.grid.left.data weight_tail (U39.equalTail ref.grid.left.data) t
  tailR : ∃ t : U39.Time, 0 < t.val ∧ right.data =
    U39.aPert ref.grid.right.data weight_tail (U39.equalTail ref.grid.right.data) t
  outer : Outer ref budget left right
  aStar : ℝ
  a_pos : 0 < aStar
  j : ℕ
  inner : Inner ref left right j
  c : ℝ
  c_eq : c = gramConstant ref j
  c_pos : 0 < c
  K₁ : ℝ
  K_eq : K₁ = L34.K₁ (pol left) (pol right)
  K_pos : 0 < K₁
  uniform : ∀ k (o v : Fin (2^k) → Bool) i,
    ‖U_rect (T d k) (col d k o (pol left)) (col d k v (pol right)) i‖ ≤ K₁
  eventually_good : ∀ᶠ n in atTop,
    (layerData d (O.φ n)).OnLayer F left right aStar c K₁ ∧
    (∀ i, aStar < F.tr ((layerData d (O.φ n)).Rwin left (left.outer i))) ∧
    (∀ i, aStar < F.tr ((layerData d (O.φ n)).Rwin right (right.outer i))) ∧
    F.tr ((layerData d (O.φ n)).diffProjection left right) < 1/100

namespace SamplingSetup
variable {hX h H} {tol : ℝ} (Z : SamplingSetup hX h H d O tol)
abbrev oriL := Z.left.ori
abbrev oriR := Z.right.ori
abbrev RL (k : ℕ) := ((d.m k).graph (Z.oriL k)).Rj
abbrev RR (k : ℕ) := ((d.m k).graph (Z.oriR k)).Rj
abbrev f (t : Samples Z.ref) := ft Z.ref Z.j t
abbrev g (t : Samples Z.ref) := gt Z.ref Z.j t
abbrev lambda (t : Samples Z.ref) := lam Z.ref Z.j t

theorem lambda_pos (t : Samples Z.ref) : 0 < Z.lambda t := (tests Z.ref Z.j t).2.2

theorem defaultL {k : ℕ} {i : Fin (2^k)}
    (hi : ∀ t, U35.cellLabel k i ∉ Z.left.outer (Z.ref.A.slot t)) :
    Z.oriL k i = true := by
  cases he : Z.oriL k i with
  | true => rfl
  | false =>
    obtain ⟨t,ht⟩ := off_default Z.outer.ctrlL he
    exact (hi t (U35.mem_win.mp ht)).elim

theorem defaultR {k : ℕ} {i : Fin (2^k)}
    (hi : ∀ t, U35.cellLabel k i ∉ Z.right.outer (Z.ref.A.slot t)) :
    Z.oriR k i = true := by
  cases he : Z.oriR k i with
  | true => rfl
  | false =>
    obtain ⟨t,ht⟩ := off_default Z.outer.ctrlR he
    exact (hi t (U35.mem_win.mp ht)).elim

theorem orientationL {k : ℕ} {i : Fin (2^k)} {t : Samples Z.ref}
    (hi : U35.cellLabel k i ∈ Z.left.outer (Z.ref.A.slot t)) :
    Z.oriL k i = actualLeftSign t.1.2 (pt Z.ref t).ε :=
  (Z.left.ori_on Z.outer.left.valid (U35.mem_win.mpr hi)).trans
    ((Z.outer.signL t).trans (Z.ref.grid.oriL t))

theorem orientationR {k : ℕ} {i : Fin (2^k)} {t : Samples Z.ref}
    (hi : U35.cellLabel k i ∈ Z.right.outer (Z.ref.A.slot t)) :
    Z.oriR k i = actualRightSign t.1.1 (pt Z.ref t).η :=
  (Z.right.ori_on Z.outer.right.valid (U35.mem_win.mpr hi)).trans
    ((Z.outer.signR t).trans (Z.ref.grid.oriR t))

theorem valuesL (t : Samples Z.ref) (i : Fin 5) {x : ℝ}
    (hx : x ∈ Z.left.outer (Z.ref.A.slot t)) :
    |phi (pol Z.left) i x - Z.ref.grid.φL i (Z.ref.A.x t)| < Z.budget.δ := by
  rw [Z.outer.left.outer] at hx
  have e := Z.outer.left.osc _ i _ _ (Metric.ball_subset_closedBall hx)
    (Metric.mem_closedBall_self Z.outer.left.valid.radius.le)
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add e (Z.outer.nearL t i)).trans_le (by linarith))

theorem valuesR (t : Samples Z.ref) (i : Fin 5) {x : ℝ}
    (hx : x ∈ Z.right.outer (Z.ref.A.slot t)) :
    |phi (pol Z.right) i x - Z.ref.grid.φR i (Z.ref.A.y t)| < Z.budget.δ := by
  rw [Z.outer.right.outer] at hx
  have e := Z.outer.right.osc _ i _ _ (Metric.ball_subset_closedBall hx)
    (Metric.mem_closedBall_self Z.outer.right.valid.radius.le)
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add e (Z.outer.nearR t i)).trans_le (by linarith))

include Z in
theorem target (hs₀ : 0 < L07.s₀ L) :
    SamplingTarget F L.ν W n_ref O.φ (fun n => layerData d (O.φ n)) := by
  have hb := Z.ref.A.budget.2
  unfold n_ref at hb
  exact ⟨hs₀,by omega,O.strictMono,Z.left,Z.right,Z.aStar,Z.c,Z.K₁,
    Z.outer.left.valid,Z.outer.right.valid,Z.a_pos,Z.c_pos,Z.K_pos,
    Z.eventually_good.mono fun _ ht => ht.1⟩

theorem gram :
    ∀ᶠ n in atTop, (gramMatrix F ((layerData d (O.φ n)).rectangles Z.left Z.right) -
      (Z.c : ℂ) • 1).PosSemidef :=
  Z.eventually_good.mono fun _ hn => ((samplingGood_iff _ _ _ _).mp hn.1.sampling).2.2.2
end SamplingSetup

/-- Fix the budget, then the two scalar models and the norm bound, then
the radius and mass bound, and only then the common nested-test index. -/
theorem result_of_reference (R₀ : ReferenceModel O) (tol : ℝ) (ht : 0 < tol) :
    ∃ Z : SamplingSetup hX h H d O tol, Z.ref = R₀ := by
  obtain ⟨B⟩ := budget_exists R₀
  obtain ⟨a⟩ := actual_exists R₀.grid.left R₀.A.left B.pos
  obtain ⟨b⟩ := actual_exists R₀.grid.right R₀.A.right B.pos
  let P := framePolys a.model a.frame
  let Q := framePolys b.model b.frame
  have hK := K_pos P Q
  have unif := all_orientations d hX h H P Q
  obtain ⟨ρ,hρ,hρt,ho⟩ := outer_exists B a b ht
  let l := leftPlan (B := B) a ρ
  let r := rightPlan (B := B) b ρ
  obtain ⟨aL,haL,hL⟩ := mass_lower d hX h H O ho.left.valid
  obtain ⟨aR,haR,hR⟩ := mass_lower d hX h H O ho.right.valid
  let aStar := min aL aR
  have ha : 0 < aStar := lt_min haL haR
  have hh := diff_mass hX h H ho.left ho.right ho.ctrlL ho.ctrlR
  obtain ⟨j,hj⟩ := inner_exists R₀ ho.left.valid ho.right.valid
    (fun t => by rw [ho.nodesL]; exact R₀.grid.hitL t)
    (fun t => by rw [ho.nodesR]; exact R₀.grid.hitR t)
  have hg := sampling_good hX h H ho hj
  refine ⟨⟨R₀,B,l,r,ρ,hρ,hρt,rfl,rfl,a.tail,b.tail,ho,aStar,ha,j,hj,
    gramConstant R₀ j,rfl,gram_pos _ _,K₁ P Q,rfl,hK,unif,?_⟩,rfl⟩
  filter_upwards [hL,hR,hh,hg] with n h₁ h₂ h₃ h₄
  have hl := h₁.mono (min_le_left aL aR)
  have hr := h₂.mono (min_le_right aL aR)
  exact ⟨⟨hl.1,hr.1,h₃.1,h₄⟩,hl.2,hr.2,h₃.2⟩

theorem result (d : Layers L W) (O : OrientationLimits d)
    (hs₀ : 0 < L07.s₀ L) (tol : ℝ) (ht : 0 < tol) :
    Nonempty (SamplingSetup hX h H d O tol) := by
  obtain ⟨R₀⟩ := L33.result H O hs₀
  obtain ⟨Z,_⟩ := result_of_reference hX h H R₀ tol ht
  exact ⟨Z⟩

end
end Compression.Work.L34
