import Approved
import Nodes.L31

/-! 下册 §§8.5–8.6。主声明 result 对 L06 的联合极限及 L31 的取向极限作参数化。
L07 的例外方向结论已由 mu1_strict 引入，构造位置无需额外研究假设。
以 python node.py check L32 核查主声明，登记依赖为 S01、P03。 -/

open Compression Compression.Book Compression.Library Filter
open scoped Topology ComplexOrder Matrix
namespace Compression.Work.L32
noncomputable section
open L06 L31
set_option autoImplicit false
set_option maxHeartbeats 1000000
local notation "I" => Set.Icc (0 : ℝ) 1

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {p u : M} {cols : Fin 2 → M}
  {L : JointLimit F X p u cols} {W D : Finset ℝ}
  {d : Layers L W} {f g : Test} {θ : Idx L → ℂ}

/-! ### §8.6  局部质量与有限禁表 -/

def IsSupportPoint (L : JointLimit F X p u cols) (x : ℝ) : Prop :=
  x ∈ I ∧ ∀ δ > 0, ∃ χ : Test, ContinuousOn χ I ∧ UnitOn χ ∧
    (∀ t ∈ I, δ ≤ |t - x| → χ t = 0) ∧ 0 < L.ν χ

def ControlAt (x : ℝ) (φ : Test) : Prop :=
  ContinuousOn φ I ∧ UnitOn φ ∧ ∃ δ > 0, ∀ t ∈ I, |t - x| < δ → φ t = 1

def atomMass (L : JointLimit F X p u cols) (x : ℝ) : ℝ :=
  sInf {r : ℝ | ∃ φ : Test, ControlAt x φ ∧ r = L.ν φ}

private theorem atomMass_le {x : ℝ} (h : ControlAt x f) : atomMass L x ≤ L.ν f := by
  apply csInf_le _ (show L.ν f ∈ {r : ℝ | ∃ φ : Test, ControlAt x φ ∧ r = L.ν φ}
    from ⟨f,h,rfl⟩)
  refine ⟨0, ?_⟩
  rintro _ ⟨φ,hφ,rfl⟩
  exact L.state.nonneg hφ.1 fun t ht => (hφ.2.1 t ht).1

private def clip (x : ℝ) : ℝ := min 1 (max 0 x)

private theorem clip_unit (x : ℝ) : clip x ∈ I :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private theorem clip_zero {x : ℝ} (h : x ≤ 0) : clip x = 0 := by
  rw [clip,max_eq_left h,min_eq_right zero_le_one]

private theorem clip_one {x : ℝ} (h : 1 ≤ x) : clip x = 1 :=
  min_eq_left (h.trans (le_max_right _ _))

private theorem finite_sum_map {A : Type} [AddCommMonoid A] (B : Test → A)
    (hz : B (fun _ => 0) = 0)
    (ha : ∀ {a b : Test}, ContinuousOn a I → ContinuousOn b I →
      B (fun t => a t + b t) = B a + B b)
    {ι : Type} (s : Finset ι) (v : ι → Test) (hv : ∀ i, ContinuousOn (v i) I) :
    B (fun t => ∑ i ∈ s, v i t) = ∑ i ∈ s, B (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hz
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [ha (hv i) (continuousOn_finset_sum _ fun j _ => hv j), ih]

/-- 同时缩小半径，直到表中不同点的梯形帽互不相交。 -/
theorem atomMass_bound (L : JointLimit F X p u cols) {c : ℝ} (S : Finset ℝ)
    (hs : ∀ x ∈ S, c ≤ atomMass L x) : S.card * c ≤ 1 := by
  have sep : ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ x ∈ (S : Set ℝ), ∀ y ∈ (S : Set ℝ),
      y ≠ x → 2 * r < |y - x| := by
    refine (eventually_all_finite S.finite_toSet).mpr fun x _ =>
      (eventually_all_finite S.finite_toSet).mpr fun y _ => ?_
    by_cases h : y = x
    · exact Eventually.of_forall fun _ hn => (hn h).elim
    have hp := abs_pos.mpr (sub_ne_zero.mpr h)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      (gt_mem_nhds (half_pos hp))] with r hr _
    change r < |y - x| / 2 at hr
    linarith
  obtain ⟨r,hr,he⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and sep).exists
  change 0 < r at hr
  let v : ℝ → Test := fun x t => clip (2 - 2 * |t - x| / r)
  have hv (x) : ControlAt x (v x) := by
    refine ⟨?_,fun _ _ => clip_unit _, r/2,half_pos hr,?_⟩
    · unfold v clip
      fun_prop
    intro t _ ht
    apply clip_one
    have : 2 * |t - x| / r ≤ 1 := (div_le_iff₀ hr).mpr (by linarith)
    linarith
  have small (t x) (h : v x t ≠ 0) : |t - x| < r := by
    by_contra! hn
    exact h (clip_zero (sub_nonpos.mpr ((le_div_iff₀ hr).mpr (by linarith))))
  have upper (t : ℝ) (_ : t ∈ I) : ∑ x ∈ S, v x t ≤ 1 := by
    by_cases h : ∃ x ∈ S, v x t ≠ 0
    · obtain ⟨x,hx,h⟩ := h
      rw [Finset.sum_eq_single_of_mem x hx]
      · exact (clip_unit _).2
      intro y hy hn
      by_contra h'
      exact not_le.mpr (he x hx y hy hn) (by
        have ht := abs_sub_le y t x
        rw [abs_sub_comm y t] at ht
        linarith [small t x h, small t y h'])
    push_neg at h
    rw [Finset.sum_eq_zero h]
    exact zero_le_one
  calc
    _ = ∑ _x ∈ S, c := by simp
    _ ≤ ∑ x ∈ S, L.ν (v x) :=
      Finset.sum_le_sum fun x hx => (hs x hx).trans (atomMass_le (hv x))
    _ = L.ν (fun t => ∑ x ∈ S, v x t) :=
      (finite_sum_map L.ν (L.state.const 0) L.state.add S v fun x => (hv x).1).symm
    _ ≤ L.ν (fun _ => 1) := L.state.mono
      (continuousOn_finset_sum _ fun x _ => (hv x).1) continuousOn_const upper
    _ = 1 := L.state.one

theorem bigAtoms_finite (L : JointLimit F X p u cols) {c : ℝ} (hc : 0 < c) :
    {x ∈ I | c ≤ atomMass L x}.Finite := by
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (1 / c)
  obtain ⟨S,hs,he⟩ := Set.Infinite.exists_subset_card_eq h n
  have hb := atomMass_bound L (c := c) S (fun _ hx => (hs hx).2)
  rw [he] at hb
  exact not_le.mpr ((div_lt_iff₀ hc).mp hn) hb

def bigAtoms (L : JointLimit F X p u cols) (c : ℝ) : Finset ℝ :=
  if hc : 0 < c then (bigAtoms_finite L hc).toFinset else ∅

theorem mem_bigAtoms (L : JointLimit F X p u cols) {c x : ℝ} (hc : 0 < c) :
    x ∈ bigAtoms L c ↔ x ∈ I ∧ c ≤ atomMass L x := by
  simp [bigAtoms,hc]

theorem bigAtoms_spec (L : JointLimit F X p u cols) {c : ℝ} (hc : 0 < c) :
    L07.InUnit (bigAtoms L c) ∧ ∀ x ∈ I, x ∉ bigAtoms L c →
      ∃ φ, ControlAt x φ ∧ L.ν φ < c := by
  refine ⟨fun _ hx => ((mem_bigAtoms L hc).mp hx).1, fun x hx hn => ?_⟩
  have hl : atomMass L x < c := lt_of_not_ge fun h => hn ((mem_bigAtoms L hc).mpr ⟨hx,h⟩)
  have one : ControlAt x (fun _ => 1) :=
    ⟨continuousOn_const,fun _ _ => ⟨zero_le_one,le_rfl⟩,1,one_pos,fun _ _ _ => rfl⟩
  obtain ⟨_,⟨φ,hφ,rfl⟩,h⟩ := exists_lt_of_csInf_lt
    (s := {r : ℝ | ∃ φ : Test, ControlAt x φ ∧ r = L.ν φ})
    ⟨_,_,one,rfl⟩ hl
  exact ⟨φ,hφ,h⟩

def atomLimit : ℝ := 1 / 10 ^ 6

theorem atomLimit_pos : 0 < atomLimit := by unfold atomLimit; positivity

theorem bigAtoms_card_le (L : JointLimit F X p u cols) :
    (bigAtoms L atomLimit).card ≤ 10 ^ 6 := by
  have h := atomMass_bound L (c := atomLimit) (bigAtoms L atomLimit)
    (fun _ hx => ((mem_bigAtoms L atomLimit_pos).mp hx).2)
  rw [atomLimit, ← mul_div_assoc, mul_one, div_le_iff₀ (by positivity), one_mul] at h
  rw [atomLimit]
  exact_mod_cast h

def forbiddenBase (L : JointLimit F X p u cols) (W : Finset ℝ) : Finset ℝ :=
  W ∪ bigAtoms L atomLimit

theorem forbiddenBase_inUnit (H : L07.ExceptionalData L W) :
    L07.InUnit (forbiddenBase L W) :=
  H.inUnit.union (bigAtoms_spec L atomLimit_pos).1

/-! ### §8.5  截断和取向选择 -/

/-- 空表不需要截断。 -/
def cutoff (D : Finset ℝ) (δ : ℝ) : Test := fun t =>
  if D.Nonempty then clip (2 * Metric.infDist t (D : Set ℝ) / δ - 1) else 1

def cutTest (D : Finset ℝ) (δ : ℝ) : Test := cutoff D δ * L07.hFun D

theorem cutoff_small {δ t a : ℝ} (hδ : 0 < δ) (ha : a ∈ D) (ht : |t - a| ≤ δ / 2) :
    cutoff D δ t = 0 := by
  rw [cutoff, if_pos (show D.Nonempty from ⟨a,ha⟩)]
  apply clip_zero
  apply sub_nonpos.mpr
  have he := Metric.infDist_le_dist_of_mem (x := t) (s := (D : Set ℝ)) (y := a) ha
  rw [Real.dist_eq] at he
  exact (div_le_iff₀ hδ).mpr (by linarith)

theorem cutoff_large {δ t : ℝ} (hδ : 0 < δ) (ht : ∀ a ∈ D, δ ≤ |t - a|) :
    cutoff D δ t = 1 := by
  unfold cutoff
  split
  · rename_i h
    have he : δ ≤ Metric.infDist t (D : Set ℝ) := by
      by_contra! hn
      obtain ⟨a,ha,hl⟩ := (Metric.infDist_lt_iff (Finset.coe_nonempty.mpr h)).mp hn
      rw [Real.dist_eq] at hl
      exact not_lt.mpr (ht a ha) hl
    have : 2 ≤ 2 * Metric.infDist t (D : Set ℝ) / δ :=
      (le_div_iff₀ hδ).mpr (by linarith)
    exact clip_one (by linarith)
  · rfl

private theorem cutoff_unit (D : Finset ℝ) (δ t : ℝ) : cutoff D δ t ∈ I := by
  unfold cutoff
  split
  · exact clip_unit _
  · exact ⟨zero_le_one,le_rfl⟩

theorem cutTest_cont (D : Finset ℝ) (δ : ℝ) : ContinuousOn (cutTest D δ) I := by
  change ContinuousOn (fun t => cutoff D δ t * L07.hFun D t) I
  refine ContinuousOn.mul (f := cutoff D δ) ?_ (L07.hFun_cont D)
  unfold cutoff
  by_cases h : D.Nonempty
  · simp only [if_pos h,clip]
    have := Metric.continuous_infDist_pt (D : Set ℝ)
    fun_prop
  · simp only [if_neg h]
    exact continuousOn_const

private theorem unit_mul (hf : UnitOn f) (hg : UnitOn g) : UnitOn (f * g) :=
  fun t ht => ⟨mul_nonneg (hf t ht).1 (hg t ht).1,
    mul_le_one₀ (hf t ht).2 (hg t ht).1 (hg t ht).2⟩

theorem cutTest_unit (hD : L07.InUnit D) (δ : ℝ) : UnitOn (cutTest D δ) :=
  unit_mul (fun t _ => cutoff_unit D δ t) (L07.hFun_unit hD)

theorem cutTest_avoids (D : Finset ℝ) {δ : ℝ} (hδ : 0 < δ) :
    AvoidsW D (cutTest D δ) := by
  refine ⟨δ/2,half_pos hδ,?_⟩
  rintro t _ ⟨a,ha,ht⟩
  rw [cutTest,Pi.mul_apply,cutoff_small hδ ha ht.le,zero_mul]

theorem avoids_subset (hs : W ⊆ D) (ha : AvoidsW D f) : AvoidsW W f := by
  obtain ⟨δ,hδ,h⟩ := ha
  refine ⟨δ,hδ,?_⟩
  rintro t ht ⟨a,ha,hl⟩
  exact h t ht ⟨a,hs ha,hl⟩

theorem cutTest_tendsto (hD : L07.InUnit D) :
    Tendsto (fun δ => supNorm (cutTest D δ - L07.hFun D)) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (L07.hFun_cont D)) _ (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hr)] with δ hδ hδr
  change 0 < δ at hδ
  rw [Real.dist_eq, sub_zero,abs_of_nonneg
    (supNorm_nonneg (f := cutTest D δ - L07.hFun D) ((cutTest_cont D δ).sub (L07.hFun_cont D)))]
  refine lt_of_le_of_lt (supNorm_le ?_) (half_lt_self hε)
  intro t ht
  rw [Pi.sub_apply,cutTest,Pi.mul_apply]
  by_cases h : ∀ a ∈ D, δ ≤ |t - a|
  · rw [cutoff_large hδ h,one_mul,sub_self,abs_zero]
    exact (half_pos hε).le
  push_neg at h
  obtain ⟨a,ha,h⟩ := h
  have hl := hu t ht a (hD a ha) (by rw [Real.dist_eq]; exact h.trans hδr)
  rw [Real.dist_eq,(L07.hFun_eq_zero_iff hD (hD a ha)).mpr ha,sub_zero] at hl
  rw [← sub_one_mul,abs_mul]
  have hb := cutoff_unit D δ t
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
    ⟨by linarith [hb.1],by linarith [hb.2]⟩)).trans hl.le

def reading {n : ℕ} (z : Fin n → ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :=
  (dotProduct (star z) (A *ᵥ z)).re

private theorem reading_sum {ι : Type} {n : ℕ} (z : Fin n → ℂ)
    (A : ι → Matrix (Fin n) (Fin n) ℂ) (s : Finset ι) :
    reading z (∑ i ∈ s, A i) = ∑ i ∈ s, reading z (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reading]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi,← ih]
    simp only [reading,Matrix.add_mulVec,dotProduct_add,Complex.add_re]

private theorem positive_term {ι : Type} {s : Finset ι} {b : ι → ℝ}
    (h : 0 < ∑ i ∈ s, b i) : ∃ i, 0 < b i := by
  by_contra! hn
  exact not_le.mpr h (Finset.sum_nonpos fun i _ => hn i)

theorem cut_positive (L : JointLimit F X p u cols) (hD : L07.InUnit D)
    {θ : Idx L → ℂ} (hne : θ ≠ 0) :
    ∃ δ > 0, 0 < reading θ (μ₁ L (cutTest D δ) (cutTest D δ)) := by
  let a := L07.hFun D
  have ha := L07.hFun_cont D
  have ht := cutTest_tendsto hD
  have ent (i j : Fin 3) : Tendsto (fun δ => L.μ (cutTest D δ) (cutTest D δ) i j)
      (𝓝[>] 0) (𝓝 (L.μ a a i j)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have hb := (ht.mul_const 1).add (ht.const_mul (supNorm a))
    rw [zero_mul,mul_zero,add_zero] at hb
    refine squeeze_zero (fun _ => norm_nonneg _) (fun δ => ?_) hb
    have hc := cutTest_cont D δ
    refine ((L.form i j).lipschitz hc ha hc ha).trans (add_le_add
      (mul_le_mul_of_nonneg_left (supNorm_le fun t htt => by
        obtain ⟨h₁,h₂⟩ := cutTest_unit hD δ t htt
        rw [abs_of_nonneg h₁]
        exact h₂) (supNorm_nonneg (hc.sub ha))) le_rfl)
  let z : Vec := ∑ b, θ b • (L07.basis₁ L b : Vec)
  have lim : Tendsto (fun δ => reading θ (μ₁ L (cutTest D δ) (cutTest D δ)))
      (𝓝[>] 0) (𝓝 (reading θ (μ₁ L a a))) := by
    simp only [reading,mu1_quad,quad]
    apply (Complex.continuous_re.tendsto _).comp
    exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
      ((ent i j).const_mul (star (z i))).mul_const (z j)
  exact ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from self_mem_nhdsWithin).and
    (lim.eventually (lt_mem_nhds (mu1_strict L hD hne)))).exists

/-- 连续、取值在单位区间、避开指定禁表的窗。 -/
structure Window (D : Finset ℝ) (f : Test) : Prop where
  cont : ContinuousOn f I
  unit : UnitOn f
  avoids : AvoidsW D f

theorem Window.nn (hf : Window D f) : NonnegOn f := fun t ht => (hf.unit t ht).1

theorem Window.subset (hf : Window D f) (hs : W ⊆ D) : Window W f :=
  ⟨hf.cont,hf.unit,avoids_subset hs hf.avoids⟩

variable (O : OrientationLimits d)

theorem zero_reading (ε η : Bool) (hf : Window W f) (hg : Window W g)
    (hz : Λ L f g = 0) (θ : Idx L → ℂ) : reading θ (O.Mlim ε η f g) = 0 := by
  have hu := O.upper ε η hf.cont hg.cont hf.nn hg.nn hf.avoids hg.avoids
  rw [hz,Complex.ofReal_zero,zero_smul,_root_.zero_sub] at hu
  have he := (Complex.nonneg_iff.mp (hu.2 θ)).1
  rw [Matrix.neg_mulVec,dotProduct_neg,Complex.neg_re] at he
  exact le_antisymm (neg_nonneg.mp he)
    (Complex.nonneg_iff.mp ((O.psd ε η hf.cont hg.cont hf.nn hg.nn).2 θ)).1

theorem start_window (hs : W ⊆ D) (hD : L07.InUnit D) (hne : θ ≠ 0) :
    ∃ f, Window D f ∧ 0 < Λ L f f ∧ ∃ ε η, 0 < reading θ (O.Mlim ε η f f) := by
  obtain ⟨δ,hδ,h⟩ := cut_positive L hD hne
  let a := cutTest D δ
  have ha : Window D a := ⟨cutTest_cont _ _,cutTest_unit hD _,cutTest_avoids D hδ⟩
  have hW := ha.subset hs
  rw [← O.sum ha.cont ha.cont hW.avoids hW.avoids,reading_sum] at h
  obtain ⟨ε,hε⟩ := positive_term h
  rw [reading_sum] at hε
  obtain ⟨η,hη⟩ := positive_term hε
  refine ⟨a,ha,lt_of_le_of_ne (mu1_trace L ha.cont ha.cont ha.nn ha.nn).2 ?_,ε,η,hη⟩
  exact fun hz => hη.ne' (zero_reading O ε η hW hW hz.symm θ)

/-! ### 网格帽与单位分割 -/

def center (N : ℕ) (k : Fin (N+1)) : ℝ := (k.val : ℝ) / N

def hat (N : ℕ) (k : Fin (N+1)) : Test := fun t =>
  max 0 (1 - (N : ℝ) * |t - center N k|)

theorem hat_cont (N : ℕ) (k : Fin (N+1)) : ContinuousOn (hat N k) I := by
  unfold hat
  fun_prop

theorem hat_unit (N : ℕ) (k : Fin (N+1)) : UnitOn (hat N k) :=
  fun _ _ => ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _ (by positivity))⟩

theorem hat_zero {N : ℕ} (hN : 1 ≤ N) (k : Fin (N+1)) (t : ℝ)
    (ht : 1 / (N : ℝ) ≤ |t - center N k|) : hat N k t = 0 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  exact max_eq_left (sub_nonpos.mpr (by rw [mul_comm]; exact (div_le_iff₀ hp).mp ht))

private theorem tent_diff (x : ℝ) : max 0 (1 - |x|) = clip (x+1) - clip x := by
  rcases le_total x 0 with h | h
  · rw [clip_zero h,sub_zero,abs_of_nonpos h,sub_neg_eq_add,add_comm 1,clip,
      min_eq_right (max_le zero_le_one (by linarith))]
  · rw [clip_one (by linarith : 1 ≤ x+1),abs_of_nonneg h,clip,max_eq_right h]
    rcases le_total x 1 with h' | h'
    · rw [min_eq_right h',max_eq_right (sub_nonneg.mpr h')]
    · rw [min_eq_left h',sub_self,max_eq_left (sub_nonpos.mpr h')]

theorem hat_sum {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ I) :
    ∑ k : Fin (N+1), hat N k t = 1 := by
  have hp : (0 : ℝ) < N := by exact_mod_cast hN
  let v := fun i : ℕ => clip ((i : ℝ) - N*t)
  have he (k : Fin (N+1)) : hat N k t = v (k.val+1) - v k.val := by
    have h : (N : ℝ) * |t - center N k| = |(k.val : ℝ) - N*t| := by
      rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,center,mul_sub,
        mul_div_cancel₀ _ hp.ne',abs_sub_comm]
    rw [hat,h,tent_diff]
    simp only [v,Nat.cast_add,Nat.cast_one]
    ring_nf
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => v (i+1) - v i),Finset.sum_range_sub]
  unfold v
  push_cast
  rw [clip_one (by nlinarith [ht.2] : 1 ≤ (N : ℝ) + 1 - N*t),
    clip_zero (by nlinarith [ht.1] : (0 : ℝ) - N*t ≤ 0),sub_zero]

theorem Window.child (hf : Window D f) {N : ℕ} (i : Fin (N+1)) :
    Window D (f * hat N i) := by
  refine ⟨hf.cont.mul (hat_cont N i),unit_mul hf.unit (hat_unit N i),?_⟩
  obtain ⟨δ,hδ,h⟩ := hf.avoids
  exact ⟨δ,hδ,fun t ht hn => by rw [Pi.mul_apply,h t ht hn,zero_mul]⟩

private theorem norm_diff_zero {a b : Test} (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (he : Set.EqOn a b I) : supNorm (a-b) = 0 := by
  refine le_antisymm (supNorm_le ?_) (supNorm_nonneg (ha.sub hb))
  intro t ht
  rw [Pi.sub_apply,he ht,sub_self,abs_zero]

private theorem M_congr (ε η : Bool) {a b : Test}
    (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    (ha : ContinuousOn a I) (hb : ContinuousOn b I)
    (ef : Set.EqOn f a I) (eg : Set.EqOn g b I) :
    O.Mlim ε η f g = O.Mlim ε η a b := by
  ext i j
  have h := (O.form ε η i j).lipschitz hf ha hg hb
  rw [norm_diff_zero hf ha ef,norm_diff_zero hg hb eg,zero_mul,mul_zero,add_zero] at h
  exact (div_left_inj' (by norm_num : (6:ℂ) ≠ 0)).mp (sub_eq_zero.mp (norm_le_zero_iff.mp h))

private theorem M_left_sum (ε η : Bool) {ι : Type} [Fintype ι] (v : ι → Test)
    (hv : ∀ i, ContinuousOn (v i) I) (hg : ContinuousOn g I) :
    O.Mlim ε η (fun t => ∑ i, v i t) g = ∑ i, O.Mlim ε η (v i) g := by
  refine finite_sum_map (fun a => O.Mlim ε η a g) ?_ ?_ _ v hv
  · simpa using O.left ε η hg hg hg 0 0
  · intro a b ha hb
    simpa only [one_mul,Complex.ofReal_one,one_smul] using O.left ε η ha hb hg 1 1

private theorem M_right_sum (ε η : Bool) {ι : Type} [Fintype ι] (v : ι → Test)
    (hv : ∀ i, ContinuousOn (v i) I) (hf : ContinuousOn f I) :
    O.Mlim ε η f (fun t => ∑ i, v i t) = ∑ i, O.Mlim ε η f (v i) := by
  refine finite_sum_map (O.Mlim ε η f) ?_ ?_ _ v hv
  · simpa using O.right ε η hf hf hf 0 0
  · intro a b ha hb
    simpa only [one_mul,Complex.ofReal_one,one_smul] using O.right ε η hf ha hb 1 1

abbrev Cell (N : ℕ) := Fin (N+1) × Fin (N+1)

theorem M_split (ε η : Bool) (hf : ContinuousOn f I) (hg : ContinuousOn g I)
    {N : ℕ} (hN : 1 ≤ N) :
    O.Mlim ε η f g = ∑ k : Cell N, O.Mlim ε η (f * hat N k.1) (g * hat N k.2) := by
  let v := fun a : Test => fun i : Fin (N+1) => a * hat N i
  have hc {a : Test} (ha : ContinuousOn a I) (i) : ContinuousOn (v a i) I :=
    ha.mul (hat_cont _ _)
  have he (a : Test) : Set.EqOn a (fun t => ∑ i, v a i t) I := by
    intro t ht
    simp only [v,Pi.mul_apply,← Finset.mul_sum,hat_sum hN ht,mul_one]
  rw [M_congr O ε η hf hg (continuousOn_finset_sum _ fun i _ => hc hf i)
    (continuousOn_finset_sum _ fun i _ => hc hg i) (he f) (he g),
    M_left_sum O ε η (v f) (hc hf) (continuousOn_finset_sum _ fun i _ => hc hg i),
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => M_right_sum O ε η (v g) (hc hg) (hc hf i)

include O in
theorem lambda_split (hf : Window W f) (hg : Window W g) {N : ℕ} (hN : 1 ≤ N) :
    Λ L f g = ∑ k : Cell N, Λ L (f * hat N k.1) (g * hat N k.2) := by
  have h (k : Cell N) := O.sum (hf.child k.1).cont (hg.child k.2).cont
    (hf.child k.1).avoids (hg.child k.2).avoids
  unfold Λ
  rw [← O.sum hf.cont hg.cont hf.avoids hg.avoids]
  simp_rw [← h]
  conv_lhs =>
    enter [1,1,2,ε,2,η]
    rw [M_split O ε η hf.cont hg.cont hN]
  rw [← Complex.re_sum,← Matrix.trace_sum]
  congr 2
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun k : Cell N =>
    fun ε => ∑ η, O.Mlim ε η (f * hat N k.1) (g * hat N k.2))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem weighted_choice {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (hb : ∀ i, 0 ≤ b i) (hz : ∀ i, b i = 0 → a i = 0) (hp : 0 < ∑ i, b i) :
    ∃ i, 0 < b i ∧ (∑ j, a j) / (∑ j, b j) ≤ a i / b i := by
  let r := (∑ j, a j) / (∑ j, b j)
  by_contra! hn
  have hl (i) (hi : 0 < b i) : a i < r * b i := (div_lt_iff₀ hi).mp (hn i hi)
  obtain ⟨i,hi⟩ := positive_term hp
  have h : ∑ i, a i < ∑ i, r * b i := by
    refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i,Finset.mem_univ i,hl i hi⟩
    rcases (hb j).eq_or_lt with hj | hj
    · rw [hz j hj.symm,← hj,mul_zero]
    · exact (hl j hj).le
  rw [← Finset.mul_sum,show r * (∑ i, b i) = ∑ i, a i from div_mul_cancel₀ _ hp.ne'] at h
  exact lt_irrefl _ h

def ratio (ε η : Bool) (θ : Idx L → ℂ) (f g : Test) : ℝ :=
  reading θ (O.Mlim ε η f g) / Λ L f g

theorem refine_window (ε η : Bool) (θ : Idx L → ℂ)
    (hs : W ⊆ D) (hf : Window D f) (hg : Window D g) (hp : 0 < Λ L f g)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ k : Cell N, 0 < Λ L (f * hat N k.1) (g * hat N k.2) ∧
      ratio O ε η θ f g ≤ ratio O ε η θ (f * hat N k.1) (g * hat N k.2) := by
  have Hf := hf.subset hs
  have Hg := hg.subset hs
  have e := lambda_split O Hf Hg hN
  rw [e] at hp
  unfold ratio
  rw [M_split O ε η hf.cont hg.cont hN,reading_sum,e]
  exact weighted_choice _ _ (fun k => (mu1_trace L (Hf.child k.1).cont
    (Hg.child k.2).cont (Hf.child k.1).nn (Hg.child k.2).nn).2)
    (fun k hz => zero_reading O ε η (Hf.child k.1) (Hg.child k.2) hz θ) hp

/-! ### 迭代细分及两侧的极限位置 -/

/-- (3.2) 只需用于压缩基的一个正对角元。 -/
theorem nu_pos (hf : Window D f) (hg : Window D g) (hp : 0 < Λ L f g) :
    0 < L.ν f ∧ 0 < L.ν g := by
  rw [Λ,Matrix.trace,Complex.re_sum] at hp
  obtain ⟨i,hi⟩ := positive_term hp
  let z : Vec := L07.basis₁ L i
  have he : (μ₁ L f g i i).re = L.μ_z f g z := by
    simp only [μ₁,compress,Matrix.of_apply,JointLimit.μ_z,L06.μ_z,quad,z,
      Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,mul_assoc]
  change 0 < (μ₁ L f g i i).re at hi
  rw [he] at hi
  exact lt_min_iff.mp (pos_of_mul_pos_right
    (hi.trans_le (L.margin hf.cont hg.cont hf.unit hg.unit z).2)
    (by unfold mass; positivity))

def grid (l : ℕ) : ℕ := 2 ^ (l + 1)
def width (l : ℕ) : ℝ := 1 / (grid l : ℝ)

theorem grid_pos (l : ℕ) : 1 ≤ grid l := Nat.one_le_pow _ _ (by decide)

theorem width_zero : Tendsto width atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
    (tendsto_add_atTop_nat 1)
  unfold width
  simpa only [grid,Nat.cast_pow,Nat.cast_ofNat,one_div,Function.comp_def]
    using (tendsto_inv_atTop_zero.comp h)

def Nested (v : ℕ → Test) : Prop :=
  ∀ ⦃m n : ℕ⦄, m ≤ n → ∀ t : ℝ, v m t = 0 → v n t = 0

def Shrinks (v : ℕ → Test) (x : ℝ) : Prop :=
  ∀ r > 0, ∀ᶠ l in atTop, ∀ t ∈ I, r ≤ |t - x| → v l t = 0

def Localized (v : ℕ → Test) (c : ℕ → ℝ) : Prop :=
  ∀ l t, width l ≤ |t - c l| → v l t = 0

private theorem nested_of_step {v : ℕ → Test}
    (h : ∀ l t, v l t = 0 → v (l+1) t = 0) : Nested v := by
  intro m n hmn t ht
  induction n, hmn using Nat.le_induction with
  | base => exact ht
  | succ n _ ih => exact h n t ih

private structure Pair (L : JointLimit F X p u cols) (D : Finset ℝ) where
  left : Test
  right : Test
  hf : Window D left
  hg : Window D right
  pos : 0 < Λ L left right

private theorem recursion {α : Type} (a : α) (step : ℕ → α → α) :
    ∃ v : ℕ → α, v 0 = a ∧ ∀ l, v (l+1) = step l (v l) :=
  ⟨Nat.rec a step,rfl,fun _ => rfl⟩

private theorem iterate_windows (ε η : Bool) (θ : Idx L → ℂ) (hs : W ⊆ D)
    (a : Pair L D) :
    ∃ (b : ℕ → Pair L D) (c e : ℕ → ℝ),
      Nested (fun l => (b l).left) ∧ Nested (fun l => (b l).right) ∧
      Localized (fun l => (b l).left) c ∧ Localized (fun l => (b l).right) e ∧
      Monotone (fun l => ratio O ε η θ (b l).left (b l).right) ∧
      ∀ l, ratio O ε η θ a.left a.right ≤ ratio O ε η θ (b l).left (b l).right := by
  let R := fun b : Pair L D => ratio O ε η θ b.left b.right
  have step (l : ℕ) (b : Pair L D) :
      ∃ (b' : Pair L D) (x y : ℝ), R b ≤ R b' ∧
        (∀ t, b.left t = 0 → b'.left t = 0) ∧ (∀ t, b.right t = 0 → b'.right t = 0) ∧
        (∀ t, width l ≤ |t - x| → b'.left t = 0) ∧
        (∀ t, width l ≤ |t - y| → b'.right t = 0) := by
    obtain ⟨k,hk,hr⟩ := refine_window O ε η θ hs b.hf b.hg b.pos (grid_pos l)
    refine ⟨⟨_,_,b.hf.child k.1,b.hg.child k.2,hk⟩,center _ k.1,center _ k.2,hr,?_,?_,?_,?_⟩
    · exact fun t ht => mul_eq_zero_of_left ht (hat _ k.1 t)
    · exact fun t ht => mul_eq_zero_of_left ht (hat _ k.2 t)
    · exact fun t ht => mul_eq_zero_of_right (b.left t) (hat_zero (grid_pos l) k.1 t ht)
    · exact fun t ht => mul_eq_zero_of_right (b.right t) (hat_zero (grid_pos l) k.2 t ht)
  choose nextPair x y spec using step
  obtain ⟨seq,h0,hsucc⟩ := recursion a nextPair
  have hs' (l : ℕ) := spec l (seq l)
  simp_rw [← hsucc] at hs'
  have mono : Monotone (fun l => R (seq l)) :=
    monotone_nat_of_le_succ fun l => (hs' l).1
  refine ⟨fun l => seq (l+1),fun l => x l (seq l),fun l => y l (seq l),?_,?_,?_,?_,
    fun _ _ h => mono (Nat.succ_le_succ h),fun l => h0 ▸ mono (Nat.zero_le (l+1))⟩
  · exact nested_of_step fun l => (hs' (l+1)).2.1
  · exact nested_of_step fun l => (hs' (l+1)).2.2.1
  · exact fun l => (hs' l).2.2.2.1
  · exact fun l => (hs' l).2.2.2.2

/-- 非零点的任一聚点均落在每个先前网格窗的闭区间内，
    因而整列中心趋于它。隔离禁表只用第一层的统一半径。 -/
theorem locate {v : ℕ → Test} {c : ℕ → ℝ} (h : ∀ l, Window D (v l))
    (hn : Nested v) (hl : Localized v c) (hp : ∀ l, 0 < L.ν (v l)) :
    ∃ x ∈ I, x ∉ D ∧ Tendsto c atTop (𝓝 x) ∧ Shrinks v x ∧ IsSupportPoint L x := by
  have ex (l : ℕ) : ∃ t ∈ I, v l t ≠ 0 := by
    by_contra! he
    have hz := L.state.mono (h l).cont (continuousOn_const (c := (0 : ℝ)))
      (fun t ht => (he t ht).le)
    rw [L.state.const] at hz
    exact not_le.mpr (hp l) hz
  choose t ht ht' using ex
  obtain ⟨x,hx,φ,hφ,hlim⟩ := isCompact_Icc.tendsto_subseq ht
  have nz (m n : ℕ) (hmn : m ≤ n) : v m (t n) ≠ 0 := fun hz => ht' n (hn hmn _ hz)
  have bound (m : ℕ) : |x - c m| ≤ width m := by
    apply le_of_tendsto (hlim.sub_const (c m)).abs
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop m)] with n hm
    exact le_of_not_gt fun hlt => nz m (φ n) hm (hl m _ hlt.le)
  have out : x ∉ D := by
    intro hxD
    obtain ⟨δ,hδ,ha⟩ := (h 0).avoids
    obtain ⟨n,he⟩ := (Metric.tendsto_nhds.mp hlim δ hδ).exists
    rw [Real.dist_eq] at he
    exact nz 0 (φ n) (Nat.zero_le _) (ha _ (ht _) ⟨x,hxD,he⟩)
  have hc : Tendsto c atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro r hr
    filter_upwards [width_zero.eventually (gt_mem_nhds hr)] with m hm
    rw [Real.dist_eq,abs_sub_comm]
    exact (bound m).trans_lt hm
  have sh : Shrinks v x := by
    intro r hr
    filter_upwards [width_zero.eventually (gt_mem_nhds (half_pos hr))] with m hm t _ ht
    apply hl
    change width m < r / 2 at hm
    linarith [abs_sub_le t (c m) x,abs_sub_comm x (c m),bound m]
  refine ⟨x,hx,out,hc,sh,hx,fun r hr => ?_⟩
  obtain ⟨l,he⟩ := (sh r hr).exists
  exact ⟨v l,(h l).cont,(h l).unit,he,hp l⟩

/-! ### 归一矩阵的紧性和严格正读数 -/

/-- 写成 Gram 矩阵，在列向量上应用 Cauchy–Schwarz。 -/
theorem entry_bound {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (ha : A.PosSemidef) (hu : (1 - A).PosSemidef) (i j : Fin n) : ‖A i j‖ ≤ 1 := by
  obtain ⟨B,hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp ha
  let v : Fin n → EuclideanSpace ℂ (Fin n) :=
    fun i => (WithLp.equiv 2 _).symm fun k => B k i
  have he (i j : Fin n) : A i j = inner (𝕜 := ℂ) (v i) (v j) := by
    rw [hB,Matrix.mul_apply,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    simp only [dotProduct,v,Equiv.apply_symm_apply,Pi.star_apply,Matrix.conjTranspose_apply]
  have hv (k : Fin n) : ‖v k‖ ≤ 1 := by
    have h := (Complex.nonneg_iff.mp (diag_nonneg hu k)).1
    rw [Matrix.sub_apply,Matrix.one_apply_eq,Complex.sub_re,Complex.one_re,he,
      inner_self_eq_norm_sq_to_K] at h
    change 0 ≤ 1 - ((‖v k‖ : ℂ) ^ 2).re at h
    rw [← Complex.ofReal_pow,Complex.ofReal_re] at h
    nlinarith
  rw [he]
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans (mul_le_one₀ (hv i) (norm_nonneg _) (hv j))

theorem matrix_subseq {n : ℕ} (Q : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ l, (Q l).PosSemidef ∧ (1 - Q l).PosSemidef) :
    ∃ (A : Matrix (Fin n) (Fin n) ℂ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      Tendsto (fun l => Q (ψ l)) atTop (𝓝 A) ∧ A.PosSemidef ∧ (1 - A).PosSemidef := by
  have hc : IsCompact {a : Fin n → Fin n → ℂ | ∀ i j, a i j ∈ Metric.closedBall 0 1} :=
    isCompact_pi_infinite fun _ => isCompact_pi_infinite fun _ => isCompact_closedBall _ _
  obtain ⟨A,_,ψ,hψ,ht⟩ := hc.tendsto_subseq (x := fun l i j => Q l i j) (by
    intro l i j
    rw [Metric.mem_closedBall,dist_zero_right]
    exact entry_bound (h l).1 (h l).2 i j)
  have lim : Tendsto (fun l => Q (ψ l)) atTop (𝓝 (Matrix.of A)) := ht
  exact ⟨_,ψ,hψ,lim,psd_limit lim (fun l => (h _).1),
    psd_limit (lim.const_sub 1) (fun l => (h _).2)⟩

private theorem reading_tendsto {n : ℕ} {Q : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {A : Matrix (Fin n) (Fin n) ℂ} (z : Fin n → ℂ) (h : Tendsto Q atTop (𝓝 A)) :
    Tendsto (fun l => reading z (Q l)) atTop (𝓝 (reading z A)) := by
  have ent (i j : Fin n) : Tendsto (fun k => Q k i j) atTop (𝓝 (A i j)) :=
    ((continuous_apply_apply i j).tendsto _).comp h
  simp only [reading,Matrix.mulVec,dotProduct,Finset.mul_sum]
  apply (Complex.continuous_re.tendsto _).comp
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    ((ent i j).mul_const (z j)).const_mul (star z i)

def quotientMat (ε η : Bool) (f g : Test) : Sq L :=
  (Λ L f g : ℂ)⁻¹ • O.Mlim ε η f g

theorem reading_quotient (ε η : Bool) (θ : Idx L → ℂ) (f g : Test) :
    reading θ (quotientMat O ε η f g) = ratio O ε η θ f g := by
  rw [quotientMat,ratio,reading,reading,Matrix.smul_mulVec_assoc,dotProduct_smul,
    smul_eq_mul,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,div_eq_mul_inv,mul_comm]


/-! ### L33 可直接使用的取向、坐标和窗口 -/

/-- 两侧共用同一个矩阵收敛子列。没有对 x 和 y 施加互异条件。 -/
structure Position (D : Finset ℝ) (θ : Idx L → ℂ) where
  x : ℝ
  y : ℝ
  hx : x ∈ I
  hy : y ∈ I
  hxD : x ∉ D
  hyD : y ∉ D
  ε : Bool
  η : Bool
  mat : Sq L
  psd : mat.PosSemidef
  le_one : (1 - mat).PosSemidef
  pos : 0 < (dotProduct (star θ) (mat *ᵥ θ)).re
  supp_x : IsSupportPoint L x
  supp_y : IsSupportPoint L y
  f : ℕ → Test
  g : ℕ → Test
  hf : ∀ l, Window D (f l)
  hg : ∀ l, Window D (g l)
  lambda_pos : ∀ l, 0 < Λ L (f l) (g l)
  nested_f : Nested f
  nested_g : Nested g
  shrink_f : Shrinks f x
  shrink_g : Shrinks g y
  centers_f : ∃ c, Localized f c ∧ Tendsto c atTop (𝓝 x)
  centers_g : ∃ c, Localized g c ∧ Tendsto c atTop (𝓝 y)
  ratio_pos : ∀ l, 0 < ratio O ε η θ (f l) (g l)
  ratio_mono : Monotone (fun l => ratio O ε η θ (f l) (g l))
  tendsto : Tendsto (fun l => (Λ L (f l) (g l) : ℂ)⁻¹ • O.Mlim ε η (f l) (g l))
    atTop (𝓝 mat)

theorem Localized.subseq {v : ℕ → Test} {c : ℕ → ℝ} {ψ : ℕ → ℕ}
    (h : Localized v c) (hψ : StrictMono ψ) :
    Localized (fun l => v (ψ l)) (fun l => c (ψ l)) := by
  intro l t ht
  have he : grid l ≤ grid (ψ l) :=
    Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (hψ.id_le l))
  have hm : width (ψ l) ≤ width l :=
    one_div_le_one_div_of_le (by exact_mod_cast grid_pos l : (0 : ℝ) < grid l)
      (by exact_mod_cast he)
  exact h _ _ (hm.trans ht)

theorem find_position (hs : W ⊆ D) (hD : L07.InUnit D) (hne : θ ≠ 0) :
    Nonempty (Position O D θ) := by
  obtain ⟨a,ha,hp,ε,η,hq⟩ := start_window O hs hD hne
  have hstart : 0 < ratio O ε η θ a a := div_pos hq hp
  obtain ⟨b,c,e,nf,ng,lf,lg,mono,lower⟩ :=
    iterate_windows O ε η θ hs ⟨a,a,ha,ha,hp⟩
  have hν (l : ℕ) := nu_pos (b l).hf (b l).hg (b l).pos
  obtain ⟨x,hx,hxD,hc,sf,sx⟩ :=
    locate (fun l => (b l).hf) nf lf (fun l => (hν l).1)
  obtain ⟨y,hy,hyD,he,sg,sy⟩ :=
    locate (fun l => (b l).hg) ng lg (fun l => (hν l).2)
  let Q := fun l => quotientMat O ε η (b l).left (b l).right
  have hQ (l : ℕ) : (Q l).PosSemidef ∧ (1 - Q l).PosSemidef := by
    have hf := (b l).hf.subset hs
    have hg := (b l).hg.subset hs
    exact O.normalized ε η hf.cont hg.cont hf.nn hg.nn hf.avoids hg.avoids (b l).pos
  obtain ⟨A,ψ,hψ,lim,psd,hu⟩ := matrix_subseq Q hQ
  have pos : 0 < reading θ A := by
    refine hstart.trans_le (ge_of_tendsto (reading_tendsto θ lim) ?_)
    refine Eventually.of_forall fun l => ?_
    unfold Q
    rw [reading_quotient]
    exact lower _
  exact ⟨{
    x := x, y := y, hx := hx, hy := hy, hxD := hxD, hyD := hyD
    ε := ε, η := η, mat := A, psd := psd, le_one := hu, pos := pos
    supp_x := sx, supp_y := sy
    f := fun l => (b (ψ l)).left
    g := fun l => (b (ψ l)).right
    hf := fun _ => (b _).hf
    hg := fun _ => (b _).hg
    lambda_pos := fun _ => (b _).pos
    nested_f := fun _ _ h => nf (hψ.monotone h)
    nested_g := fun _ _ h => ng (hψ.monotone h)
    shrink_f := fun _ hr => hψ.tendsto_atTop.eventually (sf _ hr)
    shrink_g := fun _ hr => hψ.tendsto_atTop.eventually (sg _ hr)
    centers_f := ⟨_,lf.subseq hψ,hc.comp hψ.tendsto_atTop⟩
    centers_g := ⟨_,lg.subseq hψ,he.comp hψ.tendsto_atTop⟩
    ratio_pos := fun _ => hstart.trans_le (lower _)
    ratio_mono := mono.comp hψ.monotone
    tendsto := lim }⟩

namespace Position
variable {O} (P : Position O D θ)

theorem nu_f (l : ℕ) : 0 < L.ν (P.f l) :=
  (nu_pos (P.hf l) (P.hg l) (P.lambda_pos l)).1

theorem nu_g (l : ℕ) : 0 < L.ν (P.g l) :=
  (nu_pos (P.hf l) (P.hg l) (P.lambda_pos l)).2

theorem controls (hs : forbiddenBase L W ⊆ D) :
    ∃ φx φy, (ControlAt P.x φx ∧ L.ν φx < atomLimit) ∧
      (ControlAt P.y φy ∧ L.ν φy < atomLimit) := by
  have sub : bigAtoms L atomLimit ⊆ D := Finset.Subset.trans Finset.subset_union_right hs
  obtain ⟨φx,hx⟩ := (bigAtoms_spec L atomLimit_pos).2 P.x P.hx (fun h => P.hxD (sub h))
  obtain ⟨φy,hy⟩ := (bigAtoms_spec L atomLimit_pos).2 P.y P.hy (fun h => P.hyD (sub h))
  exact ⟨φx,φy,hx,hy⟩

end Position

/-- 把所有大原子及已选过的横纵坐标放入同一张禁表后，仍可找正读数位置。 -/
theorem result (hs : forbiddenBase L W ⊆ D) (hD : L07.InUnit D) (hne : θ ≠ 0) :
    ∃ (P : Position O D θ) (φx φy : Test),
      (ControlAt P.x φx ∧ L.ν φx < atomLimit) ∧
      (ControlAt P.y φy ∧ L.ν φy < atomLimit) := by
  obtain ⟨P⟩ := find_position O (Finset.Subset.trans Finset.subset_union_left hs) hD hne
  exact ⟨P,P.controls hs⟩

end
end Compression.Work.L32

