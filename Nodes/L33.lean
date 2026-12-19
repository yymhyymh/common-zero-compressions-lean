import Approved
import Nodes.L32
import Nodes.U39

/-! 下册 §§8.7–8.8。列对按 (右列 i, 左列 j) 编号。单次的两个坐标可以重合。
零尾权只在本节的参考点使用。主声明 result 依赖 L32.result，登记项 S01、P03。
给定 L06.JointLimit、L07.ExceptionalData、L31.Layers、L31.OrientationLimits 及 s₀ > 0，
无待补前置。核查命令为 python node.py check L33。
对 R : ReferenceModel O，用 R.A.eq84、R.A.budget、R.grid.sparse_interpolation、
R.eq85 和 R.eq85_flat 读出结论。R.grid.left.perturb 和右侧同名定理提供 U39 接口。 -/
open Compression Compression.Book Compression.Library
open scoped ComplexOrder Matrix
namespace Compression.Work.L33
noncomputable section
open L06 L31 L32
set_option autoImplicit false
set_option maxHeartbeats 1000000

section Kernel
variable {s : ℕ} {B D : Matrix (Fin s) (Fin s) ℂ}

/-- 正半定矩阵的零二次型判别使用 mathlib 中的 Cᴴ C 分解。 -/
theorem mulVec_add_zero_iff (hB : B.PosSemidef) (hD : D.PosSemidef) (θ : Fin s → ℂ) :
    (B + D) *ᵥ θ = 0 ↔ B *ᵥ θ = 0 ∧ D *ᵥ θ = 0 := by
  rw [← (hB.add hD).dotProduct_mulVec_zero_iff, Matrix.add_mulVec, dotProduct_add,
    ← hB.dotProduct_mulVec_zero_iff, ← hD.dotProduct_mulVec_zero_iff]
  exact add_eq_zero_iff_of_nonneg (hB.2 θ) (hD.2 θ)

theorem ker_add (hB : B.PosSemidef) (hD : D.PosSemidef) :
    LinearMap.ker (B + D).mulVecLin =
      LinearMap.ker B.mulVecLin ⊓ LinearMap.ker D.mulVecLin := by
  ext θ
  exact mulVec_add_zero_iff hB hD θ

theorem kernel_drop (hB : B.PosSemidef) (hD : D.PosSemidef)
    {θ : Fin s → ℂ} (hθ : B *ᵥ θ = 0) (hp : 0 < (star θ ⬝ᵥ (D *ᵥ θ)).re) :
    Module.finrank ℂ (LinearMap.ker (B + D).mulVecLin) <
      Module.finrank ℂ (LinearMap.ker B.mulVecLin) := by
  rw [ker_add hB hD]
  apply Submodule.finrank_lt_finrank_of_lt
  refine lt_of_le_of_ne inf_le_left fun e => ?_
  have h := e.ge
  have hd : D *ᵥ θ = 0 := (h (show θ ∈ LinearMap.ker B.mulVecLin from hθ)).2
  simp [hd] at hp

theorem def_of_trivial_kernel (hB : B.PosSemidef)
    (h : ¬ ∃ θ : Fin s → ℂ, θ ≠ 0 ∧ B *ᵥ θ = 0) : B.PosDef := by
  refine ⟨hB.1, fun θ hθ => lt_of_le_of_ne (hB.2 θ) fun e => ?_⟩
  exact h ⟨θ,hθ,(hB.dotProduct_mulVec_zero_iff θ).mp e.symm⟩
end Kernel

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {p u : M} {cols : Fin 2 → M}
  {L : JointLimit F X p u cols} {W : Finset ℝ} {d : Layers L W}
  {O : OrientationLimits d}

abbrev Pair := Fin 5 × Fin 5
abbrev n_ref : ℕ := 75

def actualLeftSign (j : Fin 5) (ε : Bool) : Bool := if j = Fin.last 4 then !ε else ε
def actualRightSign (i : Fin 5) (η : Bool) : Bool := if i = Fin.last 4 then !η else η

structure SampleItem (O : OrientationLimits d) where
  step : Finset ℝ
  base : forbiddenBase L W ⊆ step
  unit : L07.InUnit step
  θ : Idx L → ℂ
  ne : θ ≠ 0
  P : Position O step θ
  φx : Test
  φy : Test
  ctrlX : ControlAt P.x φx ∧ L.ν φx < atomLimit
  ctrlY : ControlAt P.y φy ∧ L.ν φy < atomLimit

def SampleItem.pts (a : SampleItem O) : Finset ℝ := {a.P.x, a.P.y}

theorem SampleItem.inside (a : SampleItem O) : L07.InUnit a.pts := by
  intro z hz
  simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact a.P.hx
  · exact a.P.hy

theorem SampleItem.avoid (a : SampleItem O) : Disjoint a.pts a.step := by
  rw [Finset.disjoint_left]
  intro z hz
  simp only [pts, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl
  · exact a.P.hxD
  · exact a.P.hyD

private theorem direction (hs : 0 < L07.s₀ L) : ∃ θ : Idx L → ℂ, θ ≠ 0 :=
  ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨0,hs⟩)⟩

private theorem separate_cons {α : Type*} {n : ℕ} (f : α → Finset ℝ)
    (a : α) (v : Fin n → α) (hv : Pairwise (fun i j => Disjoint (f (v i)) (f (v j))))
    (ha : ∀ j, Disjoint (f (v j)) (f a)) :
    Pairwise (fun i j => Disjoint (f (Fin.cons (α := fun _ => α) a v i)) (f (Fin.cons (α := fun _ => α) a v j))) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [Fin.cons_zero, Fin.cons_succ]
  · exact fun h => (h rfl).elim
  · exact fun _ => (ha _).symm
  · exact fun _ => ha _
  · exact fun h => hv (fun e => h (congrArg Fin.succ e))

/-- 只对当前核维数作强归纳。递归调用的禁表同时增加两个坐标。 -/
private theorem finish_pair (O : OrientationLimits d) (k : ℕ)
    (B : Sq L) (hB : B.PosSemidef) (hk : Module.finrank ℂ (LinearMap.ker B.mulVecLin) ≤ k)
    (D : Finset ℝ) (hb : forbiddenBase L W ⊆ D) (hu : L07.InUnit D) :
    ∃ (n : ℕ) (v : Fin n → SampleItem O), n ≤ k ∧
      (∀ i, Disjoint (v i).pts D) ∧
      Pairwise (fun i j => Disjoint (v i).pts (v j).pts) ∧
      (B + ∑ i, (v i).P.mat).PosDef := by
  induction k using Nat.strong_induction_on generalizing B D with
  | h k ih =>
    by_cases he : ∃ θ : Idx L → ℂ, θ ≠ 0 ∧ B *ᵥ θ = 0
    · obtain ⟨θ,hn,hθ⟩ := he
      obtain ⟨P,x,y,hx,hy⟩ := L32.result O hb hu hn
      let a : SampleItem O := ⟨D,hb,hu,θ,hn,P,x,y,hx,hy⟩
      have drop := (kernel_drop hB P.psd hθ P.pos).trans_le hk
      obtain ⟨n,v,hnv,hv,sep,pd⟩ := ih _ drop (B + P.mat) (hB.add P.psd) le_rfl
        (D ∪ a.pts) (hb.trans Finset.subset_union_left) (hu.union a.inside)
      refine ⟨n+1, Fin.cons a v, Nat.succ_le_of_lt (hnv.trans_lt drop), ?_,
        separate_cons SampleItem.pts a v sep (fun i => (hv i).mono_right Finset.subset_union_right), ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => exact a.avoid
        | succ i => simpa only [Fin.cons_succ] using (hv i).mono_right Finset.subset_union_left
      · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ← add_assoc]
        exact pd
    · refine ⟨0, Fin.elim0, Nat.zero_le _, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i, ?_⟩
      simpa using def_of_trivial_kernel hB he

structure Batch (O : OrientationLimits d) where
  len : ℕ
  item : Fin len → SampleItem O
  pos : 0 < len
  bound : len ≤ L07.s₀ L
  sep : Pairwise (fun i j => Disjoint (item i).pts (item j).pts)
  pd : (∑ i, (item i).P.mat).PosDef

def Batch.pts (a : Batch O) : Finset ℝ := Finset.univ.biUnion fun i => (a.item i).pts

theorem Batch.sub (a : Batch O) (i : Fin a.len) : (a.item i).pts ⊆ a.pts :=
  Finset.subset_biUnion_of_mem (fun j => (a.item j).pts) (Finset.mem_univ i)

theorem Batch.inside (a : Batch O) : L07.InUnit a.pts := by
  intro z hz
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
  exact (a.item i).inside z hi

theorem single_pair (O : OrientationLimits d) (hs : 0 < L07.s₀ L)
    (D : Finset ℝ) (hb : forbiddenBase L W ⊆ D) (hu : L07.InUnit D) :
    ∃ a : Batch O, Disjoint a.pts D := by
  have hdim : Module.finrank ℂ (LinearMap.ker (0 : Sq L).mulVecLin) ≤ L07.s₀ L := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      (LinearMap.ker (0 : Sq L).mulVecLin).finrank_le
  obtain ⟨n,v,hn,hv,sep,hpd⟩ := finish_pair O _ 0 Matrix.PosSemidef.zero hdim D hb hu
  rw [zero_add] at hpd
  have hp : 0 < n := by
    by_contra! h
    have hn0 := Nat.eq_zero_of_le_zero h
    subst n
    obtain ⟨θ,hθ⟩ := direction hs
    simpa using hpd.2 θ hθ
  refine ⟨⟨n,v,hp,hn,sep,hpd⟩, Finset.disjoint_left.mpr ?_⟩
  intro z hz
  obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hz
  exact Finset.disjoint_left.mp (hv i) hi

/-- 固定次序逐项选择。递归尾部避开首项的全部坐标。 -/
private theorem many {α : Type*} (f : α → Finset ℝ) (hu : ∀ a, L07.InUnit (f a))
    (base : Finset ℝ) (pick : ∀ D, base ⊆ D → L07.InUnit D → ∃ a, Disjoint (f a) D)
    (n : ℕ) (D : Finset ℝ) (hb : base ⊆ D) (hd : L07.InUnit D) :
    ∃ v : Fin n → α, (∀ i, Disjoint (f (v i)) D) ∧
      Pairwise (fun i j => Disjoint (f (v i)) (f (v j))) := by
  induction n generalizing D with
  | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := pick D hb hd
    obtain ⟨v,hv,sep⟩ := ih (D ∪ f a) (hb.trans Finset.subset_union_left) (hd.union (hu a))
    refine ⟨Fin.cons a v, ?_, separate_cons f a v sep
      (fun i => (hv i).mono_right Finset.subset_union_right)⟩
    intro i
    cases i using Fin.cases with
    | zero => exact ha
    | succ i => simpa only [Fin.cons_succ] using (hv i).mono_right Finset.subset_union_left

structure Allocation (O : OrientationLimits d) where
  group : Pair → Batch O
  sep : Pairwise (fun i j => Disjoint (group i).pts (group j).pts)

theorem allocate (H : L07.ExceptionalData L W) (O : OrientationLimits d)
    (hs : 0 < L07.s₀ L) : Nonempty (Allocation O) := by
  obtain ⟨v,_,sep⟩ := many Batch.pts Batch.inside _ (single_pair O hs) 25 _
    (Finset.Subset.refl _) (forbiddenBase_inUnit H)
  let e : Pair ≃ Fin 25 := finProdFinEquiv
  exact ⟨⟨fun q => v (e q), fun {_ _} h => sep (e.injective.ne h)⟩⟩

namespace Allocation
variable (A : Allocation O)

abbrev T (i j : Fin 5) := A.group (i,j)
abbrev SampleIdx := Σ q : Pair, Fin (A.group q).len
abbrev atPair (i j : Fin 5) (t : Fin (A.T i j).len) : A.SampleIdx := ⟨(i,j),t⟩
def sample (t : A.SampleIdx) := (A.group t.1).item t.2
def x (t : A.SampleIdx) := (A.sample t).P.x
def y (t : A.SampleIdx) := (A.sample t).P.y
def N_tot := ∑ i : Fin 5, ∑ j : Fin 5, (A.T i j).len

theorem card : Fintype.card A.SampleIdx = A.N_tot := by
  simp only [SampleIdx, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_prod_type, N_tot, T]

theorem budget : A.N_tot ≤ 25 * L07.s₀ L ∧ 25 * L07.s₀ L ≤ n_ref := by
  constructor
  · calc
      _ ≤ ∑ _i : Fin 5, ∑ _j : Fin 5, L07.s₀ L :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (A.T i j).bound
      _ = _ := by simp; ring
  · exact Nat.mul_le_mul_left 25 (L07.finrank_V₁_le L)

/-- 式 (8.4)，保留每一对的非空性和长度上界。 -/
theorem eq84 (i j : Fin 5) :
    0 < (A.T i j).len ∧ (A.T i j).len ≤ L07.s₀ L ∧
    (∑ t, ((A.T i j).item t).P.mat).PosDef :=
  ⟨(A.T i j).pos,(A.T i j).bound,(A.T i j).pd⟩

theorem eq84_re (i j : Fin 5) (z : Idx L → ℂ) (hz : z ≠ 0) :
    0 < (star z ⬝ᵥ ((∑ t, ((A.T i j).item t).P.mat) *ᵥ z)).re :=
  (Complex.pos_iff.mp ((A.T i j).pd.2 z hz)).1

theorem separated : Pairwise (fun t u => Disjoint (A.sample t).pts (A.sample u).pts) := by
  rintro ⟨q,i⟩ ⟨r,j⟩ h
  by_cases he : q = r
  · subst r
    exact (A.group q).sep fun e => h (congrArg (Sigma.mk q) e)
  · exact (A.sep he).mono ((A.group q).sub i) ((A.group r).sub j)

theorem x_mem (t : A.SampleIdx) : A.x t ∈ (A.sample t).pts := by simp [x,SampleItem.pts]
theorem y_mem (t : A.SampleIdx) : A.y t ∈ (A.sample t).pts := by simp [y,SampleItem.pts]

theorem inj {f : A.SampleIdx → ℝ} (hf : ∀ t, f t ∈ (A.sample t).pts) :
    Function.Injective f := by
  intro t u e
  exact by_contra fun h => Finset.disjoint_left.mp (A.separated h) (hf t) (e.symm ▸ hf u)

theorem avoid_base (t : A.SampleIdx) :
    A.x t ∉ forbiddenBase L W ∧ A.y t ∉ forbiddenBase L W :=
  ⟨fun h => (A.sample t).P.hxD ((A.sample t).base h),
   fun h => (A.sample t).P.hyD ((A.sample t).base h)⟩

theorem injX : Function.Injective A.x := A.inj A.x_mem
theorem injY : Function.Injective A.y := A.inj A.y_mem

def pos : A.SampleIdx ↪ Fin n_ref :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [A.card, Fintype.card_fin]; exact A.budget.1.trans A.budget.2))

def slot (t : A.SampleIdx) : Fin (2*n_ref) := U37.front (A.pos t)

theorem slot_inj : Function.Injective A.slot := by
  intro t u e
  exact A.pos.injective (Fin.ext (show (A.pos t).val = (A.pos u).val from
    congrArg (fun r : Fin (2*n_ref) => r.val) e))

def used : Finset ℝ := Finset.univ.biUnion fun t => (A.sample t).pts

theorem used_unit : L07.InUnit A.used := by
  intro z hz
  obtain ⟨t,_,ht⟩ := Finset.mem_biUnion.mp hz
  exact (A.sample t).inside z ht

/-- 左右共用编号，但保留各自坐标。补点的横纵坐标也一起禁用。 -/
theorem fill (H : L07.ExceptionalData L W) (hs : 0 < L07.s₀ L) :
    ∃ v : Fin (2*n_ref) → SampleItem O, (∀ t, v (A.slot t) = A.sample t) ∧
      Pairwise (fun i j => Disjoint (v i).pts (v j).pts) := by
  classical
  obtain ⟨θ,hθ⟩ := direction hs
  have pick (D : Finset ℝ) (hb : forbiddenBase L W ⊆ D) (hu : L07.InUnit D) :
      ∃ a : SampleItem O, Disjoint a.pts D := by
    obtain ⟨P,x,y,hx,hy⟩ := L32.result O hb hu hθ
    let a : SampleItem O := ⟨D,hb,hu,θ,hθ,P,x,y,hx,hy⟩
    exact ⟨a,a.avoid⟩
  obtain ⟨w,hw,sep⟩ := many SampleItem.pts SampleItem.inside _ pick (2*n_ref)
    (forbiddenBase L W ∪ A.used) Finset.subset_union_left
    ((forbiddenBase_inUnit H).union A.used_unit)
  have cross (i) (t : A.SampleIdx) : Disjoint (w i).pts (A.sample t).pts :=
    (hw i).mono_right ((Finset.subset_biUnion_of_mem
      (fun j => (A.sample j).pts) (Finset.mem_univ t)).trans Finset.subset_union_right)
  let v := Function.extend A.slot A.sample w
  have ev : ∀ t, v (A.slot t) = A.sample t := A.slot_inj.extend_apply A.sample w
  refine ⟨v,ev,?_⟩
  intro i j h
  by_cases hi : ∃ t, A.slot t = i
  · obtain ⟨t,rfl⟩ := hi
    rw [ev]
    by_cases hj : ∃ u, A.slot u = j
    · obtain ⟨u,rfl⟩ := hj
      rw [ev]
      exact A.separated fun e => h (congrArg A.slot e)
    · rw [show v j = w j from Function.extend_apply' _ _ _ hj]
      exact (cross j t).symm
  · rw [show v i = w i from Function.extend_apply' _ _ _ hi]
    by_cases hj : ∃ u, A.slot u = j
    · obtain ⟨u,rfl⟩ := hj
      rw [ev]
      exact cross i u
    · rw [show v j = w j from Function.extend_apply' _ _ _ hj]
      exact sep h
end Allocation

/-! ### 支撑点、控制函数与两侧的编号 -/

private theorem support_mem {x : ℝ} (h : IsSupportPoint L x) (hx : x ∈ Set.Ioo (0:ℝ) 1) :
    x ∈ U30.supportSet L.ν := by
  refine ⟨h.1, fun U hU hxu => ?_⟩
  obtain ⟨δ,hδ,sub⟩ := Metric.isOpen_iff.mp (hU.inter isOpen_Ioo) x ⟨hxu,hx⟩
  obtain ⟨χ,hc,hu,hz,hp⟩ := h.2 δ hδ
  let c := fun t : ℝ => min (max t 0) 1
  have cm (t) : c t ∈ Set.Icc (0:ℝ) 1 :=
    ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩
  have ce (t) (ht : t ∈ Set.Icc (0:ℝ) 1) : c t = t := by
    simp only [c, max_eq_left ht.1, min_eq_left ht.2]
  have cont : Continuous (χ ∘ c) :=
    hc.comp_continuous ((continuous_id.max continuous_const).min continuous_const) cm
  refine ⟨χ ∘ c, ⟨cont,fun t => hu _ (cm t),?_⟩,
    hp.trans_le (L.state.mono hc cont.continuousOn (fun t ht => by simp [ce t ht]))⟩
  intro t ht
  have near : c t ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    exact lt_of_not_ge fun he => ht (hz _ (cm _) he)
  obtain ⟨hin,hint⟩ := sub near
  have eq : c t = t := by
    rcases le_total t 0 with h0 | h0
    · simp [c, max_eq_right h0] at hint
    rcases le_total t 1 with h1 | h1
    · exact ce t ⟨h0,h1⟩
    · simp [c, max_eq_left h0, min_eq_right h1] at hint
  rwa [eq] at hin

structure Side (L : JointLimit F X p u cols) (W : Finset ℝ) where
  node : Fin (2*n_ref) → ℝ
  inj : Function.Injective node
  supp : ∀ i, IsSupportPoint L (node i)
  avoid : ∀ i, node i ∉ forbiddenBase L W
  bounds : ∀ i, 0 < node i ∧ node i < 1
  control : Fin (2*n_ref) → Test
  small : ∀ i, ControlAt (node i) (control i) ∧ L.ν (control i) < atomLimit

theorem Side.interior (S : Side L W) : U35.Interior L.ν W S.node :=
  fun i => ⟨support_mem (S.supp i) (S.bounds i), (S.bounds i).1, (S.bounds i).2,
    fun h => S.avoid i (Finset.mem_union_left _ h)⟩

structure Grid (A : Allocation O) where
  left : Side L W
  right : Side L W
  hitL : ∀ t, left.node (A.slot t) = A.x t
  hitR : ∀ t, right.node (A.slot t) = A.y t
  signL : Fin (2*n_ref) → Bool
  signR : Fin (2*n_ref) → Bool
  oriL : ∀ t, signL (A.slot t) = actualLeftSign t.1.2 (A.sample t).P.ε
  oriR : ∀ t, signR (A.slot t) = actualRightSign t.1.1 (A.sample t).P.η

theorem grid_exists (A : Allocation O) (H : L07.ExceptionalData L W) (hs : 0 < L07.s₀ L) :
    Nonempty (Grid A) := by
  obtain ⟨v,ev,sep⟩ := A.fill H hs
  have inj (f : Fin (2*n_ref) → ℝ) (hf : ∀ i, f i ∈ (v i).pts) : Function.Injective f := by
    intro i j e
    exact by_contra fun h => Finset.disjoint_left.mp (sep h) (hf i) (e.symm ▸ hf j)
  have bounds (a : SampleItem O) {z : ℝ} (hz : z ∈ a.pts) : 0 < z ∧ z < 1 := by
    have out : z ∉ W := fun h => Finset.disjoint_left.mp a.avoid hz
      (a.base (Finset.mem_union_left _ h))
    exact ⟨lt_of_le_of_ne (a.inside z hz).1 (fun e => out (e ▸ H.zero_mem)),
      lt_of_le_of_ne (a.inside z hz).2 (fun e => out (e.symm ▸ H.one_mem))⟩
  have hx (i) : (v i).P.x ∈ (v i).pts := by simp [SampleItem.pts]
  have hy (i) : (v i).P.y ∈ (v i).pts := by simp [SampleItem.pts]
  refine ⟨⟨⟨fun i => (v i).P.x, inj _ hx, fun i => (v i).P.supp_x,
      fun i h => (v i).P.hxD ((v i).base h), fun i => bounds _ (hx i),
      fun i => (v i).φx, fun i => (v i).ctrlX⟩,
    ⟨fun i => (v i).P.y, inj _ hy, fun i => (v i).P.supp_y,
      fun i h => (v i).P.hyD ((v i).base h), fun i => bounds _ (hy i),
      fun i => (v i).φy, fun i => (v i).ctrlY⟩,
    fun t => congrArg (fun a : SampleItem O => a.P.x) (ev t),
    fun t => congrArg (fun a : SampleItem O => a.P.y) (ev t),
    Function.extend A.slot (fun t => actualLeftSign t.1.2 (A.sample t).P.ε) (fun _ => true),
    Function.extend A.slot (fun t => actualRightSign t.1.1 (A.sample t).P.η) (fun _ => true),
    A.slot_inj.extend_apply _ _, A.slot_inj.extend_apply _ _⟩⟩

/-! ### 等权零尾模型 -/
def weight (i : Fin (2*n_ref)) : ℝ := if i.val < n_ref then 1 / 75 else 0

theorem weight_front (i : Fin n_ref) : weight (U37.front i) = 1 / 75 := if_pos i.isLt
theorem weight_tail : U37.IsZeroTail (n := n_ref) weight :=
  fun i => if_neg (not_lt_of_ge (Nat.le_add_right n_ref i.val))

namespace Side
variable (S : Side L W)
def data : U37.MomentData n_ref where
  hn := by decide
  d := S.node
  w := weight
  inj := S.inj
  bounds := S.bounds
  nonneg := by intro i; unfold weight; split <;> norm_num
  total := by
    rw [U39.sum_split (n := n_ref)]
    simp only [weight_front, show ∀ i : Fin n_ref, weight (U37.back i) = 0 from weight_tail,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num [n_ref]
  positive := by intro i; rw [weight_front]; norm_num

def model := U39.refModel S.data weight_tail

theorem delta (i : Fin n_ref) : S.model.δ i = S.node (U37.front i) := rfl

theorem first (i : Fin n_ref) : S.model.z_f i = 1 / Real.sqrt 75 := by
  rw [model, U39.ref_z_f]
  change Real.sqrt (weight (U37.front i)) = _
  rw [weight_front, one_div, Real.sqrt_inv, one_div]

theorem perturb : U39.PerturbationFacts S.data weight_tail (U39.equalTail S.data) :=
  U39.uniformPerturbation S.data weight_tail
end Side

/-! ### 五个分支撑单位列。标架正交性对任意对角模型成立。 -/
structure Sparse where
  supp : Fin 5 → Finset (Fin n_ref)
  ne : ∀ j, (supp j).Nonempty
  sep : Pairwise (fun i j => Disjoint (supp i) (supp j))

namespace Sparse
variable (V : Sparse)

def col (j : Fin 5) (r : Fin n_ref) : ℝ :=
  if r ∈ V.supp j then (Real.sqrt (V.supp j).card)⁻¹ else 0

theorem pos {j r} (hr : r ∈ V.supp j) : 0 < V.col j r := by
  rw [col, if_pos hr]
  exact inv_pos.mpr (Real.sqrt_pos.mpr (by exact_mod_cast Finset.card_pos.mpr (V.ne j)))

theorem zero {j r} (hr : r ∈ V.supp j) {k} (hne : k ≠ j) : V.col k r = 0 :=
  if_neg (Finset.disjoint_right.mp (V.sep hne) hr)

theorem unit (j : Fin 5) : ∑ r, V.col j r ^ 2 = 1 := by
  have hc : (0:ℝ) < (V.supp j).card := by exact_mod_cast Finset.card_pos.mpr (V.ne j)
  simp only [col, ite_pow, zero_pow (by decide : 2 ≠ 0), ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
    inv_pow, Real.sq_sqrt hc.le, mul_inv_cancel₀ hc.ne']

theorem cross {j k : Fin 5} (h : j ≠ k) (r : Fin n_ref) :
    V.col j r * V.col k r = 0 := by
  by_cases hr : r ∈ V.supp k
  · rw [V.zero hr h, zero_mul]
  · simp [col,hr]

def frame (m : L14.DiagModel n_ref) : L14.RealFrame m where
  V := Matrix.of fun r j => V.col j.castSucc r
  gram := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    by_cases e : i = j
    · subst j; simp only [if_true, ← sq]; exact V.unit _
    · rw [if_neg e]
      exact Finset.sum_eq_zero fun r _ => V.cross (fun h => e (Fin.ext (congrArg
        (fun k : Fin 5 => k.val) h))) r
  g' := V.col (Fin.last 4)
  unit := V.unit _
  orth := by
    intro j
    apply Finset.sum_eq_zero
    intro r _
    rw [Matrix.of_apply, mul_left_comm, V.cross (Ne.symm (Fin.castSucc_ne_last j)), mul_zero]

end Sparse

namespace Allocation
variable (A : Allocation O)

def support (f : Pair → Fin 5) (j : Fin 5) : Finset (Fin n_ref) :=
  (Finset.univ.filter fun t : A.SampleIdx => f t.1 = j).image A.pos

theorem mem_support (f : Pair → Fin 5) (t : A.SampleIdx) (j : Fin 5) :
    A.pos t ∈ A.support f j ↔ f t.1 = j := by
  simp only [support, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    A.pos.injective.eq_iff, exists_eq_right]

def sparse (f : Pair → Fin 5) (hf : Function.Surjective f) : Sparse where
  supp := A.support f
  ne := by
    intro j
    obtain ⟨q,rfl⟩ := hf j
    let t : A.SampleIdx := ⟨q,⟨0,(A.group q).pos⟩⟩
    exact ⟨A.pos t,(A.mem_support f t _).mpr rfl⟩
  sep := by
    intro i j h
    apply Finset.disjoint_left.mpr
    intro r hr hs
    obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hr
    exact h (((Finset.mem_filter.mp ht).2).symm.trans ((A.mem_support f t j).mp hs))

def left := A.sparse Prod.snd (fun j => ⟨(0,j),rfl⟩)
def right := A.sparse Prod.fst (fun i => ⟨(i,0),rfl⟩)
abbrev posL := A.pos
abbrev posR := A.pos
abbrev suppL := A.left.supp
abbrev suppR := A.right.supp
abbrev colL := A.left.col
abbrev colR := A.right.col

theorem memL (t : A.SampleIdx) : A.posL t ∈ A.suppL t.1.2 :=
  (A.mem_support Prod.snd t _).mpr rfl
theorem memR (t : A.SampleIdx) : A.posR t ∈ A.suppR t.1.1 :=
  (A.mem_support Prod.fst t _).mpr rfl
end Allocation

/-- L30.B_u 的标量取值。 -/
def phi (P : Fin 5 → Polynomial ℝ) (j : Fin 5) (x : ℝ) : ℝ :=
  if j = Fin.last 4 then x * (P j).eval (x^2) else (P j).eval (x^2)

namespace Side
variable (S : Side L W) (V : Sparse)

def frame := V.frame (L14.DiagModel.ofScalarModel S.model)
def polys := L30.framePolys S.model (S.frame V)

/-- 式 (11.6)，下排取值带有一次节点因子。 -/
theorem interpolation (j : Fin 5) (r : Fin n_ref) :
    phi (S.polys V) j (S.node (U37.front r)) =
      V.col j r / Real.sqrt (1 / 75) := by
  have h := U39.sampling S.data weight_tail (V.col j) (V.col j) r
  have hw : U39.w₀ S.data r = 1 / 75 := weight_front r
  rw [hw] at h
  unfold phi polys L30.framePolys
  by_cases hj : j.val < 4
  · have ne : j ≠ Fin.last 4 := by intro e; subst j; exact lt_irrefl 4 hj
    rw [if_neg ne, dif_pos hj, L30.coeffPoly_eval]
    exact h.1
  · have e : j = Fin.last 4 := Fin.eq_last_of_not_lt hj
    rw [if_pos e, dif_neg hj, L30.coeffPoly_eval]
    subst j
    exact h.2
end Side

namespace Grid
variable {A : Allocation O} (G : Grid A)

abbrev dL := G.left.node
abbrev dR := G.right.node
abbrev frameL := G.left.frame A.left
abbrev frameR := G.right.frame A.right
abbrev PL := G.left.polys A.left
abbrev PR := G.right.polys A.right
def φL := phi G.PL
def φR := phi G.PR

theorem dL_pos (t : A.SampleIdx) : G.dL ((A.posL t).castAdd n_ref) = A.x t := G.hitL t
theorem dR_pos (t : A.SampleIdx) : G.dR ((A.posR t).castAdd n_ref) = A.y t := G.hitR t

theorem valueL (t : A.SampleIdx) (j : Fin 5) :
    G.φL j (A.x t) = A.colL j (A.posL t) / Real.sqrt (1 / 75) := by
  rw [← G.hitL t]
  exact G.left.interpolation A.left j (A.pos t)

theorem valueR (t : A.SampleIdx) (i : Fin 5) :
    G.φR i (A.y t) = A.colR i (A.posR t) / Real.sqrt (1 / 75) := by
  rw [← G.hitR t]
  exact G.right.interpolation A.right i (A.pos t)

def a (t : A.SampleIdx) := G.φL t.1.2 (A.x t) * G.φR t.1.1 (A.y t)

/-- 式 (11.6) 在指定点精确分离列对。 -/
theorem sparse_interpolation (t : A.SampleIdx) :
    G.a t = 75 * A.colL t.1.2 (A.posL t) * A.colR t.1.1 (A.posR t) ∧
    0 < G.a t ∧ ∀ i j, (i,j) ≠ t.1 → G.φL j (A.x t) * G.φR i (A.y t) = 0 := by
  have ha : G.a t = 75 * A.colL t.1.2 (A.posL t) * A.colR t.1.1 (A.posR t) := by
    rw [a, G.valueL, G.valueR, div_mul_div_comm, ← sq, Real.sq_sqrt (by norm_num)]
    ring
  refine ⟨ha,?_,?_⟩
  · rw [ha]
    exact mul_pos (mul_pos (by norm_num) (A.left.pos (A.memL t))) (A.right.pos (A.memR t))
  · intro i j ne
    rw [G.valueL, G.valueR]
    by_cases h : j = t.1.2
    · have hi : i ≠ t.1.1 := fun e => ne (Prod.ext e h)
      have hz : A.colR i (A.posR t) = 0 := A.right.zero (A.memR t) hi
      rw [hz, zero_div, mul_zero]
    · have hz : A.colL j (A.posL t) = 0 := A.left.zero (A.memL t) h
      rw [hz, zero_div, zero_mul]

theorem a_pos (t : A.SampleIdx) : 0 < G.a t := (G.sparse_interpolation t).2.1

end Grid


/-! ### 有限维紧性与 (8.5) -/

private theorem uniform_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (f g : E → ℝ) (cf : Continuous f) (cg : Continuous g)
    (pf : ∀ x, x ≠ 0 → 0 < f x) (pg : ∀ x, x ≠ 0 → 0 < g x)
    (sf : ∀ (r : ℝ) x, f (r • x) = r^2 * f x)
    (sg : ∀ (r : ℝ) x, g (r • x) = r^2 * g x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b^2 * g x ≤ f x := by
  let S := Metric.sphere (0 : E) 1
  have ne {x} (hx : x ∈ S) : x ≠ 0 := by
    intro e
    simp [S,e] at hx
  have lower : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ S, c * g x ≤ f x := by
    by_cases h : S.Nonempty
    · have cont : ContinuousOn (fun x => f x / g x) S :=
        cf.continuousOn.div cg.continuousOn (fun x hx => (pg x (ne hx)).ne')
      obtain ⟨x,hx,hm⟩ := (isCompact_sphere (0:E) 1).exists_isMinOn h cont
      exact ⟨_, div_pos (pf x (ne hx)) (pg x (ne hx)),
        fun y hy => (le_div_iff₀ (pg y (ne hy))).mp (hm hy)⟩
    · exact ⟨1,one_pos,fun x hx => (h ⟨x,hx⟩).elim⟩
  obtain ⟨c,hc,h⟩ := lower
  refine ⟨Real.sqrt c,Real.sqrt_pos.mpr hc,fun x => ?_⟩
  rw [Real.sq_sqrt hc.le]
  by_cases he : x = 0
  · simpa [he] using (show c * g ((0:ℝ) • x) ≤ f ((0:ℝ) • x) by rw [sf,sg]; simp)
  have hn := norm_pos_iff.mpr he
  have hu : ‖x‖⁻¹ • x ∈ S := by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ hn.ne']
  have hh := h _ hu
  rw [sf, sg, mul_left_comm] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

abbrev Coeff (L : JointLimit F X p u cols) := L30.TripleIdx (L07.s₀ L) → ℂ
def block (γ : Coeff L) (i j : Fin 5) : Idx L → ℂ := fun a => γ (a,i,j)
def coeffSq (γ : Coeff L) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, ∑ a : Idx L, ‖γ (a,i,j)‖ ^ 2

private theorem nonzero_block {γ : Coeff L} (h : γ ≠ 0) :
    ∃ i j, block γ i j ≠ 0 := by
  by_contra! he
  apply h
  funext ⟨a,i,j⟩
  exact congrFun (he i j) a

private theorem coeff_pos (γ : Coeff L) (h : γ ≠ 0) : 0 < coeffSq γ := by
  obtain ⟨i,j,hh⟩ := nonzero_block h
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hh
  have hp : 0 < ‖γ (a,i,j)‖ ^ 2 := pow_pos (norm_pos_iff.mpr ha) _
  unfold coeffSq
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,?_⟩
  refine Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) ⟨j,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨a,Finset.mem_univ _,hp⟩

private theorem coeff_scale (r : ℝ) (γ : Coeff L) :
    coeffSq (r • γ) = r^2 * coeffSq γ := by
  simp only [coeffSq,Pi.smul_apply,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,Finset.mul_sum]

private theorem sum_read {s : ℕ} {ι : Type} (z : Fin s → ℂ)
    (D : ι → Matrix (Fin s) (Fin s) ℂ) (S : Finset ι) :
    reading z (∑ t ∈ S, D t) = ∑ t ∈ S, reading z (D t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [reading]
  | @insert t S ht ih =>
    rw [Finset.sum_insert ht,Finset.sum_insert ht,← ih]
    simp only [reading,Matrix.add_mulVec,dotProduct_add,Complex.add_re]

private theorem read_scale {s : ℕ} (D : Matrix (Fin s) (Fin s) ℂ) (r : ℝ) (z : Fin s → ℂ) :
    reading (r • z) D = r^2 * reading z D := by
  rw [reading,reading,star_smul,star_trivial,Matrix.mulVec_smul,smul_dotProduct,
    dotProduct_smul,Complex.smul_re,Complex.smul_re,smul_eq_mul,smul_eq_mul,sq,mul_assoc]

namespace Grid
variable {A : Allocation O} (G : Grid A)

def pairEnergy (i j : Fin 5) (z : Idx L → ℂ) : ℝ :=
  ∑ t : Fin (A.T i j).len, |G.a (A.atPair i j t)| ^ 2 * reading z ((A.T i j).item t).P.mat

def energy (γ : Coeff L) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, G.pairEnergy i j (block γ i j)

theorem pair_nonneg (i j : Fin 5) (z : Idx L → ℂ) : 0 ≤ G.pairEnergy i j z :=
  Finset.sum_nonneg fun t _ =>
    mul_nonneg (sq_nonneg _) (Complex.nonneg_iff.mp (((A.T i j).item t).P.psd.2 z)).1

theorem pair_pos (i j : Fin 5) (z : Idx L → ℂ) (hz : z ≠ 0) :
    0 < G.pairEnergy i j z := by
  have hp : 0 < reading z (∑ t, ((A.T i j).item t).P.mat) :=
    A.eq84_re i j z hz
  rw [sum_read] at hp
  have hex : ∃ t, 0 < reading z ((A.T i j).item t).P.mat := by
    by_contra! hn
    exact not_le.mpr hp (Finset.sum_nonpos fun t _ => hn t)
  obtain ⟨t,htp⟩ := hex
  exact Finset.sum_pos' (fun u _ =>
    mul_nonneg (sq_nonneg _) (Complex.nonneg_iff.mp (((A.T i j).item u).P.psd.2 z)).1)
    ⟨t,Finset.mem_univ _,mul_pos (pow_pos (abs_pos.mpr (G.a_pos _).ne') _) htp⟩

theorem energy_pos (γ : Coeff L) (h : γ ≠ 0) : 0 < G.energy γ := by
  obtain ⟨i,j,hz⟩ := nonzero_block h
  refine Finset.sum_pos' (fun k _ => Finset.sum_nonneg fun l _ => G.pair_nonneg k l _)
    ⟨i,Finset.mem_univ _,?_⟩
  exact Finset.sum_pos' (fun l _ => G.pair_nonneg i l _)
    ⟨j,Finset.mem_univ _,G.pair_pos i j _ hz⟩

theorem energy_scale (r : ℝ) (γ : Coeff L) : G.energy (r • γ) = r^2 * G.energy γ := by
  have he (i j) : block (r • γ) i j = r • block γ i j := rfl
  simp only [energy,pairEnergy,he,read_scale,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem energy_continuous : Continuous G.energy := by
  unfold energy pairEnergy reading block
  simp only [Matrix.mulVec,dotProduct,Pi.star_apply]
  fun_prop

theorem lower_bound : ∃ b : ℝ, 0 < b ∧ ∀ γ : Coeff L, b ^ 2 * coeffSq γ ≤ G.energy γ :=
  uniform_bound G.energy coeffSq G.energy_continuous (by unfold coeffSq; fun_prop)
    G.energy_pos coeff_pos G.energy_scale coeff_scale

end Grid

/-- 所有窗口、坐标及控制函数通过 A 和 grid 取出。b 在选实际层之前确定。 -/
structure ReferenceModel (O : OrientationLimits d) where
  A : Allocation O
  grid : Grid A
  b : ℝ
  b_pos : 0 < b
  bound : ∀ γ : Coeff L, b ^ 2 * coeffSq γ ≤ grid.energy γ

namespace ReferenceModel
variable (R : ReferenceModel O)

/-- 式 (8.5) 按 L30.TripleIdx 的 (a,i,j) 次序展开。 -/
theorem eq85 (γ : L30.TripleIdx (L07.s₀ L) → ℂ) :
    R.b ^ 2 * (∑ i : Fin 5, ∑ j : Fin 5, ∑ a : Idx L, ‖γ (a,i,j)‖ ^ 2) ≤
      ∑ i : Fin 5, ∑ j : Fin 5, ∑ t : Fin (R.A.T i j).len,
        |R.grid.a (R.A.atPair i j t)| ^ 2 *
          (dotProduct (star (block γ i j))
            (((R.A.T i j).item t).P.mat *ᵥ block γ i j)).re :=
  R.bound γ

/-- 与 L30 的 Gram 下界及 L34 逐窗求和直接衔接。 -/
theorem eq85_flat (γ : L30.TripleIdx (L07.s₀ L) → ℂ) :
    R.b ^ 2 * (∑ l, ‖γ l‖ ^ 2) ≤
      ∑ t : R.A.SampleIdx, |R.grid.a t| ^ 2 *
        reading (block γ t.1.1 t.1.2) (R.A.sample t).P.mat := by
  have hc : (∑ l, ‖γ l‖ ^ 2) = coeffSq γ := by
    simp only [L30.TripleIdx, Fintype.sum_prod_type, coeffSq]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hc, Fintype.sum_sigma, Fintype.sum_prod_type]
  exact R.bound γ

end ReferenceModel

/-- s₀ = 0 的情形由 L10 处理。此处只用给定的联合极限、例外表和取向极限。 -/
theorem result (H : L07.ExceptionalData L W) (O : OrientationLimits d)
    (hs₀ : 0 < L07.s₀ L) : Nonempty (ReferenceModel O) := by
  obtain ⟨A⟩ := allocate H O hs₀
  obtain ⟨G⟩ := grid_exists A H hs₀
  obtain ⟨b,hb,h⟩ := G.lower_bound
  exact ⟨⟨A,G,b,hb,h⟩⟩

end
end Compression.Work.L33
