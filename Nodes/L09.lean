import Approved
import Nodes.L07
import Nodes.U32
import Mathlib.Topology.Instances.Matrix

/-! 下册 §3.6。先固定共同期望极限与有限表，再一次选完实际符号。
后面的连续逼近只改变测试函数，始终使用同一列符号。 -/

open Compression Compression.Book Compression.Library Filter
open scoped Topology
namespace Compression.Work.L09
noncomputable section
set_option autoImplicit false

open L06
local notation "I" => Set.Icc (0 : ℝ) 1

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {J₀ p U u : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : JointLimit F X p u cols} {W : Finset ℝ}

/-- 每一层的精确谱测试和式 (3.5) 的两项共用同一列实际符号。 -/
structure JointSelection (L : JointLimit F X p u cols) (W : Finset ℝ) where
  v : ℕ → Test
  sign : ∀ k, U11.SignFun (v k)
  exact : ∀ k, U25.LayerExact F X p u cols k W (v k)
  nu_tendsto : ∀ f : Test, ContinuousOn f I →
    Tendsto (fun k => U30.nuSign F X p u cols (v k) f) atTop (𝓝 (L.ν f))
  mu_tendsto : ∀ f g : Test, ContinuousOn f I → ContinuousOn g I →
    Tendsto (fun k => μSign F X p u cols (v k) f g) atTop (𝓝 (L.μ f g))

private abbrev Index4 := ℕ × ℕ × Fin 3 × Fin 3

/-- 同时列入所有矩形的实部与虚部。枚举允许重复，满射性保证无遗漏。 -/
theorem exists_moments (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (L : JointLimit F X p u cols) (W : Finset ℝ) :
    ∃ v : ℕ → Test,
      (∀ k, U11.SignFun (v k) ∧ U25.LayerExact F X p u cols k W (v k)) ∧
      (∀ f : Test, ContinuousOn f I →
        Tendsto (fun k => U30.nuSign F X p u cols (v k) f) atTop (𝓝 (L.ν f))) ∧
      ∀ a b : ℕ, ∀ i j : Fin 3,
        Tendsto (fun k => μSign F X p u cols (v k) (even a) (even b) i j)
          atTop (𝓝 (L.μ (even a) (even b) i j)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat Index4
  let P : Index4 → U29.OpPoly M := fun (a,b,i,j) => rectPoly X a b i j
  let E : Index4 → ℂ := fun (a,b,i,j) => L.μ (even a) (even b) i j
  let r (d : Index4) (v : Test) := F.tau (U29.evalPoly (P d) (U11.J F p u cols v))
  have ht (d : Index4) :
      Tendsto (fun n => gridC (L.sub n) (r d)) atTop (𝓝 (E d)) := by
    obtain ⟨a,b,i,j⟩ := d
    exact L.poly_tendsto hX h a b i j
  have hr (d : Index4) :
      Tendsto (fun n => U30.gridAvg (L.sub n) (fun v => (r d v).re))
        atTop (𝓝 (E d).re) :=
    ((Complex.continuous_re.tendsto _).comp (ht d)).congr'
      (Eventually.of_forall fun n => gridC_map (L.sub n) (r d) Complex.reLm)
  have hi (d : Index4) :
      Tendsto (fun n => U30.gridAvg (L.sub n) (fun v => (r d v).im))
        atTop (𝓝 (E d).im) :=
    ((Complex.continuous_im.tendsto _).comp (ht d)).congr'
      (Eventually.of_forall fun n => gridC_map (L.sub n) (r d) Complex.imLm)
  obtain ⟨v,hv,hre,him,hν⟩ := U32.exists_opPoly hX h L.strictMono L.scalar
    (P ∘ e) (fun n => (E (e n)).re) (fun n => (E (e n)).im)
    (fun n => hr (e n)) (fun n => hi (e n)) W
  refine ⟨v,hv,hν,fun a b i j => ?_⟩
  obtain ⟨n,hn⟩ := he (a,b,i,j)
  have conv : Tendsto (fun k => r (e n) (v k)) atTop (𝓝 (E (e n))) := by
    have t := (hre n).ofReal.add ((him n).ofReal.mul_const Complex.I)
    rw [Complex.re_add_im] at t
    exact t.congr' (Eventually.of_forall fun k => Complex.re_add_im _)
  rw [hn] at conv
  exact conv.congr' (Eventually.of_forall fun k => (μSign_poly hX h (hv k).1 a b i j).symm)

private theorem poly_cont (P : Polynomial ℝ) :
    ContinuousOn (fun t : ℝ => P.eval (t^2)) I :=
  (P.continuous.comp (continuous_id.pow 2)).continuousOn

/-- 只需对实线性组合封闭，就可从偶次幂推广到任意偶多项式。 -/
private theorem even_induction (D : Test → Prop) (hm : ∀ a, D (even a))
    (lin : ∀ {f g : Test}, ContinuousOn f I → ContinuousOn g I →
      D f → D g → ∀ a b : ℝ, D (fun t => a*f t + b*g t))
    (P : Polynomial ℝ) : D (fun t => P.eval (t^2)) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simpa only [Polynomial.eval_add, one_mul] using
      lin (poly_cont P) (poly_cont Q) hP hQ 1 1
  | monomial n c =>
    simpa only [Polynomial.eval_monomial, ← pow_mul, even, zero_mul, add_zero] using
      lin (even_cont n) (even_cont n) (hm n) (hm n) c 0

section Approximation
variable {A : ℕ → Test → Test → ℂ} {B : Test → Test → ℂ}
  (hA : ∀ k, IsForm (A k)) (hB : IsForm B)
  (hm : ∀ a b, Tendsto (fun k => A k (even a) (even b)) atTop (𝓝 (B (even a) (even b))))
include hA hB hm

private theorem poly_limit (P Q : Polynomial ℝ) :
    Tendsto (fun k => A k (fun t => P.eval (t^2)) (fun t => Q.eval (t^2)))
      atTop (𝓝 (B (fun t => P.eval (t^2)) (fun t => Q.eval (t^2)))) := by
  let D (f g : Test) := Tendsto (fun k => A k f g) atTop (𝓝 (B f g))
  refine even_induction (fun f => D f (fun t => Q.eval (t^2))) (fun n => ?_) ?_ P
  · refine even_induction (D (even n)) (hm n) ?_ Q
    intro f g hf hg tf tg a b
    unfold D at *
    rw [hB.right (even_cont n) hf hg]
    exact ((tf.const_mul (a:ℂ)).add (tg.const_mul (b:ℂ))).congr'
      (Eventually.of_forall fun k => ((hA k).right (even_cont n) hf hg a b).symm)
  · intro f g hf hg tf tg a b
    unfold D at *
    rw [hB.left hf hg (poly_cont Q)]
    exact ((tf.const_mul (a:ℂ)).add (tg.const_mul (b:ℂ))).congr'
      (Eventually.of_forall fun k => ((hA k).left hf hg (poly_cont Q) a b).symm)

/-- 两端使用同一对逼近多项式。误差分为实际读数、偶多项式极限、极限读数三项。 -/
private theorem continuous_limit {f g : Test} (hf : ContinuousOn f I) (hg : ContinuousOn g I) :
    Tendsto (fun k => A k f g) atTop (𝓝 (B f g)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have hf0 := supNorm_nonneg hf
  have hg0 := supNorm_nonneg hg
  let C := supNorm g + (supNorm f + 1)
  have hc : 0 < C := by unfold C; positivity
  let δ := min 1 (ε/3/C)
  have hd : 0 < δ := by unfold δ; positivity
  have hd1 : δ ≤ 1 := min_le_left _ _
  have hdC : δ * C ≤ ε/3 := (le_div_iff₀ hc).mp (min_le_right _ _)
  obtain ⟨P,hP⟩ := U30.exists_even_poly hf hd
  obtain ⟨Q,hQ⟩ := U30.exists_even_poly hg hd
  let f₀ := fun t : ℝ => P.eval (t^2)
  let g₀ := fun t : ℝ => Q.eval (t^2)
  have df : supNorm (f-f₀) ≤ δ := supNorm_le fun t ht => (hP t ht).le
  have dg : supNorm (g-g₀) ≤ δ := supNorm_le fun t ht => (hQ t ht).le
  have bf : supNorm f₀ ≤ supNorm f + 1 := by
    apply supNorm_le
    intro t ht
    have err : |f₀ t - f t| ≤ 1 := (abs_sub_comm _ _).trans_le ((hP t ht).le.trans hd1)
    have ht' := abs_sub_le (f₀ t) (f t) 0
    rw [sub_zero, sub_zero] at ht'
    exact ht'.trans ((add_le_add err (le_supNorm hf ht)).trans_eq (add_comm _ _))
  have near {R : Test → Test → ℂ} (hR : IsForm R) :
      dist (R f g) (R f₀ g₀) ≤ ε/3 := by
    rw [dist_eq_norm]
    refine (hR.lipschitz hf (poly_cont P) hg (poly_cont Q)).trans ?_
    calc
      _ ≤ δ * supNorm g + (supNorm f + 1) * δ :=
        add_le_add (mul_le_mul_of_nonneg_right df hg0)
          (mul_le_mul bf dg (supNorm_nonneg (hg.sub (poly_cont Q))) (by positivity))
      _ = δ * C := by unfold C; ring
      _ ≤ ε/3 := hdC
  filter_upwards [Metric.tendsto_nhds.mp (poly_limit hA hB hm P Q) (ε/3) (by positivity)]
    with k hk
  change dist (A k f₀ g₀) (B f₀ g₀) < ε/3 at hk
  have hb := near hB
  rw [dist_comm] at hb
  exact (dist_triangle (A k f g) (A k f₀ g₀) (B f g)).trans_lt (by
    linarith [near (hA k), dist_triangle (A k f₀ g₀) (B f₀ g₀) (B f g)])

end Approximation

namespace JointSelection
variable (sel : JointSelection L W) {f g : Test}

theorem atSign (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) (k : ℕ) :
    U11.SignHalf F (X 0) (X 1) p U u cols (sel.v k) :=
  h.atSign (sel.sign k)

theorem mu_entry_tendsto (hf : ContinuousOn f I) (hg : ContinuousOn g I) (i j : Fin 3) :
    Tendsto (fun k => μSign F X p u cols (sel.v k) f g i j) atTop (𝓝 (L.μ f g i j)) :=
  ((continuous_apply_apply i j).tendsto _).comp (sel.mu_tendsto f g hf hg)

theorem moment_tendsto (a b : ℕ) (i j : Fin 3) :
    Tendsto (fun k => μSign F X p u cols (sel.v k) (even a) (even b) i j)
      atTop (𝓝 (L.μ (even a) (even b) i j)) :=
  sel.mu_entry_tendsto (even_cont a) (even_cont b) i j

theorem poly_tendsto (P Q : Polynomial ℝ) :
    Tendsto (fun k => μSign F X p u cols (sel.v k)
      (fun t => P.eval (t^2)) (fun t => Q.eval (t^2)))
      atTop (𝓝 (L.μ (fun t => P.eval (t^2)) (fun t => Q.eval (t^2)))) :=
  sel.mu_tendsto _ _ (poly_cont P) (poly_cont Q)

theorem quad_tendsto (hf : ContinuousOn f I) (hg : ContinuousOn g I) (z : Vec) :
    Tendsto (fun k => quad (μSign F X p u cols (sel.v k) f g) z)
      atTop (𝓝 (quad (L.μ f g) z)) := by
  unfold quad
  exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ =>
    ((sel.mu_entry_tendsto hf hg i j).const_mul (star (z i))).mul_const (z j)

theorem mu_z_tendsto (hf : ContinuousOn f I) (hg : ContinuousOn g I) (z : Vec) :
    Tendsto (fun k => μ_z (μSign F X p u cols (sel.v k)) f g z)
      atTop (𝓝 (L.μ_z f g z)) :=
  (Complex.continuous_re.tendsto _).comp (sel.quad_tendsto hf hg z)

/-- 式 (3.2) 的两端。实际层与极限对同一对单位区间值函数有相同的边缘估计，
其中 mass z = 3 * ∑ i, ‖z i‖ ^ 2。 -/
theorem margin (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (hf : ContinuousOn f I) (hg : ContinuousOn g I) (uf : UnitOn f) (ug : UnitOn g)
    (z : Vec) (k : ℕ) :
    (0 ≤ μ_z (μSign F X p u cols (sel.v k)) f g z ∧
      μ_z (μSign F X p u cols (sel.v k)) f g z ≤ mass z *
        min (U30.nuSign F X p u cols (sel.v k) f) (U30.nuSign F X p u cols (sel.v k) g)) ∧
    (0 ≤ L.μ_z f g z ∧ L.μ_z f g z ≤ mass z * min (L.ν f) (L.ν g)) := by
  have H := sel.atSign h k
  exact ⟨μ_at_margin H.proj H.tr (half_difference H.chart.plus) hX hf hg uf ug z,
    L.margin hf hg uf ug z⟩

end JointSelection

/-- 任意给定的共同期望极限和有限表均可在同一列实际符号上实现。 -/
theorem exists_for_limit (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (L : JointLimit F X p u cols) (W : Finset ℝ) : Nonempty (JointSelection L W) := by
  obtain ⟨v,hv,hν,hm⟩ := exists_moments hX h L W
  refine ⟨⟨v,fun k => (hv k).1,fun k => (hv k).2,hν,?_⟩⟩
  intro f g hf hg
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  have forms (k : ℕ) : IsForm (fun a b => μSign F X p u cols (v k) a b i j) := by
    have H := h.atSign (hv k).1
    exact μ_at_form hX H.proj H.tr (U11.J F p u cols (v k)) i j
  exact continuous_limit forms (L.form i j) (fun a b => hm a b i j) hf hg

/-- §3.6 的实际选择。可直接用 (result hX h L W).v k 取第 k 层。 -/
def result (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (L : JointLimit F X p u cols) (W : Finset ℝ) : JointSelection L W :=
  Classical.choice (exists_for_limit hX h L W)

/-- 保留给定的 L，先由 L07 固定含 0、1 的例外表，再作共同选择。 -/
theorem exists_with_exceptional (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (L : JointLimit F X p u cols) :
    ∃ W : Finset ℝ, L07.ExceptionalData L W ∧ Nonempty (JointSelection L W) := by
  obtain ⟨W,H⟩ := L07.result L
  exact ⟨W,H,exists_for_limit hX h L W⟩

/-- 下游可用 obtain ⟨L,W,H,⟨sel⟩⟩ := L09.exists_complete hX h。 -/
theorem exists_complete (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u) :
    ∃ L : JointLimit F X p u cols, ∃ W : Finset ℝ,
      L07.ExceptionalData L W ∧ Nonempty (JointSelection L W) := by
  obtain ⟨L⟩ := L06.exists_joint hX h
  exact ⟨L,exists_with_exceptional hX h L⟩

end
end Compression.Work.L09
