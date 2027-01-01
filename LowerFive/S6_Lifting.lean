import LowerFive.S6_Words
import LowerFive.S6_Spectrum
import Nodes.U09

/-! The inside filter is the matrix size and sample filter. The outside
filter increases the precision of a fixed finite family of approximants. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open Compression.Work
open scoped Matrix.L2OpNorm
variable {α : Type v} {s : α → ℕ} {L : Filter α} {r : ℕ}
  {S : M → (∀ i, Mat (s i)) → Prop}

theorem eval_strong {x : Fin m → M} {a : ℕ → Fin m → M}
    (h : ∀ j, F.BoundedStrong atTop (fun l => a l j) (x j)) (p : StarPoly m) :
    F.BoundedStrong atTop (fun l => eval (a l) p) (eval x p) := by
  induction p with
  | const c => exact U09.boundedStrong_const F _ _
  | var j => exact h j
  | varStar j => exact U09.boundedStrong_star F (h j)
  | add p q hp hq => exact U09.boundedStrong_add F hp hq
  | neg p hp =>
    simp only [eval]
    simpa only [neg_one_smul] using U09.boundedStrong_smul F (-1:ℂ) hp
  | mul p q hp hq => exact F.strongMul hp hq

theorem iterated_limit {f : ℕ → α → ℂ} {g : ℕ → ℂ} {c : ℂ}
    (h : ∀ l, Tendsto (f l) L (𝓝 (g l))) (hg : Tendsto g atTop (𝓝 c)) :
    Tendsto (fun b : ℕ × α => f b.1 b.2) (atTop.curry L) (𝓝 c) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [eventually_curry_iff]
  filter_upwards [Metric.tendsto_nhds.mp hg (ε/2) (by positivity)] with l hl
  filter_upwards [Metric.tendsto_nhds.mp (h l) (ε/2) (by positivity)] with a ha
  exact (dist_triangle (f l a) (g l) c).trans_lt (by linarith)

theorem lift_aux (law : WordLaw F L S) (dense : DenseWords F S)
    {x : Fin m → M} {X : ∀ i, Fin m → Mat (s i)}
    (hx : ∀ j, S (x j) (fun i => X i j)) (y : Fin r → M) :
    ∃ (R : ℝ) (Y : ℕ → ∀ i, Fin r → Mat (s i)), 1 ≤ R ∧
      (∀ l i j, ‖Fin.append (X i) (Y l i) j‖ ≤ R) ∧
      Moments (s := fun b : ℕ × α => s b.2) (atTop.curry L)
        (fun b => Fin.append (X b.2) (Y b.1 b.2)) F (Fin.append x y) := by
  choose z Z hz he hb hB using fun (l : ℕ) (j : Fin r) =>
    bounded_approximation law dense (y j) (ε := 1/((l:ℝ)+1)) (by positivity)
  obtain ⟨b,hb'⟩ := (Set.finite_range (fun j => 2*‖y j‖+3)).bddAbove
  refine ⟨max 1 b, fun l i j => Z l j i,le_max_left _ _,?_,?_⟩
  · intro l i j
    cases j using Fin.addCases with
    | left j =>
      rw [Fin.append_left]
      exact ((law.2.2.2 (hx j)).1 i).trans (le_max_left _ _)
    | right j =>
      rw [Fin.append_right]
      exact ((hB l j i).trans (hb' (Set.mem_range_self j))).trans (le_max_right _ _)
  have hz' (j : Fin r) : F.BoundedStrong atTop (fun l => z l j) (y j) := by
    refine ⟨⟨_,fun l => hb l j⟩,fun a => ?_⟩
    have ht := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const ‖a‖
    rw [zero_mul] at ht
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => Real.sqrt_nonneg _)
    exact fun l => (U08.n2_mul_right F _ _).trans
      (mul_le_mul_of_nonneg_right (he l j).le (norm_nonneg a))
  let w := fun l => Fin.append x (z l)
  let W := fun l i => Fin.append (X i) (fun j => Z l j i)
  have hs (j : Fin (m+r)) : F.BoundedStrong atTop (fun l => w l j) (Fin.append x y j) := by
    cases j using Fin.addCases with
    | left j => simpa only [w, Fin.append_left] using U09.boundedStrong_const F atTop (x j)
    | right j => simpa only [w, Fin.append_right] using hz' j
  have hw (l : ℕ) : Moments L (W l) F (w l) := by
    apply Hull.moments law
    intro j
    cases j using Fin.addCases with
    | left j => simpa only [W,w,Fin.append_left] using Hull.word (hx j)
    | right j => simpa only [W,w,Fin.append_right] using hz l j
  intro p
  exact iterated_limit (f := fun l i => trn (eval (W l i) p)) (fun l => hw l p)
    (F.strongTrace (eval_strong hs p))

def energy (a : Mat n) : ℝ := (trn (star a*a)).re

theorem residual {x : Fin m → M} {X : ∀ i, Fin m → Mat (s i)}
    (h : Moments L X F x) {p : StarPoly m} (hp : eval x p = 0) :
    Tendsto (fun i => energy (eval (X i) p)) L (𝓝 0) := by
  have he := h (.mul (adj p) p)
  simp only [eval,eval_adj,hp,star_zero,zero_mul,map_zero] at he
  exact Complex.continuous_re.continuousAt.tendsto.comp he

end Compression.LowerFive.Ch06
