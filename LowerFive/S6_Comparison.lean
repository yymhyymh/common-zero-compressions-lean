import LowerFive.S6_Upper
import LowerFive.S6_Ensembles

/-! Comparing the entropy of the initial coordinates with a true finite
system. Only the original coordinates incur the lower-cover cost. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm

variable {α : Type v} {s : α → ℕ} {L : Filter α} {S : M → (∀ i, Mat (s i)) → Prop}
  {r : ℕ} {X : ∀ i, Tuple m (s i)} {x : Fin m → M}

/-- A bound on every eventual cover. The error term is uniform in the
radius, including when the eventual event depends on the radius. -/
def Wide (L : Filter α) (X : ∀ i, Tuple m (s i)) (b : ℝ) : Prop :=
  ∃ K : ℝ, ∀ (t c : ℝ), 0 < t → ∀ A : ∀ n, Finset (Tuple m n),
    (∀ n, 0 < n → ((A n).card:ℝ) ≤ Real.exp (c*n^2)) →
    (∀ᶠ i in L, ∃ u ∈ A (s i), ‖X i-u‖ ≤ t) → b * (-Real.log t) ≤ c+K

theorem wide_append {b : ℝ} (h : Wide L X b) (Y : ℕ → ∀ i, Tuple r (s i)) :
    Wide (s := fun p : ℕ × α => s p.2) (atTop.curry L)
      (fun p => Fin.append (X p.2) (Y p.1 p.2)) b := by
  classical
  obtain ⟨K,h⟩ := h
  refine ⟨K,fun t c ht A hA hnet => ?_⟩
  let f := fun n (z : Tuple (m+r) n) i => z (Fin.castAdd r i)
  apply h t c ht (fun n => (A n).image (f n))
  · intro n hn
    exact (Nat.cast_le.mpr Finset.card_image_le).trans (hA n hn)
  rw [eventually_curry_iff] at hnet
  obtain ⟨l,hl⟩ := hnet.exists
  filter_upwards [hl] with i hi
  obtain ⟨z,hz,hz'⟩ := hi
  refine ⟨_,Finset.mem_image_of_mem (f _) hz,?_⟩
  rw [pi_norm_le_iff_of_nonneg ht.le] at hz' ⊢
  intro j
  have := hz' (Fin.castAdd r j)
  simpa only [Pi.sub_apply,Fin.append_left,f] using this

theorem eventually_good (h : Moments L X F x) (hn : ∀ᶠ i in L, 0 < s i)
    {R : ℝ} (hb : ∀ i j, ‖X i j‖ ≤ R) (hR : 1 ≤ R)
    (ps : List (StarPoly m)) (hp : ∀ p ∈ ps, eval x p = 0)
    (B : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*m ≤ N)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ a : ℝ, 0 < a ∧ ∀ ρ : ℝ, 0 < ρ → ∀ᶠ i in L,
      Good ps R a (matrixKerDim B hm hk (fun j => dEval T x (ps.get j)) + δ) ρ (X i) := by
  obtain ⟨a,ha,hs⟩ := system_count h hn B ps hm hk hd
  refine ⟨a,ha,fun ρ hρ => ?_⟩
  have he : ∀ᶠ i in L, ∀ j, ‖flat (eval (X i) (ps.get j))‖ ≤ ρ^2 * Real.sqrt (s i) := by
    rw [eventually_all]
    intro j
    exact energy_small (residual h (hp _ (List.get_mem _ _))) hn (pow_pos hρ 2)
  filter_upwards [he,hs] with i hi hi'
  exact ⟨(pi_norm_le_iff_of_nonneg (zero_le_one.trans hR)).mpr (hb i),hi',hi⟩

theorem compare_covers {b R a d : ℝ} (h : Wide L X b) (hn : ∀ᶠ i in L, 0 < s i)
    (hR : 1 ≤ R) (ha : 0 < a) {ps : List (StarPoly m)}
    (hg : ∀ t, 0 < t → ∀ᶠ i in L, Good ps R a d t (X i)) : b ≤ d := by
  classical
  obtain ⟨K,hlow⟩ := h
  by_contra! hd
  let l := (|cost m d|+1)/(b-d)
  have hl : 0 < l := div_pos (by positivity) (sub_pos.mpr hd)
  have hgap : cost m d + d*l < b*l := by
    have hh : (b-d)*l = |cost m d|+1 := mul_div_cancel₀ _ (sub_pos.mpr hd).ne'
    linarith [le_abs_self (cost m d)]
  obtain ⟨r,hr,hu⟩ := upper_cover (d := d) ps hR ha hl
  obtain ⟨k,hk⟩ := exists_nat_gt ((budget m R r + K + b*Real.log r)/(b*l-(cost m d+d*l)))
  rw [div_lt_iff₀ (sub_pos.mpr hgap)] at hk
  let t := r / Real.exp (k*l)
  have ht : 0 < t := by unfold t; positivity
  choose! A _ hnet hsize using hu k
  have hh := hlow t (budget m R r+k*(cost m d+d*l)) ht A hsize (by
    filter_upwards [hn,hg t ht] with i hi hy
    exact hnet _ hi _ hy)
  unfold t at hh
  rw [Real.log_div hr.ne' (Real.exp_pos _).ne',Real.log_exp] at hh
  linarith

theorem from_word_law {b : ℝ} (hn : ∀ᶠ i in L, 0 < s i)
    (law : WordLaw F L S) (dense : DenseWords F S) (hx : ∀ j, S (x j) (fun i => X i j))
    (h : Wide L X b) (T : TensorOpData F) : MicrostatesKerLowerBound F T x b := by
  intro r y ps z hp N hN B hm hk
  obtain ⟨R,Y,hR,hcap,hlim⟩ := lift_aux law dense hx y
  have hn' : ∀ᶠ i in (atTop : Filter ℕ).curry L, 0 < s i.2 :=
    eventually_curry_iff.mpr (Eventually.of_forall fun _ => hn)
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨a,ha,hg⟩ := eventually_good hlim hn' (fun i => hcap i.1 i.2) hR ps hp B hm hk hδ
  exact compare_covers (wide_append h Y) hn' hR ha hg

end Compression.LowerFive.Ch06
