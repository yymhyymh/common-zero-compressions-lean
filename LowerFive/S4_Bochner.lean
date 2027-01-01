import LowerFive.S4_PositiveKernel
import LowerFive.S4_Square

/-! Moving the time integral through a fixed trace pairing by the bounded
Borel functional calculus on a compact real interval. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)
variable {y t : ℝ}

open Set
abbrev box := Icc (-‖T.H‖) ‖T.H‖
def clamp : ℝ → T.box := projIcc _ _ (neg_le_self (norm_nonneg _))

theorem clamp_cont : Continuous T.clamp := continuous_projIcc

theorem realFC_sum {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    T.realFC (fun x => f x + g x) = T.realFC f + T.realFC g := by
  unfold realFC II1.fc
  simp only [Complex.ofReal_add]
  exact F.borel.sum T.selfadj (valid_cont _ (Complex.continuous_ofReal.comp hf))
    (valid_cont _ (Complex.continuous_ofReal.comp hg))

theorem realFC_scale {f : ℝ → ℝ} (c : ℝ) (hf : Continuous f) :
    T.realFC (fun x => c*f x) = c • T.realFC f := by
  unfold realFC II1.fc
  simp only [Complex.ofReal_mul]
  rw [F.borel.prod T.selfadj (valid_cont _ continuous_const)
    (valid_cont _ (f:=fun t => (f t:ℂ)) (Complex.continuous_ofReal.comp hf)),
    F.borel.scalar T.selfadj,smul_mul_assoc,one_mul,Complex.coe_smul]

def pair (b : M) (f : ℝ → ℝ) := F.tau (star b*(T.realFC f*T.v))

theorem pair_scale (b : M) (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    T.pair b (fun u => c*f u) = c • T.pair b f := by
  rw [pair,pair,T.realFC_scale c hf,smul_mul_assoc,mul_smul_comm,tau_real]

def pairing (b : M) : C(T.box,ℝ) →L[ℝ] ℂ := by
  let L : C(T.box,ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun f => T.pair b (fun u => f (T.clamp u))
      map_add' := by
        intro f g
        simp only [ContinuousMap.add_apply,pair]
        rw [T.realFC_sum (f:=fun u => f (T.clamp u)) (g:=fun u => g (T.clamp u)) (f.continuous.comp T.clamp_cont)
          (g.continuous.comp T.clamp_cont),add_mul,mul_add,map_add]
      map_smul' := by
        intro c f
        exact T.pair_scale b c (f.continuous.comp T.clamp_cont) }
  apply L.mkContinuous (‖b‖*‖T.v‖)
  intro f
  have bound : ‖T.realFC (fun t => f (T.clamp t))‖ ≤ ‖f‖ := by
    apply F.borel.bound T.selfadj (valid_cont _ (Complex.continuous_ofReal.comp
      (f.continuous.comp T.clamp_cont)))
    intro u _
    simpa only [Function.comp_apply,Complex.norm_real] using f.norm_coe_le_norm (T.clamp u)
  apply (F.tau_rank _).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) (F.rk_le_one _)).trans
  rw [mul_right_comm ‖b‖,mul_assoc]
  apply (norm_mul_le _ _).trans
  rw [norm_star]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right bound (norm_nonneg _))) (norm_nonneg _)

theorem pairing_eq (b : M) (f : C(T.box,ℝ)) {g : ℝ → ℝ}
    (hg : Continuous g) (eq : ∀ u : T.box, f u = g u) :
    T.pairing b f = T.pair b g := by
  change T.pair b (fun u => f (T.clamp u)) = _
  unfold pair realFC II1.fc
  congr 3
  apply F.borel.agree T.selfadj (valid_cont _ (Complex.continuous_ofReal.comp
    (f.continuous.comp T.clamp_cont))) (valid_cont _ (Complex.continuous_ofReal.comp hg))
  intro u hu
  change (f (T.clamp u):ℂ) = (g u:ℂ)
  rw [clamp,projIcc_of_mem _ (show u ∈ Icc (-‖T.H‖) ‖T.H‖ from abs_le.mp hu),eq]

def sectionFn (y t u : ℝ) := (Poisson.kernel y t u)^2
theorem section_cont (hy : 0 < y) : Continuous (sectionFn y t) := by
  unfold sectionFn Poisson.kernel
  exact (continuous_const.div (by fun_prop) (fun _ => by positivity)).pow _

def curves (y : ℝ) (hy : 0 < y) : C(ℝ,C(T.box,ℝ)) :=
  ContinuousMap.curry (⟨fun p => sectionFn y p.1 p.2,by
    unfold sectionFn Poisson.kernel
    exact (continuous_const.div (by fun_prop) (fun _ => by positivity)).pow _⟩ :
      C(ℝ × T.box,ℝ))

theorem pairing_curve (hy : 0 < y) (b : M) (t : ℝ) :
    T.pairing b (T.curves y hy t) = T.pair b (sectionFn y t) :=
  T.pairing_eq b _ (section_cont hy) (fun _ => rfl)

theorem curve_cont (hy : 0 < y) (b : M) : Continuous (fun t => T.pair b (sectionFn y t)) := by
  simpa only [Function.comp_def,T.pairing_curve hy] using
    (T.pairing b).continuous.comp (T.curves y hy).continuous

theorem pair_integral (hy : 0 < y) (b : M) :
    (2*y/Real.pi) • (∫ t in closedWindow, T.pair b (sectionFn y t)) =
      T.pair b (Poisson.weight y) := by
  let f := T.curves y hy
  have hi : Integrable f (volume.restrict closedWindow) := f.continuous.integrableOn_Icc
  calc
    _ = (2*y/Real.pi) • (∫ t in closedWindow, T.pairing b (f t)) := by
      simp only [f,T.pairing_curve hy]
    _ = T.pairing b ((2*y/Real.pi) • ∫ t in closedWindow, f t) := by
      rw [(T.pairing b).integral_comp_comm hi,map_smul]
    _ = _ := by
      apply T.pairing_eq _ _ (Poisson.continuous_weight y)
      intro u
      rw [Poisson.square_normalized hy,ContinuousMap.smul_apply,smul_eq_mul,
        ← ContinuousMap.evalCLM_apply ℝ u,← (ContinuousMap.evalCLM ℝ u).integral_comp_comm hi]
      rfl
end Pullback
end Compression.LowerFive.Ch12_14
