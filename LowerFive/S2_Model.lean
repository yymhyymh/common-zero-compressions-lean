import LowerFive.S2_Density
import LowerFive.S2_Amalgamation

/-! A concrete reference pair of projections for each target weight p.
Conjugation by the third generator supplies an independent copy. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable {F : II1 M} (FT : FreeTriple F) {b : M}

def conjugateThird (b : M) := FT.X₀ 2 * b * FT.X₀ 2

theorem conjugate_proj (hb : Projection b) : Projection (conjugateThird FT b) := by
  obtain ⟨hs,hx,_⟩ := FT.hX₀ 2
  constructor
  · unfold conjugateThird
    rw [← mul_assoc,← mul_assoc,mul_assoc _ (FT.X₀ 2) (FT.X₀ 2),hx,mul_one,
      mul_assoc _ b b,hb.sq]
  · simp [conjugateThird,hs,hb.sa,mul_assoc]

theorem conjugate_trace (b : M) : F.tr (conjugateThird FT b) = F.tr b := by
  rw [conjugateThird,F.traceFacts.cyclic,← mul_assoc,(FT.hX₀ 2).2.1,one_mul]

theorem conjugate_alternating {p : ℝ} (hb : Projection b) (h : b ∈ D₀ FT)
    (ht : F.tr b = p) :
    Alternating F b ((2:ℝ) • conjugateThird FT b - 1) p (↑(1-2*p):ℂ) := by
  let D := b - (p:ℂ) • (1:M)
  let C := FT.X₀ 2
  have hd : D ∈ D₀ FT := (D₀ FT).sub_mem h ((D₀ FT).smul_mem (D₀ FT).one_mem _)
  have hd' : F.tau D = 0 := by
    rw [show D = b-(p:ℂ) • (1:M) from rfl,map_sub,tau_sa F hb.sa,ht,map_smul,F.one,
      smul_eq_mul,mul_one,sub_self]
  have he : (2:ℝ) • conjugateThird FT b - 1 + (↑(1-2*p):ℂ) • (1:M) = (2:ℂ) • (C*D*C) := by
    unfold D C conjugateThird
    rw [mul_sub,mul_smul_comm,mul_one,sub_mul,smul_mul_assoc,(FT.hX₀ 2).2.1,
      ← Complex.coe_smul (2:ℝ)]
    push_cast
    module
  have hcore : Core FT (C*D*C) := core_join FT (core_gen FT) hd hd' (core_gen FT)
  have hpow (n : ℕ) : Tail FT 2 (C*D*C*(D*(C*D*C))^n) := by
    induction n with
    | zero => simpa only [pow_zero,mul_one] using hcore.1
    | succ n ih =>
      rw [pow_succ']
      simpa only [mul_assoc] using hcore.2 D hd hd' _ ih
  intro n
  rw [he,mul_smul_comm,smul_pow,smul_pow,smul_mul_assoc,mul_smul_comm,map_smul,map_smul,
    map_smul]
  change (2:ℂ)^(n+1) • F.tau ((D*(C*D*C))^(n+1)) = 0 ∧
    (2:ℂ) • (2:ℂ)^n • F.tau (C*D*C*(D*(C*D*C))^n) = 0
  rw [pow_succ' (D*(C*D*C)),mul_assoc D (C*D*C) ((D*(C*D*C))^n)]
  rw [tail_centered FT hd hd' (hpow n),tail_trace FT (hpow n)]
  simp

include FT in
/-- Realize the law used in the quantile change without postulating a free model. -/
theorem reference_pair {σ : ℝ} (hs : 0 ≤ σ) (hs' : σ < 1) :
    ∃ b c : M, Projection b ∧ Projection c ∧
      F.tr b = (1-σ)/2 ∧ F.tr c = (1-σ)/2 ∧
      Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ := by
  have hp : 0 < (1-σ)/2 := by linarith
  obtain ⟨s,hb,ht,_⟩ := exists_cut F (originalQ_proj FT 0)
    (corner_comp (originalQ_proj FT 0) _) (v₀_sa FT) (original_atomless FT 0 1 (by decide))
    hp.le (by rw [originalQ_tr]; linarith)
  have hmem : F.spectral (v₀ FT) (cutSet s) ∈ D₀ FT :=
    firstPair_span FT (cut_mem F _ (v₀_mem FT) (v₀_sa FT) s)
  refine ⟨_,_,hb.proj,conjugate_proj FT hb.proj,ht,(conjugate_trace FT _).trans ht,?_⟩
  have hm := conjugate_alternating FT hb.proj hmem ht
  rwa [show (1:ℝ)-2*((1-σ)/2) = σ by ring] at hm

theorem original_density {l r : ℝ} (hl : 0 < l) (hlr : l < r) (hr : r < 1) :
    F.tr (comp (originalQ FT 0) (F.spectral (v₀ FT) (Ioc l r))) =
      ∫ t in Ioc l r, density 0 t := by
  apply projection_density F (originalQ_proj FT 0) (originalQ_proj FT 1) _
    le_rfl zero_lt_one _ hl hlr (by simpa using hr)
  · rw [originalQ_tr]; norm_num
  · rw [show (2:ℝ) • originalQ FT 1 - 1 = FT.X₀ 1 from positiveHalf_center _]
    simpa [originalQ] using original_pair FT 0 1 (by decide)

theorem density_dominated {σ t : ℝ} (ht : t ∈ Ioo 0 (1-σ^2)) :
    density σ t ≤ density 0 t := by
  have ht' : t < 1 := by nlinarith [ht.2]
  have hp := ht.1
  rw [density_formula ht,density_formula (σ := (0:ℝ)) (by simpa using And.intro hp ht')]
  exact div_le_div_of_nonneg_right (Real.sqrt_le_sqrt
    (mul_le_mul_of_nonneg_left (by norm_num; nlinarith) hp.le))
    (by have := sub_pos.mpr ht'; positivity)

end Compression.LowerFive.Ch02_03_04
