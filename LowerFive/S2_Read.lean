import LowerFive.S2_Matrix

/-! Real bounded functions in a fixed corner, with the ambient unit
replaced by the corner projection in constant terms. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

def BoundedReal (f : ℝ → ℝ) := Measurable f ∧ ∃ B : ℝ, ∀ t, |f t| ≤ B

variable {f g : ℝ → ℝ}

theorem BoundedReal.const (a : ℝ) : BoundedReal (fun _ => a) :=
  ⟨measurable_const,|a|,fun _ => le_rfl⟩

theorem BoundedReal.add (hf : BoundedReal f) (hg : BoundedReal g) :
    BoundedReal (fun t => f t + g t) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨b,hb⟩ := hg.2
  exact ⟨hf.1.add hg.1,a+b,fun t => (abs_add_le _ _).trans (add_le_add (ha t) (hb t))⟩

theorem BoundedReal.sub (hf : BoundedReal f) (hg : BoundedReal g) :
    BoundedReal (fun t => f t - g t) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨b,hb⟩ := hg.2
  exact ⟨hf.1.sub hg.1,a+b,fun t => (abs_sub _ _).trans (add_le_add (ha t) (hb t))⟩

theorem BoundedReal.mul (hf : BoundedReal f) (hg : BoundedReal g) :
    BoundedReal (fun t => f t * g t) := by
  obtain ⟨a,ha⟩ := hf.2
  obtain ⟨b,hb⟩ := hg.2
  refine ⟨hf.1.mul hg.1,a*b,fun t => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha t) (hb t) (abs_nonneg _) ((abs_nonneg _).trans (ha t))

omit [WStarAlgebra M] in
theorem BoundedReal.valid (hf : BoundedReal f) (x : M) :
    ValidBorel x (fun t => (f t : ℂ)) := by
  obtain ⟨a,ha⟩ := hf.2
  exact ⟨Complex.measurable_ofReal.comp hf.1,a,fun t _ => by simpa using ha t⟩

variable (F : II1 M) {b H : M}

def readReal (b H : M) (f : ℝ → ℝ) := F.fcCorner b H (fun t => (f t:ℂ))

theorem read_corner (hb : Projection b) (H : M) (f : ℝ → ℝ) : InCorner b (readReal F b H f) :=
  corner_comp hb _

theorem read_sa (hb : Projection b) (hs : star H = H) (hf : BoundedReal f) :
    star (readReal F b H f) = readReal F b H f := by
  apply sa_comp hb
  unfold II1.fc
  rw [← F.borel.adj hs (hf.valid H)]
  simp

theorem read_const (hb : Projection b) (hs : star H = H) (a : ℝ) :
    readReal F b H (fun _ => a) = a • b := by
  rw [readReal,II1.fcCorner,II1.fc,F.borel.scalar hs,Complex.coe_smul,comp_smul,comp_id hb]

theorem read_add (b : M) (hs : star H = H) (hf : BoundedReal f) (hg : BoundedReal g) :
    readReal F b H (fun t => f t + g t) = readReal F b H f + readReal F b H g := by
  simp only [readReal,II1.fcCorner,II1.fc,Complex.ofReal_add,
    F.borel.sum hs (hf.valid H) (hg.valid H),comp_add]

theorem read_sub (b : M) (hs : star H = H) (hf : BoundedReal f) (hg : BoundedReal g) :
    readReal F b H (fun t => f t - g t) = readReal F b H f - readReal F b H g := by
  simp only [readReal,II1.fcCorner,Complex.ofReal_sub,
    fc_sub F hs (hf.valid H) (hg.valid H),comp_sub]

theorem read_mul (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (hf : BoundedReal f) (hg : BoundedReal g) :
    readReal F b H (fun t => f t * g t) = readReal F b H f * readReal F b H g := by
  have hc := F.fc_commute hs (hH.2.trans hH.1.symm) (hg.valid H)
  simp only [readReal,II1.fcCorner,II1.fc,Complex.ofReal_mul,
    F.borel.prod hs (hf.valid H) (hg.valid H)]
  let X := F.fc H (fun t => (f t:ℂ))
  let Y := F.fc H (fun t => (g t:ℂ))
  change b*(X*Y)*b=b*X*b*(b*Y*b)
  change Y*b=b*Y at hc
  have he : b*Y*b=Y*b := by rw [← hc,mul_assoc,hb.sq]
  rw [he,mul_assoc (b*X) b (Y*b),← mul_assoc b Y b,he]
  simp only [mul_assoc]

theorem read_commute (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (hf : BoundedReal f) (hg : BoundedReal g) :
    readReal F b H f * readReal F b H g = readReal F b H g * readReal F b H f := by
  rw [← read_mul F hb hH hs hf hg,← read_mul F hb hH hs hg hf]
  simp only [mul_comm]

theorem read_bound (hb : Projection b) (hs : star H = H)
    (hf : BoundedReal f) {R : ℝ} (h : ∀ t, |f t| ≤ R) :
    ‖readReal F b H f‖ ≤ R := by
  let x := F.fc H (fun t => (f t:ℂ))
  have hx : ‖x‖ ≤ R := F.borel.bound hs (hf.valid H) (by intro t _; simpa using h t)
  change ‖b*x*b‖ ≤ _
  refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm hb)).trans ?_)
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) (proj_norm hb)).trans hx)

def clamp (t : ℝ) := min 1 (max 0 t)
def off (t : ℝ) := Real.sqrt (t*(1-t))

theorem clamp_range (t : ℝ) : clamp t ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem clamp_eq {t : ℝ} (h : t ∈ Icc (0:ℝ) 1) : clamp t = t := by
  rw [clamp,max_eq_right h.1,min_eq_right h.2]

theorem theta_clamp (t : ℝ) : theta (clamp t) = theta t := by
  by_cases h : t ∈ Icc (0:ℝ) 1
  · rw [clamp_eq h]
  rcases lt_or_ge t 0 with ht|ht
  · rw [theta,theta,clamp,max_eq_left ht.le,min_eq_right zero_le_one]
    rw [Real.arccos_eq_pi.mpr (by linarith),Real.arccos_eq_pi.mpr (by linarith)]
  · have hu : 1 < t := lt_of_not_ge (fun h' => h ⟨ht,h'⟩)
    rw [theta,theta,clamp,max_eq_right ht,min_eq_left hu.le]
    rw [Real.arccos_eq_zero.mpr (by linarith),Real.arccos_eq_zero.mpr (by linarith)]

theorem unit_bounded (hf : Measurable f) (hu : ∀ t, f t ∈ Icc (0:ℝ) 1) : BoundedReal f :=
  ⟨hf,1,fun t => by rw [abs_of_nonneg (hu t).1];exact (hu t).2⟩

theorem clamp_bounded : BoundedReal clamp :=
  unit_bounded (by unfold clamp; fun_prop) clamp_range

theorem off_bounded (hf : BoundedReal f) : BoundedReal (fun t => off (f t)) := by
  obtain ⟨R,hR⟩ := (hf.mul ((BoundedReal.const 1).sub hf)).2
  exact ⟨Real.continuous_sqrt.measurable.comp (hf.1.mul (measurable_const.sub hf.1)),
    Real.sqrt R,fun t => by
      change |off (f t)| ≤ _
      rw [off,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact Real.sqrt_le_sqrt ((le_abs_self _).trans (hR t))⟩

theorem off_sq {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : off t*off t = t-t*t := by
  rw [← pow_two,off,Real.sq_sqrt (mul_nonneg ht.1 (sub_nonneg.mpr ht.2))]
  ring

theorem read_off_sq (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (hf : BoundedReal f) (hu : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    let V := readReal F b H f
    let K := readReal F b H (fun t => off (f t))
    K*K=V-V*V := by
  dsimp only
  rw [← read_mul F hb hH hs (off_bounded hf) (off_bounded hf),
    ← read_mul F hb hH hs hf hf,← read_sub F b hs hf (hf.mul hf)]
  simp_rw [off_sq (hu _)]

theorem read_pos (hb : Projection b) (hs : star H = H)
    (hf : BoundedReal f) (h : ∀ t, 0 ≤ f t) : Pos (readReal F b H f) := by
  obtain ⟨a,ha⟩ := F.borel.pos hs (hf.valid H) (fun t _ => ⟨rfl,h t⟩)
  refine ⟨a*b,?_⟩
  rw [readReal,II1.fcCorner,comp,II1.fc,ha,star_mul,hb.sa]
  simp only [mul_assoc]

omit [WStarAlgebra M] in
theorem positive_root_eq {x y : M} (hx : Pos x) (hy : Pos y) (he : x*x=y*y) : x=y := by
  letI : PartialOrder M := CStarAlgebra.spectralOrder M
  letI : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  have h₁ : 0 ≤ x := by obtain ⟨a,rfl⟩ := hx; exact star_mul_self_nonneg _
  have h₂ : 0 ≤ y := by obtain ⟨a,rfl⟩ := hy; exact star_mul_self_nonneg _
  exact (CFC.sqrt_unique he h₁).symm.trans (CFC.sqrt_mul_self y h₂)

theorem read_clamp {c : M} (hb : Projection b) (hc : Projection c)
    (ha : comp b (F.spectral (comp b c) {0})=0) :
    readReal F b (comp b c) clamp = comp b c := by
  let H := comp b c
  have hs := sa_comp hb hc.sa
  have hH := corner_comp hb c
  have hn : ‖H‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm hb)).trans ?_)
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (proj_norm hc)).trans (proj_norm hb))
  have hv := validChi H (S := Ioi 0) measurableSet_Ioi
  have hp : comp b (F.spectral H (Ioi 0)) = b := by
    apply F.piece_eq (spectral_corner_piece F hb hH hs measurableSet_Ioi) hb
    rw [← tailV_corner F hb hH hs ha,tailV_zero F hb hc ha]
  let P := F.spectral H (Ioi 0)
  have hfix : P*b=b := by
    have hcomm : P*b=b*P := F.fc_commute hs (hH.2.trans hH.1.symm) hv
    change b*P*b=b at hp
    rwa [← hcomm,mul_assoc,hb.sq] at hp
  let f := fun t => (clamp t:ℂ)
  let g := fun t : ℝ => (t:ℂ)
  have hf : ValidBorel H f := clamp_bounded.valid H
  have hg : ValidBorel H g :=
    ⟨Complex.measurable_ofReal,1,fun t ht => by simpa [g] using ht.trans hn⟩
  have hv' (u : ℝ → ℂ) (hu : ValidBorel H u) :
      ValidBorel H (fun t => u t * chi (Ioi 0) t) := by
    obtain ⟨R,hR⟩ := hu.2
    refine ⟨hu.1.mul hv.1,R,fun t ht => ?_⟩
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (valid_chi_bound _ _)).trans (hR t ht)
  have he := F.borel.agree hs (hv' _ hf) (hv' _ hg) (by
    intro t ht
    by_cases h : 0 < t
    · rw [show f t = g t from congrArg Complex.ofReal (clamp_eq
        ⟨h.le,(le_abs_self _).trans (ht.trans hn)⟩)]
    · simp [chi,h])
  rw [F.borel.prod hs hf hv,F.borel.prod hs hg hv,show F.borel.val H g = H from F.borel.coord hs] at he
  change F.fc H f * P = H*P at he
  change b*F.fc H f*b=H
  calc
    _ = b*(F.fc H f * P)*b := by simp only [mul_assoc,hfix]
    _ = H := by rw [he,mul_assoc,mul_assoc,hfix,hH.2,hH.1]

end Compression.LowerFive.Ch02_03_04
