import Approved
import Nodes.L07
import Nodes.U09

/-! 下册 §3.5。U29 先在每个符号上给出多项式等式。
其后的截断、取上确界与镜像交织都只涉及固定的算子。 -/
open Compression Compression.Book Compression.Library Filter MeasureTheory
open scoped Topology
namespace Compression.Work.L08
noncomputable section
set_option autoImplicit false

local notation "I" => Set.Icc (0 : ℝ) 1

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {X : Fin 3 → M} {p u J₀ U : M} {cols : Fin 2 → M}
  {s : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  {L : L06.JointLimit F X p u cols} {W : Finset ℝ} {v : L06.Test}

section Polynomial
open U29

omit [WStarAlgebra M] in
theorem T_z_eq (p : M) (X : Fin 3 → M) (z : L06.Vec) :
    L06.T_z p X z = (1-p) * (∑ i, z i • X i) * p := by
  simp only [L06.T_z, L06.T_raw, U12.rawCross, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc]

/-- 将复系数先并入固定算子。词表与网格、符号均无关。 -/
def weightedPoly (X : Fin 3 → M) (W : Finset ℝ) (z : L06.Vec) : OpPoly M :=
  let P := compRealPoly (L07.pPoly W) (ZPoly (X 2))
  let R := addPoly (constPoly 1) (smulPoly (-1) halfPoly)
  let T := mulPoly (mulPoly R (constPoly (∑ i, z i • X i))) halfPoly
  mulPoly (mulPoly P T) P

theorem weightedPoly_eval (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (W : Finset ℝ) (z : L06.Vec) (v : L06.Test) :
    evalPoly (weightedPoly X W z) (U11.J F p u cols v) =
      Polynomial.aeval (U30.Z F X p u cols v) (L07.pPoly W) *
        L06.T_z (U11.half F p u cols v) X z *
        Polynomial.aeval (U30.Z F X p u cols v) (L07.pPoly W) := by
  simp only [weightedPoly, eval_mulPoly, eval_compRealPoly, eval_ZPoly, eval_addPoly,
    eval_constPoly, eval_smulPoly, eval_halfPoly, neg_one_smul, ← sub_eq_add_neg,
    T_z_eq, U11.half, U30.Z]

theorem poly_vanish (H : L07.ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (hv : U11.SignFun v) {z : L06.Vec} (hz : z ∈ L07.V₀ L) :
    Polynomial.aeval (U30.Z F X p u cols v) (L07.pPoly W) *
      L06.T_z (U11.half F p u cols v) X z *
      Polynomial.aeval (U30.Z F X p u cols v) (L07.pPoly W) = 0 := by
  rw [← weightedPoly_eval]
  refine exact_zero_gridAvg h.base h.coord _ L.strictMono ?_ hv
  simp only [weightedPoly_eval]
  exact H.pPoly_n2sq_tendsto hX h hz

end Polynomial


/-! ### 有界截断。这里 x 和 f 均固定。 -/

def cutSet (f : ℝ → ℝ) (n : ℕ) : Set ℝ :=
  {t ∈ I | 1 / ((n : ℝ) + 1) ≤ |f t|}

def liveSet (f : ℝ → ℝ) : Set ℝ := {t ∈ I | f t ≠ 0}

def b (f : ℝ → ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  if 1 / ((n : ℝ) + 1) ≤ |f t| then (f t)⁻¹ else 0

def Qn (F : II1 M) (x : M) (f : ℝ → ℝ) (n : ℕ) := F.spectral x (cutSet f n)

def Qv (F : II1 M) (x : M) (W : Finset ℝ) := F.spectral x (I \ (W : Set ℝ))

variable {f : ℝ → ℝ} {x T : M}

private theorem cut_meas (hf : Continuous f) (n : ℕ) : MeasurableSet (cutSet f n) :=
  measurableSet_Icc.inter (measurableSet_le measurable_const hf.abs.measurable)

private theorem cut_mono (f : ℝ → ℝ) : Monotone (cutSet f) := by
  intro m n h t ht
  exact ⟨ht.1, (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < m + 1)
    (by exact_mod_cast Nat.add_le_add_right h 1)).trans ht.2⟩

private theorem cut_union (f : ℝ → ℝ) : (⋃ n, cutSet f n) = liveSet f := by
  ext t
  rw [Set.mem_iUnion]
  constructor
  · rintro ⟨n, hi, hn⟩
    exact ⟨hi, abs_pos.mp (lt_of_lt_of_le (by positivity) hn)⟩
  · rintro ⟨hi, ht⟩
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr ht)
    exact ⟨n, hi, hn.le⟩

private theorem live_meas (hf : Continuous f) : MeasurableSet (liveSet f) := by
  rw [← cut_union]
  exact MeasurableSet.iUnion (cut_meas hf)

omit [WStarAlgebra M] in
private theorem validChi (x : M) {S : Set ℝ} (hs : MeasurableSet S) :
    ValidBorel x (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

omit [WStarAlgebra M] in
theorem valid_b (x : M) (hf : Continuous f) (n : ℕ) :
    ValidBorel x (fun t => (b f n t : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp (Measurable.ite
    (measurableSet_le measurable_const hf.abs.measurable) hf.measurable.inv measurable_const),
    (n : ℝ) + 1, fun t _ => ?_⟩
  rw [Complex.norm_real, Real.norm_eq_abs, b]
  split
  · rename_i ht
    rw [abs_inv]
    simpa only [one_div, inv_inv] using
      one_div_le_one_div_of_le (by positivity) ht
  · rw [abs_zero]
    positivity

variable (F)

theorem Qn_mono (hx : star x = x) (hf : Continuous f) {m n : ℕ} (hmn : m ≤ n) :
    Piece (Qn F x f m) (Qn F x f n) :=
  F.borel.mono hx (cut_meas hf m) (cut_meas hf n) (cut_mono f hmn)

/-- 迹测度的下连续性给出余投影迹趋零。U09 将其提升为有界强收敛。 -/
theorem Qn_strong (hx : star x = x) (hf : Continuous f) :
    F.BoundedStrong atTop (Qn F x f) (F.spectral x (liveSet f)) := by
  let Q := F.spectral x (liveSet f)
  have hQ : Projection Q := F.spectral_proj hx (live_meas hf)
  have sub (n : ℕ) : Piece (Qn F x f n) Q := by
    apply F.borel.mono hx (cut_meas hf n) (live_meas hf)
    rw [← cut_union]
    exact Set.subset_iUnion _ n
  letI := F.borel.prob hx
  have lim : Tendsto (fun n => F.tr (Qn F x f n)) atTop (𝓝 (F.tr Q)) := by
    have ht := tendsto_measure_iUnion_atTop (μ := F.borel.μ x) (cut_mono f)
    rw [cut_union] at ht
    simp only [Qn, Q, F.spectral_mass hx (cut_meas hf _), F.spectral_mass hx (live_meas hf)]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  have diff : F.BoundedStrong atTop (fun n => Q - Qn F x f n) 0 := by
    apply U09.proj_tendsto_zero F (fun n => ((sub n).compl hQ).proj)
    simpa only [map_sub, sub_self] using lim.const_sub (F.tr Q)
  simpa only [sub_sub_cancel, sub_zero] using
    U09.boundedStrong_sub F (U09.boundedStrong_const F atTop Q) diff

theorem Qn_sup (hx : star x = x) (hf : Continuous f) :
    ProjSup (Set.range (Qn F x f)) (F.spectral x (liveSet f)) := by
  have hp := F.spectral_proj hx (live_meas hf)
  refine ⟨hp, ?_, ?_⟩
  · rintro _ ⟨n,rfl⟩
    apply F.borel.mono hx (cut_meas hf n) (live_meas hf)
    rw [← cut_union]
    exact Set.subset_iUnion _ n
  · intro q hq h
    have ht := Qn_strong F hx hf
    have he (n : ℕ) := (h _ (Set.mem_range_self (f := Qn F x f) n)).left
    have hm := F.strongMul (U09.boundedStrong_const F atTop q) ht
    simp only [he] at hm
    have eq := U09.boundedStrong_unique F hm ht
    exact ⟨hp, by simpa only [star_mul, hp.sa, hq.sa] using congrArg star eq, eq⟩


local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

omit [WStarAlgebra M] in
private theorem valid_mul {g k : ℝ → ℂ} (hg : ValidBorel x g) (hk : ValidBorel x k) :
    ValidBorel x (fun t => g t * k t) := by
  obtain ⟨A,hA⟩ := hg.2
  obtain ⟨B,hB⟩ := hk.2
  refine ⟨hg.1.mul hk.1, A * B, fun t ht => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (hA t ht) (hB t ht) (norm_nonneg _) ((norm_nonneg _).trans (hA t ht))

/- S01 的 agree 只直接提供闭范数区间上的一致性。用正支撑及零角公式
将它缩到 [0,1]，特别保留零特征值处的函数值。 -/
private theorem fc_unit_congr (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1)
    {g k : ℝ → ℂ} (hg : ValidBorel x g) (hk : ValidBorel x k)
    (he : ∀ t ∈ I, g t = k t) : F.fc x g = F.fc x k := by
  have sx := (IsSelfAdjoint.of_nonneg hx).star_eq
  let a := CFC.sqrt x
  have ha : star a * a = x := by
    rw [(IsSelfAdjoint.of_nonneg (show 0 ≤ a from CFC.sqrt_nonneg)).star_eq]
    exact CFC.sqrt_mul_sqrt_self x hx
  let P := F.spectral x (Set.Ioi 0)
  have hp : Projection P := F.spectral_proj sx measurableSet_Ioi
  have xp : x * P = x := by
    have ep : P = F.rs a := by rw [U06.rs_spectral, ha]
    rw [ep, ← ha, mul_assoc, (F.rs_spec a).fix]
  have hc : InCorner P x := ⟨by simpa only [star_mul, hp.sa, sx] using congrArg star xp, xp⟩
  have valid := validChi x (S := Set.Ioi 0) measurableSet_Ioi
  have eq : P * F.fc x g = P * F.fc x k := by
    unfold P II1.spectral II1.fc
    rw [← F.borel.prod sx (validChi x measurableSet_Ioi) hg,
        ← F.borel.prod sx (validChi x measurableSet_Ioi) hk]
    apply F.borel.agree sx (valid_mul valid hg) (valid_mul valid hk)
    intro t ht
    by_cases h : 0 < t
    · rw [he t ⟨h.le, (le_abs_self _).trans (ht.trans hn)⟩]
    · simp [chi, h]
  rw [F.fc_corner hp hc sx hg, F.fc_corner hp hc sx hk, he 0 (by simp),
    II1.fcCorner, II1.fcCorner, comp, comp, eq]

/-- 截断逆乘在两侧都给出同一谱投影。 -/
theorem Qn_factor (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) (hf : Continuous f) (n : ℕ) :
    let B := F.fc x (fun t => (b f n t : ℂ))
    B * cfc f x = Qn F x f n ∧ cfc f x * B = Qn F x f n := by
  have sx := (IsSelfAdjoint.of_nonneg hx).star_eq
  have vb := valid_b x hf n
  have vf := U30.valid_extend x hf.continuousOn
  dsimp only
  rw [← L06.window_cfc F hx hn hf.continuousOn]
  unfold L06.window II1.fc
  rw [← F.borel.prod sx vb vf, ← F.borel.prod sx vf vb]
  have eq : (fun t => U30.extend f t * (b f n t : ℂ)) =
      (fun t => (b f n t : ℂ) * U30.extend f t) := funext fun _ => mul_comm _ _
  rw [eq, and_self]
  apply fc_unit_congr F hx hn (valid_mul vb vf) (validChi _ (cut_meas hf n))
  intro t ht
  simp only [U30.extend, abs_of_nonneg ht.1, min_eq_left ht.2, chi, cutSet,
    Set.mem_setOf_eq, ht, true_and, b]
  split
  · rename_i h
    have hne : f t ≠ 0 := abs_pos.mp (lt_of_lt_of_le (by positivity) h)
    simp [hne]
  · simp

theorem Qn_vanish (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) (hf : Continuous f)
    (hT : cfc f x * T * cfc f x = 0) (n : ℕ) :
    Qn F x f n * T * Qn F x f n = 0 := by
  obtain ⟨hl,hr⟩ := Qn_factor F hx hn hf n
  let B := F.fc x (fun t => (b f n t : ℂ))
  calc
    _ = (B * cfc f x) * T * (cfc f x * B) := by rw [hl,hr]
    _ = B * (cfc f x * T * cfc f x) * B := by simp only [mul_assoc]
    _ = 0 := by rw [hT, mul_zero, zero_mul]

/-- 非零集投影是最小左支撑，故能比较两个不同自伴元的谱演算。 -/
theorem live_left (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) (hf : Continuous f) :
    Left (cfc f x) (F.spectral x (liveSet f)) := by
  have sx := (IsSelfAdjoint.of_nonneg hx).star_eq
  have vs := validChi x (live_meas hf)
  have vf := U30.valid_extend x hf.continuousOn
  refine ⟨F.spectral_proj sx (live_meas hf), ?_, ?_⟩
  · rw [← L06.window_cfc F hx hn hf.continuousOn]
    unfold L06.window II1.spectral II1.fc
    rw [← F.borel.prod sx vs vf]
    apply fc_unit_congr F hx hn (valid_mul vs vf) vf
    intro t ht
    by_cases h : f t = 0 <;>
      simp [chi, liveSet, ht.1, ht.2, U30.extend, abs_of_nonneg ht.1, min_eq_left ht.2, h]
  · intro q hq h
    apply (Qn_sup F sx hf).least q hq
    rintro _ ⟨n,rfl⟩
    have hp := F.spectral_proj sx (cut_meas hf n)
    have he : q * Qn F x f n = Qn F x f n := by
      rw [← (Qn_factor F hx hn hf n).2, ← mul_assoc, h]
    exact ⟨hp, by simpa only [Qn, star_mul, hp.sa, hq.sa] using congrArg star he, he⟩

/-- 由谱支撑也可去掉截断集定义中的区间限制。 -/
theorem Qn_spectral (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) (hf : Continuous f) (n : ℕ) :
    Qn F x f n = F.spectral x {t | 1 / ((n : ℝ) + 1) ≤ |f t|} := by
  apply fc_unit_congr F hx hn (validChi _ (cut_meas hf n))
    (validChi _ (measurableSet_le measurable_const hf.abs.measurable))
  intro t ht
  simp only [chi, cutSet, Set.mem_setOf_eq, ht, true_and]

omit [WStarAlgebra M] in
theorem subrect {a b q : M} (ha : Piece a q) (hb : Piece b q)
    (hT : q * T * q = 0) : a * T * b = 0 := by
  calc
    _ = (a*q) * T * (q*b) := by rw [ha.right,hb.left]
    _ = a * (q*T*q) * b := by simp only [mul_assoc]
    _ = 0 := by rw [hT,mul_zero,zero_mul]

/-- 同一层内先取两个截断指标的最大值，再对全部交叉项取上确界。 -/
theorem live_vanish (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) (hf : Continuous f)
    (hT : cfc f x * T * cfc f x = 0) :
    F.spectral x (liveSet f) * T * F.spectral x (liveSet f) = 0 := by
  have sx := (IsSelfAdjoint.of_nonneg hx).star_eq
  have sup := Qn_sup F sx hf
  apply F.sup_cross sup sup
  rintro _ ⟨m,rfl⟩ _ ⟨n,rfl⟩
  exact subrect (Qn_mono F sx hf (le_max_left m n)) (Qn_mono F sx hf (le_max_right m n))
    (Qn_vanish F hx hn hf hT (max m n))

section Square

variable {d : M}

omit [WStarAlgebra M] in
private theorem square_bounds (hd : 0 ≤ d) (hn : ‖d‖ ≤ 1) (he : d*d = x) :
    0 ≤ x ∧ ‖x‖ ≤ 1 := by
  rw [← he]
  exact ⟨by simpa only [(IsSelfAdjoint.of_nonneg hd).star_eq] using star_mul_self_nonneg d,
    (norm_mul_le d d).trans (mul_le_one₀ hn (norm_nonneg _) hn)⟩

/-- S01 未假定任意 Borel 复合律。对 d² 和 d 分别认出同一个
p_W(d²) 的最小左支撑，利用 W ⊆ [0,1] 排除负平方根。 -/
theorem Qv_eq (hW : L07.InUnit W) (hd : 0 ≤ d) (hn : ‖d‖ ≤ 1) (he : d*d = x) :
    F.spectral x (liveSet (L07.pPoly W).eval) = Qv F d W := by
  let g : ℝ → ℝ := fun t => (L07.pPoly W).eval (t ^ 2)
  have hg : Continuous g := (L07.pPoly W).continuous.comp (continuous_id.pow 2)
  have sets : liveSet g = I \ (W : Set ℝ) := by
    ext t
    change (t ∈ I ∧ g t ≠ 0) ↔ (t ∈ I ∧ t ∉ W)
    refine and_congr_right fun ht => not_congr ?_
    simpa only [L07.hFun, sq_eq_zero_iff, g] using L07.hFun_eq_zero_iff hW ht
  obtain ⟨hx,hxn⟩ := square_bounds hd hn he
  have eq : cfc g d = cfc (L07.pPoly W).eval x := by
    have sa := IsSelfAdjoint.of_nonneg hd
    unfold g
    rw [cfc_map_polynomial (L07.pPoly W) (fun t : ℝ => t ^ 2) d sa,
      cfc_pow_id (R := ℝ) d 2 sa, sq d, he, cfc_polynomial _ _ (IsSelfAdjoint.of_nonneg hx)]
  have hs := live_left F hd hn hg
  rw [sets, eq] at hs
  exact left_unique (live_left F hx hxn (L07.pPoly W).continuous) hs

end Square

variable {F}

theorem rect_vanish_full (H : L07.ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (hv : U11.SignFun v) {z : L06.Vec} (hz : z ∈ L07.V₀ L) :
    Qv F (U30.D F X p u cols v) W * L06.T_z (U11.half F p u cols v) X z *
      Qv F (U30.D F X p u cols v) W = 0 := by
  have A := h.atSign hv
  have hj := L06.half_difference A.chart.plus
  have hd : 0 ≤ U30.D F X p u cols v := CFC.sqrt_nonneg
  have hn : ‖U30.D F X p u cols v‖ ≤ 1 := L06.D_norm A.proj A.tr hj hX
  have he : U30.D F X p u cols v * U30.D F X p u cols v = U30.Z F X p u cols v :=
    L06.D_sq A.proj A.tr hj hX
  obtain ⟨hx,hxn⟩ := square_bounds hd hn he
  rw [← Qv_eq F H.inUnit hd hn he]
  apply live_vanish F hx hxn (L07.pPoly W).continuous
  rw [cfc_polynomial _ _ (IsSelfAdjoint.of_nonneg hx)]
  exact poly_vanish H hX h hv hz


/-! ### 共同坐标。p 在本节表示所选符号的半角。 -/

def Qcorner (F : II1 M) (X : Fin 3 → M) (p : M) (W : Finset ℝ) :=
  F.spectral (F.modulus (comp p (X 2))) (I \ (W : Set ℝ))

def Tcorner (w p : M) (X : Fin 3 → M) (z : L06.Vec) :=
  ∑ i, z i • crossOp w p X i

structure CornerIdentities (p w Q q : M) : Prop where
  proj : Projection Q
  piece : Piece q p
  left : p * Q = q
  right : Q * p = q
  compress : comp p Q = q
  complement : Q * (1-p) = (1-p) * Q
  mirror : w * Q = q * w
  mirror_compl : w * Q * (1-p) = q * w
  commute : Q * w = w * Q

section Mirror
variable {J w G : M}

private theorem modulus_corner (F : II1 M) (hp : Projection p) (a : M) :
    InCorner p (F.modulus (comp p a)) := by
  have hc : InCorner p (comp p a) := (U05.corner_iff hp).mpr ⟨a,rfl⟩
  have hr := (F.rs_spec _).least p hp hc.2
  have fix : F.rs (comp p a) * F.modulus (comp p a) = F.modulus (comp p a) :=
    (F.pol _).absSupport.fix
  have l : p * F.modulus (comp p a) = F.modulus (comp p a) := by
    rw [← fix, ← mul_assoc, hr.left]
  have sa : star (F.modulus (comp p a)) = F.modulus (comp p a) := (F.pol _).sa
  exact ⟨l, by simpa only [star_mul, hp.sa, sa] using congrArg star l⟩

theorem corner_identities (h0 : 0 ∈ W) (C : U12.MirrorChart F X p J w G) :
    CornerIdentities p w (Qv F (L06.D X J) W) (Qcorner F X p W) := by
  let y := F.modulus (comp p (X 2))
  let d := F.modulus (comp (1-p) (X 2))
  let S := I \ (W : Set ℝ)
  let Q := Qv F (L06.D X J) W
  let q := Qcorner F X p W
  have hp := C.chart.lp
  have hy : InCorner p y := modulus_corner F hp _
  have hd : InCorner (1-p) d := modulus_corner F C.chart.rp _
  have sy : star y = y := (F.pol _).sa
  have sd : star (L06.D X J) = L06.D X J :=
    (IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq
  have hs : MeasurableSet S := measurableSet_Icc.diff W.measurableSet
  have hQ : Projection Q := F.spectral_proj sd hs
  have hq : Piece q p := by
    have hz : chi S 0 = 0 := by simp [chi, S, h0]
    change Piece (F.fc y (chi S)) p
    rw [F.fc_corner_zero hp hy sy (validChi y hs) hz]
    exact U05.spectral_piece F hp hy sy hs
  have blocks : L06.D X J = y + d := C.dist.sqrt
  have pd : p * d = 0 := by
    rw [← hd.1, ← mul_assoc, mul_sub, mul_one, hp.sq, sub_self, zero_mul]
  have yp : y * p = p * L06.D X J := by
    rw [blocks, mul_add, hy.1, pd, add_zero, hy.2]
  have yw : y * w = w * L06.D X J := by
    have wy : w * y = 0 := by
      rw [← C.equiv.onSrc, mul_assoc, sub_mul, one_mul, hy.1, sub_self, mul_zero]
    have mir : w * d * star w = y := C.mirrorAbs
    rw [blocks, mul_add, wy, zero_add, ← mir, mul_assoc, C.equiv.initial, mul_assoc, hd.2]
  have pq : p * Q = q :=
    (F.borel.intertwine sy sd yp (validChi _ hs) (validChi _ hs)).symm.trans hq.right
  have qp : Q * p = q := by
    simpa only [star_mul, hp.sa, hQ.sa, hq.proj.sa] using congrArg star pq
  have mw : w * Q = q * w :=
    (F.borel.intertwine sy sd yw (validChi _ hs) (validChi _ hs)).symm
  refine ⟨hQ, hq, pq, qp, ?_, ?_, mw, ?_, ?_⟩
  · change p * Q * p = q
    rw [pq, hq.right]
  · change Q * (1-p) = (1-p) * Q
    rw [mul_sub, sub_mul, mul_one, one_mul, pq, qp]
  · change w * Q * (1-p) = q * w
    rw [mw, mul_assoc, C.equiv.onSrc]
  · change Q * w = w * Q
    rw [mw, ← qp, mul_assoc, C.equiv.onDst]

theorem Tcorner_eq (C : U12.MirrorChart F X p J w G) (z : L06.Vec) :
    Tcorner w p X z = w * L06.T_z p X z := by
  simp only [Tcorner, C.raw, L06.T_z, L06.T_raw, Finset.mul_sum, mul_smul_comm]

theorem to_corner (h0 : 0 ∈ W) (C : U12.MirrorChart F X p J w G) {z : L06.Vec}
    (hT : Qv F (L06.D X J) W * L06.T_z p X z * Qv F (L06.D X J) W = 0) :
    Qcorner F X p W * Tcorner w p X z * Qcorner F X p W = 0 := by
  have A := corner_identities h0 C
  rw [Tcorner_eq C, ← mul_assoc, ← A.mirror, ← A.right, ← mul_assoc,
    mul_assoc w, mul_assoc w, hT, mul_zero, zero_mul]

end Mirror


/-! ### 逐符号接口。调用者可沿用已选的任意镜像坐标。 -/

variable (H : L07.ExceptionalData L W) (hX : SymInput F.tr X)
    (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U s Alg u)
    (hv : U11.SignFun v)
include H hX h hv

theorem rect_vanish_corner {w G : M}
    (C : U12.MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G)
    {z : L06.Vec} (hz : z ∈ L07.V₀ L) :
    let a := U11.half F p u cols v
    Qcorner F X a W * Tcorner w a X z * Qcorner F X a W = 0 :=
  to_corner H.zero_mem C (rect_vanish_full H hX h hv hz)

/-- 两个小块可独立选取。第二式将右侧小块送回另一半角。 -/
theorem small_blocks {w G : M}
    (C : U12.MirrorChart F X (U11.half F p u cols v) (U11.J F p u cols v) w G)
    {z : L06.Vec} (hz : z ∈ L07.V₀ L) {eL eR : M}
    (hl : Piece eL (Qcorner F X (U11.half F p u cols v) W))
    (hr : Piece eR (Qcorner F X (U11.half F p u cols v) W)) :
    eR * Tcorner w (U11.half F p u cols v) X z * eL = 0 ∧
    (star w * eR * w) * (∑ i, z i • X i) * eL = 0 := by
  have he := subrect hr hl (rect_vanish_corner H hX h hv C hz)
  refine ⟨he, ?_⟩
  have fix := (hl.trans (corner_identities H.zero_mem C).piece).left
  rw [Tcorner_eq C, T_z_eq, ← mul_assoc w, ← mul_assoc w, C.equiv.onSrc] at he
  simpa only [mul_assoc, fix, mul_zero] using congrArg (fun a => star w * a) he

/-- 式 (3.4) 及其任意共同坐标版本。 -/
theorem result {z : L06.Vec} (hz : z ∈ L07.V₀ L) :
    let a := U11.half F p u cols v
    let Q := Qv F (U30.D F X p u cols v) W
    Q * L06.T_z a X z * Q = 0 ∧
      ∀ {w G : M}, U12.MirrorChart F X a (U11.J F p u cols v) w G →
        Qcorner F X a W * Tcorner w a X z * Qcorner F X a W = 0 :=
  ⟨rect_vanish_full H hX h hv hz, fun C => rect_vanish_corner H hX h hv C hz⟩

/-- 未选坐标时可一次取得同一对 w,G，供所有方向使用。 -/
theorem exists_mirror :
    let a := U11.half F p u cols v
    ∃ w G, U12.MirrorChart F X a (U11.J F p u cols v) w G ∧
      CornerIdentities a w (Qv F (U30.D F X p u cols v) W) (Qcorner F X a W) ∧
      ∀ z ∈ L07.V₀ L, Qcorner F X a W * Tcorner w a X z * Qcorner F X a W = 0 := by
  obtain ⟨w, G, C⟩ := (U12.forVaryingHalf F hX h hv).1
  exact ⟨w, G, C, corner_identities H.zero_mem C, fun _ hz => rect_vanish_corner H hX h hv C hz⟩

end
end Compression.Work.L08
