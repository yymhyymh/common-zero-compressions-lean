import Approved
import Nodes.L10
import Nodes.U35

open Compression Compression.Book Compression.Library Set Filter
open scoped Topology
namespace Compression.Work.L11
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

local notation "I" => Icc (0 : ℝ) 1

def halfTan (t : ℝ) : ℝ := t / (1 + Real.sqrt (1 - t ^ 2))

theorem halfTan_continuous : Continuous halfTan := by
  unfold halfTan
  exact continuous_id.div (continuous_const.add (continuous_const.sub
    (continuous_id.pow 2)).sqrt) (fun _ => by positivity)

theorem halfTan_mem {t : ℝ} (ht : t ∈ I) : halfTan t ∈ I := by
  unfold halfTan
  exact ⟨div_nonneg ht.1 (by positivity), (div_le_one (by positivity)).mpr
    (ht.2.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))⟩

theorem halfTan_strictMonoOn : StrictMonoOn halfTan I := by
  intro a ha b hb hab
  unfold halfTan
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  have hm : 1 + Real.sqrt (1 - b^2) ≤ 1 + Real.sqrt (1 - a^2) := by
    gcongr
    exact ha.1
  exact (mul_le_mul_of_nonneg_left hm ha.1).trans_lt (mul_lt_mul_of_pos_right hab (by positivity))

theorem halfTan_inverse {t : ℝ} (ht : t ∈ I) :
    t = 2 * halfTan t / (1 + halfTan t ^ 2) ∧
    Real.sqrt (1 - t ^ 2) = 2 / (1 + halfTan t ^ 2) - 1 := by
  let root := Real.sqrt (1 - t ^ 2)
  have hsq : root ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (by nlinarith [ht.1,ht.2])
  have hp : 0 < 1 + root := by unfold root; positivity
  have eq : 1 + halfTan t ^ 2 = 2 / (1 + root) := by
    change 1 + (t / (1 + root)) ^ 2 = _
    field_simp
    nlinarith
  rw [eq]
  change t = 2 * (t / (1 + root)) / _ ∧ root = _
  constructor <;> field_simp

theorem halfTan_threshold (s : ℝ) : ∃ r : ℝ, ∀ t ∈ I, s < halfTan t ↔ r < t := by
  by_cases hn : s < 0
  · exact ⟨s, fun t ht => iff_of_true (hn.trans_le (halfTan_mem ht).1) (hn.trans_le ht.1)⟩
  by_cases hu : 1 < s
  · exact ⟨1, fun t ht => iff_of_false (not_lt.mpr ((halfTan_mem ht).2.trans hu.le))
      (not_lt.mpr ht.2)⟩
  obtain ⟨r,hr,eq⟩ := intermediate_value_Icc (zero_le_one : (0:ℝ) ≤ 1)
    halfTan_continuous.continuousOn (show s ∈ Icc (halfTan 0) (halfTan 1) by
      simpa [halfTan] using (show s ∈ I from ⟨le_of_not_gt hn,le_of_not_gt hu⟩))
  exact ⟨r,fun t ht => eq ▸ (halfTan_strictMonoOn.lt_iff_lt hr ht)⟩

variable {M : Type*} [CStarAlgebra M]
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {e d x y V : M}

private theorem spec_unit (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) : spectrum ℝ x ⊆ I := by
  rcases subsingleton_or_nontrivial M with h | h
  · intro t ht
    exfalso; apply ht
    change IsUnit (algebraMap ℝ M t - x)
    rw [Subsingleton.elim (algebraMap ℝ M t - x) 1]
    exact isUnit_one
  exact fun t ht => ⟨spectrum_nonneg_of_nonneg hx ht,
    (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem ht).trans hn)⟩

theorem halfTan_contraction (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) :
    0 ≤ cfc halfTan x ∧ ‖cfc halfTan x‖ ≤ 1 := by
  have hp : 0 ≤ cfc halfTan x := cfc_nonneg fun _ ht => (halfTan_mem (spec_unit hx hn ht)).1
  exact ⟨hp,(CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mpr
    (cfc_le_one _ _ fun _ ht => (halfTan_mem (spec_unit hx hn ht)).2)⟩

variable [WStarAlgebra M] (F : II1 M)

omit [WStarAlgebra M] in
private theorem validChi (z : M) {S : Set ℝ} (hs : MeasurableSet S) : ValidBorel z (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const,1,fun _ _ => ?_⟩
  unfold chi
  split <;> simp

private theorem live_tail (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) (s : ℝ) :
    Left (cfc (fun t => max (t-s) 0) x) (F.spectral x (Ioi s)) := by
  have sa := IsSelfAdjoint.of_nonneg hx
  have full := (L08.live_left F hx hn (continuous_const (y := (1:ℝ)))).fix
  rw [show L08.liveSet (fun _ => (1:ℝ)) = I by ext; simp [L08.liveSet],
    cfc_const_one ℝ x sa,mul_one] at full
  have eq : F.spectral x (Ioi s) = F.spectral x (L08.liveSet (fun t => max (t-s) 0)) := by
    have fn : (fun t => chi I t * chi (Ioi s) t) = chi (L08.liveSet (fun t => max (t-s) 0)) := by
      funext t
      by_cases ht : s < t
      · simp [chi,L08.liveSet,ht,max_eq_left (sub_pos.mpr ht).le,(sub_pos.mpr ht).ne']
      · simp [chi,L08.liveSet,ht,max_eq_right (sub_nonpos.mpr (le_of_not_gt ht))]
    unfold II1.spectral II1.fc
    rw [← fn,F.borel.prod sa.star_eq (validChi x measurableSet_Icc) (validChi x measurableSet_Ioi)]
    exact (congrArg (· * F.spectral x (Ioi s)) full |>.trans (one_mul _)).symm
  rw [eq]
  exact L08.live_left F hx hn (by fun_prop)

theorem openTail_halfTan (hx : 0 ≤ x) (hn : ‖x‖ ≤ 1) (e : M) {s r : ℝ}
    (cut : ∀ t ∈ I, s < halfTan t ↔ r < t) :
    U16.openTail F e (cfc halfTan x) s = U16.openTail F e x r := by
  obtain ⟨hp,hm⟩ := halfTan_contraction hx hn
  have hg : Continuous (fun t => max (t-s) 0) := by fun_prop
  have hleft := live_tail F hp hm s
  rw [← cfc_comp _ _ x (IsSelfAdjoint.of_nonneg hx) hg.continuousOn
    halfTan_continuous.continuousOn] at hleft
  have hs := left_unique hleft (L08.live_left F hx hn (hg.comp halfTan_continuous))
  have hr := left_unique (live_tail F hx hn r) (L08.live_left F hx hn (by fun_prop))
  have eq : F.spectral (cfc halfTan x) (Ioi s) = F.spectral x (Ioi r) := by
    rw [hs,hr]
    congr 1
    ext t
    simp only [L08.liveSet,mem_setOf_eq,Function.comp_apply]
    refine and_congr_right fun ht => ?_
    by_cases h : r < t
    · simp [max_eq_left (sub_pos.mpr ((cut t ht).mpr h)).le,max_eq_left (sub_pos.mpr h).le,
        (sub_pos.mpr ((cut t ht).mpr h)).ne',(sub_pos.mpr h).ne']
    · simp [max_eq_right (sub_nonpos.mpr (le_of_not_gt (mt (cut t ht).mp h))),
        max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  exact congrArg (fun z => F.tr (comp e z)) eq

theorem tailDiff_halfTan (he : Projection e) (hd : Projection d)
    (cx : InCorner e x) (hx : 0 ≤ x) (nx : ‖x‖ ≤ 1)
    (cy : InCorner d y) (hy : 0 ≤ y) (ny : ‖y‖ ≤ 1) :
    U21.tailDiffPos F e (cfc halfTan x) d (cfc halfTan y) ≤ U21.tailDiffPos F e x d y ∧
    U21.tailDiffNeg F e (cfc halfTan x) d (cfc halfTan y) ≤ U21.tailDiffNeg F e x d y := by
  have sx := (IsSelfAdjoint.of_nonneg hx).star_eq
  have sy := (IsSelfAdjoint.of_nonneg hy).star_eq
  constructor <;> apply ciSup_le <;> intro s <;>
    obtain ⟨r,hr⟩ := halfTan_threshold s <;>
    rw [openTail_halfTan F hx nx e hr,openTail_halfTan F hy ny d hr]
  · exact le_ciSup (U21.tailDiffPos_bddAbove F he hd cx sx cy sy) r
  · exact le_ciSup (U21.tailDiffNeg_bddAbove F he hd cx sx cy sy) r

include F in
private theorem move_cfc (hx : 0 ≤ x) (nx : ‖x‖ ≤ 1) (hy : 0 ≤ y) (ny : ‖y‖ ≤ 1)
    (eq : x * V = V * y) {f : ℝ → ℝ} (hf : Continuous f) : cfc f x * V = V * cfc f y := by
  rw [← L06.window_cfc F hx nx hf.continuousOn,← L06.window_cfc F hy ny hf.continuousOn]
  exact F.borel.intertwine (IsSelfAdjoint.of_nonneg hx).star_eq
    (IsSelfAdjoint.of_nonneg hy).star_eq eq (U30.valid_extend _ hf.continuousOn)
    (U30.valid_extend _ hf.continuousOn)

include F in
theorem halfTan_corner (he : Projection e) (cx : InCorner e x) (hx : 0 ≤ x) (nx : ‖x‖ ≤ 1) :
    InCorner e (cfc halfTan x) ∧ 0 ≤ cfc halfTan x ∧ cfc halfTan x ≤ e := by
  have hf := halfTan_continuous.continuousOn (s := I)
  have hc : InCorner e (cfc halfTan x) := by
    rw [← L06.window_cfc F hx nx hf,L06.window,F.fc_corner_zero he cx
      (IsSelfAdjoint.of_nonneg hx).star_eq (U30.valid_extend _ hf) (by simp [U30.extend,halfTan])]
    exact U05.fcCorner_mem F he _ _
  obtain ⟨hp,hn⟩ := halfTan_contraction hx nx
  have h := conjugate_nonneg (sub_nonneg.mpr
    ((CStarAlgebra.norm_le_one_iff_of_nonneg _ hp).mp hn)) e
  rw [he.sa,mul_sub,mul_one,hc.1,sub_mul,he.sq,hc.2] at h
  exact ⟨hc,hp,sub_nonneg.mp h⟩

def recip (t : ℝ) := 1 / (1 + halfTan t ^ 2)
def cosine (t : ℝ) := Real.sqrt (1 - t ^ 2)
def invCorner (e x : M) := cfc recip x * e

theorem recip_continuous : Continuous recip :=
  continuous_const.div (continuous_const.add (halfTan_continuous.pow 2)) (fun _ => by positivity)

structure RationalData (e x : M) : Prop where
  corner : InCorner e (cfc halfTan x)
  nonneg : 0 ≤ cfc halfTan x
  upper : cfc halfTan x ≤ e
  lower : e ≤ e + cfc halfTan x ^ 2
  invMem : InCorner e (invCorner e x)
  left : invCorner e x * (e + cfc halfTan x ^ 2) = e
  right : (e + cfc halfTan x ^ 2) * invCorner e x = e
  sine : x = 2 * (cfc halfTan x * invCorner e x)
  cosFC : U33.G e x = cfc cosine x * e
  cos : U33.G e x = 2 * invCorner e x - e

include F in
theorem rationalData (he : Projection e) (cx : InCorner e x) (hx : 0 ≤ x) (nx : ‖x‖ ≤ 1) :
    RationalData e x := by
  have sx := IsSelfAdjoint.of_nonneg hx
  have hf := halfTan_continuous
  have hb := recip_continuous
  have hg : Continuous cosine := by unfold cosine; fun_prop
  have comm {f : ℝ → ℝ} (h : Continuous f) : cfc f x * e = e * cfc f x :=
    move_cfc F hx nx hx nx (cx.2.trans cx.1.symm) h
  obtain ⟨cm,hp,hu⟩ := halfTan_corner F he cx hx nx
  have inv : (1 + cfc halfTan x ^ 2) * cfc recip x = 1 := by
    have eq : (fun t => (1 + halfTan t ^ 2) * recip t) = fun _ => 1 := by
      funext t
      unfold recip
      field_simp
    have h := congrArg (fun f => cfc f x) eq
    dsimp only at h
    rw [cfc_mul _ _ x (continuous_const.add (hf.pow 2)).continuousOn hb.continuousOn,
      cfc_add x (fun _ => 1) _ continuousOn_const (hf.pow 2).continuousOn,
      cfc_pow _ _ x hf.continuousOn,cfc_const_one ℝ x sx] at h
    exact h
  have right : (e + cfc halfTan x ^ 2) * invCorner e x = e := by
    have eq : e + cfc halfTan x ^ 2 = e * (1 + cfc halfTan x ^ 2) := by
      rw [mul_add,mul_one,pow_two,← mul_assoc,cm.1]
    rw [eq,invCorner,← mul_assoc,mul_assoc e,inv,mul_one,he.sq]
  have sa : star (invCorner e x) = invCorner e x := by
    rw [invCorner,star_mul,he.sa,show star (cfc recip x) = cfc recip x from IsSelfAdjoint.cfc,
      comm hb]
  have sq : 0 ≤ cfc halfTan x ^ 2 := by
    rw [pow_two]
    simpa only [(IsSelfAdjoint.of_nonneg hp).star_eq] using star_mul_self_nonneg (cfc halfTan x)
  have cosFC : U33.G e x = cfc cosine x * e := by
    have eq : cfc cosine x * cfc cosine x = 1 - x*x := by
      rw [← cfc_mul _ _ x hg.continuousOn hg.continuousOn]
      have hh : EqOn (fun t => cosine t * cosine t) (fun t => 1 - t^2) (spectrum ℝ x) := by
        intro t ht
        have h := spec_unit hx nx ht
        exact Real.mul_self_sqrt (by nlinarith [h.1,h.2])
      rw [cfc_congr hh,cfc_sub (fun _ => 1) (fun t => t^2),cfc_const_one ℝ x sx,
        cfc_pow_id (R := ℝ) x 2 sx,pow_two]
    apply CFC.sqrt_unique
    · rw [← mul_assoc,mul_assoc _ e,← comm hg,← mul_assoc,eq,mul_assoc,he.sq,sub_mul,
        one_mul,mul_assoc,cx.2]
    · have h := conjugate_nonneg (cfc_nonneg (a := x) (f := cosine)
        (fun _ _ => Real.sqrt_nonneg _)) e
      rwa [he.sa,← comm hg,mul_assoc,he.sq] at h
  refine ⟨cm,hp,hu,le_add_of_nonneg_right sq,?_,?_,right,?_,cosFC,?_⟩
  · unfold invCorner
    exact ⟨by rw [← mul_assoc,← comm hb,mul_assoc,he.sq],by rw [mul_assoc,he.sq]⟩
  · simpa only [star_mul,star_add,star_pow,sa,he.sa,(IsSelfAdjoint.of_nonneg hp).star_eq]
      using congrArg star right
  · have eq : EqOn (id : ℝ → ℝ) (fun t => 2 * (halfTan t * recip t)) (spectrum ℝ x) := by
      intro t ht
      simpa only [id_eq,recip,div_eq_mul_inv,one_mul,mul_assoc] using
        (halfTan_inverse (spec_unit hx nx ht)).1
    have h := cfc_congr eq
    rw [cfc_id ℝ x sx,cfc_const_mul 2 _ x (hf.mul hb).continuousOn,
      cfc_mul _ _ x hf.continuousOn hb.continuousOn,two_smul] at h
    simpa only [cx.2,add_mul,mul_assoc,invCorner,two_mul] using congrArg (· * e) h
  · have eq : EqOn cosine (fun t => 2 * recip t - 1) (spectrum ℝ x) := by
      intro t ht
      simpa only [cosine,recip,div_eq_mul_inv,one_mul] using (halfTan_inverse (spec_unit hx nx ht)).2
    rw [cosFC,cfc_congr eq,cfc_sub _ _ x (continuous_const.mul hb).continuousOn continuousOn_const,
      cfc_const_mul 2 _ x hb.continuousOn,cfc_const_one ℝ x sx,two_smul,sub_mul,add_mul,
      one_mul,two_mul,invCorner]

theorem square_rank (a b : M) : F.rk (a^2 - b^2) ≤ 2 * F.rk (a-b) := by
  have eq : a^2 - b^2 = a*(a-b) + (a-b)*b := by rw [pow_two,pow_two,mul_sub,sub_mul]; abel
  rw [eq,two_mul]
  exact (F.rk_add _ _).trans (add_le_add (F.rk_mul_right _ _) (F.rk_mul_left _ _))

omit [WStarAlgebra M] in
theorem inverse_difference (px : RationalData e x) (py : RationalData e y) :
    invCorner e x - invCorner e y =
      invCorner e x * (cfc halfTan y ^ 2 - cfc halfTan x ^ 2) * invCorner e y := by
  rw [← add_sub_add_left_eq_sub (cfc halfTan y ^ 2) (cfc halfTan x ^ 2) e,
    mul_sub,sub_mul,mul_assoc,py.right,px.left,px.invMem.2,py.invMem.1]

theorem inverse_rank (px : RationalData e x) (py : RationalData e y) :
    F.rk (invCorner e x - invCorner e y) ≤ 2 * F.rk (cfc halfTan x - cfc halfTan y) := by
  rw [inverse_difference px py]
  refine (F.rk_mul_left _ _).trans ((F.rk_mul_right _ _).trans ?_)
  have sign := F.rk_mul_right (-1) (cfc halfTan x ^ 2 - cfc halfTan y ^ 2)
  rw [neg_one_mul,neg_sub] at sign
  exact sign.trans (square_rank F _ _)

theorem rational_rank (he : Projection e) (cx : InCorner e x) (hx : 0 ≤ x) (ux : x ≤ e)
    (cy : InCorner e y) (hy : 0 ≤ y) (uy : y ≤ e) :
    F.rk (x-y) ≤ 3 * F.rk (cfc halfTan x - cfc halfTan y) ∧
    F.rk (U33.G e x - U33.G e y) ≤ 2 * F.rk (cfc halfTan x - cfc halfTan y) := by
  have px := rationalData F he cx hx
    ((CStarAlgebra.norm_le_norm_of_nonneg_of_le hx ux).trans (U35.proj_norm he))
  have py := rationalData F he cy hy
    ((CStarAlgebra.norm_le_norm_of_nonneg_of_le hy uy).trans (U35.proj_norm he))
  have hi := inverse_rank F px py
  have sine : x-y = 2 * ((cfc halfTan x - cfc halfTan y) * invCorner e x +
      cfc halfTan y * (invCorner e x - invCorner e y)) := by
    refine (congrArg₂ (· - ·) px.sine py.sine).trans ?_
    rw [← mul_sub,sub_mul,mul_sub (cfc halfTan y)]
    congr 1
    abel
  have cos : U33.G e x - U33.G e y = 2 * (invCorner e x - invCorner e y) := by
    rw [px.cos,py.cos,sub_sub_sub_cancel_right,mul_sub]
  rw [sine,cos]
  refine ⟨(F.rk_mul_right _ _).trans ((F.rk_add _ _).trans ?_), (F.rk_mul_right _ _).trans hi⟩
  exact (add_le_add (F.rk_mul_left _ _) ((F.rk_mul_right _ _).trans hi)).trans (by linarith)

omit [WStarAlgebra M] in
private theorem nonneg_of_pos (hp : Library.Pos x) : 0 ≤ x := by
  obtain ⟨z,rfl⟩ := hp
  exact star_mul_self_nonneg _

private theorem band_unit {l r : ℝ} {F : II1 M} (he : Projection e)
    (hp : U33.Band F e x l r) (hl : 0 ≤ l) (hr : r ≤ 1) :
    0 ≤ x ∧ x ≤ e ∧ ‖x‖ ≤ 1 := by
  have hx := nonneg_of_pos (hp.positive he hl)
  have hn : 0 ≤ e := by simpa only [he.sa,he.sq] using star_mul_self_nonneg e
  have le : x ≤ e := (sub_nonneg.mp (nonneg_of_pos hp.upper)).trans
    (by simpa only [one_smul] using smul_le_smul_of_nonneg_right hr hn)
  exact ⟨hx,le,(CStarAlgebra.norm_le_norm_of_nonneg_of_le hx le).trans (U35.proj_norm he)⟩

include F in
theorem halfTan_transport (he : Projection e) (w : EquivBy d e V)
    (cx : InCorner d x) (hx : 0 ≤ x) (nx : ‖x‖ ≤ 1)
    (hy : 0 ≤ V*x*star V) (ny : ‖V*x*star V‖ ≤ 1) :
    cfc halfTan (V*x*star V) = V * cfc halfTan x * star V := by
  have cy : InCorner e (V*x*star V) := by
    have eq : star V * e = star V := by simpa only [star_mul,he.sa] using congrArg star w.onDst
    exact ⟨by rw [← mul_assoc,← mul_assoc,w.onDst],by rw [mul_assoc,eq]⟩
  have eq : V*x*star V*V = V*x := by rw [mul_assoc,w.initial,mul_assoc,cx.2]
  rw [← move_cfc F hy ny hx nx eq halfTan_continuous,mul_assoc _ V (star V),w.final,
    (halfTan_corner F he cy hy ny).1.2]

variable (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M) (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ)
local notation "E" => U11.half F p u cols v
local notation "Y₀" => U34.Yv F X p u cols v
local notation "G₀" => CFC.sqrt (E - Y₀ * Y₀)
local notation "A" => U34.posProj F X p u cols k W v
local notation "D" => U34.negProj F X p u cols k W v
local notation "P₀" => U34.posAmp F X p u cols k W v
local notation "N" => U34.negAmpRaw F X p u cols k W v
local notation "Z" => U34.Q₀ F X p u cols k W v
local notation "mass" => U34.mass F X p u cols k W v
local notation "q" => U35.Qj F X p u cols k W v
local notation "Q" => L08.Qcorner F X E W

def ρ (j : Fin (2^k)) (V : M) := F.rk (cfc halfTan (P₀ j) - cfc halfTan (Z j V))

local notation "loss" => ρ F X p u cols k W v

structure CellMatch (j : Fin (2^k)) (ζ : ℝ) (V : M) : Prop extends
    U34.CellData F X p u cols k W v j where
  equiv : EquivBy (D j) (A j) V
  transport : cfc halfTan (Z j V) = V * cfc halfTan (N j) * star V
  rankSigma : 2 * loss j V < 4 * mass j / (4^k : ℝ) + ζ
  band : U33.Band F (A j) (Z j V) (U34.lo k j) (U34.hi k j)
  trace : F.tr (P₀ j) = F.tr (Z j V)
  columns : U07.ColFrame (A j) (U34.v_cell (A j) V)
  projection : U33.Q_cell (U34.v_cell (A j) V) = q j
  compression : U33.Y_cell (U34.v_cell (A j) V) (P₀ j) (Z j V) = comp (q j) Y₀
  rankP : F.rk (P₀ j - Z j V) ≤ 3 * loss j V
  rankCos : F.rk (U33.G (A j) (P₀ j) - U33.G (A j) (Z j V)) ≤ 2 * loss j V

variable {F X p u cols k W v}

theorem cell_match {j : Fin (2^k)} {ζ : ℝ} (data : U34.CellData F X p u cols k W v j)
    (hz : 0 < ζ) : ∃ V, CellMatch F X p u cols k W v j ζ V := by
  have ha := data.posPiece.proj
  have hd := data.negPiece.proj
  obtain ⟨hl,_,hu⟩ := U34.endpoints k j
  obtain ⟨hp,up,np⟩ := band_unit ha data.posBand hl hu
  obtain ⟨hn,_,nn⟩ := band_unit hd data.negBand hl hu
  obtain ⟨cp,sp,_⟩ := halfTan_corner F ha data.posBand.corner hp np
  obtain ⟨cn,sn,_⟩ := halfTan_corner F hd data.negBand.corner hn nn
  have tails (s : ℝ) : |2 * U16.openTail F (A j) (cfc halfTan (P₀ j)) s -
      2 * U16.openTail F (D j) (cfc halfTan (N j)) s| ≤ 2 * mass j / (4^k : ℝ) := by
    obtain ⟨r,hr⟩ := halfTan_threshold s
    rw [openTail_halfTan F hp np _ hr,openTail_halfTan F hn nn _ hr,← mul_sub,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact data.tail r
  obtain ⟨V,w,bound⟩ := U21.rank_match_scaled F ha hd data.equal cp
    (IsSelfAdjoint.of_nonneg sp).star_eq cn (IsSelfAdjoint.of_nonneg sn).star_eq
    (by norm_num : (0:ℝ) < 2) (fun s => (abs_sub_le_iff.mp (tails s)).1)
    (fun s => (abs_sub_le_iff.mp (tails s)).2) hz
  obtain ⟨hq,ht⟩ := U34.transport ha hd w data.negBand
  obtain ⟨hzp,uz,nz⟩ := band_unit ha hq hl hu
  have move : cfc halfTan (Z j V) = V * cfc halfTan (N j) * star V :=
    halfTan_transport F ha w data.negBand.corner hn nn hzp nz
  obtain ⟨rp,rg⟩ := rational_rank F ha data.posBand.corner hp up hq.corner hzp uz
  obtain ⟨fr,pr,compY⟩ := U34.frame ha hd data.orth data.reduce w
  refine ⟨V,data,w,move,?_,hq,data.moment.trans ht.symm,fr,pr,compY,rp,rg⟩
  rw [ρ,move]
  rw [← add_div,show 2 * mass j + 2 * mass j = 4 * mass j by ring] at bound
  exact bound

theorem CellMatch.scaled {j : Fin (2^k)} {ζ : ℝ} (m : CellMatch F X p u cols k W v j ζ V) :
    2 * F.rk (P₀ j - Z j V) ≤ 3 * (2 * loss j V) ∧
    2 * F.rk (U33.G (A j) (P₀ j) - U33.G (A j) (Z j V)) ≤ 2 * (2 * loss j V) := by
  constructor <;> linarith only [m.rankP,m.rankCos]

def graphV (c : U35.CellGraphInput F X p u cols k W v) (j : Fin (2^k)) :=
  U33.V F (c.frame j) (P₀ j) (c.neg j) (c.eps j)

structure CellSplit (c : U35.CellGraphInput F X p u cols k W v) (j : Fin (2^k)) : Prop
    extends c.Cell j where
  rankY : F.rk (comp (c.Rj j) Y₀) ≤ 6 * loss j (c.V j)
  rankGL : F.rk (c.Rj j * G₀ * c.Lj j) ≤ 2 * loss j (c.V j)
  rectY : U33.B_sqrt (P₀ j) (c.neg j) * (star (graphV c j) * Y₀ * graphV c j) *
      U33.B_sqrt (P₀ j) (c.neg j) = (P₀ j)^2 - (c.neg j)^2
  rectG : U33.B_sqrt (P₀ j) (c.neg j) * (star (graphV c j) * G₀ * c.Lj j) =
    (U33.G (A j) (P₀ j) - U33.G (A j) (c.neg j)) * CFC.sqrt (P₀ j) *
      (star (c.frame j 0) * c.Lj j)

private theorem split_of_graph {c : U35.CellGraphInput F X p u cols k W v} {j : Fin (2^k)} {ζ : ℝ}
    (m : CellMatch F X p u cols k W v j ζ (c.V j)) (g : c.Cell j) : CellSplit c j := by
  refine ⟨g,g.rank.trans ?_,g.rankG.trans m.rankCos,?_,?_⟩
  · change 2 * F.rk (P₀ j - Z j (c.V j)) ≤ _
    linarith only [m.rankP]
  · have fix : c.Rj j * graphV c j = graphV c j := by
      change graphV c j * star (graphV c j) * graphV c j = _
      rw [mul_assoc,graphV,g.graph.initial,g.graph.onSrc]
    have src : q j * graphV c j = graphV c j := by
      calc
        _ = q j * (c.Rj j * graphV c j) := by rw [fix]
        _ = _ := by rw [← mul_assoc,g.right.left,fix]
    have dst : star (graphV c j) * q j = star (graphV c j) := by
      have hq : Projection (q j) := m.projection ▸ m.columns.projection
      simpa only [star_mul,hq.sa] using congrArg star src
    have eq : U33.T F (c.frame j) (P₀ j) (c.neg j) (c.eps j) =
        star (graphV c j) * Y₀ * graphV c j := by
      have cy : U33.Y_cell (c.frame j) (P₀ j) (c.neg j) = comp (q j) Y₀ := m.compression
      change star (graphV c j) * U33.Y_cell _ _ _ * graphV c j = _
      rw [cy,comp,← mul_assoc,← mul_assoc,dst,mul_assoc _ (q j),src]
    rw [← eq,pow_two,pow_two]
    exact g.graph.rectY
  · have eq : star (graphV c j) * G₀ * c.Lj j = star (graphV c j) *
        U33.G_cell (c.frame j) (A j) (P₀ j) (c.neg j) * c.Lj j := by
      rw [← g.align,← mul_assoc,mul_assoc _ (q j),g.left.left]
    rw [eq]
    exact g.graph.rectG (U34.endpoints k j).2.2

theorem CellSplit.reduceG {c : U35.CellGraphInput F X p u cols k W v} {j : Fin (2^k)}
    (g : CellSplit c j) (hj : Projection (q j)) : G₀ * q j = q j * G₀ := by
  have sa (z : M) : star (CFC.sqrt z) = CFC.sqrt z :=
    (IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq
  have hs : star (G₀ * q j) = G₀ * q j := by
    rw [g.align,U33.G_eq]
    simp only [U33.G,star_add,star_mul,star_star,sa,mul_assoc]
  rw [star_mul,hj.sa,sa] at hs
  exact hs.symm

private theorem sum_rank {ι : Type*} (F : II1 M) (s : Finset ι) (z : ι → M) :
    F.rk (∑ j ∈ s, z j) ≤ ∑ j ∈ s, F.rk (z j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,Finset.sum_empty,F.rk_proj
      (show Projection (0:M) from ⟨zero_mul _,star_zero _⟩),map_zero]
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (F.rk_add _ _).trans (add_le_add le_rfl ih)

def total (c : U35.CellGraphInput F X p u cols k W v) := ∑ j, loss j (c.V j)

structure LayerDecomposition (c : U35.CellGraphInput F X p u cols k W v) : Prop where
  assembly : U35.Assembly c
  cell : ∀ j, CellSplit c j
  corner : U35.Q F X p u cols k W v = Q
  rows : U35.Rows F Y₀ Q c.R c.L (U35.width k) (6 * total c)
  halfL : F.tr c.L = F.tr Q / 2
  rankH : F.rk (U35.H c.R Y₀) ≤ 6 * total c
  diagonalG : c.R * G₀ * c.L = ∑ j, c.Rj j * G₀ * c.Lj j
  rankG : F.rk (c.R * G₀ * c.L) ≤ 2 * total c

theorem LayerDecomposition.mirror_rank {c : U35.CellGraphInput F X p u cols k W v}
    (a : LayerDecomposition c) {J w G : M} (chart : U12.MirrorChart F X E J w G) :
    F.rk (c.R * G * c.L) ≤ 2 * total c := by
  rw [chart.root.sqrt]
  exact a.rankG

structure LayerMatch (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ) (ζ : Fin (2^k) → ℝ) where
  V : Fin (2^k) → M
  positive : ∀ j, 0 < ζ j
  budget : ∑ j, ζ j < U35.width k
  cell : ∀ j, CellMatch F X p u cols k W v j (ζ j) (V j)
  totalSigma : 2 * ∑ j, ρ F X p u cols k W v j (V j) < 2 / (4^k : ℝ) + U35.width k

variable {ζ : Fin (2^k) → ℝ}

def LayerMatch.graph (m : LayerMatch F X p u cols k W v ζ) (ori : Fin (2^k) → Bool) :
    U35.CellGraphInput F X p u cols k W v := ⟨m.V,ori,fun j => (m.cell j).equiv⟩

def LayerMatch.sumRank (m : LayerMatch F X p u cols k W v ζ) := ∑ j, loss j (m.V j)

theorem LayerMatch.total_graph (m : LayerMatch F X p u cols k W v ζ) (ori : Fin (2^k) → Bool) :
    total (m.graph ori) = m.sumRank := rfl

variable {J₀ U : M} {flag : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)
  (hv : U11.SignFun v) (hex : U25.LayerExact F X p u cols k W v)

include hX h hv hex in
theorem cell_split (m : LayerMatch F X p u cols k W v ζ) (ori : Fin (2^k) → Bool)
    (j : Fin (2^k)) : CellSplit (m.graph ori) j :=
  split_of_graph (m.cell j) (U35.cell_graph hX h hv hex (m.graph ori) j)

include hX h hv hex in
theorem two_orientations (m : LayerMatch F X p u cols k W v ζ) (j : Fin (2^k)) :
    ∀ ε : Bool, CellSplit (m.graph (fun _ => ε)) j :=
  fun ε => cell_split hX h hv hex m (fun _ => ε) j

include hX h hv hex in
theorem layer_match (hz : ∀ j, 0 < ζ j) (hs : ∑ j, ζ j < U35.width k) :
    Nonempty (LayerMatch F X p u cols k W v ζ) := by
  choose V hm using fun j => cell_match (U34.cell_data j hX h hv hex) (hz j)
  have hb : 2 * ∑ j, mass j ≤ 1 := U25.layer_mass_sum_le hX h hv hex
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => (hm j).rankSigma.le
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_div,← Finset.mul_sum] at hsum
  exact ⟨⟨V,hz,hs,hm,hsum.trans_lt (add_lt_add_of_le_of_lt
    (div_le_div_of_nonneg_right (by linarith only [hb]) (by positivity)) hs)⟩⟩

include hX h hv in
theorem corner_eq (hW : 0 ∈ W) (k : ℕ) : U35.Q F X p u cols k W v = Q := by
  change (∑ j, U35.Qj F X p u cols k W v j) = F.spectral (F.modulus Y₀) (I \ (W : Set ℝ))
  rw [← U35.region_all k hW,← U35.cut_sum F (Y := F.modulus Y₀) (F.pol Y₀).sa]
  exact Finset.sum_congr rfl fun j _ => (U35.cuts hX h hv j).2.2.1

include hX h hv hex in
theorem decompose (hW : 0 ∈ W) (m : LayerMatch F X p u cols k W v ζ)
    (ori : Fin (2^k) → Bool) : LayerDecomposition (m.graph ori) := by
  let c := m.graph ori
  have a := U35.assemble hX h hv hex hW c
  have cells (j : Fin (2^k)) : CellSplit c j := split_of_graph (m.cell j) (a.cell j)
  have eq := corner_eq hX h hv hW k
  have diag : c.R * G₀ * c.L = ∑ j, c.Rj j * G₀ * c.Lj j := by
    rw [U35.CellGraphInput.L,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have fix : c.R * q j = c.Rj j := (a.block.fixR j).2
    rw [← fix,mul_assoc c.R (q j),← (cells j).reduceG (a.block.proj j),
      ← mul_assoc c.R G₀,mul_assoc _ (q j),(cells j).left.left]
  have rh : F.rk (U35.H c.R Y₀) ≤ 6 * total c := by
    rw [show U35.H c.R Y₀ = ∑ j, comp (c.Rj j) Y₀ from a.block.diagonal a.block.right,
      total,Finset.mul_sum]
    exact (sum_rank F _ _).trans (Finset.sum_le_sum fun j _ => (cells j).rankY)
  have rows := a.rows
  rw [eq] at rows
  refine ⟨a,cells,eq,{rows with rank := mul_le_mul_of_nonneg_left rh (by norm_num)},
    rows.equal.symm.trans rows.half,rh,diag,?_⟩
  change F.rk (c.R * G₀ * c.L) ≤ 2 * total c
  rw [diag,total,Finset.mul_sum]
  exact (sum_rank F _ _).trans (Finset.sum_le_sum fun j _ => (cells j).rankGL)

theorem sumRank_tendsto {s : ℕ → ℝ → ℝ} {tol : (n : ℕ) → Fin (2^n) → ℝ}
    (m : (n : ℕ) → LayerMatch F X p u cols n W (s n) (tol n)) :
    Tendsto (fun n => (m n).sumRank) atTop (𝓝 0) := by
  have t4 := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 4⁻¹) (by norm_num)
  have bound : Tendsto (fun n : ℕ => 2 / (4^n : ℝ) + U35.width n) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,inv_pow,mul_zero,zero_add] using
      (t4.const_mul 2).add U35.width_zero
  have nn (n : ℕ) : 0 ≤ (m n).sumRank := Finset.sum_nonneg fun j _ => F.rk_nonneg _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bound nn (fun n => ?_)
  exact le_trans (show (m n).sumRank ≤ 2 * (m n).sumRank by linarith only [nn n])
    (m n).totalSigma.le

include hX h in
theorem result {limit : L06.JointLimit F X p u cols} (hW : 0 ∈ W)
    (sel : L09.JointSelection limit W) :
    ∃ m : (n : ℕ) → LayerMatch F X p u cols n W (sel.v n) (U34.cellTol n),
      (∀ n ori, LayerDecomposition ((m n).graph ori)) ∧
      Tendsto (fun n => (m n).sumRank) atTop (𝓝 0) := by
  let m := fun n => Classical.choice (layer_match hX h (sel.sign n) (sel.exact n)
    (U34.cellTol_pos n) (U34.cellTol_lt n))
  exact ⟨m,fun n => decompose hX h (sel.sign n) (sel.exact n) hW (m n),sumRank_tendsto m⟩

end
end Compression.Work.L11
