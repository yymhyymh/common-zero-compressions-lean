import Approved

/-! U43 · 角内振幅与迹零行的约化平分（上册第 83、88 页）。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U43
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] {p x E Z : M} {a b d : ℝ}

/-- 区间端点乘角单位 p，因而补角上的零不计入谱界。 -/
def InInterval (p x : M) (a b : ℝ) : Prop :=
  Library.Pos (x - a • p) ∧ Library.Pos (b • p - x)

abbrev InBounds (p x : M) (a b : ℝ) := InInterval p x a b

def osc (p x : M) : ℝ :=
  sInf {d : ℝ | 0 ≤ d ∧ ∃ a b : ℝ, b - a = d ∧ InInterval p x a b}

theorem osc_nonneg (p x : M) : 0 ≤ osc p x :=
  Real.sInf_nonneg fun _ h => h.1

theorem InInterval.osc_le (h : InInterval p x a b) (hab : a ≤ b) : osc p x ≤ b - a :=
  csInf_le ⟨0, fun _ hd => hd.1⟩ ⟨sub_nonneg.mpr hab, a, b, rfl, h⟩

theorem norm_projection_le_one (hp : Projection p) : ‖p‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := p)
  rw [hp.sa, hp.sq] at h
  nlinarith

theorem norm_comp_le (hp : Projection p) (x : M) : ‖comp p x‖ ≤ ‖x‖ := by
  have h := norm_projection_le_one hp
  calc
    _ ≤ ‖p * x‖ * ‖p‖ := norm_mul_le _ _
    _ ≤ ‖p * x‖ := mul_le_of_le_one_right (norm_nonneg _) h
    _ ≤ ‖p‖ * ‖x‖ := norm_mul_le _ _
    _ ≤ ‖x‖ := mul_le_of_le_one_left (norm_nonneg _) h

section Order
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

private theorem pos_iff_nonneg : Library.Pos x ↔ 0 ≤ x := by
  constructor
  · rintro ⟨y, rfl⟩
    exact star_mul_self_nonneg y
  · intro hx
    have hs : IsSelfAdjoint (CFC.sqrt x) := .of_nonneg CFC.sqrt_nonneg
    exact ⟨CFC.sqrt x, by rw [hs, CFC.sqrt_mul_sqrt_self _ hx]⟩

theorem inInterval_iff : InInterval p x a b ↔ a • p ≤ x ∧ x ≤ b • p := by
  simp only [InInterval, pos_iff_nonneg, sub_nonneg]

private theorem proj_nonneg (hp : Projection p) : 0 ≤ p :=
  pos_iff_nonneg.mp ⟨p, by rw [hp.sa, hp.sq]⟩

theorem inInterval_norm (hp : Projection p) (hc : InCorner p x) (hx : star x = x) :
    InInterval p x (-‖x‖) ‖x‖ := by
  have hs : IsSelfAdjoint x := hx
  have hi := CStarAlgebra.conjugate_le_norm_smul (a := p) hs
  have lo := CStarAlgebra.conjugate_le_norm_smul (a := p) hs.neg
  rw [hp.sa, hc.1, hc.2, hp.sq] at hi
  rw [hp.sa, mul_neg, neg_mul, hc.1, hc.2, norm_neg, hp.sq] at lo
  rw [inInterval_iff, neg_smul]
  exact ⟨neg_le.mp lo, hi⟩

theorem osc_le_two_mul_norm (hp : Projection p) (hc : InCorner p x) (hx : star x = x) :
    osc p x ≤ 2 * ‖x‖ := by
  rw [two_mul, ← sub_neg_eq_add]
  exact (inInterval_norm hp hc hx).osc_le (neg_le_self (norm_nonneg _))

/-- 下界集的上确界和上界集的下确界同时取到。零角直接取 [0,0]。 -/
theorem osc_attained (hp : Projection p) (hc : InCorner p x) (hx : star x = x) :
    ∃ a b : ℝ, b - a = osc p x ∧ InInterval p x a b := by
  have h := inInterval_norm hp hc hx
  by_cases hz : p = 0
  · have hx0 : x = 0 := hc.1.symm.trans (by rw [hz, zero_mul])
    refine ⟨-‖x‖, ‖x‖, ?_, h⟩
    have hu := osc_le_two_mul_norm hp hc hx
    have hl := osc_nonneg p x
    simp only [hx0, norm_zero] at hu hl ⊢
    linarith
  have hpos : 0 < p := lt_of_le_of_ne (proj_nonneg hp) (Ne.symm hz)
  let L := {r : ℝ | r • p ≤ x}
  let U := {r : ℝ | x ≤ r • p}
  have sep : ∀ r ∈ L, ∀ s ∈ U, r ≤ s := fun _ hr _ hs =>
    (smul_le_smul_iff_of_pos_right hpos).mp (le_trans hr hs)
  obtain ⟨hl, hu⟩ := inInterval_iff.mp h
  have bl : BddAbove L := ⟨‖x‖, fun r hr => sep r hr _ hu⟩
  have bu : BddBelow U := ⟨-‖x‖, sep _ hl⟩
  have cl : IsClosed L := isClosed_le (continuous_id.smul continuous_const) continuous_const
  have cu : IsClosed U := isClosed_le continuous_const (continuous_id.smul continuous_const)
  have hL := cl.csSup_mem ⟨_, hl⟩ bl
  have hU := cu.csInf_mem ⟨_, hu⟩ bu
  have hi := inInterval_iff.mpr (show sSup L • p ≤ x ∧ x ≤ sInf U • p from ⟨hL, hU⟩)
  refine ⟨_, _, le_antisymm ?_ (hi.osc_le (sep _ hL _ hU)), hi⟩
  unfold osc
  refine le_csInf ⟨_, sub_nonneg.mpr (sep _ hL _ hU), _, _, rfl, hi⟩ ?_
  rintro _ ⟨_, a, b, rfl, hab⟩
  obtain ⟨ha, hb⟩ := inInterval_iff.mp hab
  exact sub_le_sub (csInf_le bu hb) (le_csSup bl ha)

theorem osc_le_iff (hp : Projection p) (hc : InCorner p x) (hx : star x = x) :
    osc p x ≤ d ↔ ∃ a b : ℝ, a ≤ b ∧ b - a ≤ d ∧ InInterval p x a b := by
  constructor
  · intro hd
    obtain ⟨a, b, he, hi⟩ := osc_attained hp hc hx
    exact ⟨a, b, sub_nonneg.mp (he.symm ▸ osc_nonneg p x), he.trans_le hd, hi⟩
  · rintro ⟨a, b, hab, hd, hi⟩
    exact (hi.osc_le hab).trans hd

/-- 区间包含零时也给出全空间中的谱界。 -/
theorem InInterval.norm_le (h : InInterval p x a b) (hp : Projection p) (hx : star x = x)
    (ha : a ≤ 0) (hb : 0 ≤ b) : ‖x‖ ≤ b - a := by
  obtain ⟨hl, hu⟩ := inInterval_iff.mp h
  have hp1 := (CStarAlgebra.norm_le_one_iff_of_nonneg p (proj_nonneg hp)).mp
    (norm_projection_le_one hp)
  have lo : algebraMap ℝ M a ≤ x := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (smul_le_smul_of_nonpos_left hp1 ha).trans hl
  have hi : x ≤ algebraMap ℝ M b := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact hu.trans (smul_le_smul_of_nonneg_left hp1 hb)
  rcases subsingleton_or_nontrivial M with hM | hM
  · rw [Subsingleton.elim x 0, norm_zero]
    exact sub_nonneg.mpr (ha.trans hb)
  have hs : IsSelfAdjoint x := hx
  rcases CStarAlgebra.norm_or_neg_norm_mem_spectrum hs with ht | ht
  · linarith only [ha, (le_algebraMap_iff_spectrum_le hs).mp hi _ ht]
  · linarith only [hb, (algebraMap_le_iff_le_spectrum hs).mp lo _ ht]

end Order

section Trace
variable [WStarAlgebra M] (F : II1 M)

private theorem tr_nonneg (h : Library.Pos x) : 0 ≤ F.tr x := by
  obtain ⟨y, rfl⟩ := h
  exact F.positive y

theorem InInterval.contains_zero (h : InInterval p x a b) (hp : 0 < F.tr p)
    (hz : F.tr x = 0) : a ≤ 0 ∧ 0 ≤ b := by
  have hl := tr_nonneg F h.1
  have hu := tr_nonneg F h.2
  simp only [map_sub, map_smul, smul_eq_mul, hz, sub_zero] at hl hu
  exact ⟨nonpos_of_mul_nonpos_left (sub_nonneg.mp hl) hp, nonneg_of_mul_nonneg_left hu hp⟩

theorem norm_le_osc (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    (hz : F.tr x = 0) : ‖x‖ ≤ osc p x := by
  by_cases h0 : p = 0
  · have hx0 : x = 0 := hc.1.symm.trans (by rw [h0, zero_mul])
    rw [hx0, norm_zero]
    exact osc_nonneg _ _
  obtain ⟨a, b, he, hi⟩ := osc_attained hp hc hx
  obtain ⟨ha, hb⟩ := hi.contains_zero F (F.proj_pos hp h0) hz
  exact (hi.norm_le hp hx ha hb).trans_eq he

end Trace

/-! ### 任意子投影压缩都保区间。交换性只用于直和分解。 -/

private theorem pos_comp (hE : Projection E) (h : Library.Pos x) : Library.Pos (comp E x) := by
  obtain ⟨y, rfl⟩ := h
  exact ⟨y * E, by rw [comp, star_mul, hE.sa, mul_assoc, mul_assoc, mul_assoc]⟩

theorem InInterval.compress (h : InInterval p x a b) (hE : Piece E p) :
    InInterval E (comp E x) a b := by
  have he : comp E p = E := by rw [comp, hE.right, hE.proj.sq]
  have hl := pos_comp hE.proj h.1
  have hu := pos_comp hE.proj h.2
  rw [comp_sub, comp_smul, he] at hl hu
  exact ⟨hl, hu⟩

theorem osc_comp_le (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    (hE : Piece E p) : osc E (comp E x) ≤ osc p x := by
  obtain ⟨a, b, he, hi⟩ := osc_attained hp hc hx
  have hab : a ≤ b := sub_nonneg.mp (he.symm ▸ osc_nonneg p x)
  exact ((hi.compress hE).osc_le hab).trans_eq he

theorem InInterval.split (h : InInterval p Z a b) (hp : Projection p) (hE : Piece E p) :
    InInterval E (comp E Z) a b ∧ InInterval (p - E) (comp (p - E) Z) a b :=
  ⟨h.compress hE, h.compress (hE.compl hp)⟩

theorem osc_split_le (hp : Projection p) (hc : InCorner p Z) (hs : star Z = Z)
    (hE : Piece E p) :
    osc E (comp E Z) ≤ osc p Z ∧ osc (p - E) (comp (p - E) Z) ≤ osc p Z :=
  ⟨osc_comp_le hp hc hs hE, osc_comp_le hp hc hs (hE.compl hp)⟩

theorem norm_split_le (hp : Projection p) (hE : Piece E p) (Z : M) :
    ‖comp E Z‖ ≤ ‖Z‖ ∧ ‖comp (p - E) Z‖ ≤ ‖Z‖ :=
  ⟨norm_comp_le hE.proj Z, norm_comp_le (hE.compl hp).proj Z⟩

/-- 从左侧缩小行投影，右侧的情形由 Piece.restrict 给出。 -/
theorem restrict_left (hE : Piece E p) {Q Y : M} (h : p * Y * Q = 0) :
    E * Y * Q = 0 := by
  rw [← hE.right, mul_assoc E p, mul_assoc, h, mul_zero]

theorem comp_corner (hp : Projection p) (x : M) : InCorner p (comp p x) :=
  ⟨by rw [comp, ← mul_assoc, ← mul_assoc, hp.sq], by rw [comp, mul_assoc, hp.sq]⟩

theorem comp_sa (hp : Projection p) (hx : star x = x) : star (comp p x) = comp p x := by
  rw [comp, star_mul, star_mul, hp.sa, hx, mul_assoc]

variable [WStarAlgebra M]

/-- 同一行的两片约化压缩，质量始终按全迹计。外部矩形中的 Y 可以与 Z 不同。 -/
structure HalveSplit (F : II1 M) (p Z E : M) : Prop where
  piece : Piece E p
  complPiece : Piece (p - E) p
  orth : E * (p - E) = 0
  sum : E + (p - E) = p
  trLeft : F.tr E = F.tr p / 2
  trRight : F.tr (p - E) = F.tr p / 2
  comm : E * Z = Z * E
  commRight : (p - E) * Z = Z * (p - E)
  crossLR : E * Z * (p - E) = 0
  crossRL : (p - E) * Z * E = 0
  decomp : Z = comp E Z + comp (p - E) Z
  saLeft : star (comp E Z) = comp E Z
  saRight : star (comp (p - E) Z) = comp (p - E) Z
  cornerLeft : InCorner E (comp E Z)
  cornerRight : InCorner (p - E) (comp (p - E) Z)
  trZeroLeft : F.tr (comp E Z) = 0
  trZeroRight : F.tr (comp (p - E) Z) = 0
  normLeft : ‖comp E Z‖ ≤ ‖Z‖
  normRight : ‖comp (p - E) Z‖ ≤ ‖Z‖
  bounds : ∀ a b : ℝ, InInterval p Z a b →
    InInterval E (comp E Z) a b ∧ InInterval (p - E) (comp (p - E) Z) a b
  oscLeft : osc E (comp E Z) ≤ osc p Z
  oscRight : osc (p - E) (comp (p - E) Z) ≤ osc p Z
  zeroRight : ∀ Q Y : M, Q * Y * p = 0 → Q * Y * E = 0 ∧ Q * Y * (p - E) = 0
  zeroLeft : ∀ Q Y : M, p * Y * Q = 0 → E * Y * Q = 0 ∧ (p - E) * Y * Q = 0

variable (F : II1 M)

/-- 用共享库的交换投影链平分单个自伴元，允许零角和谱原子。 -/
theorem exists_halveSplit (hp : Projection p) (hc : InCorner p Z) (hs : star Z = Z)
    (hz : F.tr Z = 0) : ∃ E, HalveSplit F p Z E := by
  obtain ⟨E, he, tl, tr, hcomm, zl, zr⟩ := F.halve_zero hp hc hs hz
  have hr := he.compl hp
  have hsum : E + (p - E) = p := add_sub_cancel _ _
  have horth : E * (p - E) = 0 := by rw [mul_sub, he.right, he.proj.sq, sub_self]
  have hcomm' : (p - E) * Z = Z * (p - E) := by rw [sub_mul, mul_sub, hc.1, hc.2, hcomm]
  obtain ⟨nl, nr⟩ := norm_split_le hp he Z
  obtain ⟨ol, or'⟩ := osc_split_le hp hc hs he
  exact ⟨E, {
    piece := he
    complPiece := hr
    orth := horth
    sum := hsum
    trLeft := tl
    trRight := tr
    comm := hcomm
    commRight := hcomm'
    crossLR := by rw [hcomm, mul_assoc, horth, mul_zero]
    crossRL := by rw [mul_assoc, ← hcomm, ← mul_assoc, sub_mul, he.left, he.proj.sq,
      sub_self, zero_mul]
    decomp := by
      rw [comp, comp, hcomm, hcomm', mul_assoc, mul_assoc, he.proj.sq, hr.proj.sq,
        ← mul_add, hsum, hc.2]
    saLeft := comp_sa he.proj hs
    saRight := comp_sa hr.proj hs
    cornerLeft := comp_corner he.proj Z
    cornerRight := comp_corner hr.proj Z
    trZeroLeft := zl
    trZeroRight := zr
    normLeft := nl
    normRight := nr
    bounds := fun _ _ h => h.split hp he
    oscLeft := ol
    oscRight := or'
    zeroRight := fun _ _ h => ⟨he.restrict h, hr.restrict h⟩
    zeroLeft := fun _ _ h => ⟨restrict_left he h, restrict_left hr h⟩
  }⟩

/-- 正质量行分成两条正质量行，可直接用于下一轮。 -/
theorem exists_halveSplit_pos (hp : Projection p) (ht : 0 < F.tr p) (hc : InCorner p Z)
    (hs : star Z = Z) (hz : F.tr Z = 0) :
    ∃ E, HalveSplit F p Z E ∧ 0 < F.tr E ∧ 0 < F.tr (p - E) := by
  obtain ⟨E, h⟩ := exists_halveSplit F hp hc hs hz
  exact ⟨E, h, by rw [h.trLeft]; exact half_pos ht, by rw [h.trRight]; exact half_pos ht⟩

/-- U43 · 一般平分、正质量特化和迹零自伴行的振幅估计。 -/
theorem result (hp : Projection p) (hc : InCorner p Z) (hs : star Z = Z) (hz : F.tr Z = 0) :
    (∃ E, HalveSplit F p Z E) ∧
    (0 < F.tr p → ∃ E, HalveSplit F p Z E ∧ 0 < F.tr E ∧ 0 < F.tr (p - E)) ∧
    ‖Z‖ ≤ osc p Z ∧ osc p Z ≤ 2 * ‖Z‖ :=
  ⟨exists_halveSplit F hp hc hs hz, fun ht => exists_halveSplit_pos F hp ht hc hs hz,
    norm_le_osc F hp hc hs hz, osc_le_two_mul_norm hp hc hs⟩

end
end Compression.Work.U43
