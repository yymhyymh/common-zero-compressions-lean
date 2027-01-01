import LowerFive.S2_Atoms

/-! Intersections, exact support ranks, and the third symmetry. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b c x p w : M}

/-- Trivial intersection of the two ranges, tested on elements of M. -/
def DisjointRange (b c : M) : Prop := ∀ y : M, b*y = y → c*y = y → y = 0

omit [WStarAlgebra M] in
theorem DisjointRange.symm (h : DisjointRange b c) : DisjointRange c b :=
  fun y hy hz => h y hz hy

omit [WStarAlgebra M] in
theorem DisjointRange.mono (h : DisjointRange b c) (hp : Piece p c) : DisjointRange b p :=
  fun y hy hz => h y hy (by rw [← hz, ← mul_assoc, hp.left])

theorem compression_disjoint (hb : Projection b) (hc : Projection c)
    (h : ∀ t : ℝ, comp b (F.spectral (comp b c) {t}) = 0) :
    DisjointRange b c ∧ DisjointRange b (1-c) := by
  constructor
  · intro y hy hz
    exact no_eigen F (sa_comp hb hc.sa) 1 (h _) hy (by
      rw [comp,mul_assoc,hy,mul_assoc,hz,hy,Complex.ofReal_one,one_smul])
  · intro y hy hz
    have h0 : c*y = 0 := by rw [sub_mul,one_mul] at hz; exact sub_eq_self.mp hz
    exact no_eigen F (sa_comp hb hc.sa) 0 (h _) hy (by
      rw [comp,mul_assoc,hy,mul_assoc,h0,mul_zero,Complex.ofReal_zero,zero_smul])

theorem rank_of_injective (hb : Projection b) (x : M)
    (h : ∀ y : M, b*y = y → x*y = 0 → y = 0) :
    F.rk (x*b) = F.tr b := by
  obtain ⟨u, hu, he, ht, _⟩ := F.kernelIn hb x
  rw [h u hu.left he,map_zero] at ht
  exact (sub_eq_zero.mp ht.symm).symm

theorem disjoint_rank (hb : Projection b) (h : DisjointRange b (1-c)) :
    F.rk (c*b) = F.tr b :=
  rank_of_injective F hb c fun y hy hz => h _ hy (by rw [sub_mul,one_mul,hz,sub_zero])

theorem disjoint_complement_rank (hb : Projection b) (h : DisjointRange b c) :
    F.rk ((1-c)*b) = F.tr b := by
  apply rank_of_injective F hb
  intro y hy hz
  rw [sub_mul,one_mul,sub_eq_zero] at hz
  exact h _ hy hz.symm

omit [WStarAlgebra M] in
theorem piece_of_left (hb : Projection b) (hc : Projection c) (h : c*b=b) : Piece b c :=
  ⟨hb, by simpa only [star_mul, hb.sa, hc.sa] using congrArg star h, h⟩

theorem ls_annihilate (hp : Projection p) (h : p*x = 0) : p*F.ls x = 0 := by
  have hl := (F.ls_spec x).least (1-p) ((piece_one hp).compl proj_one).proj
    (by rw [sub_mul,one_mul,h,sub_zero])
  have he := hl.left
  rw [sub_mul,one_mul] at he
  exact sub_eq_self.mp he

theorem ls_piece (hc : Projection c) (b : M) : Piece (F.ls (c*b)) c :=
  (F.ls_spec _).least _ hc (by rw [← mul_assoc,hc.sq])

def meetComplement (b c : M) := c - F.ls (c*b)

theorem meet_spec (hb : Projection b) (hc : Projection c) :
    Piece (meetComplement F b c) (1-b) ∧ Piece (meetComplement F b c) c ∧
    ∀ u : M, Piece u (1-b) → Piece u c → Piece u (meetComplement F b c) := by
  have hl := ls_piece F hc b
  have hq : Piece (meetComplement F b c) c := hl.compl hc
  have hq0 : meetComplement F b c * b = 0 := by
    have he := (F.ls_spec (c*b)).fix
    rw [← mul_assoc,hl.right] at he
    rw [meetComplement,sub_mul,he,sub_self]
  refine ⟨piece_of_left hq.proj ((piece_one hb).compl proj_one).proj ?_, hq, ?_⟩
  · rw [sub_mul,one_mul,rev_prod hq.proj hb hq0,sub_zero]
  · intro u hw hu
    have hub := hw.right
    rw [mul_sub,mul_one] at hub
    have he := ls_annihilate F hu.proj (x := c*b)
      (by rw [← mul_assoc,hu.right,sub_eq_self.mp hub])
    apply piece_of_left hu.proj hq.proj
    rw [meetComplement,sub_mul,hu.left,rev_prod hu.proj hl.proj he,sub_zero]

theorem meet_trace (hb : Projection b) (h : DisjointRange b (1-c)) :
    F.tr (meetComplement F b c) = F.tr c - F.tr b := by
  rw [meetComplement,map_sub,← II1.rk,disjoint_rank F hb h]

theorem disjoint_difference_rank (hb : Projection b) (hc : Projection c)
    (h : DisjointRange b c) (a : ℝ) (ha : a ≠ 0) :
    F.rk (a • (b-c)) = F.tr b + F.tr c := by
  have he : F.rk (a • (b-c)) = F.rk (b-c) := by
    unfold II1.rk
    apply congrArg F.tr
    apply left_unique (F.ls_spec _)
    have hl := F.ls_spec (b-c)
    refine ⟨hl.proj, by rw [mul_smul_comm,hl.fix], ?_⟩
    intro q hq hq'
    rw [mul_smul_comm] at hq'
    exact hl.least _ hq (smul_right_injective M ha hq')
  rw [he]
  apply le_antisymm
  · have ht := F.rk_add b (-c)
    have hneg : F.ls (-c) = F.ls c := by
      have hl := F.ls_spec c
      exact left_unique (F.ls_spec _) ⟨hl.proj, by rw [mul_neg,hl.fix],
        fun q hq hq' => hl.least _ hq (by simpa using hq')⟩
    rw [show F.rk (-c) = F.rk c by rw [II1.rk,hneg]; rfl,
      F.rk_proj hb, F.rk_proj hc, ← sub_eq_add_neg] at ht
    exact ht
  let p := F.rs (b-c)
  have hp : Projection p := (F.rs_spec _).proj
  have eq : b*(1-p) = c*(1-p) := by
    rw [← sub_eq_zero, ← sub_mul, mul_sub, mul_one, show (b-c)*p = _ from (F.rs_spec _).fix,
      sub_self]
  have h0 : b*(1-p) = 0 := h _ (by rw [← mul_assoc,hb.sq]) (by rw [eq,← mul_assoc,hc.sq])
  have bp : Piece b p := by
    rw [mul_sub,mul_one,sub_eq_zero] at h0
    exact ⟨hb,h0.symm,by simpa [hp.sa,hb.sa] using congrArg star h0.symm⟩
  have cp : Piece c p := by
    rw [eq,mul_sub,mul_one,sub_eq_zero] at h0
    exact ⟨hc,h0.symm,by simpa [hp.sa,hc.sa] using congrArg star h0.symm⟩
  have hl : Piece (F.ls ((1-b)*c)) (p-b) := by
    apply (F.ls_spec _).least _ (bp.compl hp).proj
    rw [← mul_assoc, mul_sub, mul_one, sub_mul p b b,bp.left,hb.sq,sub_self,sub_zero,sub_mul,
      cp.left,sub_mul,one_mul]
  have ht := F.piece_trace hl (bp.compl hp).proj
  rw [← II1.rk,disjoint_complement_rank F hc h.symm,map_sub] at ht
  rw [F.rk_right]
  change _ ≤ F.tr p
  linarith

def positiveHalf (x : M) := (1/2 : ℝ) • (1 + x)

omit [WStarAlgebra M] in
theorem positiveHalf_proj (hs : star x = x) (hx : x*x=1) : Projection (positiveHalf x) := by
  constructor
  · rw [positiveHalf,smul_mul_assoc,mul_smul_comm,add_mul,one_mul,mul_add,mul_one,hx]
    module
  · simp [positiveHalf,hs]

omit [WStarAlgebra M] in
theorem positiveHalf_center (x : M) : (2:ℝ) • positiveHalf x - 1 = x := by
  unfold positiveHalf
  module

theorem positiveHalf_trace (ht : F.tr x = 0) : F.tr (positiveHalf x) = 1/2 := by
  rw [positiveHalf,map_smul,map_add,ht,F.traceFacts.one,smul_eq_mul]
  norm_num

theorem third_distance {e : ℝ} (hb : Projection b) (hc : Projection c)
    (ht : F.tr b = e) (htc : F.tr (b*c) = e/2)
    (h₁ : DisjointRange b c) (h₀ : DisjointRange b (1-c)) :
    let y := (2:ℝ) • (b + meetComplement F b c) - 1 - ((2:ℝ) • c - 1)
    F.n2 y = 2 * Real.sqrt e ∧ F.rk y = 2*e := by
  let p := F.ls (c*b)
  have hp : Piece p c := ls_piece F hc _
  have ht' : F.tr p = e := (disjoint_rank F hb h₀).trans ht
  have hq : p*b = c*b := by
    have h := (F.ls_spec (c*b)).fix
    rwa [← mul_assoc,hp.right] at h
  have htp : F.tr (p*b) = e/2 := by rw [hq,F.traceFacts.cyclic,htc]
  have eq : (2:ℝ) • (b + meetComplement F b c) - 1 - ((2:ℝ) • c - 1) = (2:ℝ) • (b-p) := by
    change (2:ℝ) • (b + (c-p)) - 1 - _ = _
    module
  dsimp only
  rw [eq]
  constructor
  · have h2 : F.n2sq ((2:ℝ) • (b-p)) = 4 * e := by
      rw [II1.n2sq,star_smul,star_trivial,star_sub,hb.sa,hp.proj.sa,smul_mul_assoc,
        mul_smul_comm,sub_mul,mul_sub,mul_sub,hb.sq,hp.proj.sq,map_smul,map_smul,
        map_sub,map_sub,map_sub,F.traceFacts.cyclic b p,htp,ht,ht']
      simp only [smul_eq_mul]
      ring
    rw [II1.n2,h2,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  · rw [disjoint_difference_rank F hb hp.proj (h₁.mono hp) _ (by norm_num), ht,ht',two_mul]

/-- The third row in the original coordinates. Both disjointness assertions
are used, once for the lost rank and once for the rank of the perturbation. -/
theorem third_row (FT : FreeTriple F) {E : M} {e : ℝ} (hE : Projection E)
    (ht : F.tr E = e) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)
    (h : Alternating F E (FT.X₀ 2) e 0) :
    let Q := positiveHalf (FT.X₀ 2)
    let q := Q - F.ls (Q*E)
    let Y := (2:ℝ) • (E + q) - 1
    DisjointRange E Q ∧ DisjointRange E (1-Q) ∧ F.rk (Q*E) = e ∧
    Piece q (1-E) ∧ Piece q Q ∧
    (∀ u : M, Piece u (1-E) → Piece u Q → Piece u q) ∧
    F.tr q = 1/2-e ∧ F.n2 (Y - FT.X₀ 2) = 2 * Real.sqrt e ∧ F.rk (Y - FT.X₀ 2) = 2*e := by
  obtain ⟨hs,hx,htx⟩ := FT.hX₀ 2
  let Q := positiveHalf (FT.X₀ 2)
  have hQ : Projection Q := positiveHalf_proj hs hx
  have ha := compression_atomless F (σ := 0) hE hs hx ht le_rfl he
    (by norm_num at hu; linarith) (by simpa using h)
  have hc := projection_compression_atomless F hE hQ (by
    rw [show (2:ℝ) • Q - 1 = FT.X₀ 2 from positiveHalf_center _]
    exact ha)
  obtain ⟨h₁,h₀⟩ := compression_disjoint F hE hQ hc
  have heq : F.tr (E * FT.X₀ 2) = 0 := by
    have h' := (h 0).1
    have hτ : F.tau (FT.X₀ 2) = 0 := by rw [tau_sa F hs,htx,Complex.ofReal_zero]
    simp only [Nat.zero_add,pow_one,zero_smul,add_zero,sub_mul,smul_mul_assoc,one_mul,
      map_sub,map_smul,hτ,smul_zero,sub_zero] at h'
    rw [II1.tr_eq_re,h',Complex.zero_re]
  have htc : F.tr (E*Q) = e/2 := by
    rw [show Q = (1/2:ℝ) • (1 + FT.X₀ 2) from rfl,mul_smul_comm,mul_add,mul_one,map_smul,
      map_add,ht,heq,smul_eq_mul]
    ring
  have hd := third_distance F hE hQ ht htc h₁ h₀
  rw [show (2:ℝ) • Q - 1 = FT.X₀ 2 from positiveHalf_center _] at hd
  obtain ⟨hw,hq,hl⟩ := meet_spec F hE hQ
  exact ⟨h₁,h₀,(disjoint_rank F hE h₀).trans ht,hw,hq,hl,
    (meet_trace F hE h₀).trans (by rw [ht,positiveHalf_trace F htx]),hd⟩

end Compression.LowerFive.Ch02_03_04
