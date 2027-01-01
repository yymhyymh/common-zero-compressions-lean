import LowerFive.S2_Transport

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} (FT : FreeTriple F)
variable (e : ℝ) (he : 0 < e) (hu : e ≤ (10 : ℝ)⁻¹ ^ 12)

def cutValue (s : ℝ) := (cutSet s).indicator (fun _ => (1:ℝ))

theorem cut_bounded (s : ℝ) : BoundedReal (cutValue s) := by
  refine ⟨measurable_const.indicator (measurable_cutSet s),1,?_⟩
  intro t
  by_cases h : t ∈ cutSet s <;> simp [cutValue,h]

theorem read_cut (F : II1 M) (b H : M) (s : ℝ) :
    readReal F b H (cutValue s) = comp b (F.spectral H (cutSet s)) := by
  have he : (fun t => (cutValue s t:ℂ)) = chi (cutSet s) := by
    ext1 t
    by_cases h : t ∈ cutSet s <;> simp [cutValue,chi,h]
  rw [readReal,he]
  rfl

def eval₀ (f : ℝ → ℝ) := readReal F (originalQ FT 0) (v₀ FT) f

theorem eval₀_corner (f : ℝ → ℝ) : InCorner (originalQ FT 0) (eval₀ FT f) :=
  read_corner F (originalQ_proj FT 0) _ _

theorem eval₀_mul {f g : ℝ → ℝ} (hf : BoundedReal f) (hg : BoundedReal g) :
    eval₀ FT (fun t => f t*g t) = eval₀ FT f * eval₀ FT g :=
  read_mul F (originalQ_proj FT 0) (corner_comp (originalQ_proj FT 0) _)
    (v₀_sa FT) hf hg

theorem eval₀_cut :
    eval₀ FT (cutValue (topLevel FT e he hu)) = topE FT e he hu := by
  have h := (topE_spec FT e he hu).1
  rw [eval₀,read_cut]
  change comp (originalQ FT 0) (topE FT e he hu) = _
  rw [comp,h.left,h.right]

theorem eval₀_top {g : ℝ → ℝ} (hg : BoundedReal g) {a : ℝ}
    (ha : ∀ t, topLevel FT e he hu < t → g t = a) :
    eval₀ FT g * topE FT e he hu = a • topE FT e he hu := by
  let s := topLevel FT e he hu
  have h : (fun t => g t * cutValue s t) = (fun t => a * cutValue s t) := by
    funext t
    by_cases ht : t ∈ cutSet s
    · rw [ha t ht.1]
    · simp [cutValue,ht]
  have hh := congrArg (eval₀ FT) h
  rw [eval₀_mul FT hg (cut_bounded s),eval₀_mul FT (BoundedReal.const a) (cut_bounded s),
    eval₀_cut FT e he hu] at hh
  rw [hh,show eval₀ FT (fun _ => a) = a • originalQ FT 0 from
    read_const F (originalQ_proj FT 0) (v₀_sa FT) a,smul_mul_assoc,(topE_spec FT e he hu).1.left]

theorem eval₀_commute {g : ℝ → ℝ} (hg : BoundedReal g) :
    eval₀ FT g * topE FT e he hu = topE FT e he hu * eval₀ FT g := by
  rw [← eval₀_cut FT e he hu]
  exact read_commute F (originalQ_proj FT 0) (corner_comp (originalQ_proj FT 0) _)
    (v₀_sa FT) hg (cut_bounded _)

theorem newB_top :
    let E := topE FT e he hu
    let P := newB FT e he hu
    Piece E P ∧ P*polarU FT*E = 0 := by
  let E := topE FT e he hu
  let P := newB FT e he hu
  let g := ψ FT e he hu
  let k := fun t => off (g t)
  have hg : eval₀ FT g * E = E := by
    simpa only [one_smul] using eval₀_top FT e he hu (ψ_bounded FT e he hu)
      (a:=1) (fun _ ht => ψ_top FT e he hu ht.le)
  have hk : eval₀ FT k * E = 0 := by
    simpa only [zero_smul] using eval₀_top FT e he hu (off_bounded (ψ_bounded FT e he hu))
      (a:=0) (fun _ ht => by simp [ψ_top FT e he hu ht.le,off])
  have hE := (topE_spec FT e he hu).1
  have hb := originalQ_proj FT 0
  have hU := (polarU_spec FT).1
  have h₁ : P*originalQ FT 0 = eval₀ FT g + polarU FT*eval₀ FT k :=
    matrixP_first hb hU (eval₀_corner FT g) (eval₀_corner FT k)
  have h₂ : P*polarU FT = eval₀ FT k + polarU FT*(originalQ FT 0 - eval₀ FT g) :=
    matrixP_second hb hU (eval₀_corner FT g) (eval₀_corner FT k)
  refine ⟨piece_of_left hE.proj (newB_spec FT e he hu).1 ?_,?_⟩
  · change P*E = E
    calc
      _ = P*originalQ FT 0*E := by rw [mul_assoc,hE.left]
      _ = E := by rw [h₁,add_mul,hg,mul_assoc,hk,mul_zero,add_zero]
  · change P*polarU FT*E = 0
    rw [h₂,add_mul,hk,mul_assoc,sub_mul,hE.left,hg,sub_self,mul_zero,zero_add]

theorem polar_cross :
    cross (originalQ FT 0) (originalQ FT 1) =
      polarU FT * eval₀ FT (fun t => off (clamp t)) := by
  let b := originalQ FT 0
  let c := originalQ FT 1
  have hU := (polarU_spec FT).1
  have h : c*b = eval₀ FT clamp + polarU FT*eval₀ FT (fun t => off (clamp t)) := by
    unfold c
    rw [← (polarU_spec FT).2]
    exact matrixP_first (originalQ_proj FT 0) hU (eval₀_corner FT _) (eval₀_corner FT _)
  change (1-b)*c*b = _
  rw [mul_assoc,h,mul_add,← mul_assoc,hU.onDst,sub_mul,one_mul,(eval₀_corner FT _).1,
    sub_self,zero_add]

theorem newB_kill : newB FT e he hu * topF FT e he hu = 0 := by
  let E := topE FT e he hu
  let b := originalQ FT 0
  let c := originalQ FT 1
  have h : (1-b)*c*E = cross b c * E := by
    rw [cross,mul_assoc ((1-b)*c),(topE_spec FT e he hu).1.left]
  apply kill_ls F
  rw [h,polar_cross FT,mul_assoc (polarU FT),
    eval₀_commute FT e he hu (off_bounded clamp_bounded),
    ← mul_assoc (polarU FT),← mul_assoc,← mul_assoc,(newB_top FT e he hu).2,zero_mul]

theorem rowB_spec :
    let E := topE FT e he hu
    let f := topF FT e he hu
    let q := rowB FT e he hu
    Piece q (1-E) ∧ F.tr q = 1/2-e ∧ E + q = newB FT e he hu ∧
      q*f = 0 ∧ ‖((2:ℝ) • (E+q) - 1) - FT.X₀ 1‖ < 4 * Real.pi * e := by
  obtain ⟨hP,ht,hn⟩ := newB_spec FT e he hu
  obtain ⟨hE,he',_⟩ := topE_spec FT e he hu
  have h := (newB_top FT e he hu).1
  have hf := (topL_spec FT e he hu).2.1.left
  rw [sub_mul,one_mul] at hf
  dsimp only [rowB]
  rw [add_sub_cancel,map_sub,ht,he']
  refine ⟨piece_of_left (h.compl hP).proj ((piece_one hE.proj).compl proj_one).proj ?_,
    rfl,rfl,?_,hn⟩
  · rw [sub_mul,one_mul,mul_sub,h.right,h.proj.sq,sub_self,sub_zero]
  · rw [sub_mul,newB_kill,sub_eq_self.mp hf,sub_zero]

theorem rowA_kill : rowA FT e he hu * topF FT e he hu = 0 := by
  have ht := topL_spec FT e he hu
  have hh := ht.2.2.2.2.1
  rw [topL,mul_add,(topE_spec FT e he hu).1.left] at hh
  rw [rowA,mul_assoc,add_eq_left.mp hh,mul_zero]

end Compression.LowerFive.Ch02_03_04
