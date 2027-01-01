import LowerFive.S2_Membership
import LowerFive.S2_PairReal

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {b u v k x y c P E f : M}

omit [WStarAlgebra M] in
theorem central_columns (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k) :
    let P := matrixP b u v k
    let Z := b*P + P*b - b - P
    Z*b = v-b ∧ Z*u = u*(v-b) := by
  dsimp only
  constructor
  · rw [sub_mul,sub_mul,add_mul,mul_assoc,mul_assoc,hb.sq,matrixP_first hb hu hv hk,
      mul_add,hv.1,← mul_assoc,cross_zero hu,zero_mul,add_zero]
    abel
  · rw [sub_mul,sub_mul,add_mul,mul_assoc,mul_assoc,cross_zero hu,mul_zero,
      matrixP_second hb hu hv hk,mul_add,hk.1,← mul_assoc,cross_zero hu,zero_mul,
      mul_sub,mul_sub]
    abel

omit [WStarAlgebra M] in
theorem matrix_central (hb : Projection b) (hu : EquivBy b (1-b) u)
    (hv : InCorner b v) (hk : InCorner b k) (hx : InCorner b x) (hy : InCorner b y)
    (hm : v*x=x*v) (hn : v*y=y*v) :
    let P := matrixP b u v k
    let c := matrixP b u x y
    let Z := b*P + P*b - b - P
    Z*c = c*Z := by
  let P := matrixP b u v k
  let c := matrixP b u x y
  let Z := b*P + P*b - b - P
  obtain ⟨h₁,h₂⟩ := central_columns hb hu hv hk
  have h₃ : c*b=x+u*y := matrixP_first hb hu hx hy
  have h₄ : c*u=y+u*(b-x) := matrixP_second hb hu hx hy
  have hl {t : M} (ht : InCorner b t) : Z*t = (v-b)*t := by
    rw [← h₁,mul_assoc,ht.1]
  have hr : c*(v-b) = (x+u*y)*(v-b) := by
    rw [← h₃,mul_assoc,mul_sub b,hv.1,hb.sq]
  have h₅ : (v-b)*y=y*(v-b) := by rw [sub_mul,mul_sub,hy.1,hy.2,hn]
  have h₆ : (v-b)*x=x*(v-b) := by rw [sub_mul,mul_sub,hx.1,hx.2,hm]
  have h₇ : (v-b)*(b-x)=(b-x)*(v-b) := by
    rw [mul_sub _ b x,h₆,sub_mul b x,sub_mul,hv.2,mul_sub b,hv.1]
  change Z*c=c*Z
  apply columns_ext hu
  · rw [mul_assoc,mul_assoc c,h₃,h₁,hr,mul_add,hl hx,← mul_assoc Z,h₂,mul_assoc u,
      h₅,h₆,add_mul,mul_assoc u]
  · rw [mul_assoc,mul_assoc c,h₄,h₂,← mul_assoc c,h₄,mul_add,hl hy,← mul_assoc Z,
      h₂,mul_assoc u,h₇,h₅,add_mul,mul_assoc u]

omit [WStarAlgebra M] in
theorem restrict_real
    (he : Piece E b) (he' : Piece E P) (hf : Piece f (1-E))
    (h₁ : Piece (b-E) (1-E)) (h₂ : Piece (P-E) (1-E)) :
    pairT (1-E) f (b-E) (P-E) = comp (1-(E+f)) ((2:ℝ) • (b*P+P*b-b-P)+1) := by
  have hw := ((piece_one he.proj).compl proj_one).proj
  have h : (b-E)*(P-E)+(P-E)*(b-E)-(b-E)-(P-E)=b*P+P*b-b-P := by
    simp only [sub_mul,mul_sub,he.left,he.right,he'.left,he'.right,he.proj.sq]
    abel
  have hEf := hf.left
  rw [sub_mul,one_mul] at hEf
  have hz : (1-(E+f))*E=0 := by
    rw [sub_mul,one_mul,add_mul,he.proj.sq,rev_prod he.proj hf.proj (sub_eq_self.mp hEf),
      add_zero,sub_self]
  rw [pairT,pairReal_formula hw h₁ h₂,h,sub_sub,← add_sub_assoc,comp,mul_sub (1-(E+f)) _ E,hz,sub_zero]
  rfl

variable {F : II1 M} (FT : FreeTriple F)
variable (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

def realT := pairT (cornerW FT e he hu) (topF FT e he hu) (rowA FT e he hu) (rowB FT e he hu)

theorem realT_commute :
    realT FT e he hu * originalQ FT 1 = originalQ FT 1 * realT FT e he hu := by
  let b := originalQ FT 0
  let c := originalQ FT 1
  let P := newB FT e he hu
  let Z := b*P+P*b-b-P
  let E := topE FT e he hu
  let f := topF FT e he hu
  let z := 1-(E+f)
  have hb := originalQ_proj FT 0
  have hH : InCorner b (v₀ FT) := corner_comp hb _
  have hZ : Z*c=c*Z := by
    have h := matrix_central hb (polarU_spec FT).1
      (eval₀_corner FT (ψ FT e he hu)) (eval₀_corner FT (fun t => off (ψ FT e he hu t)))
      (eval₀_corner FT clamp) (eval₀_corner FT (fun t => off (clamp t)))
      (read_commute F hb hH (v₀_sa FT) (ψ_bounded FT e he hu) clamp_bounded)
      (read_commute F hb hH (v₀_sa FT) (ψ_bounded FT e he hu) (off_bounded clamp_bounded))
    unfold c
    rw [← (polarU_spec FT).2]
    exact h
  have hz : z*c = c*z := by
    change (1-topL FT e he hu)*originalQ FT 1 = originalQ FT 1*(1-topL FT e he hu)
    rw [sub_mul,mul_sub,one_mul,mul_one,(topL_spec FT e he hu).2.2.2.2.2.1]
  have hE := (topE_spec FT e he hu).1
  obtain ⟨hA,_,heq,_⟩ := rowA_spec FT e he hu
  have heq' : rowA FT e he hu = b-E := by
    unfold b E
    rw [← heq,add_sub_cancel_left]
  rw [heq'] at hA
  have hT : realT FT e he hu = comp z ((2:ℝ) • Z + 1) := by
    rw [realT,heq']
    exact restrict_real hE (newB_top FT e he hu).1 (topL_spec FT e he hu).2.1 hA
      (rowB_spec FT e he hu).1
  have hm : ((2:ℝ) • Z + 1)*c = c*((2:ℝ) • Z + 1) := by
    rw [add_mul,smul_mul_assoc,hZ,one_mul,mul_add,mul_smul_comm,mul_one]
  change realT FT e he hu*c=c*realT FT e he hu
  rw [hT,comp,mul_assoc _ z c,hz,← mul_assoc, mul_assoc z _ c,hm,← mul_assoc z,hz]
  simp only [mul_assoc]

theorem rows_T_atomless (i j : Fin 3) (hij : i ≠ j)
    (hf : Piece f (cornerW FT e he hu)) (ht : F.tr f = e)
    (hbf : rows FT e he hu i*f = 0) (hcf : rows FT e he hu j*f = 0) (t : ℝ) :
    let w := cornerW FT e he hu
    let q := rows FT e he hu
    comp (w-f) (F.spectral (pairT w f (q i) (q j)) {t}) = 0 := by
  obtain ⟨hw,htw⟩ := cornerW_spec FT e he hu
  have hw' : 0 < F.tr (cornerW FT e he hu) := by linarith [small_e e hu]
  have hq := fun i => (rows_spec FT e he hu i).1
  have hh : 0 < 1/2-e := sub_pos.mpr (small_e e hu)
  have ha (i j : Fin 3) (hne : i ≠ j) := free_pair_atomless F hw hw' (div_pos hh hw')
    ((div_le_iff₀ hw').mpr (by linarith)) hq
    (fun k => by rw [(rows_spec FT e he hu k).2,div_mul_cancel₀ _ hw'.ne'])
    (rows_free FT e he hu) hne
  apply pairT_atomless F hw hf (hq i) (hq j) hbf hcf _ (ha i j hij) (ha j i hij.symm)
  obtain ⟨p,hp,htp,_,_,hmax⟩ := rows_pair_f FT e he hu i j hij
  have h := F.piece_eq (hmax _ hf hbf hcf) hp.proj (ht.trans htp.symm)
  rwa [h]

theorem realT_atomless (t : ℝ) :
    comp (rest FT e he hu) (F.spectral (realT FT e he hu) {t}) = 0 := by
  have h := topL_spec FT e he hu
  have ht := rows_T_atomless FT e he hu 0 1 (by decide) h.2.1 h.2.2.1
    (rowA_kill FT e he hu) (rowB_spec FT e he hu).2.2.2.1 t
  rw [rest,topL,← sub_sub]
  exact ht

end Compression.LowerFive.Ch02_03_04
