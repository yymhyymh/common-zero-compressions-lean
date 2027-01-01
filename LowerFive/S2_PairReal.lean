import LowerFive.S2_Grouping

/-! The diffuse real part on the complement of the common zero piece. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b c f w y : M}

def pairReal (w b c : M) :=
  let U := ((2:ℝ) • b - w) * ((2:ℝ) • c - w)
  (1/2:ℝ) • (U + star U)

def pairT (w f b c : M) := comp (w-f) (pairReal w b c)

omit [WStarAlgebra M] in
theorem pairReal_formula (hw : Projection w) (hb : Piece b w) (hc : Piece c w) :
    pairReal w b c = (2:ℝ) • (b*c+c*b-b-c) + w := by
  unfold pairReal
  simp only [star_mul,star_sub,star_smul,star_trivial,hb.proj.sa,hc.proj.sa,hw.sa,
    sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hb.left,hc.left,hb.right,hc.right,hw.sq]
  module

omit [WStarAlgebra M] in
theorem pairT_sa (hw : Projection w) (hf : Piece f w) (b c : M) :
    star (pairT w f b c) = pairT w f b c := by
  apply sa_comp (hf.compl hw).proj
  simp [pairReal,add_comm]

omit [WStarAlgebra M] in
theorem pairT_swap (hw : Projection w) (hb : Piece b w) (hc : Piece c w) (f : M) :
    pairT w f b c = pairT w f c b := by
  rw [pairT,pairT,pairReal_formula hw hb hc,pairReal_formula hw hc hb,add_comm (b*c)]
  congr 2
  module

omit [WStarAlgebra M] in
theorem pairT_left (hw : Projection w) (hb : Piece b w) (hc : Piece c w)
    (hbf : b*f=0) : b*pairT w f b c = (2:ℝ) • comp b c-b := by
  have he : b*(w-f) = b := by rw [mul_sub,hb.right,hbf,sub_zero]
  have hV : comp b c*(w-f) = comp b c := by rw [comp,mul_assoc,he]
  have hu : b*pairReal w b c = (2:ℝ) • comp b c-b := by
    rw [pairReal_formula hw hb hc,mul_add,mul_smul_comm,mul_sub,mul_sub,mul_add,
      ← mul_assoc,hb.proj.sq,← mul_assoc,hb.right,comp]
    module
  rw [pairT,comp,← mul_assoc,← mul_assoc,he,hu,sub_mul,smul_mul_assoc,he,hV]

theorem pairT_kills (hw : Projection w) (hb : Piece b w) (hc : Piece c w)
    (hbf : b*f=0) (ha : ∀ t : ℝ, comp b (F.spectral (comp b c) {t}) = 0)
    (t : ℝ) (hy : pairT w f b c*y = (t:ℂ) • y) : b*y = 0 := by
  have he := congrArg (b*·) hy
  dsimp only at he
  rw [← mul_assoc,pairT_left hw hb hc hbf,sub_mul,smul_mul_assoc,mul_smul_comm,
    Complex.coe_smul] at he
  apply no_eigen F (sa_comp hb.proj hc.proj.sa) ((t+1)/2) (ha _) (by rw [← mul_assoc,hb.proj.sq])
  rw [← mul_assoc,(corner_comp hb.proj c).2,Complex.coe_smul]
  calc
    _ = (1/2:ℝ) • (((2:ℝ) • (comp b c*y)-b*y) + b*y) := by module
    _ = _ := by rw [he]; module

theorem pairT_atomless (hw : Projection w) (hf : Piece f w) (hb : Piece b w) (hc : Piece c w)
    (hbf : b*f=0) (hcf : c*f=0)
    (hmax : ∀ u, Piece u w → b*u=0 → c*u=0 → Piece u f)
    (ha : ∀ t : ℝ, comp b (F.spectral (comp b c) {t}) = 0)
    (ha' : ∀ t : ℝ, comp c (F.spectral (comp c b) {t}) = 0) (t : ℝ) :
    comp (w-f) (F.spectral (pairT w f b c) {t}) = 0 := by
  let z := w-f
  let H := pairT w f b c
  have hz : Piece z w := hf.compl hw
  have hH : InCorner z H := corner_comp hz.proj _
  have hs : star H = H := pairT_sa hw hf b c
  let P := F.spectral H {t}
  let Y := comp z P
  have hY : Piece Y z := spectral_corner_piece F hz.proj hH hs (measurableSet_singleton _)
  have he : H*Y = (t:ℂ) • Y := by
    have hP : P*z=z*P := F.fc_commute hs (hH.2.trans hH.1.symm)
      (validChi _ (measurableSet_singleton t))
    have hv : Y = P*z := by rw [show Y = z*P*z from rfl,← hP,mul_assoc,hz.proj.sq]
    rw [hv,← mul_assoc,show H*P = (t:ℂ) • P from spectral_eigen F hs t,smul_mul_assoc]
  have h₁ := pairT_kills F hw hb hc hbf ha t he
  have h₂ := pairT_kills F (y := Y) hw hc hb hcf ha' t (by rw [← pairT_swap hw hb hc];exact he)
  have h := hmax _ (hY.trans hz) h₁ h₂
  have he' := hY.left
  change (w-f)*Y = Y at he'
  rw [sub_mul,(hY.trans hz).left,h.left,sub_self] at he'
  exact he'.symm

theorem witness_pair_pieces {e : ℝ} (W : CommonPieceWitness F e) (i : Fin 3) :
    Piece (W.q i) W.w := by
  rw [W.w_def]
  apply piece_of_left (W.projq i) ((piece_one W.projE).compl proj_one).proj
  rw [sub_mul,one_mul,W.orth_Eq,sub_zero]

theorem witness_pairT_atomless {e : ℝ} (W : CommonPieceWitness F e)
    (i j : Fin 3) (hij : i ≠ j) (hf : Piece f W.w) (ht : F.tr f = e)
    (hbf : W.q i*f = 0) (hcf : W.q j*f = 0) (t : ℝ) :
    comp (W.w-f) (F.spectral (pairT W.w f (W.q i) (W.q j)) {t}) = 0 := by
  have hw : Projection W.w := W.w_def.symm ▸ ((piece_one W.projE).compl proj_one).proj
  have htw : F.tr W.w = 1-e := by rw [W.w_def,map_sub,F.traceFacts.one,W.trE]
  have he := W.he_pos
  have hu := W.he_le
  norm_num at hu
  have hw' : 0 < F.tr W.w := by linarith
  have hq := witness_pair_pieces F W
  have hh : 0 < 1/2-e := by linarith
  have ha (i j : Fin 3) (hne : i ≠ j) := free_pair_atomless F hw hw' (div_pos hh hw')
    ((div_le_iff₀ hw').mpr (by linarith)) hq
    (fun k => by rw [W.trq,div_mul_cancel₀ _ hw'.ne']) W.free_q hne
  apply pairT_atomless F hw hf (hq i) (hq j) hbf hcf _ (ha i j hij) (ha j i hij.symm)
  obtain ⟨p,hp,htp,_,_,hmax⟩ := W.pair_f i j hij
  have h := F.piece_eq (hmax _ hf hbf hcf) hp.proj (ht.trans htp.symm)
  rwa [h]

end Compression.LowerFive.Ch02_03_04
