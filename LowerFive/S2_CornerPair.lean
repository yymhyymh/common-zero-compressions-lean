import LowerFive.S2_Intersection

/-! Applying the compression equation in a non-unital corner, without
changing the underlying factor or its ambient trace. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b c w x : M} {r σ : ℂ}


variable {ι : Type*} {S : ι → Set M}

theorem free_list (hf : FreeInCorner F w S) (Y : ι → M)
    (hy : ∀ i, Y i ∈ S i ∧ InCorner w (Y i) ∧ F.tau (Y i) = 0)
    (l : List ι) (hn : l ≠ []) (hl : l.Chain' (· ≠ ·)) :
    F.tau (l.map Y).prod = 0 := by
  have hp := List.length_pos_iff.mpr hn
  have he := hf l.length l.get (Y ∘ l.get) hp (by
    intro i hi
    exact List.chain'_iff_get.mp hl i.val (by omega)) (fun i => hy (l.get i))
  rwa [← List.map_ofFn, List.ofFn_get] at he

def alternatingList (i j : ι) : ℕ → List ι
  | 0 => []
  | n+1 => i::j::alternatingList i j n

theorem alternatingList_chain {i j : ι} (hne : i ≠ j) (n : ℕ) :
    (j :: alternatingList i j n).Chain' (· ≠ ·) := by
  induction n with
  | zero => exact List.chain'_singleton _
  | succ n ih => exact List.chain'_cons.mpr ⟨hne.symm,List.chain'_cons.mpr ⟨hne,ih⟩⟩

omit [WStarAlgebra M] in
theorem alternatingList_prod (Y : ι → M) (i j : ι) (n : ℕ) :
    ((alternatingList i j n).map Y).prod = (Y i * Y j)^n := by
  induction n with
  | zero => simp [alternatingList]
  | succ n ih => rw [alternatingList,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,
      ih,pow_succ',mul_assoc]

theorem free_pair_moments (hf : FreeInCorner F w S) (Y : ι → M)
    (hy : ∀ i, Y i ∈ S i ∧ InCorner w (Y i) ∧ F.tau (Y i) = 0) {i j : ι} (hne : i ≠ j) (n : ℕ) :
    F.tau ((Y i * Y j)^(n+1)) = 0 ∧ F.tau (Y j * (Y i * Y j)^n) = 0 := by
  constructor
  · rw [← alternatingList_prod]
    exact free_list F hf Y hy _ (by simp [alternatingList])
      (List.chain'_cons.mpr ⟨hne, alternatingList_chain hne n⟩)
  · have h := free_list F hf Y hy _ (List.cons_ne_nil _ _) (alternatingList_chain hne n)
    rwa [List.map_cons,List.prod_cons,alternatingList_prod] at h

def projectionSpaces (w : M) (q : ι → M) (i : ι) :=
   {y : M | ∃ c₁ c₂ : ℂ, y = c₁ • w + c₂ • q i}

theorem centered_letters {q : ι → M} (hw : Projection w) (hq : ∀ i, Piece (q i) w)
    (ht : ∀ i, (F.tr (q i):ℂ) = r * F.tr w) (i : ι) :
    (q i - r • w) ∈ projectionSpaces w q i ∧ InCorner w (q i - r • w) ∧
      F.tau (q i - r • w) = 0 := by
  refine ⟨⟨-r,1,by module⟩, ⟨?_,?_⟩, ?_⟩
  · rw [mul_sub,(hq i).left,mul_smul_comm,hw.sq]
  · rw [sub_mul,(hq i).right,smul_mul_assoc,hw.sq]
  · rw [map_sub,map_smul,smul_eq_mul,tau_sa F (hq i).proj.sa,tau_sa F hw.sa,ht,sub_self]

omit [WStarAlgebra M] in
theorem compress_letters (hw' : Projection w) (hb : Piece b w) (hc : Piece c w) (r : ℂ) (n : ℕ) :
    let x := (2:ℝ) • c - 1
    let a := x + (1-2*r) • (1:M)
    b * a * ((b - r • 1) * a)^n =
      (2:ℂ)^(n+1) • (b * (c-r • w) * ((b-r • w)*(c-r • w))^n) := by
  let x := (2:ℝ) • c - 1
  let a := x + (1-2*r) • (1:M)
  have hw : w*a = (2:ℂ) • (c-r • w) := by
    unfold a x
    rw [mul_add,mul_sub,mul_smul_comm,mul_smul_comm,hc.left,mul_one,
      ← Complex.coe_smul (2:ℝ),Complex.ofReal_ofNat]
    module
  have he : b * a = (2:ℂ) • (b*(c-r • w)) := by
    rw [← mul_smul_comm,← hw,← mul_assoc,hb.right]
  let D := b-r • (1:M)
  let A := c-r • w
  let B := b-r • w
  have aux (u : M) (hu : u*w = u) (k : ℕ) :
      u * (D*a)^k = (2:ℂ)^k • (u*(B*A)^k) := by
    induction k generalizing u with
    | zero => simp
    | succ k ih =>
      have huv : u * D = u * B := by
        unfold D B
        rw [mul_sub,mul_sub,mul_smul_comm,mul_smul_comm,hu,mul_one]
      have hub : u*B*w = u*B := by
        unfold B
        rw [mul_sub,mul_smul_comm,sub_mul,mul_assoc,hb.right,hu,smul_mul_assoc,hu]
      have hua : u * (D*a) = (2:ℂ) • (u * (B*A)) := by
        rw [← mul_assoc,huv,← mul_assoc,← mul_smul_comm,← hw,← mul_assoc,hub]
      have hA : A*w = A := by
        unfold A
        rw [sub_mul,hc.right,smul_mul_assoc,hw'.sq]
      rw [pow_succ',pow_succ' (B*A),← mul_assoc,hua,smul_mul_assoc,
        ih (u*(B*A)) (by rw [mul_assoc,mul_assoc,hA]),smul_smul,pow_succ',mul_assoc,mul_assoc]
  change b*a*(D*a)^n = (2:ℂ)^(n+1) • (b*A*(B*A)^n)
  rw [he,smul_mul_assoc,aux _ (by rw [mul_sub,mul_smul_comm,hb.right,sub_mul,mul_assoc,
    hc.right,smul_mul_assoc,hb.right]),smul_smul,pow_succ']

theorem cornerWords_free {q : ι → M} (hw : Projection w) (hq : ∀ i, Piece (q i) w)
    (ht : ∀ i, (F.tr (q i):ℂ) = r * F.tr w)
    (hf : FreeInCorner F w (projectionSpaces w q)) {i j : ι} (hne : i ≠ j) :
    CornerWords F (q i) ((2:ℝ) • q j - 1) r (1-2*r) := by
  intro n
  have he := free_pair_moments F hf _ (centered_letters F hw hq ht) hne n
  let A := q j - r • w
  let B := q i - r • w
  have hh : F.tau ((B*A)^(n+1)) = 0 := he.1
  have hA : w*A = A := (centered_letters F hw hq ht j).2.1.1
  rw [pow_succ'] at hh
  have he' : B*A = q i * A - r • A := by
    unfold B
    rw [sub_mul,smul_mul_assoc,hA]
  have hk : B*A*(B*A)^n = (q i*A-r • A)*(B*A)^n := congrArg (· * (B*A)^n) he'
  rw [hk,sub_mul,smul_mul_assoc,map_sub,map_smul,he.2,smul_zero,sub_zero] at hh
  rw [compress_letters hw (hq i) (hq j) r n,map_smul,hh,smul_zero]

theorem free_pair_atomless {q : ι → M} {p : ℝ} (hw : Projection w) (hw' : 0 < F.tr w)
    (hp : 0 < p) (hp' : p ≤ 1/2) (hq : ∀ i, Piece (q i) w)
    (ht : ∀ i, F.tr (q i) = p * F.tr w)
    (hf : FreeInCorner F w (projectionSpaces w q)) {i j : ι} (hne : i ≠ j) :
    ∀ t : ℝ, comp (q i) (F.spectral (comp (q i) (q j)) {t}) = 0 := by
  have hb := (hq i).proj
  have hc := (hq j).proj
  apply projection_compression_atomless F hb hc
  let x := (2:ℝ) • q j - 1
  have hs : star x = x := by simp [x,hc.sa]
  have hx : x*x=1 := by
    unfold x
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hc.sq,mul_one,one_mul]
    module
  have hr : (↑(F.tr w):ℂ)⁻¹ * F.tau (q i) = (p:ℂ) := by
    rw [tau_sa F hb.sa,ht,Complex.ofReal_mul,mul_comm (p:ℂ),
      inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hw'.ne')]
  have h := cornerWords_free F (r := p) hw hq (fun k => by rw [ht,Complex.ofReal_mul]) hf hne
  intro t
  have hP := (spectral_corner_piece F hb (corner_comp hb x) (sa_comp hb hs)
    (measurableSet_singleton t)).proj
  apply F.proj_zero hP
  suffices he : F.tr (comp (q i) (F.spectral (comp (q i) x) {t})) / F.tr w = 0 from
    (div_eq_zero_iff.mp he).resolve_right hw'.ne'
  apply residue_eq_zero (div_nonneg (F.traceFacts.nonneg hP) hw'.le)
    (show 0 ≤ 1-2*p by linarith) (show 2*p ≤ 1-(1-2*p) by linarith)
    (fun z => (↑(F.tr w):ℂ)⁻¹ * cornerC F (q i) (comp (q i) x) z)
  · intro z hz
    push_cast
    exact scaled_quadratic F hb hs hx _ hr (Complex.ofReal_ne_zero.mpr hp.ne') h hz
  · rw [Complex.ofReal_div, ← tau_sa F hP.sa,div_eq_mul_inv]
    rw [mul_comm]
    apply ((corner_residue F hb (corner_comp hb x) (sa_comp hb hs) t).const_mul
      (↑(F.tr w):ℂ)⁻¹).congr'
    exact Eventually.of_forall fun ε => mul_left_comm _ _ _

theorem common_zero (hw : Projection w) (hb : Piece b w) (hc : Piece c w)
    (h : DisjointRange b c) :
    ∃ f : M, Piece f w ∧ F.tr f = F.tr w - F.tr b - F.tr c ∧ b*f = 0 ∧ c*f = 0 ∧
      ∀ u : M, Piece u w → b*u = 0 → c*u = 0 → Piece u f := by
  let d := w-b
  have hd : Piece d w := hb.compl hw
  let l := F.ls (d*c)
  have hl : Piece l d := ls_piece F hd.proj c
  have hf := hl.compl hd.proj
  have bd : b*d = 0 := by rw [show d = w-b from rfl,mul_sub,hb.right,hb.proj.sq,sub_self]
  refine ⟨d-l,hf.trans hd,?_,?_,?_,?_⟩
  · have hk : F.tr l = F.tr c := by
      change F.rk ((w-b)*c) = _
      rw [show (w-b)*c = (1-b)*c by rw [sub_mul,sub_mul,hc.left,one_mul]]
      exact disjoint_complement_rank F hc.proj h.symm
    rw [map_sub,show d = w-b from rfl,map_sub,hk]
  · rw [← hf.left,← mul_assoc,bd,zero_mul]
  · apply rev_prod hf.proj hc.proj
    have he : l * (d*c) = d*c := (F.ls_spec _).fix
    rw [← mul_assoc,hl.right] at he
    rw [sub_mul, he, sub_self]
  · intro u hu hbu hcu
    have hdu : d*u = u := by rw [show d = w-b from rfl,sub_mul,hu.left,hbu,sub_zero]
    have hud := (piece_of_left hu.proj hd.proj hdu).right
    have hul := ls_annihilate F hu.proj (x := d*c)
      (by rw [← mul_assoc,hud,rev_prod hc.proj hu.proj hcu])
    exact piece_of_left hu.proj hf.proj (by
      rw [sub_mul,hdu,rev_prod hu.proj hl.proj hul,sub_zero])

theorem pair_f {q : Fin 3 → M} {e : ℝ} (hw : Projection w) (htw : F.tr w = 1-e)
    (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)
    (hq : ∀ i, Piece (q i) w) (ht : ∀ i, F.tr (q i) = 1/2-e)
    (hf : FreeInCorner F w (projectionSpaces w q)) (i j : Fin 3) (hne : i ≠ j) :
    ∃ f : M, Piece f w ∧ F.tr f = e ∧ q i*f = 0 ∧ q j*f = 0 ∧
      ∀ u : M, Piece u w → q i*u = 0 → q j*u = 0 → Piece u f := by
  norm_num at hu
  have hw' : 0 < F.tr w := by linarith
  have hh : 0 < 1/2-e := by linarith
  have ha := free_pair_atomless F hw hw' (div_pos hh hw')
    ((div_le_iff₀ hw').mpr (by linarith)) hq
    (fun k => by rw [ht,div_mul_cancel₀ _ hw'.ne']) hf hne
  have hd := (compression_disjoint F (hq i).proj (hq j).proj ha).1
  obtain ⟨u,huw,hut,h₁,h₂,hmax⟩ := common_zero F hw (hq i) (hq j) hd
  exact ⟨u,huw,by rw [hut,htw,ht,ht]; ring,h₁,h₂,hmax⟩

end Compression.LowerFive.Ch02_03_04
