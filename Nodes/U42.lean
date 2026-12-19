import Approved
import Nodes.U41
import Nodes.U43
import Mathlib.Analysis.CStarAlgebra.CStarMatrix

/-! U42 · 两个不交换偏差与自由格，§12.4–12.6。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U42
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open U43 U41 U07
open scoped Matrix
universe u
variable {M : Type u} [CStarAlgebra M] {p q e x y v : M} {a b ζ Δ l r ε : ℝ}

section Utils
variable {ι : Type} [Fintype ι] {P : ι → M} {f : ι → ℝ}

def step (P : ι → M) (f : ι → ℝ) := ∑ i, f i • P i

structure Partition (p : M) (P : ι → M) : Prop where
  orth : Library.OrthogonalFamily P
  total : ∑ i, P i = p

theorem Partition.sub (h : Partition p P) (i) : Piece (P i) p := by
  classical
  refine ⟨h.orth.proj i, ?_, ?_⟩
  swap
  · rw [← h.total, Finset.sum_mul, Fintype.sum_eq_single i, (h.orth.proj i).sq]
    exact fun j hj => h.orth.sep j i hj
  · rw [← h.total, Finset.mul_sum, Fintype.sum_eq_single i, (h.orth.proj i).sq]
    exact fun j hj => h.orth.sep i j hj.symm

theorem Partition.mem (h : Partition p P) (f : ι → ℝ) : InCorner p (step P f) := by
  constructor
  · simp only [step, Finset.mul_sum, mul_smul_comm, fun i => (h.sub i).left]
  · simp only [step, Finset.sum_mul, smul_mul_assoc, fun i => (h.sub i).right]

theorem Partition.sa (h : Partition p P) (f : ι → ℝ) : star (step P f) = step P f := by
  simp [step, star_sum, star_smul, fun i => (h.orth.proj i).sa]

theorem Partition.const (h : Partition p P) (c : ℝ) : step P (fun _ => c) = c • p := by
  rw [step, ← Finset.smul_sum, h.total]

theorem Partition.mul (h : Partition p P) (f g : ι → ℝ) :
    step P f * step P g = step P (fun i => f i * g i) := by
  classical
  rw [step, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [step, Finset.mul_sum, Fintype.sum_eq_single i, smul_mul_assoc, mul_smul_comm,
    (h.orth.proj i).sq, mul_smul]
  intro j hj
  rw [smul_mul_assoc, mul_smul_comm, h.orth.sep i j hj.symm, smul_zero, smul_zero]

theorem step_sub (P : ι → M) (f g : ι → ℝ) :
    step P f - step P g = step P (fun i => f i - g i) := by
  simp only [step, sub_smul, Finset.sum_sub_distrib]

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

theorem Partition.interval (h : Partition p P) (hf : ∀ i, f i ∈ Set.Icc a b) :
    InInterval p (step P f) a b := by
  have pos (i) : 0 ≤ P i := by
    simpa only [(h.orth.proj i).sa, (h.orth.proj i).sq] using star_mul_self_nonneg (P i)
  rw [inInterval_iff, ← h.const a, ← h.const b]
  exact ⟨Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (hf i).1 (pos i),
    Finset.sum_le_sum fun i _ => smul_le_smul_of_nonneg_right (hf i).2 (pos i)⟩

theorem Partition.bound (h : Partition p P) (hp : Projection p) (ha : 0 ≤ a)
    (hf : ∀ i, |f i| ≤ a) : ‖step P f‖ ≤ 2*a := by
  rw [two_mul, ← sub_neg_eq_add]
  exact (h.interval fun i => abs_le.mp (hf i)).norm_le hp (h.sa f) (neg_nonpos.mpr ha) ha

end Utils

section Spectral
variable [WStarAlgebra M] (F : II1 M)
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {u : M}

/- U04 的半直线估计为私有声明，在这里用相同的 Borel 演算论证。 -/
omit [WStarAlgebra M] in
private theorem validChi (u : M) {S : Set ℝ} (h : MeasurableSet S) :
    ValidBorel u (chi S) := by
  classical
  refine ⟨Measurable.ite h measurable_const measurable_const, 1, fun t _ => ?_⟩
  simp only [chi]
  split <;> simp

omit [WStarAlgebra M] in
private theorem validProd {f g : ℝ → ℂ} (hf : ValidBorel u f) (hg : ValidBorel u g) :
    ValidBorel u (fun t => f t * g t) := by
  obtain ⟨mf,a,ha⟩ := hf
  obtain ⟨mg,b,hb⟩ := hg
  refine ⟨mf.mul mg,a*b, fun t ht => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha t ht) (hb t ht) (norm_nonneg _) ((norm_nonneg _).trans (ha t ht))

private theorem fcLe (F : II1 M) (hu : star u = u) {f g : ℝ → ℂ}
    (hf : ValidBorel u f) (hg : ValidBorel u g)
    (h : ∀ t, (f t).im = (g t).im ∧ (f t).re ≤ (g t).re) :
    F.borel.val u f ≤ F.borel.val u g := by
  have hm : ValidBorel u (fun _ => (-1:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  have hn := validProd hm hf
  have hd : ValidBorel u (fun t => g t + -1 * f t) := by
    obtain ⟨a,ha⟩ := hn.2
    obtain ⟨b,hb⟩ := hg.2
    exact ⟨hg.1.add hn.1,b+a,fun t ht => (norm_add_le _ _).trans (add_le_add (hb t ht) (ha t ht))⟩
  have pos := F.borel.pos hu hd (by
    intro t _
    simp only [neg_one_mul,← sub_eq_add_neg,Complex.sub_im,Complex.sub_re]
    exact ⟨sub_eq_zero.mpr (h t).1.symm,sub_nonneg.mpr (h t).2⟩)
  rw [F.borel.sum hu hg hn,F.borel.prod hu hm hf,F.borel.scalar hu] at pos
  obtain ⟨b,hb⟩ := pos
  apply sub_nonneg.mp
  simpa only [neg_one_smul,neg_mul,one_mul,← sub_eq_add_neg] using
    (show 0 ≤ F.borel.val u g + (-1:ℂ) • (1:M) * F.borel.val u f by
      rw [hb]; exact star_mul_self_nonneg _)

/-- Spectral half-lines give opposite bounds after compression. -/
private theorem halfLines (F : II1 M) (hu : star u = u) (t : ℝ) :
    let r := F.spectral u (Set.Ioi t)
    let l := F.spectral u (Set.Iic t)
    r + l = 1 ∧ (∀ q, Piece q r → t • q ≤ q*u*q) ∧ (∀ q, Piece q l → q*u*q ≤ t • q) := by
  have hi := validChi u (show MeasurableSet (Set.Ioi t) from measurableSet_Ioi)
  have hj := validChi u (show MeasurableSet (Set.Iic t) from measurableSet_Iic)
  have hc : ValidBorel u (fun _ => (t:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  have hx : ValidBorel u (fun y => (y:ℂ)) :=
    ⟨Complex.measurable_ofReal,‖u‖,fun y hy => by simpa using hy⟩
  refine ⟨?_,?_,?_⟩
  · have eq : (fun y => chi (Set.Ioi t) y + chi (Set.Iic t) y) = fun _ => (1:ℂ) := by
      ext1 y
      by_cases h : t < y
      · simp [chi,h,not_le.mpr h]
      · simp [chi,h,le_of_not_gt h]
    rw [II1.spectral,II1.spectral,II1.fc,II1.fc,← F.borel.sum hu hi hj,eq,F.borel.scalar hu,one_smul]
  · intro q hq
    have h := fcLe F hu (validProd hc hi) (validProd hx hi) (by
      intro y
      by_cases h : t < y
      · simp [chi,h,h.le]
      · simp [chi,h])
    rw [F.borel.prod hu hc hi,F.borel.prod hu hx hi,F.borel.scalar hu,F.borel.coord hu,
      Complex.coe_smul,smul_mul_assoc,one_mul] at h
    have he : F.borel.val u (chi (Set.Ioi t)) * q = q := hq.left
    simpa only [hq.proj.sa,mul_smul_comm,smul_mul_assoc,mul_assoc,he,hq.proj.sq] using
      conjugate_le_conjugate h q
  · intro q hq
    have h := fcLe F hu (validProd hx hj) (validProd hc hj) (by
      intro y
      by_cases h : y ≤ t <;> simp [chi,h])
    rw [F.borel.prod hu hx hj,F.borel.prod hu hc hj,F.borel.scalar hu,F.borel.coord hu,
      Complex.coe_smul,smul_mul_assoc,one_mul] at h
    have he : F.borel.val u (chi (Set.Iic t)) * q = q := hq.left
    simpa only [hq.proj.sa,mul_smul_comm,smul_mul_assoc,mul_assoc,he,hq.proj.sq] using
      conjugate_le_conjugate h q

end Spectral

variable {n : ℕ}

private theorem prepend {P : Fin n → M} (hq : Piece q p) (h : Partition (p-q) P) :
    Partition p (Fin.cons q P : Fin (n+1) → M) := by
  have z (i) : q * P i = 0 := by
    rw [← (h.sub i).left, ← mul_assoc, mul_sub, hq.right, hq.proj.sq, sub_self, zero_mul]
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hq.proj
    | succ j => simpa using h.orth.proj j
  · intro i j
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [Fin.cons_zero,
      Fin.cons_succ, Fin.succ_inj] <;> intro hij
    · exact (hij rfl).elim
    · exact z _
    · simpa only [star_mul, hq.proj.sa, fun i => (h.orth.proj i).sa, star_zero] using
        congrArg star (z ‹Fin n›)
    · exact h.orth.sep _ _ (fun e => hij (congrArg Fin.succ e))
  · simp [Fin.sum_univ_succ, h.total]

section Approx
variable [WStarAlgebra M] (F : II1 M)
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

omit [WStarAlgebra M] in
private theorem meet {a b : M} (ha : Projection a) (hb : Projection b)
    (h : a*b = b*a) : Piece (a*b) a ∧ Piece (a*b) b := by
  have l : a*(a*b) = a*b := by rw [← mul_assoc, ha.sq]
  have r : (a*b)*b = a*b := by rw [mul_assoc, hb.sq]
  have l' : b*(a*b) = a*b := by rw [← mul_assoc, ← h, r]
  have r' : (a*b)*a = a*b := by rw [mul_assoc, ← h, l]
  have pr : Projection (a*b) :=
    ⟨by rw [← mul_assoc, r', r], by rw [star_mul,ha.sa,hb.sa,h]⟩
  exact ⟨⟨pr,r',l⟩,⟨pr,r,l'⟩⟩

include F in
/-- 逐次用 (-∞, t] 截取剩余谱片，分点归左片。只保留非零项。 -/
private theorem windows (hx : star x = x) (n : ℕ)
    (hp : Projection p) (hc : p*x = x*p) (hi : InInterval p (comp p x) a b)
    (hw : b-a ≤ (n+1:ℝ)*ζ) :
    ∃ (k : ℕ) (P : Fin k → M), Partition p P ∧ ∀ i,
      P i ≠ 0 ∧ P i*x = x*P i ∧ ∃ s t, t-s ≤ ζ ∧ InInterval (P i) (comp (P i) x) s t := by
  induction n generalizing p a with
  | zero =>
    by_cases he : p = 0
    · subst p
      exact ⟨0, fun _ => 0, ⟨⟨fun i => i.elim0,fun i => i.elim0⟩,by simp⟩,fun i => i.elim0⟩
    exact ⟨1,fun _ => p,⟨⟨fun _ => hp,fun i j h => (h (Subsingleton.elim i j)).elim⟩,
      Fin.sum_univ_one _⟩,fun _ => ⟨he,hc,a,b,by simpa using hw,hi⟩⟩
  | succ n ih =>
    let t := a + ζ
    let L := F.spectral x (Set.Iic t)
    let R := F.spectral x (Set.Ioi t)
    let Q := p * L
    obtain ⟨sum, high, low⟩ := halfLines F hx t
    have mL := meet hp (F.spectral_proj hx (S := Set.Iic t) measurableSet_Iic)
      (F.fc_commute hx hc.symm (validChi x measurableSet_Iic)).symm
    have mR := meet hp (F.spectral_proj hx (S := Set.Ioi t) measurableSet_Ioi)
      (F.fc_commute hx hc.symm (validChi x measurableSet_Ioi)).symm
    have eq : p - Q = p * R := by
      apply sub_eq_iff_eq_add.mpr
      change p = p * R + p * L
      rw [← mul_add, show R + L = 1 from sum, mul_one]
    have cL : L*x = x*L := F.fc_commute hx rfl (validChi x measurableSet_Iic)
    have cQ : Q*x = x*Q := by unfold Q; rw [mul_assoc, cL, ← mul_assoc, hc, mul_assoc]
    have restrict {y : M} (hy : Piece y p) : InInterval y (comp y x) a b := by
      have H := hi.compress hy
      rwa [comp,comp,← mul_assoc,← mul_assoc,hy.right,mul_assoc,hy.left] at H
    have rest := mL.1.compl hp
    have hi' : InInterval (p-Q) (comp (p-Q) x) t b :=
      inInterval_iff.mpr ⟨high _ (eq.symm ▸ mR.2), (inInterval_iff.mp (restrict rest)).2⟩
    obtain ⟨k,P,hP,H⟩ := ih rest.proj (by rw [sub_mul,mul_sub,hc,cQ]) hi'
      (by dsimp [t]; push_cast at hw; linarith)
    by_cases h0 : Q = 0
    · exact ⟨k,P,by simpa only [show p*L = 0 from h0,sub_zero] using
        (show Partition (p-p*L) P from hP),H⟩
    refine ⟨k+1,_,prepend mL.1 hP,?_⟩
    intro i
    cases i using Fin.cases with
    | zero =>
      exact ⟨h0,cQ,a,t,by dsimp [t]; linarith,inInterval_iff.mpr
        ⟨(inInterval_iff.mp (restrict mL.1)).1,low _ mL.2⟩⟩
    | succ j => simpa using H j

private theorem avg {s t : ℝ} (hq : 0 < F.tr q) (hi : InInterval q y s t) :
    F.tr y / F.tr q ∈ Set.Icc s t := by
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := hi
  have ha := F.positive u
  have hb := F.positive v
  change 0 ≤ F.tr (star u * u) at ha
  change 0 ≤ F.tr (star v * v) at hb
  rw [← hu,map_sub,map_smul,smul_eq_mul] at ha
  rw [← hv,map_sub,map_smul,smul_eq_mul] at hb
  exact ⟨(le_div_iff₀ hq).mpr (sub_nonneg.mp ha),(div_le_iff₀ hq).mpr (sub_nonneg.mp hb)⟩


/-- 保迹的谱阶梯。各片与原算子交换，系数取压缩的迹均值。 -/
theorem finite_step (hp : Projection p) (hc : InCorner p x) (hx : star x = x)
    (hi : InInterval p x a b) (hz : 0 < ζ) :
    ∃ (n : ℕ) (P : Fin n → M) (f : Fin n → ℝ), Partition p P ∧
      (∀ i, P i ≠ 0 ∧ P i*x = x*P i ∧ f i = F.tr (P i*x) / F.tr (P i) ∧
        f i ∈ Set.Icc a b) ∧
      InCorner p (step P f) ∧ star (step P f) = step P f ∧ F.tr (step P f) = F.tr x ∧
      ‖x - step P f‖ < ζ ∧ InInterval p (step P f) a b := by
  let d := ζ/4
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨n,hn⟩ := exists_nat_gt ((b-a)/d)
  obtain ⟨k,P,hP,H⟩ := windows F hx n hp (hc.1.trans hc.2.symm)
    (show InInterval p (comp p x) a b by rwa [comp,hc.1,hc.2])
    (show b-a ≤ (n+1:ℝ)*d by linarith [(div_lt_iff₀ hd).mp hn])
  let f := fun i => F.tr (P i*x) / F.tr (P i)
  have pos i := F.proj_pos (hP.orth.proj i) (H i).1
  have eq i : comp (P i) x = P i*x := by
    rw [comp,mul_assoc,← (H i).2.1,← mul_assoc,(hP.orth.proj i).sq]
  have range i : f i ∈ Set.Icc a b :=
    avg F (pos i) (by rw [← eq]; exact hi.compress (hP.sub i))
  have err i : InInterval (P i) (P i*x - f i • P i) (-d) d := by
    obtain ⟨s,t,w,h⟩ := (H i).2.2
    rw [eq] at h
    obtain ⟨hs,ht⟩ := inInterval_iff.mp h
    have hf : f i ∈ Set.Icc s t := avg F (pos i) h
    have nn : 0 ≤ P i := by
      simpa only [(hP.orth.proj i).sa,(hP.orth.proj i).sq] using star_mul_self_nonneg (P i)
    rw [inInterval_iff, le_sub_iff_add_le, sub_le_iff_le_add, ← add_smul, ← add_smul]
    exact ⟨(smul_le_smul_of_nonneg_right (by linarith [hf.2] : -d+f i ≤ s) nn).trans hs,
      ht.trans (smul_le_smul_of_nonneg_right (by linarith [hf.1] : t ≤ d+f i) nn)⟩
  have sum : ∑ i, P i*x = x := by rw [← Finset.sum_mul,hP.total,hc.1]
  refine ⟨k,P,f,hP,fun i => ⟨(H i).1,(H i).2.1,rfl,range i⟩,hP.mem f,hP.sa f,
    ?_,?_,hP.interval range⟩
  · rw [step,map_sum]
    simp only [map_smul,smul_eq_mul,f,fun i => div_mul_cancel₀ (F.tr (P i*x)) (pos i).ne',
      ← map_sum,sum]
  · have he : InInterval p (x - step P f) (-d) d := by
      have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ => (inInterval_iff.mp (err i)).1
      have hh' := Finset.sum_le_sum (s := Finset.univ) fun i _ => (inInterval_iff.mp (err i)).2
      simp only [← Finset.smul_sum,hP.total,Finset.sum_sub_distrib,sum] at hh hh'
      exact inInterval_iff.mpr ⟨hh,hh'⟩
    exact (he.norm_le hp (by rw [star_sub,hx,hP.sa]) (neg_nonpos.mpr hd.le) hd.le).trans_lt
      (by unfold d; linarith)

end Approx


section Merge
open scoped Classical
variable {m k : ℕ} {P : Fin n → M} {Q : Fin m → M}

def supp (P : Fin n → M) := Finset.univ.filter fun i => P i ≠ 0

theorem active {i : Fin n} : i ∈ supp P ↔ P i ≠ 0 := by simp [supp]

private theorem live (hp : Partition p P) (h : p ≠ 0) : (supp P).Nonempty := by
  by_contra! hh
  exact h (hp.total.symm.trans (Finset.sum_eq_zero fun i _ =>
    by_contra fun hi => hh ⟨i,active.mpr hi⟩))

private theorem trim (hp : Partition p P) (f : Fin n → ℝ) (i : Fin n)
    (hi : i ∈ supp P) (hq : Piece q (P i)) :
    ∃ A : Fin n → M, Partition (p-q) A ∧ step P f = f i • q + step A f ∧
      supp A ⊆ supp P ∧ (q = P i → (supp A).card < (supp P).card) := by
  let A := fun j => P j - if j = i then q else 0
  have sub (j) : Piece (A j) (P j) := by
    by_cases h : j = i
    · subst j; simpa [A] using hq.compl (hp.orth.proj i)
    · simp only [A,if_neg h,sub_zero]
      exact ⟨hp.orth.proj j,(hp.orth.proj j).sq,(hp.orth.proj j).sq⟩
  have hs : supp A ⊆ supp P := by
    intro j hj
    apply active.mpr
    intro z
    exact active.mp hj ((sub j).right.symm.trans (by rw [z,mul_zero]))
  refine ⟨A,⟨⟨fun j => (sub j).proj,?_⟩,?_⟩,?_,hs,?_⟩
  · intro j k h
    rw [← (sub j).right, ← (sub k).left, mul_assoc, ← mul_assoc (P j), hp.orth.sep j k h,
      zero_mul,mul_zero]
  · simp [A, Finset.sum_sub_distrib, hp.total]
  · have eq (j) : f j • A j = f j • P j - if j=i then f j • q else 0 := by
      unfold A; split <;> simp [smul_sub]
    simp [step,eq,Finset.sum_sub_distrib]
  · intro h
    exact Finset.card_lt_card ⟨hs,fun inc => active.mp (inc hi) (by simp [A,h])⟩

private theorem transport_add {s t w z : M} {c : ℝ} {f : Fin k → ℝ} {R : Fin k → M}
    (hs : Piece s p) (ht : Piece t e) (hv : EquivBy s t v)
    (hw : EquivBy (p-s) (e-t) w) (hx : InCorner (p-s) x)
    (hz : z = c • s + x) (hy : w*x*star w = step R f) :
    EquivBy p e (v+w) ∧ (v+w)*z*star (v+w) =
      step (Fin.cons t R : Fin (k+1) → M) (Fin.cons c f) := by
  have a : v*p = v := by rw [← hv.onSrc, mul_assoc,hs.right]
  have b : e*v = v := by rw [← hv.onDst, ← mul_assoc,ht.left]
  have d : w*s = 0 := by rw [← hw.onSrc,mul_assoc,sub_mul,hs.left,hs.proj.sq,sub_self,mul_zero]
  have g : t*w = 0 := by rw [← hw.onDst,← mul_assoc,mul_sub,ht.right,ht.proj.sq,sub_self,zero_mul]
  have vs : s*star v = star v := by simpa [star_mul,hs.proj.sa] using congrArg star hv.onSrc
  have vt : star v*t = star v := by simpa [star_mul,ht.proj.sa] using congrArg star hv.onDst
  have h₁ : star v*w = 0 := by rw [← vt,mul_assoc,g,mul_zero]
  have h₂ : w*star v = 0 := by rw [← vs,← mul_assoc,d,zero_mul]
  have h₃ : star w*v = 0 := by simpa [star_mul] using congrArg star h₁
  have h₄ : v*star w = 0 := by simpa [star_mul] using congrArg star h₂

  have h₆ : v*x = 0 := by rw [← hx.1,← mul_assoc,mul_sub,a,hv.onSrc,sub_self,zero_mul]
  have h₇ : x*star v = 0 := by
    have u : p*star v = star v := by rw [← vs,← mul_assoc,hs.left]
    rw [← hx.2,mul_assoc,sub_mul,u,vs,sub_self,mul_zero]
  have wp := hw.onSrc
  have ew := hw.onDst
  rw [mul_sub,d,sub_zero] at wp
  rw [sub_mul,g,sub_zero] at ew
  refine ⟨⟨?_,?_,by rw [add_mul,a,wp],by rw [mul_add,b,ew]⟩,?_⟩
  · simp only [star_add,add_mul,mul_add,h₁,h₃,hv.initial,hw.initial,add_zero,zero_add,
      add_sub_cancel]
  · simp only [star_add,add_mul,mul_add,h₂,h₄,hv.final,hw.final,add_zero,zero_add,
      add_sub_cancel]
  · have h₈ : w*x*star v = 0 := by rw [mul_assoc,h₇,mul_zero]
    simp only [hz,star_add,add_mul,mul_add,mul_smul_comm,smul_mul_assoc,hv.onSrc,d,
      smul_zero,h₆,add_zero,zero_add,hv.final,h₄,h₈,hy]
    simp [step,Fin.sum_univ_succ]

private theorem cons_mono {f : Fin k → ℝ} (h : Monotone f) (ha : ∀ i, a ≤ f i) :
    Monotone (Fin.cons a f : Fin (k+1) → ℝ) := by
  intro i j ij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact le_rfl
  · simpa using ha _
  · exact (not_lt.mpr ij (Fin.succ_pos _)).elim
  · simpa using h (Fin.succ_le_succ_iff.mp ij)

private theorem cons_anti {f : Fin k → ℝ} (h : Antitone f) (ha : ∀ i, f i ≤ a) :
    Antitone (Fin.cons a f : Fin (k+1) → ℝ) := by
  intro i j ij
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact le_rfl
  · simpa using ha _
  · exact (not_lt.mpr ij (Fin.succ_pos _)).elim
  · simpa using h (Fin.succ_le_succ_iff.mp ij)


/-- 合并累积质量分点。每次耗尽至少一张表的当前片，递归只在剩余角中进行。 -/
theorem merge [WStarAlgebra M] (F : II1 M) (f : Fin n → ℝ) (g : Fin m → ℝ)
    (hp : Projection p) (hq : Projection q) (he : Projection e)
    (hP : Partition p P) (hQ : Partition q Q) (tp : F.tr p = F.tr e) (tq : F.tr q = F.tr e) :
    ∃ (k : ℕ) (R : Fin k → M) (u w : Fin k → ℝ) (V W : M), Partition e R ∧
      Monotone u ∧ Antitone w ∧
      (∀ j, ∃ i ∈ supp P, u j = f i) ∧ (∀ j, ∃ i ∈ supp Q, w j = g i) ∧
      (EquivBy p e V ∧ V * step P f * star V = step R u) ∧
      (EquivBy q e W ∧ W * step Q g * star W = step R w) := by
  induction hN : (supp P).card + (supp Q).card using Nat.strong_induction_on
      generalizing p q e P Q with
  | h N ih =>
    by_cases z : e = 0
    · subst e
      have zp := F.proj_zero hp (tp.trans (map_zero _))
      have zq := F.proj_zero hq (tq.trans (map_zero _))
      subst p q
      have h0 : EquivBy (0:M) 0 0 := ⟨mul_zero _,zero_mul _,zero_mul _,zero_mul _⟩
      refine ⟨0,fun _ => 0, fun _ => 0, fun _ => 0,0,0,
        ⟨⟨fun i => i.elim0,fun i => i.elim0⟩,by simp⟩,fun i => i.elim0,
        fun i => i.elim0,fun i => i.elim0,fun i => i.elim0,
        ⟨h0,by simp [step]⟩,h0,by simp [step]⟩
    obtain ⟨i,hi,lo⟩ := Finset.exists_min_image _ f (live hP (fun h =>
      z (F.proj_zero he (by rw [← tp,h,map_zero]))))
    obtain ⟨j,hj,up⟩ := Finset.exists_max_image _ g (live hQ (fun h =>
      z (F.proj_zero he (by rw [← tq,h,map_zero]))))
    let t := min (F.tr (P i)) (F.tr (Q j))
    have ht := le_min (F.traceFacts.nonneg (hP.orth.proj i)) (F.traceFacts.nonneg (hQ.orth.proj j))
    obtain ⟨a,ha,ta⟩ := F.cuts (hP.orth.proj i) t ht (min_le_left _ _)
    obtain ⟨b,hb,tb⟩ := F.cuts (hQ.orth.proj j) t ht (min_le_right _ _)
    have ap := ha.trans (hP.sub i)
    have bq := hb.trans (hQ.sub j)
    obtain ⟨c,hc,tc⟩ := F.cuts he t ht (ta.symm.trans_le ((F.piece_trace ap hp).trans_eq tp))
    obtain ⟨A,hA,ea,sa,da⟩ := trim hP f i hi ha
    obtain ⟨B,hB,eb,sb,db⟩ := trim hQ g j hj hb
    have lt : (supp A).card + (supp B).card < N := by
      rw [← ‹(supp P).card + (supp Q).card = N›]
      rcases le_total (F.tr (P i)) (F.tr (Q j)) with h|h
      · exact Nat.add_lt_add_of_lt_of_le (da (F.piece_eq ha (hP.orth.proj i)
          (ta.trans (min_eq_left h)))) (Finset.card_le_card sb)
      · exact Nat.add_lt_add_of_le_of_lt (Finset.card_le_card sa)
          (db (F.piece_eq hb (hQ.orth.proj j) (tb.trans (min_eq_right h))))
    obtain ⟨k,R,u,w,V,W,hR,mu,mw,hu,hw,v₁,v₂⟩ :=
      ih _ lt (ap.compl hp).proj (bq.compl hq).proj (hc.compl he).proj hA hB
        (by rw [map_sub,map_sub,ta,tc,tp]) (by rw [map_sub,map_sub,tb,tc,tq]) rfl
    obtain ⟨v,hv⟩ := F.equivOfTrace ha.proj hc.proj (ta.trans tc.symm)
    obtain ⟨w',hw'⟩ := F.equivOfTrace hb.proj hc.proj (tb.trans tc.symm)
    refine ⟨k+1,_,_,_,_,_,prepend hc hR,cons_mono mu (a := f i) ?_,cons_anti mw (a := g j) ?_,
      ?_,?_,transport_add ap hc hv v₁.1 (hA.mem f) ea v₁.2,
      transport_add bq hc hw' v₂.1 (hB.mem g) eb v₂.2⟩
    · intro l
      obtain ⟨a,h,rfl'⟩ := hu l
      exact (lo a (sa h)).trans_eq rfl'.symm
    · intro l
      obtain ⟨b,h,rfl'⟩ := hw l
      exact rfl'.trans_le (up b (sb h))
    · intro l
      cases l using Fin.cases with
      | zero => exact ⟨i,hi,rfl⟩
      | succ l =>
        obtain ⟨a,h,H⟩ := hu l
        exact ⟨a,sa h,by simpa using H⟩
    · intro l
      cases l using Fin.cases with
      | zero => exact ⟨j,hj,rfl⟩
      | succ l =>
        obtain ⟨b,h,H⟩ := hw l
        exact ⟨b,sb h,by simpa using H⟩

end Merge


section Copies

def copy (v x : M) := v*x*star v

private theorem contraction (hp : Projection p) (h : star v*v = p) : ‖v‖ ≤ 1 := by
  have a := CStarRing.norm_star_mul_self (x := v)
  rw [h] at a
  nlinarith [norm_projection_le_one hp]

private theorem move_bound (hp : Projection p) (h : EquivBy p e v) (x : M) :
    ‖copy v x‖ ≤ ‖x‖ := by
  have hv := contraction hp h.initial
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((norm_star v).trans_le hv)).trans ((norm_mul_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hv)))

variable [WStarAlgebra M] (F : II1 M)

structure Centered (F : II1 M) (p x : M) : Prop where
  mem : InCorner p x
  sa : star x = x
  tr : F.tr x = 0

private theorem move_trace (h : EquivBy p e v) (hx : InCorner p x) :
    F.tr (copy v x) = F.tr x := by
  rw [copy,F.traceFacts.cyclic,← mul_assoc,h.initial,hx.1]

private theorem moved {F : II1 M} (he : Projection e) (h : EquivBy p e v) (hx : Centered F p x) :
    Centered F e (copy v x) := by
  have hs : star v * e = star v := by simpa [star_mul,he.sa] using congrArg star h.onDst
  exact ⟨⟨by rw [copy,← mul_assoc,← mul_assoc,h.onDst],by rw [copy,mul_assoc,hs]⟩,
    by rw [copy,star_mul,star_star,star_mul,hx.sa,mul_assoc],(move_trace F h hx.mem).trans hx.tr⟩

def width (p x q y : M) := max (osc p x) (osc q y)

def freeStep (R : Fin n → M) (f g : Fin n → ℝ) := -(step R f + step R g)

structure Stairs (F : II1 M) (e p x q y : M) (ζ : ℝ) (R : Fin n → M)
    (f g : Fin n → ℝ) (V W : M) : Prop where
  part : Partition e R
  inc : Monotone f
  dec : Antitone g
  range_sum : ∀ i j, |(f i + g i) - (f j + g j)| ≤ width p x q y
  bounds : ∀ i, |f i| ≤ width p x q y ∧ |g i| ≤ width p x q y ∧
    |-(f i + g i)| ≤ width p x q y
  mean₁ : ∑ i, f i * F.tr (R i) = 0
  mean₂ : ∑ i, g i * F.tr (R i) = 0
  free : Centered F e (freeStep R f g)
  small : osc e (freeStep R f g) ≤ width p x q y
  first : EquivBy p e V
  second : EquivBy q e W
  real₁ : Centered F e (copy V x)
  real₂ : Centered F e (copy W y)
  err₁ : ‖copy V x - step R f‖ < ζ
  err₂ : ‖copy W y - step R g‖ < ζ

private theorem transported {F : II1 M} (hp : Projection p) (hx : Centered F p x)
    (hv : EquivBy p e v) (hi : InCorner p y) (ht : F.tr y = F.tr x)
    (hz : ‖x-y‖ < ζ) {z : M} (heq : v*y*star v = z) :
    F.tr z = 0 ∧ ‖copy v x - z‖ < ζ := by
  subst z
  refine ⟨(move_trace F hv hi).trans (ht.trans hx.tr),?_⟩
  rw [copy,← sub_mul,← mul_sub]
  exact (move_bound hp hv _).trans_lt hz

omit [WStarAlgebra M] in
private theorem free_eq (R : Fin n → M) (f g : Fin n → ℝ) :
    freeStep R f g = step R (fun i => -(f i + g i)) := by
  simp [freeStep,step,neg_smul,add_smul,Finset.sum_add_distrib]

/-- 两张反向表在同一角内实现，两个真实拷贝分别搬运。 -/
theorem rearrange (hp : Projection p) (hq : Projection q) (he : Projection e)
    (tp : F.tr p = F.tr e) (tq : F.tr q = F.tr e) (hx : Centered F p x)
    (hy : Centered F q y) (hz : 0 < ζ) :
    ∃ (k : ℕ) (R : Fin k → M) (f g : Fin k → ℝ) (V W : M), Stairs F e p x q y ζ R f g V W := by
  obtain ⟨a,b,ab,hi⟩ := osc_attained hp hx.mem hx.sa
  obtain ⟨c,d,cd,hj⟩ := osc_attained hq hy.mem hy.sa
  obtain ⟨_,P,u,hP,hu,mu,_,tu,eu,_⟩ := finite_step F hp hx.mem hx.sa hi hz
  obtain ⟨_,Q,w,hQ,hw,mw,_,tw,ew,_⟩ := finite_step F hq hy.mem hy.sa hj hz
  obtain ⟨k,R,f,g,V,W,hR,mf,mg,hf,hg,⟨hv,ev⟩,⟨hw',ew'⟩⟩ :=
    merge F u w hp hq he hP hQ tp tq
  obtain ⟨tf,ef⟩ := transported hp hx hv mu tu eu ev
  obtain ⟨tg,eg⟩ := transported hq hy hw' mw tw ew ew'
  have rf i : f i ∈ Set.Icc a b := by
    obtain ⟨j,_,eq⟩ := hf i
    rw [eq]; exact (hu j).2.2.2
  have rg i : g i ∈ Set.Icc c d := by
    obtain ⟨j,_,eq⟩ := hg i
    rw [eq]; exact (hw j).2.2.2
  let D := width p x q y
  have da : b-a ≤ D := ab.trans_le (le_max_left _ _)
  have dc : d-c ≤ D := cd.trans_le (le_max_right _ _)
  have pos (i : Fin k) : 0 < F.tr e := by
    obtain ⟨j,_,_⟩ := hf i
    exact ((F.proj_pos (hP.sub j).proj (hu j).1).trans_le
      (F.piece_trace (hP.sub j) hp)).trans_eq tp
  have bound (i j) : f i + g i - (f j + g j) ≤ D := by
    rcases le_total i j with h|h
    · linarith only [mf h,(rg i).2,(rg j).1,dc]
    · linarith only [mg h,(rf i).2,(rf j).1,da]
  have free : Centered F e (freeStep R f g) := by
    refine ⟨by rw [free_eq]; exact hR.mem _,by rw [free_eq]; exact hR.sa _,?_⟩
    rw [freeStep,map_neg,map_add,tf,tg,add_zero,neg_zero]
  have span : osc e (freeStep R f g) ≤ D ∧ ∀ i, |-(f i + g i)| ≤ D := by
    cases isEmpty_or_nonempty (Fin k) with
    | inl h =>
      have z : freeStep R f g = 0 := by simp [freeStep,step]
      refine ⟨(osc_le_two_mul_norm he free.mem free.sa).trans ?_,fun i => isEmptyElim i⟩
      rw [z,norm_zero,mul_zero]
      exact (osc_nonneg _ _).trans (le_max_left _ _)
    | inr h =>
      let s := fun i => -(f i + g i)
      obtain ⟨i,_,lo⟩ := Finset.exists_min_image _ s Finset.univ_nonempty
      obtain ⟨j,_,up⟩ := Finset.exists_max_image _ s Finset.univ_nonempty
      have H : InInterval e (freeStep R f g) (s i) (s j) := by
        rw [free_eq]
        exact hR.interval fun m => ⟨lo m (Finset.mem_univ _),up m (Finset.mem_univ _)⟩
      have L : s j - s i ≤ D := by dsimp [s]; linarith only [bound i j]
      obtain ⟨ha,hb⟩ := H.contains_zero F (pos i) free.tr
      refine ⟨(H.osc_le (lo j (Finset.mem_univ _))).trans L,fun m => ?_⟩
      change |s m| ≤ D
      exact abs_le.mpr ⟨by linarith [lo m (Finset.mem_univ _)],by linarith [up m (Finset.mem_univ _)]⟩
  refine ⟨k,R,f,g,V,W,hR,mf,mg,fun i j => abs_le.mpr ⟨?_,bound i j⟩,fun i => ?_,
    by simpa [step,map_sum] using tf,by simpa [step,map_sum] using tg,
    free,span.1,hv,hw',moved he hv hx,moved he hw' hy,ef,eg⟩
  · change -D ≤ _
    linarith only [bound j i]
  · obtain ⟨ha,hb⟩ := hi.contains_zero F (tp.symm ▸ pos i) hx.tr
    obtain ⟨hc,hd⟩ := hj.contains_zero F (tq.symm ▸ pos i) hy.tr
    refine ⟨?_,?_,span.2 i⟩
    · change |f i| ≤ D
      exact abs_le.mpr ⟨by linarith [(rf i).1],by linarith [(rf i).2]⟩
    · change |g i| ≤ D
      exact abs_le.mpr ⟨by linarith [(rg i).1],by linarith [(rg i).2]⟩

end Copies


/-! ### 四阶放大。即使四个 e 放不进原因子，也可以在矩阵代数中用 U19。 -/

abbrev Four (M : Type u) := CStarMatrix (Fin 4) (Fin 4) M

def amp (A : Mat M) : Four M := CStarMatrix.ofMatrix A
def unit4 (e : M) : Mat M := Matrix.diagonal fun _ => e
def diag4 (e : M) (d : Fin 4 → ℝ) : Mat M := Matrix.diagonal fun i => d i • e
def scalar4 (e : M) (A : Mat ℝ) : Mat M := Matrix.of fun i j => A i j • e

section Amplify
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
open Matrix

private theorem amp_mul (A B : Mat M) : amp (A * B) = amp A * amp B := rfl
private theorem amp_star (A : Mat M) : amp Aᴴ = star (amp A) := rfl
omit [CStarAlgebra M] in
private theorem amp_inj : Function.Injective (amp (M := M)) := CStarMatrix.ofMatrix.injective
private theorem at_le (A : Four M) (i j) : ‖A i j‖ ≤ ‖A‖ := CStarMatrix.norm_entry_le_norm

private def single4 (i j : Fin 4) (x : M) : Four M :=
  amp (Matrix.of fun a b => if a=i ∧ b=j then x else 0)

private theorem single_apply (i j : Fin 4) (x : M) (a b) :
    single4 i j x a b = if a=i ∧ b=j then x else 0 := rfl

private theorem single_star (i j : Fin 4) (x : M) :
    star (single4 i j x) = single4 j i (star x) := by
  apply CStarMatrix.ext
  intro a b
  change star (single4 i j x b a) = _
  simp [single_apply,and_comm,apply_ite star]

private theorem single_mul (i j k l : Fin 4) (x y : M) :
    single4 i j x * single4 k l y = if j=k then single4 i l (x*y) else 0 := by
  apply CStarMatrix.ext
  intro a b
  rw [CStarMatrix.mul_apply,Fintype.sum_eq_single j]
  · by_cases h : j=k <;> by_cases u : a=i <;> by_cases w : b=l <;>
      simp [single_apply,h,u,w]
  · intro t ht; simp [single_apply,ht]

private def embed (i : Fin 4) : M →⋆ₙₐ[ℂ] Four M where
  toFun := single4 i i
  map_zero' := by apply CStarMatrix.ext; simp [single_apply]
  map_add' x y := by
    apply CStarMatrix.ext; intro a b
    simp only [single_apply,CStarMatrix.add_apply]; split <;> simp
  map_mul' x y := by rw [single_mul,if_pos rfl]
  map_smul' c x := by
    apply CStarMatrix.ext; intro a b
    change single4 i i (c • x) a b = c • single4 i i x a b
    simp only [single_apply]; split <;> simp
  map_star' x := (single_star i i x).symm

private theorem single_le (i j : Fin 4) (x : M) : ‖single4 i j x‖ ≤ ‖x‖ := by
  have h := CStarRing.norm_star_mul_self (x := single4 i j x)
  rw [single_star,single_mul,if_pos rfl] at h
  have u : ‖single4 j j (star x*x)‖ ≤ ‖star x*x‖ :=
    NonUnitalStarAlgHom.norm_apply_le (embed (M := M) j) (star x*x)
  rw [h,CStarRing.norm_star_mul_self] at u
  nlinarith [norm_nonneg x]

private theorem sum_apply4 {ι : Type} [Fintype ι] (A : ι → Four M) (i j : Fin 4) :
    (∑ k, A k) i j = ∑ k, A k i j := by
  let L : Four M →+ M := { toFun := fun T => T i j, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact map_sum L A _

theorem norm_four (A : Four M) (h : ∀ i j, ‖A i j‖ ≤ a) : ‖A‖ ≤ 16*a := by
  have eq : A = ∑ i, ∑ j, single4 i j (A i j) := by
    apply CStarMatrix.ext
    intro i j
    simp [sum_apply4,single_apply,ite_and]
  calc
    _ = ‖∑ i, ∑ j, single4 i j (A i j)‖ := congrArg norm eq
    _ ≤ ∑ _i : Fin 4, ∑ _j : Fin 4, a := (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (single_le _ _ _).trans (h i j)))
    _ = _ := by simp; ring

private def cols (e : M) (i : Fin 4) := single4 i 0 e
private def emb (x : M) := single4 0 0 x
private theorem emb_zero : emb (0 : M) = 0 := map_zero (embed (M := M) 0)
private theorem emb_star (x : M) : star (emb x) = emb (star x) := single_star _ _ _
private theorem emb_smul (a : ℝ) (x : M) : emb (a • x) = a • emb x := by
  apply CStarMatrix.ext; intro i j
  change single4 0 0 (a • x) i j = a • single4 0 0 x i j
  simp only [single_apply]; split <;> simp

private theorem emb_dist (x y : M) : ‖emb x - emb y‖ ≤ ‖x-y‖ := by
  have eq : emb x - emb y = emb (x-y) := (map_sub (embed (M := M) 0) x y).symm
  rw [eq]; exact single_le _ _ _

private theorem emb_inj : Function.Injective (emb (M := M)) := by
  intro x y h
  simpa [emb,single_apply] using congrArg (fun T : Four M => T 0 0) h

private theorem cols_frame (he : Projection e) : ColFrame (emb e) (cols e) := by
  apply ColFrame.of_gram
  · exact ⟨by simp [emb,single_mul,he.sq],by rw [emb_star,he.sa]⟩
  · intro i j
    simp only [cols,emb,single_star,single_mul,he.sq,he.sa]

private theorem cols_unit (he : Projection e) : frameProj (cols e) = amp (unit4 e) := by
  apply CStarMatrix.ext
  intro i j
  rw [frameProj,sum_apply4]
  change _ = diagonal (fun _ => e) i j
  simp [cols,single_star,single_mul,he.sa,he.sq,single_apply,ite_and,diagonal_apply,eq_comm]

private theorem support_iff {A : Mat M} :
    InCorner (amp (unit4 e)) (amp A) ↔ ∀ i j, InCorner e (A i j) := by
  rw [InCorner,← amp_mul,← amp_mul,amp_inj.eq_iff,amp_inj.eq_iff,
    ← Matrix.ext_iff,← Matrix.ext_iff]
  simp only [unit4,diagonal_mul,mul_diagonal,InCorner,forall_and]

private theorem coord_eq (hp : Projection e) {A : Mat M} (h : ∀ i j, InCorner e (A i j)) (i j) :
    coords (cols e) (cols e) (amp A) i j = emb (A i j) := by
  change star (single4 i 0 e) * amp A * single4 j 0 e = _
  have he : star e * A i j = A i j := by
    rw [hp.sa,(h i j).1]
  apply CStarMatrix.ext
  intro a b
  rw [single_star,CStarMatrix.mul_apply,Fintype.sum_eq_single j]
  · rw [CStarMatrix.mul_apply,Fintype.sum_eq_single i]
    · change single4 0 i (star e) a i * A i j * _ = _
      by_cases u : a=0 <;> by_cases w : b=0 <;> simp [emb,single_apply,u,w,he,(h i j).2]
    · intro t ht; simp [single_apply,ht]
  · intro t ht; simp [single_apply,ht]


private theorem scalar_mem (he : Projection e) (a : ℝ) : InCorner e (a • e) :=
  ⟨by rw [mul_smul_comm,he.sq],by rw [smul_mul_assoc,he.sq]⟩

private theorem model_eq (he : Projection e) (l r : ℝ) :
    U19.model (emb e) (cols e) (xVec l r) (yVec l r) = amp (scalar4 e (T_star l r)) := by
  let A := scalar4 e (T_star l r)
  have mem : ∀ i j, InCorner e (A i j) := fun _ _ => scalar_mem he _
  have hs : InCorner (frameProj (cols e)) (amp A) := by
    rw [cols_unit he]; exact support_iff.mpr mem
  have eq : coords (cols e) (cols e) (amp A) = scalar4 (emb e) (T_star l r) := by
    apply Matrix.ext; intro i j
    rw [coord_eq he mem]
    exact emb_smul _ _
  have h := assemble_coords (cols e) (cols e) hs
  rw [eq] at h
  exact h

end Amplify

section Local
open U19
variable {δ C : ℝ} {s : Fin 3} {w : Fin 4 → M} {T : M}

/-- 乙的槽 s 读末对角。上三角项不作交换化处理。 -/
private theorem fix_cells (B : ModeB.{u} false (xVec l r) (yVec l r) s δ C)
    (hd : 0 < δ) (hc : 0 < C) (hz : 0 < ζ) (hw : ColFrame e w)
    (ht : InCorner (frameProj w) T) (hs : star T = T)
    (hn : ‖T - model e w (xVec l r) (yVec l r)‖ ≤ δ)
    (d : Fin 3 → M) (hm : ∀ i, i ≠ s → InCorner e (d i) ∧ star (d i) = d i)
    (nd : ∀ i, i ≠ s → ‖d i - yVec l r i • e‖ ≤ δ)
    (last : coords w w T 3 3 = 0)
    (off : ∀ i j : Fin 3, i ≠ j → coords w w T i.castSucc j.castSucc = 0)
    (res : ∀ i : Fin 3, i ≠ s → ‖d i - coords w w T i.castSucc i.castSucc‖ ≤ ζ) :
    ∃ U, CornerUnitary (frameProj w) U ∧ ‖U - frameProj w‖ ≤ C*ζ ∧
      let Y := coords w w (star U*T*U)
      Y 3 3 = 0 ∧ (∀ i : Fin 3, i ≠ s → Y i.castSucc i.castSucc = d i) ∧
        ∀ i j : Fin 3, i ≠ j → Y i.castSucc j.castSucc = 0 := by
  have h0 : InCorner e 0 := ⟨mul_zero _,zero_mul _⟩
  have bound (h₁ h₂) :
      ‖readout hw (some s) T - pack (diagB s 0 d) 0 h₁ h₂‖ ≤ ζ := by
    rw [norm_sub_rev, Prod.norm_def]
    apply max_le <;> apply (pi_norm_le_iff_of_nonneg hz.le).mpr
    · intro i
      change ‖diagB s 0 d i - ((readout hw (some s) T).1 i).val‖ ≤ _
      rw [readout_diag hw _ hs]
      by_cases hi : i=s
      · subst i
        rw [diagB,if_pos rfl,slot,if_pos rfl]
        change ‖(0:M) - coords w w T 3 3‖ ≤ _
        rw [last,sub_self,norm_zero]; exact hz.le
      · simpa [diagB,slot,hi,Ne.symm hi] using res i hi
    · rintro ⟨⟨i,j⟩,hij⟩
      change ‖(0:M) - coords w w T i.castSucc j.castSucc‖ ≤ _
      rw [off i j hij.ne,sub_self,norm_zero]; exact hz.le
  have ha : U18.arrowLast (xVec l r) (yVec l r) = 0 := by
    simp [U18.arrowLast,xVec,yVec,Fin.sum_univ_three,Fin.sum_univ_four]
  obtain ⟨K,hK,hU,hY⟩ := B hw T ht hs hn 0 d 0 ⟨h0,star_zero _⟩ hm
    (fun _ _ _ => h0) (fun _ _ _ => (star_zero _).symm)
    (by rw [ha,zero_smul,sub_self,norm_zero]; exact hd.le) nd (fun _ _ _ => by
      change ‖(0:M)‖ ≤ _; simpa using hd.le)
  exact ⟨frameProj w * U15.expOp K,hU,hK.2.2.2.2.trans
    (mul_le_mul_of_nonneg_left (bound _ _) hc.le),hY⟩

private theorem cu_star (he : Projection e) (h : InCorner e x) : InCorner e (star x) :=
  ⟨by simpa [star_mul,he.sa] using congrArg star h.2,
    by simpa [star_mul,he.sa] using congrArg star h.1⟩

private theorem cu_mul (hx : InCorner e x) (hy : InCorner e y) : InCorner e (x*y) :=
  ⟨by rw [← mul_assoc,hx.1],by rw [mul_assoc,hy.2]⟩

private theorem cu_prod (hx : CornerUnitary e x) (hy : CornerUnitary e y) :
    CornerUnitary e (x*y) := by
  refine ⟨cu_mul hx.1 hy.1,?_,?_⟩
  · rw [star_mul,mul_assoc,← mul_assoc (star x),hx.2.1,hy.1.1,hy.2.1]
  · rw [star_mul,← mul_assoc,mul_assoc x,hy.2.2,hx.1.2,hx.2.2]

private theorem conj_bound (he : Projection e) (hu : CornerUnitary e v) (x : M) :
    ‖star v * x * v‖ ≤ ‖x‖ := by
  have hv := contraction he hu.2.1
  exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hv).trans
    ((norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ((norm_star _).trans_le hv))))

private theorem conj_diff (he : Projection e) (hu : CornerUnitary e v) (hx : InCorner e x) :
    ‖star v * x * v - x‖ ≤ 2*‖x‖*‖v-e‖ := by
  have hv := contraction he hu.2.1
  have eq : star v*x*v - x = star (v-e)*x*v + x*(v-e) := by
    rw [star_sub,he.sa,sub_mul,hx.1,sub_mul,mul_sub,hx.2]; abel
  have h := (norm_mul_le (star (v-e)*x) v).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans (norm_mul_le _ _))
  rw [norm_star] at h
  rw [eq]
  exact (norm_add_le _ _).trans ((add_le_add h (norm_mul_le _ _)).trans_eq (by ring))

end Local


section Matrices
open Matrix hiding star_mul
open U19
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

private theorem unit_proj (he : Projection e) : Projection (amp (unit4 e)) := by
  rw [← cols_unit he]; exact (cols_frame he).projection

private theorem diag_mem (he : Projection e) (x : Fin 4 → ℝ) :
    InCorner (amp (unit4 e)) (amp (diag4 e x)) := by
  rw [support_iff]
  intro i j
  rw [diag4,diagonal_apply]
  split
  · exact scalar_mem he _
  · exact ⟨mul_zero _,zero_mul _⟩

private theorem diag_sa (he : Projection e) (x : Fin 4 → ℝ) :
    star (amp (diag4 e x)) = amp (diag4 e x) := by
  rw [← amp_star]
  apply congrArg amp
  apply Matrix.ext; intro i j
  by_cases h : i=j <;> simp [diag4,diagonal_apply,h,eq_comm,star_smul,he.sa]

def turn (e : M) (l r : ℝ) (O : Mat M) := Oᴴ * diag4 e (xVec l r) * O

private theorem turn_eq (e : M) (l r : ℝ) (O : Mat M) :
    amp (turn e l r O) = star (amp O) * amp (diag4 e (xVec l r)) * amp O := rfl

private theorem turn_mem {O : Mat M} (he : Projection e)
    (h : CornerUnitary (amp (unit4 e)) (amp O)) :
    InCorner (amp (unit4 e)) (amp (turn e l r O)) := by
  rw [turn_eq]
  exact cu_mul (cu_mul (cu_star (unit_proj he) h.1) (diag_mem he _)) h.1

private theorem turn_sa (he : Projection e) (l r : ℝ) (O : Mat M) :
    star (amp (turn e l r O)) = amp (turn e l r O) := by
  rw [turn_eq,star_mul,star_mul,star_star,diag_sa he,mul_assoc]

/-- 只消除指定格的剩余误差，保留对整个旋转及自由对角的定量控制。 -/
private theorem correct {δ C : ℝ} {s : Fin 3}
    (B : ModeB.{u} false (xVec l r) (yVec l r) s δ C)
    (hd : 0 < δ) (hc : 0 < C) (hz : 0 < ζ) (he : Projection e)
    {O : Mat M} (ho : CornerUnitary (amp (unit4 e)) (amp O))
    (hn : ‖amp (turn e l r O) - amp (scalar4 e (T_star l r))‖ ≤ δ)
    (d : Fin 3 → M) (hm : ∀ i, i ≠ s → InCorner e (d i) ∧ star (d i) = d i)
    (nd : ∀ i, i ≠ s → ‖d i - yVec l r i • e‖ ≤ δ)
    (last : turn e l r O 3 3 = 0)
    (off : ∀ i j : Fin 3, i ≠ j → turn e l r O i.castSucc j.castSucc = 0)
    (res : ∀ i : Fin 3, i ≠ s → ‖d i - turn e l r O i.castSucc i.castSucc‖ ≤ ζ) :
    ∃ U : Mat M, CornerUnitary (amp (unit4 e)) (amp U) ∧
      ‖amp U - amp O‖ ≤ C*ζ ∧
      ‖amp (turn e l r U) - amp (turn e l r O)‖ ≤ 2*‖amp (diag4 e (xVec l r))‖*(C*ζ) ∧
      turn e l r U 3 3 = 0 ∧
      (∀ i : Fin 3, i ≠ s → turn e l r U i.castSucc i.castSucc = d i) ∧
      ∀ i j : Fin 3, i ≠ j → turn e l r U i.castSucc j.castSucc = 0 := by
  let T := turn e l r O
  have ht : InCorner (amp (unit4 e)) (amp T) := turn_mem he ho
  have ht' := support_iff.mp ht
  have htarget (i) (h : i ≠ s) : InCorner (emb e) (emb (d i)) ∧ star (emb (d i)) = emb (d i) := by
    obtain ⟨⟨a,b⟩,c⟩ := hm i h
    exact ⟨⟨by simp [emb,single_mul,a],by simp [emb,single_mul,b]⟩,by rw [emb_star,c]⟩
  obtain ⟨V,hV,hv,h₃,h₁,h₂⟩ :=
    fix_cells B hd hc hz (cols_frame he) (T := amp T) (by rw [cols_unit he]; exact ht)
      (turn_sa he _ _ _) (by rw [model_eq he]; exact hn) (fun i => emb (d i)) htarget
      (fun i h => by rw [← emb_smul]; exact (emb_dist _ _).trans (nd i h))
      (by rw [coord_eq he ht',show T 3 3 = 0 from last,emb_zero])
      (fun i j h => by rw [coord_eq he ht',show T _ _ = 0 from off i j h,emb_zero])
      (fun i h => by rw [coord_eq he ht']; exact (emb_dist _ _).trans (res i h))
  rw [cols_unit he] at hV hv
  let U := CStarMatrix.ofMatrix.symm (amp O * V)
  have hu : amp U = amp O * V := rfl
  have cu : CornerUnitary (amp (unit4 e)) (amp U) := cu_prod ho hV
  have eq : amp (turn e l r U) = star V * amp T * V := by
    unfold T; rw [turn_eq,turn_eq,hu,star_mul]; simp only [mul_assoc]
  have H (i j) : coords (cols e) (cols e) (star V * amp T * V) i j =
      emb (turn e l r U i j) := by
    rw [← eq,coord_eq he (support_iff.mp (turn_mem he cu))]
  refine ⟨U,cu,?_,?_,?_,?_,?_⟩
  · rw [hu,show amp O * V - amp O = amp O * (V - amp (unit4 e)) by rw [mul_sub,ho.1.2]]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (contraction (unit_proj he) ho.2.1)).trans hv)
  · rw [eq]
    have hT : ‖amp T‖ ≤ ‖amp (diag4 e (xVec l r))‖ := conj_bound (unit_proj he) ho _
    exact (conj_diff (unit_proj he) hV ht).trans
      (mul_le_mul (by gcongr) hv (norm_nonneg _) (by positivity))
  · exact emb_inj ((H 3 3).symm.trans (h₃.trans emb_zero.symm))
  · exact fun i hi => emb_inj ((H _ _).symm.trans (h₁ i hi))
  · exact fun i j hij => emb_inj ((H _ _).symm.trans ((h₂ i j hij).trans emb_zero.symm))

def patch (P : Fin n → M) (A : Fin n → Mat ℝ) : Mat M :=
  Matrix.of fun i j => step P (fun k => A k i j)

variable {P : Fin n → M}

private theorem patch_mul (h : Partition e P) (A B : Fin n → Mat ℝ) :
    patch P A * patch P B = patch P fun k => A k * B k := by
  apply Matrix.ext; intro i j
  simp only [patch,of_apply,mul_apply,h.mul]
  simp only [step,Finset.sum_smul]
  exact Finset.sum_comm

private theorem patch_star (h : Partition e P) (A : Fin n → Mat ℝ) :
    (patch P A)ᴴ = patch P fun k => (A k)ᵀ := by
  apply Matrix.ext; intro i j
  simp only [patch,conjTranspose_apply,of_apply,h.sa,transpose_apply]

private theorem patch_diag (h : Partition e P) (x : Fin 4 → ℝ) :
    patch P (fun _ => diagonal x) = diag4 e x := by
  apply Matrix.ext; intro i j
  by_cases hij : i=j <;> simp [patch,diag4,h.const,diagonal_apply,hij]

private theorem patch_one (h : Partition e P) :
    patch P (fun _ => 1) = unit4 e := by
  apply Matrix.ext; intro i j
  by_cases hij : i=j <;> simp [patch,unit4,h.const,diagonal_apply,one_apply,hij]

private theorem patch_near (h : Partition e P) (he : Projection e) (ha : 0 < a)
    {A : Fin n → Mat ℝ} {B : Mat ℝ} (H : ∀ k i j, |A k i j - B i j| < a) :
    ‖amp (patch P A) - amp (scalar4 e B)‖ ≤ 32*a := by
  rw [show 32*a = 16*(2*a) by ring]
  apply norm_four
  intro i j
  change ‖step P (fun k => A k i j) - B i j • e‖ ≤ _
  rw [← h.const,step_sub]
  exact h.bound he ha.le fun k => (H k i j).le

/-- 拼接的两个算子范数误差只含固定四阶因子。 -/
theorem patch_spec (he : Projection e) (h : Partition e P) (ha : 0 < a)
    {d : Fin n → Vec} (hd : ∀ k j, |d k j| < gap l r)
    (hz : ∀ k, d k 0 + d k 1 + d k 2 = 0) (hn : ∀ k, Near l r a (d k)) :
    let O := patch P (fun k => O_pert l r (d k))
    let T := turn e l r O
    CornerUnitary (amp (unit4 e)) (amp O) ∧
    T = patch P (fun k => T_pert l r (d k)) ∧
    ‖amp O - amp (scalar4 e (O_star l r))‖ ≤ 32*a ∧
    ‖amp T - amp (scalar4 e (T_star l r))‖ ≤ 32*a ∧
    T 3 3 = 0 ∧ (∀ i j : Fin 3, i ≠ j → T i.castSucc j.castSucc = 0) ∧
    ∀ i : Fin 3, T i.castSucc i.castSucc = yVec l r i • e + step P (fun k => d k i) := by
  intro O T
  have sp k := pert_spec (l := l) (r := r) (hd k) (hz k)
  have eq : T = patch P (fun k => T_pert l r (d k)) := by
    unfold T turn O
    rw [patch_star h,← patch_diag h,patch_mul h,patch_mul h]
    exact congrArg (patch P) (funext fun k => (sp k).2.2.1)
  refine ⟨⟨support_iff.mpr fun _ _ => h.mem _,?_,?_⟩,eq,
    patch_near h he ha (fun k => (hn k).2.2.2.1),?_⟩
  · rw [← amp_star,← amp_mul]
    unfold O
    rw [patch_star h,patch_mul h,← patch_one h]
    exact congrArg (fun A => amp (patch P A)) (funext fun k => (sp k).1)
  · rw [← amp_star,← amp_mul]
    unfold O
    rw [patch_star h,patch_mul h,← patch_one h]
    exact congrArg (fun A => amp (patch P A)) (funext fun k => (sp k).2.1)
  · rw [eq]
    have top k (i j : Fin 3) : T_pert l r (d k) i.castSucc j.castSucc =
        diagonal (yPert l r (d k)) i j :=
      congrFun (congrFun (sp k).2.2.2.1 i) j
    refine ⟨patch_near h he ha (fun k => (hn k).2.2.2.2),?_,?_,?_⟩
    · simp [patch,step,fun k => (sp k).2.2.2.2.1]
    · intro i j hij
      simp [patch,step,top,diagonal_apply_ne _ hij]
    · intro i
      simp only [patch,of_apply,top,diagonal_apply_eq,yPert,step,add_smul,
        Finset.sum_add_distrib,← Finset.smul_sum,h.total]

end Matrices


/-! ### 读出三格、总迹和末列。 -/

def place {A : Type*} (i j : Fin 3) (x y z : A) (k : Fin 3) :=
  if k=i then x else if k=j then y else z

def out (l r : ℝ) (e : M) (i j : Fin 3) (x y z : M) (k : Fin 3) :=
  yVec l r k • e + place i j x y z k

variable {i j s : Fin 3}

private theorem cover (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) (k : Fin 3) :
    k = i ∨ k = j ∨ k = s := by
  exact (by decide : ∀ i j s : Fin 3, i ≠ j → i ≠ s → j ≠ s →
    ∀ k : Fin 3, k = i ∨ k = j ∨ k = s) i j s hij his hjs k

private theorem sum_place {A : Type*} [AddCommMonoid A] (hij : i ≠ j) (his : i ≠ s)
    (hjs : j ≠ s) (x y z : A) : ∑ k, place i j x y z k = x+y+z := by
  have eq (k : Fin 3) : place i j x y z k =
      (if k=i then x else 0) + (if k=j then y else 0) + (if k=s then z else 0) := by
    rcases cover hij his hjs k with rfl|rfl|rfl <;>
      simp [place,hij,his,hjs,Ne.symm hij,Ne.symm his,Ne.symm hjs]
  simp [eq,Finset.sum_add_distrib]

section FinalBounds
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

theorem perturb_interval (hp : Projection p) (hi : InInterval p x a b)
    (hc : InCorner p (y-x)) (hs : star (y-x) = y-x) (hn : ‖y-x‖ ≤ ζ) :
    InInterval p y (a-ζ) (b+ζ) := by
  obtain ⟨lo,up⟩ := inInterval_iff.mp hi
  obtain ⟨l',u'⟩ := inInterval_iff.mp (inInterval_norm hp hc hs)
  have nn : 0 ≤ p := by simpa [hp.sa,hp.sq] using star_mul_self_nonneg p
  have hh := smul_le_smul_of_nonneg_right hn nn
  rw [inInterval_iff,sub_smul,add_smul]
  rw [neg_smul] at l'
  constructor
  · calc
      _ ≤ x + -(‖y-x‖ • p) := by rw [sub_eq_add_neg]; exact add_le_add lo (neg_le_neg hh)
      _ ≤ x + (y-x) := add_le_add le_rfl l'
      _ = _ := add_sub_cancel _ _
  · calc
      y = x + (y-x) := (add_sub_cancel _ _).symm
      _ ≤ _ := add_le_add up (u'.trans hh)

theorem perturb_osc (hp : Projection p) (hx : InCorner p x) (hs : star x = x)
    (hy : InCorner p y) (ht : star y = y) (hn : ‖y-x‖ ≤ ζ) :
    osc p y ≤ osc p x + 2*ζ := by
  obtain ⟨a,b,eq,h⟩ := osc_attained hp hx hs
  have hh := perturb_interval hp h
    (show InCorner p (y-x) from ⟨by rw [mul_sub,hy.1,hx.1],by rw [sub_mul,hy.2,hx.2]⟩)
    (by rw [star_sub,ht,hs]) hn
  have hz := (norm_nonneg _).trans hn
  exact (hh.osc_le (by linarith [osc_nonneg p x])).trans_eq (by linarith)

private theorem last_bound (hl : 0 < l) (hr : l < r) (he : Projection e)
    {U : Mat M} (hu : U19.CornerUnitary (amp (unit4 e)) (amp U))
    (hd : ‖amp U - amp (scalar4 e (O_star l r))‖ < ε/2) : LastBound e U ε := by
  intro k
  let b := (1/2:ℝ) • e
  have hb : ‖b‖ ≤ 1 := by
    rw [show b = (1/2:ℝ) • e from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num)]
    linarith [norm_projection_le_one he]
  have ha : ‖U k 3‖ ≤ 1 :=
    (at_le (amp U) k 3).trans (contraction (unit_proj he) hu.2.1)
  have near := (at_le (amp U - amp (scalar4 e (O_star l r))) k 3).trans_lt hd
  change ‖U k 3 - O_star l r k 3 • e‖ < _ at near
  rw [last_half hl hr] at near
  have eq : star b*b = (1/4:ℝ) • e := by
    unfold b
    rw [star_smul,star_trivial,he.sa,smul_mul_assoc,mul_smul_comm,he.sq,smul_smul]
    norm_num
  have hh := U15.gram_sub_le (star (U k 3)) (star b)
  rw [star_star,star_star,eq,← star_sub,norm_star,norm_star,norm_star] at hh
  exact hh.trans_lt ((mul_le_mul_of_nonneg_right (by linarith : ‖U k 3‖ + ‖b‖ ≤ 2)
    (norm_nonneg _)).trans_lt (by change 2*‖U k 3 - (1/2:ℝ) • e‖ < ε; linarith))

variable [WStarAlgebra M] (F : II1 M)

private theorem cyclic4 (A B : Mat M) :
    (∑ k, F.tr ((A*B) k k)) = ∑ k, F.tr ((B*A) k k) := by
  simp only [Matrix.mul_apply,map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => F.traceFacts.cyclic _ _

private theorem trace_free (he : Projection e) {U : Mat M} {z : M}
    (h : OpSpec e (xVec l r) (out l r e i j x y z) U)
    (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s)
    (hx : F.tr x = 0) (hy : F.tr y = 0) : F.tr z = 0 := by
  let A := diag4 e (xVec l r)
  have eq : U * Uᴴ * A = A := by
    rw [h.2.2.1]
    unfold A diag4
    rw [Matrix.diagonal_mul_diagonal]
    simp only [mul_smul_comm,he.sq]
  have H : (∑ k, F.tr (turn e l r U k k)) = ∑ k, F.tr (A k k) := by
    unfold turn
    rw [cyclic4 F _ U,← mul_assoc,eq]
  have top (k : Fin 3) : turn e l r U k.castSucc k.castSucc = out l r e i j x y z k :=
    (congrFun (congrFun h.2.2.2.1 k) k).trans (Matrix.diagonal_apply_eq _ _)
  have last : turn e l r U (Fin.last 3) (Fin.last 3) = 0 := h.2.2.2.2
  rw [Fin.sum_univ_castSucc,last,map_zero,add_zero] at H
  simp only [top,out,map_add,map_smul,smul_eq_mul,Finset.sum_add_distrib,← map_sum,
    sum_place hij his hjs] at H
  simp [Fin.sum_univ_three,Fin.sum_univ_four,A,diag4,xVec,yVec,hx,hy] at H
  linarith

end FinalBounds


/-- 两个指定位置 i、j，余下的位置 s 自由。 -/
structure Output [WStarAlgebra M] (F : II1 M) (l r ε η : ℝ) (i j s : Fin 3)
    (e p x q y V W : M) (U : Mat M) (z : M) : Prop where
  distinct : i ≠ j ∧ i ≠ s ∧ j ≠ s
  first : EquivBy p e V
  second : EquivBy q e W
  real₁ : Centered F e (copy V x)
  real₂ : Centered F e (copy W y)
  spec : OpSpec e (xVec l r) (out l r e i j (copy V x) (copy W y) z) U
  last : LastBound e U ε
  free : Centered F e z
  bound : osc e z ≤ width p x q y + η

section Finish
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable [WStarAlgebra M] {F : II1 M} {η δ C : ℝ}

private theorem finish (hl : 0 < l) (hr : l < r)
    (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s)
    (B : U19.ModeB.{u} false (xVec l r) (yVec l r) s δ C)
    (hd : 0 < δ) (hc : 0 < C) (hz : 0 < ζ) (he : Projection e)
    (hp : Projection p) (hq : Projection q) (hx : Centered F p x) (hy : Centered F q y)
    {R : Fin n → M} {f g : Fin n → ℝ} {V W : M} (H : Stairs F e p x q y ζ R f g V W)
    (ha : 0 < a) (da : 32*a ≤ δ) (wd : width p x q y ≤ δ)
    (hg : width p x q y < gap l r)
    (near : ∀ d : Vec, (∀ k, |d k| ≤ width p x q y) → Near l r a d)
    (se : C*ζ + 32*a < ε/2)
    (sz : 2*(2*‖amp (diag4 e (xVec l r))‖*(C*ζ)) ≤ η) :
    ∃ (U : Mat M) (z : M), Output F l r ε η i j s e p x q y V W U z := by
  let d : Fin n → Vec := fun m => place i j (f m) (g m) (-(f m + g m))
  have db (m k) : |d m k| ≤ width p x q y := by
    unfold d place
    split
    · exact (H.bounds m).1
    split
    · exact (H.bounds m).2.1
    · exact (H.bounds m).2.2
  have dz m : d m 0 + d m 1 + d m 2 = 0 := by
    rw [← Fin.sum_univ_three]
    unfold d
    rw [sum_place hij his hjs,add_neg_cancel]
  let O := patch R (fun m => O_pert l r (d m))
  obtain ⟨ho,_,no,nt,last,off,top⟩ := patch_spec he H.part ha
    (fun m k => (db m k).trans_lt hg) dz (fun m => near _ (db m))
  let D := place i j (copy V x) (copy W y) (0:M)
  let target := fun k => yVec l r k • e + D k
  have ok (k) (h : k ≠ s) : Centered F e (D k) ∧ ‖D k‖ ≤ δ ∧
      ‖D k - step R (fun m => d m k)‖ < ζ := by
    rcases cover hij his hjs k with h'|h'|h'
    · subst k
      simp only [D,d,place,if_true]
      exact ⟨H.real₁,(move_bound hp H.first x).trans ((norm_le_osc F hp hx.mem hx.sa hx.tr).trans
        ((le_max_left _ _).trans wd)),H.err₁⟩
    · subst k
      simp only [D,d,place,if_neg hij.symm,if_true]
      exact ⟨H.real₂,(move_bound hq H.second y).trans ((norm_le_osc F hq hy.mem hy.sa hy.tr).trans
        ((le_max_right _ _).trans wd)),H.err₂⟩
    · exact (h h').elim
  have mem (k) (h : k ≠ s) : InCorner e (target k) ∧ star (target k) = target k := by
    have hD := (ok k h).1
    have hY := scalar_mem he (yVec l r k)
    exact ⟨⟨by dsimp only [target]; rw [mul_add,hY.1,hD.mem.1],by dsimp only [target]; rw [add_mul,hY.2,hD.mem.2]⟩,
      by dsimp only [target]; rw [star_add,star_smul,star_trivial,he.sa,hD.sa]⟩
  have size (k) (h : k ≠ s) : ‖target k - yVec l r k • e‖ ≤ δ := by
    dsimp only [target]; rw [add_sub_cancel_left]; exact (ok k h).2.1
  have err (k : Fin 3) (h : k ≠ s) :
      ‖target k - turn e l r O k.castSucc k.castSucc‖ ≤ ζ := by
    dsimp only [target]; rw [top,add_sub_add_left_eq_sub]
    exact (ok k h).2.2.le
  obtain ⟨U,hu,nu,ny,zero,hit,zeros⟩ :=
    correct B hd hc hz he ho (nt.trans da) target mem size last off err
  let Y := turn e l r U
  let t := s.castSucc
  let z := Y t t - yVec l r s • e
  have diag (k : Fin 3) : Y k.castSucc k.castSucc = out l r e i j (copy V x) (copy W y) z k := by
    by_cases h : k = s
    · subst k
      simp only [out,place,if_neg his.symm,if_neg hjs.symm,z,t,add_sub_cancel]
    · rw [show Y _ _ = target k from hit k h]
      rcases cover hij his hjs k with h'|h'|h'
      · subst k; simp [target,D,out,place]
      · subst k; simp [target,D,out,place]
      · exact (h h').elim
  have spec : OpSpec e (xVec l r) (out l r e i j (copy V x) (copy W y) z) U := by
    refine ⟨support_iff.mp hu.1,amp_inj hu.2.1,amp_inj hu.2.2,?_,zero⟩
    apply Matrix.ext; intro a b
    rw [Matrix.submatrix_apply,Matrix.diagonal_apply]
    split
    · subst b; exact diag a
    · exact zeros a b (by assumption)
  have cen : Centered F e z := by
    have m : InCorner e (Y t t) := support_iff.mp (turn_mem he hu) _ _
    have u := scalar_mem he (yVec l r s)
    have sa : star (Y t t) = Y t t := congrArg (fun A : Four M => A t t) (turn_sa he l r U)
    exact ⟨⟨by dsimp only [z]; rw [mul_sub,m.1,u.1],by dsimp only [z]; rw [sub_mul,m.2,u.2]⟩,
      by dsimp only [z]; rw [star_sub,sa,star_smul,star_trivial,he.sa],
      trace_free F he spec hij his hjs H.real₁.tr H.real₂.tr⟩
  have small : ‖z - freeStep R f g‖ ≤ 2*‖amp (diag4 e (xVec l r))‖*(C*ζ) := by
    have old : turn e l r O t t = yVec l r s • e + freeStep R f g := by
      unfold t
      rw [top,free_eq]
      simp only [d,place,if_neg his.symm,if_neg hjs.symm]
    rw [show z - freeStep R f g = Y t t - turn e l r O t t by dsimp only [z]; rw [old,sub_add_eq_sub_sub]]
    exact (at_le (amp Y - amp (turn e l r O)) t t).trans ny
  have close : ‖amp U - amp (scalar4 e (O_star l r))‖ < ε/2 :=
    (norm_sub_le_norm_sub_add_norm_sub (amp U) (amp O) _).trans_lt
      ((add_le_add nu no).trans_lt se)
  exact ⟨U,z,⟨hij,his,hjs⟩,H.first,H.second,H.real₁,H.real₂,spec,
    last_bound hl hr he hu close,cen,
    (perturb_osc he H.free.mem H.free.sa cen.mem cen.sa small).trans (add_le_add H.small sz)⟩

end Finish


/-- 门槛在因子、位置、源角、输入和本轮振幅增量之前选定。 -/
theorem result (hl : 0 < l) (hr : l < r) (hε : 0 < ε) :
    ∃ Δstar > 0, Δstar ≤ gap l r / 2 ∧
      ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
        (i j s : Fin 3), i ≠ j → i ≠ s → j ≠ s →
      ∀ {p q e x y : M}, Projection p → Projection q → Projection e →
        F.tr p = F.tr e → F.tr q = F.tr e → Centered F p x → Centered F q y →
        width p x q y < Δstar → ∀ η : ℝ, 0 < η →
        ∃ (V W : M) (U : Mat M) (z : M), Output F l r ε η i j s e p x q y V W U z := by
  obtain ⟨δ,C,hd,hc,B⟩ := modeB.{u} hl hr
  let a := min (δ/32) (ε/256)
  have ha : 0 < a := by unfold a; positivity
  have da : 32*a ≤ δ := by linarith [show a ≤ δ/32 from min_le_left _ _]
  have ea : 32*a ≤ ε/8 := by linarith [show a ≤ ε/256 from min_le_right _ _]
  obtain ⟨ρ,hρ,hg,near⟩ := uniform_delta hl hr ha
  refine ⟨min (gap l r / 2) (min δ ρ),lt_min (half_pos (gap_pos hl hr)) (lt_min hd hρ),
    min_le_left _ _,?_⟩
  intro M _ _ F i j s hij his hjs p q e x y hp hq he tp tq hx hy hw η hη
  have h := (lt_min_iff.mp (lt_min_iff.mp hw).2)
  letI : PartialOrder M := CStarAlgebra.spectralOrder M
  letI : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  let N := ‖amp (diag4 e (xVec l r))‖
  have nn : 0 ≤ N := norm_nonneg _
  let ζ := min (ε/8) (η/(4*(N+1))) / C
  have hz : 0 < ζ := by unfold ζ; positivity
  have H : C*ζ = min (ε/8) (η/(4*(N+1))) := mul_div_cancel₀ _ hc.ne'
  have se : C*ζ + 32*a < ε/2 := by
    have t : C*ζ ≤ ε/8 := H.trans_le (min_le_left _ _)
    linarith
  have sz : 2*(2*N*(C*ζ)) ≤ η := by
    have t := (le_div_iff₀ (by positivity : 0 < 4*(N+1))).mp
      (H.trans_le (min_le_right _ _))
    linarith [mul_pos hc hz]
  obtain ⟨k,R,f,g,V,W,S⟩ := rearrange F hp hq he tp tq hx hy hz
  exact ⟨V,W,finish hl hr hij his hjs (B s).1 hd hc hz he hp hq hx hy S ha da h.1.le
    (h.2.trans_le hg) (fun d h' => near d fun k => (h' k).trans_lt h.2) se sz⟩

/-- U44 §12.9 的位置约定。按顺序传入第二套右格和第一套左格的负偏差。 -/
theorem central (hl : 0 < l) (hr : l < r) (hε : 0 < ε) :
    ∃ Δstar > 0, Δstar ≤ gap l r / 2 ∧
      ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
        {p q e x y : M}, Projection p → Projection q → Projection e →
        F.tr p = F.tr e → F.tr q = F.tr e → Centered F p x → Centered F q y →
        width p x q y < Δstar → ∀ η : ℝ, 0 < η →
        ∃ (V W : M) (U : Mat M) (z : M), Output F l r ε η 0 2 1 e p x q y V W U z := by
  obtain ⟨d,hd,hg,H⟩ := result.{u} hl hr hε
  exact ⟨d,hd,hg,fun F => H F 0 2 1 (by decide) (by decide) (by decide)⟩


section Lift
variable [WStarAlgebra M] {F : II1 M} {η : ℝ} {V W z : M} {U : Mat M}

/-- 在任意已有标架上提升。若 X 的旧坐标是四个标量，新标架直接给出指定压缩。 -/
theorem Output.lift (h : Output F l r ε η i j s e p x q y V W U z)
    {v : Fin 4 → M} (hv : ColFrame e v) :
    let A := assemble v v U
    let w := fun k => A * v k
    U19.CornerUnitary (frameProj v) A ∧ ColFrame e w ∧ frameProj w = frameProj v ∧
    coords v v A = U ∧
    (∀ k, ‖star (star (v k) * w 3) * (star (v k) * w 3) - (1/4 : ℝ) • e‖ < ε) ∧
    ∀ X : M, coords v v X = diag4 e (xVec l r) →
      (coords w w X).submatrix Fin.castSucc Fin.castSucc =
        Matrix.diagonal (out l r e i j (copy V x) (copy W y) z) ∧
      star (w 3) * X * w 3 = 0 := by
  intro A w
  have m := h.spec.1
  have hs : ∀ a b, InCorner e (Uᴴ a b) := fun a b => cu_star hv.proj (m b a)
  have ca : coords v v A = U := coords_assemble hv hv m
  have cu : U19.CornerUnitary (frameProj v) A := by
    refine ⟨assemble_support hv hv _,?_,?_⟩
    · unfold A
      rw [star_assemble,assemble_mul v v hv _ m,h.spec.2.1,assemble_diagonal hv]
    · unfold A
      rw [star_assemble,assemble_mul v v hv _ hs,h.spec.2.2.1,assemble_diagonal hv]
  have hw : ColFrame e w := by
    apply ColFrame.of_gram hv.proj
    intro a b
    unfold w
    rw [star_mul,mul_assoc,← mul_assoc (star A),cu.2.1,hv.fix,hv.gram]
  have total : frameProj w = frameProj v := by
    calc
      frameProj w = A * frameProj v * star A := by
        simp only [frameProj,w,star_mul,Finset.mul_sum,Finset.sum_mul,mul_assoc]
      _ = frameProj v := by rw [cu.1.2,cu.2.2]
  refine ⟨cu,hw,total,ca,?_,?_⟩
  · intro k
    have eq : star (v k)*w 3 = U k 3 := by
      unfold w
      rw [← mul_assoc]; exact congrFun (congrFun ca k) 3
    rw [eq]; exact h.last k
  · intro X hX
    have sa := cu_star hv.projection cu.1
    have eq : coords w w X = Uᴴ * diag4 e (xVec l r) * U := by
      rw [← ca,← hX,← coords_star,← coords_mul,← coords_mul,sa.2,
        mul_assoc (star A * X),cu.1.1]
      apply Matrix.ext; intro a b
      simp only [coords,Matrix.of_apply,w,star_mul,mul_assoc]
    have hit := h.spec.2.2.2
    change (coords w w X).submatrix _ _ = _ ∧ coords w w X 3 3 = 0
    rw [eq]; exact hit

/-- 中央自由格的三个实际读数，左、右两格按 U44 的顺序传参。 -/
theorem Output.central_spec (h : Output F l r ε η 0 2 1 e p x q y V W U z) :
    OpSpec e (xVec l r) ![(-aVal l r) • e + copy V x, z, aVal l r • e + copy W y] U := by
  have H := h.spec
  have eq : out l r e 0 2 (copy V x) (copy W y) z =
      ![(-aVal l r) • e + copy V x, z, aVal l r • e + copy W y] := by
    funext k
    fin_cases k <;> simp [out,place,yVec]
  rw [eq] at H
  exact H

theorem Centered.neg (h : Centered F p x) : Centered F p (-x) :=
  ⟨⟨by rw [mul_neg,h.mem.1],by rw [neg_mul,h.mem.2]⟩,
    by rw [star_neg,h.sa],by rw [map_neg,h.tr,neg_zero]⟩

omit [WStarAlgebra M] in
theorem osc_neg (hp : Projection p) (hc : InCorner p x) (hs : star x = x) :
    osc p (-x) = osc p x := by
  have aux {y : M} (hy : InCorner p y) (sa : star y = y) : osc p (-y) ≤ osc p y := by
    obtain ⟨a,b,hw,hi⟩ := osc_attained hp hy sa
    have H : InInterval p (-y) (-b) (-a) := by
      simp only [InInterval,neg_smul,neg_sub_neg]
      exact ⟨hi.2,hi.1⟩
    exact (H.osc_le (by linarith [osc_nonneg p y])).trans_eq (by linarith)
  refine le_antisymm (aux hc hs) ?_
  simpa only [neg_neg] using aux (y := -x)
    ⟨by rw [mul_neg,hc.1],by rw [neg_mul,hc.2]⟩ (by rw [star_neg,hs])

/-- 取达到振幅的区间，给出迹零谱阶梯及各系数的界。零角也适用。 -/
theorem Centered.finite_step (h : Centered F p x) (hp : Projection p) (hz : 0 < ζ) :
    ∃ (k : ℕ) (P : Fin k → M) (f : Fin k → ℝ), Partition p P ∧
      (∀ i, P i ≠ 0 ∧ P i*x = x*P i ∧ f i = F.tr (P i*x) / F.tr (P i) ∧ |f i| ≤ osc p x) ∧
      Centered F p (step P f) ∧ ‖x - step P f‖ < ζ ∧ osc p (step P f) ≤ osc p x := by
  obtain ⟨a,b,hw,hi⟩ := osc_attained hp h.mem h.sa
  obtain ⟨k,P,f,hP,hf,m,sa,tr,err,interval⟩ := U42.finite_step F hp h.mem h.sa hi hz
  refine ⟨k,P,f,hP,fun i => ?_,⟨m,sa,tr.trans h.tr⟩,err,
    (interval.osc_le (by linarith [osc_nonneg p x])).trans_eq hw⟩
  obtain ⟨nz,comm,eq,lo,up⟩ := hf i
  have pos := (F.proj_pos (hP.sub i).proj nz).trans_le (F.piece_trace (hP.sub i) hp)
  obtain ⟨ha,hb⟩ := hi.contains_zero F pos h.tr
  exact ⟨nz,comm,eq,abs_le.mpr ⟨by linarith,by linarith⟩⟩

end Lift
end
end Compression.Work.U42

