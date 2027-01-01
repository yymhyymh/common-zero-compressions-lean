import LowerFive.S3_RectUnion
import Nodes.U01
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open MeasureTheory Filter
section Point
variable (F : II1 M) {Y K : M} {S : Set ℝ} {t : ℝ}
-- Scalar cuts and shifts follow the local Borel calculation in Nodes.U23.
omit [WStarAlgebra M] in
theorem validChi (Y : M) (hs : MeasurableSet S) : ValidBorel Y (chi S) := by
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun _ _ => ?_⟩
  unfold chi
  split <;> simp

def shift (t s : ℝ) : ℂ := (s : ℂ) + -(t : ℂ)

omit [WStarAlgebra M] in
theorem validShift (Y : M) (t : ℝ) : ValidBorel Y (shift t) := by
  refine ⟨Complex.measurable_ofReal.add measurable_const, ‖Y‖ + |t|, fun s hs => ?_⟩
  exact (norm_add_le _ _).trans (add_le_add (by simpa using hs) (by simp))

omit [WStarAlgebra M] in
theorem validProd {f g : ℝ → ℂ} (hf : ValidBorel Y f) (hg : ValidBorel Y g) :
    ValidBorel Y (fun s => f s * g s) := by
  obtain ⟨a, ha⟩ := hf.2
  obtain ⟨b, hb⟩ := hg.2
  refine ⟨hf.1.mul hg.1, a*b, fun s hs => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha s hs) (hb s hs) (norm_nonneg _) ((norm_nonneg _).trans (ha s hs))

theorem val_shift (hy : star Y = Y) (t : ℝ) :
    F.borel.val Y (shift t) = Y - t • (1 : M) := by
  have hc : ValidBorel Y (fun s => (s : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖Y‖, fun s hs => by simpa using hs⟩
  have ht : ValidBorel Y (fun _ => -(t : ℂ)) := ⟨measurable_const, _, fun _ _ => le_rfl⟩
  unfold shift
  rw [F.borel.sum hy hc ht, F.borel.coord hy, F.borel.scalar hy, neg_smul,
    Complex.coe_smul, sub_eq_add_neg]

theorem scalar_cut_zero (hs : MeasurableSet S) (ht : t ∉ S) :
    F.spectral (t • (1 : M)) S = 0 := by
  let Z := t • (1 : M)
  have hz : star Z = Z := by simp [Z, star_smul]
  have hv := validShift Z t
  obtain ⟨hi, he⟩ := F.borel.trace hz (validProd hv hv)
  rw [F.borel.prod hz hv hv, val_shift F hz, show Z - t • (1 : M) = 0 from sub_self _,
    zero_mul, map_zero] at he
  have hr : (fun s => RCLike.re (shift t s * shift t s)) = fun s => (s - t)^2 := by
    funext s
    change (shift t s * shift t s).re = _
    simp [shift, pow_two, sub_eq_add_neg]
  have hi' := hi.re
  have he' := integral_re hi
  rw [hr] at hi'
  rw [hr, ← he, map_zero] at he'
  have ha := (integral_eq_zero_iff_of_nonneg (fun s => sq_nonneg (s - t)) hi').mp he'
  have hzero : F.borel.μ Z S = 0 := by
    apply compl_mem_ae_iff.mp
    filter_upwards [ha] with s hs'
    have hst : s = t := sub_eq_zero.mp (sq_eq_zero_iff.mp hs')
    exact hst.symm ▸ ht
  apply F.proj_zero (F.spectral_proj hz hs)
  rw [F.spectral_mass hz hs, measureReal_def, hzero, ENNReal.toReal_zero]


theorem spectral_compl (hy : star Y = Y) (hs : MeasurableSet S) :
    F.spectral Y Sᶜ = 1 - F.spectral Y S := by
  apply eq_sub_of_add_eq
  have he : (fun s => chi Sᶜ s + chi S s) = fun _ => (1 : ℂ) := by
    funext s
    by_cases hm : s ∈ S <;> simp [chi, hm]
  unfold II1.spectral II1.fc
  rw [← F.borel.sum hy (validChi Y hs.compl) (validChi Y hs), he, F.borel.scalar hy, one_smul]


theorem spectral_eigen (hy : star Y = Y) (t : ℝ) :
    Y * F.spectral Y {t} = t • F.spectral Y {t} := by
  have h := F.borel.prod hy (validShift Y t) (validChi Y (measurableSet_singleton t))
  have z : (fun s => shift t s * chi {t} s) = fun _ => (0:ℂ) := by
    funext s
    by_cases hs : s = t <;> simp [shift,chi,hs]
  rw [z,F.borel.scalar hy,zero_smul,val_shift F hy,sub_mul,smul_mul_assoc,one_mul] at h
  exact sub_eq_zero.mp h.symm

theorem spectral_fix (hy : star Y = Y) (he : Y*K=t • K) : F.spectral Y {t} * K = K := by
  have ht : star (t • (1:M)) = t • (1:M) := by simp
  have hs : F.spectral (t • (1:M)) {t} = 1 := by
    have h := scalar_cut_zero F (measurableSet_singleton t).compl (by simp : t ∉ ({t} : Set ℝ)ᶜ)
    rw [spectral_compl F ht (measurableSet_singleton t),sub_eq_zero] at h
    exact h.symm
  have h : F.spectral Y {t} * K = K * F.spectral (t • (1:M)) {t} :=
    F.borel.intertwine hy ht (by rw [mul_smul_comm,mul_one,he])
      (validChi Y (measurableSet_singleton t)) (validChi _ (measurableSet_singleton t))
  rw [h,hs,mul_one]

theorem endpoint_meet {p r q : M} (hq : Projection q) (hp : Piece p q) (hr : Piece r q)
    (hy : star Y = Y) (h : Y = p+r-q) :
    let u := F.spectral Y {1}
    let w := F.spectral Y {-1}
    Piece u p ∧ Piece u r ∧ Piece w (q-p) ∧ Piece w (q-r) ∧
    F.tr Y = F.tr u - F.tr w := by
  intro u w
  have hu : Projection u := F.spectral_proj hy (measurableSet_singleton _)
  have hw : Projection w := F.spectral_proj hy (measurableSet_singleton _)
  have y1 : Y*u=u := (spectral_eigen F hy 1).trans (one_smul _ _)
  have yn : Y*w= -w := (spectral_eigen F hy (-1)).trans (neg_one_smul _ _)
  have qy : q*Y=Y := by rw [h,mul_sub,mul_add,hp.left,hr.left,hq.sq]
  have qu : q*u=u := by
    calc
      q*u = q*(Y*u) := by rw [y1]
      _ = u := by rw [← mul_assoc,qy,y1]
  have qw : q*w=w := by
    have e := congrArg (q * ·) yn
    change q*(Y*w) = q*(-w) at e
    rw [← mul_assoc,qy,yn,mul_neg,neg_inj] at e
    exact e.symm
  have eq := y1
  rw [h,sub_mul,add_mul,qu] at eq
  obtain ⟨pu,ru⟩ := sum_zero_proj F (hp.compl hq).proj (hr.compl hq).proj
    (show (q-p+(q-r))*u=0 by
      rw [add_mul,sub_mul,sub_mul,qu]
      linear_combination (norm := abel) -eq)
  rw [sub_mul,qu,sub_eq_zero] at pu ru
  have eq' := yn
  rw [h,sub_mul,qw] at eq'
  obtain ⟨pw,rw'⟩ := sum_zero_proj F hp.proj hr.proj
    (show (p+r)*w=0 by linear_combination (norm := abel) eq')
  have up := subOfFix hu hp.proj pu.symm
  have ur := subOfFix hu hr.proj ru.symm
  have wp := subOfFix hw (hp.compl hq).proj (by rw [sub_mul,qw,pw,sub_zero])
  have wr := subOfFix hw (hr.compl hq).proj (by rw [sub_mul,qw,rw',sub_zero])
  refine ⟨up,ur,wp,wr,?_⟩
  obtain ⟨a,ap,ar,ma,ta,_⟩ := U06.meet F hp.proj hr.proj
  have au : a=u := by
    have au : u*a=a := by
      apply spectral_fix F hy
      rw [h,sub_mul,add_mul,ap.left,ar.left,(ap.trans hp).left,one_smul,add_sub_cancel_right]
    exact au.symm.trans (ma u up ur).right
  obtain ⟨b,br,bp,mb,tb,_⟩ := U06.meet F (hr.compl hq).proj (hp.compl hq).proj
  have bw : b=w := by
    have bw : w*b=b := by
      have qb := (bp.trans (hp.compl hq)).left
      have b₁ := bp.left
      have b₂ := br.left
      rw [sub_mul,qb,sub_eq_self] at b₁ b₂
      apply spectral_fix F hy
      rw [h,sub_mul,add_mul,b₁,b₂,qb,zero_add,_root_.zero_sub,neg_one_smul]
    exact bw.symm.trans (mb w wr wp).right
  have eqR : (1-(q-p))*(q-r) = star ((1-r)*p) := by
    rw [star_mul,hp.proj.sa,star_sub,star_one,hr.proj.sa,
      sub_mul,one_mul,sub_mul,mul_sub,mul_sub,hq.sq,hr.left,hp.right,mul_sub,mul_one]
    abel
  rw [au] at ta
  rw [bw,eqR,F.rk_star,map_sub] at tb
  rw [h,map_sub,map_add]
  linarith
end Point

abbrev EndIndex := Fin 3 × Bool
def point (b : Bool) : ℝ := if b then 1 else -1
def atom (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (i : EndIndex) :=
  F.spectral (Tj W P a i.1) {point i.2}
def c (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) :=
  ∑ i, (F.tr (atom W P a i))^2
def m (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) :=
  ∑ i, F.tr (atom W P a i)
def G (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) :=
  W.Q a - ∑ i, atom W P a i

section Ends
variable (hP : Row W.X 1 P)
include hP
theorem ends (a j : Fin 3) :
    let u := atom W P a (j,true)
    let w := atom W P a (j,false)
    Piece u (R W P a 0) ∧ Piece u (R W P a j.succ) ∧
    Piece w (W.Q a - R W P a 0) ∧ Piece w (W.Q a - R W P a j.succ) ∧
    F.tr (Tj W P a j) = F.tr u - F.tr w :=
  endpoint_meet F (qHalf W a).1 (R_piece hP a 0) (R_piece hP a j.succ)
    (Tj_sa hP a j) (Tj_eq W P a j)

theorem atomPiece (a : Fin 3) (i : EndIndex) : Piece (atom W P a i) (W.Q a) := by
  rcases i with ⟨j,_|_⟩
  · exact (ends hP a j).2.2.1.trans ((R_piece hP a 0).compl (qHalf W a).1)
  · exact (ends hP a j).1.trans (R_piece hP a 0)

theorem v_le_c (a : Fin 3) : v F P ≤ c W P a := by
  rw [← traceT_sq hP a,c,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  rw [Fintype.sum_bool]
  have h : F.tr (Tj W P a j) = F.tr (atom W P a (j,true)) - F.tr (atom W P a (j,false)) :=
    (ends hP a j).2.2.2.2
  rw [h]
  nlinarith [mul_nonneg (F.traceFacts.nonneg (atomPiece hP a (j,true)).proj)
    (F.traceFacts.nonneg (atomPiece hP a (j,false)).proj)]

omit hP in
theorem m_sq (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) :
    m W P a ^ 2 ≤ 6 * c W P a := by
  let f (i : EndIndex) := F.tr (atom W P a i)
  let s := ∑ i, f i
  have hh : 0 ≤ ∑ i, (36 * f i ^ 2 - 12 * s * f i + s^2) := by
    exact Finset.sum_nonneg fun i _ => by nlinarith [sq_nonneg (6 * f i - s)]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,Finset.sum_const,Finset.card_univ,show Fintype.card EndIndex = 6 by decide,
    nsmul_eq_mul] at hh
  change s^2 ≤ 6 * ∑ i, f i ^ 2
  change 0 ≤ 36 * (∑ i, f i ^ 2) - 12 * s * s + (↑(6:ℕ):ℝ) * s^2 at hh
  norm_num at hh
  linarith


theorem atom_eigen (a : Fin 3) (i : EndIndex) :
    Tj W P a i.1 * atom W P a i = point i.2 • atom W P a i :=
  spectral_eigen F (Tj_sa hP _ _) _

theorem atom_kill (a : Fin 3) (i : EndIndex) (k : Fin 3) (hk : k ≠ i.1) :
    Tj W P a k * atom W P a i = 0 := by
  let p := atom W P a i
  let x := Tj W P a
  have hp : Piece p (W.Q a) := atomPiece hP _ _
  let f (j : Fin 3) := F.tr (star (x j*p) * (x j*p))
  have hn (j) : 0 ≤ f j := F.positive _
  have ht : ∑ j, f j = F.tr p := by
    have eq (j) : star (x j*p) * (x j*p) = p*(x j)^2*p := by
      rw [star_mul,hp.proj.sa,show star (x j) = x j from Tj_sa hP a j,pow_two]
      simp only [mul_assoc]
    simp only [f,eq,← map_sum,← Finset.sum_mul,← Finset.mul_sum,x,
      (clifford hP a).1,hp.right,hp.proj.sq]
  have he : f i.1 = F.tr p := by
    unfold f
    rw [show x i.1*p=point i.2 • p from atom_eigen hP a i]
    cases hi : i.2 <;> simp [point,hp.proj.sa,hp.proj.sq]
  rw [← Finset.add_sum_erase _ f (Finset.mem_univ i.1),he] at ht
  have hl := Finset.single_le_sum (f := f) (s := Finset.univ.erase i.1)
    (fun j _ => hn j) (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
  exact F.faithful _ (show f k = 0 by linarith [hn k])

theorem atom_family (a : Fin 3) : OrthogonalFamily (atom W P a) := by
  refine ⟨fun i => (atomPiece hP a i).proj,?_⟩
  intro i j hij
  have h := congrArg star (atom_eigen hP a i)
  rw [star_mul,(atomPiece hP a i).proj.sa,Tj_sa hP,star_smul,star_trivial,(atomPiece hP a i).proj.sa] at h
  have eq := congrArg (· * atom W P a j) h
  dsimp only at eq
  rw [mul_assoc,smul_mul_assoc] at eq
  by_cases hj : i.1 = j.1
  · rw [hj,atom_eigen hP a j,mul_smul_comm] at eq
    have hn : point j.2 ≠ point i.2 := by
      intro e'
      apply hij
      exact Prod.ext hj (by cases hi : i.2 <;> cases hk : j.2 <;> norm_num [hi,hk,point] at e' ⊢)
    exact (smul_eq_zero.mp (show (point j.2 - point i.2) •
      (atom W P a i * atom W P a j)=0 by rw [sub_smul,eq,sub_self])).resolve_left (sub_ne_zero.mpr hn)
  · rw [atom_kill hP _ _ _ hj,mul_zero] at eq
    exact (smul_eq_zero.mp eq.symm).resolve_left (by cases hi : i.2 <;> simp [point])

theorem sum_atom_piece (a : Fin 3) : Piece (∑ i, atom W P a i) (W.Q a) := by
  refine subOfFix (U01.finite_merge_II1 F (X := W.X) (atom_family hP a) Finset.univ).1 (qHalf W a).1 ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (atomPiece hP a i).left

theorem G_piece (a : Fin 3) : Piece (G W P a) (W.Q a) :=
  (sum_atom_piece hP a).compl (qHalf W a).1

theorem G_trace (a : Fin 3) : F.tr (G W P a) = 1/2 - m W P a := by
  rw [G,map_sub,map_sum,(qHalf W a).2,m]

theorem G_kill (a : Fin 3) (i : EndIndex) : G W P a * atom W P a i=0 := by
  rw [G,sub_mul,(atomPiece hP a i).left,Finset.sum_mul,Finset.sum_eq_single_of_mem i
    (Finset.mem_univ i),(atomPiece hP a i).proj.sq,sub_self]
  exact fun j _ h => (atom_family hP a).sep j i h


theorem G_comm_T (a k : Fin 3) : G W P a * Tj W P a k = Tj W P a k * G W P a := by
  rw [G,sub_mul,mul_sub,(Tj_corner W P a k).1,(Tj_corner W P a k).2,
    Finset.sum_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : k = i.1
  · subst k
    have h := congrArg star (atom_eigen hP a i)
    rw [star_mul,(atomPiece hP a i).proj.sa,Tj_sa hP,star_smul,star_trivial,(atomPiece hP a i).proj.sa] at h
    rw [h,atom_eigen hP]
  · have hz := congrArg star (atom_kill hP a i k h)
    rw [star_mul,(atomPiece hP a i).proj.sa,Tj_sa hP,star_zero] at hz
    rw [hz,atom_kill hP _ _ _ h]

theorem G_T_trace (a k : Fin 3) : F.tr (G W P a * Tj W P a k) = 0 := by
  rw [G_comm_T hP,G,mul_sub,(Tj_corner W P a k).2,Finset.mul_sum,
    Fintype.sum_prod_type,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  · rw [Fintype.sum_bool,atom_eigen hP a (k,true),atom_eigen hP a (k,false)]
    simp only [map_sub,map_add,map_smul,point,smul_eq_mul,ite_true,Bool.false_eq_true,
      ite_false,(ends hP a k).2.2.2.2]
    ring
  · intro j _ hj
    exact Finset.sum_eq_zero fun b _ => atom_kill hP a (j,b) k (Ne.symm hj)

theorem GR_piece (a : Fin 3) (l : Fin 4) :
    Piece (G W P a * R W P a l) (G W P a) ∧
    Piece (G W P a * R W P a l) (R W P a l) ∧
    F.tr (G W P a * R W P a l) = F.tr (G W P a) / 2 := by
  have hp := G_piece hP a
  have hr := R_piece hP a l
  have hc : G W P a * R W P a l = R W P a l * G W P a := by
    apply smul_right_injective M (by norm_num : (2:ℝ) ≠ 0)
    dsimp only
    rw [← mul_smul_comm,← smul_mul_assoc,hadamard hP,mul_add,add_mul,hp.right,hp.left,
      Finset.mul_sum,Finset.sum_mul]
    simp only [mul_smul_comm,smul_mul_assoc,G_comm_T hP]
  have h : Projection (G W P a * R W P a l) := by
    refine ⟨?_,by rw [star_mul,hp.proj.sa,hr.proj.sa,← hc]⟩
    rw [mul_assoc,← mul_assoc (R W P a l),← hc,mul_assoc (G W P a) (R W P a l) (R W P a l),hr.proj.sq,
      ← mul_assoc,hp.proj.sq]
  refine ⟨subOfFix h hp.proj (by rw [← mul_assoc,hp.proj.sq]),
    subOfFix h hr.proj (by rw [hc,← mul_assoc,hr.proj.sq]),?_⟩
  have ht := congrArg (fun x => F.tr (G W P a * x)) (hadamard hP a l)
  simp only [mul_smul_comm,mul_add,hp.right,Finset.mul_sum,map_add,map_smul,map_sum,
    G_T_trace hP,mul_zero,smul_zero,Finset.sum_const_zero,add_zero,smul_eq_mul] at ht
  linarith


theorem GR_disjoint (a : Fin 3) (l k : Fin 4) (hlk : l ≠ k) :
    NoMeet (G W P a * R W P a l) (G W P a * R W P a k) := by
  intro u hul huk
  have ul := hul.trans (GR_piece hP a l).2.1
  have uk := huk.trans (GR_piece hP a k).2.1
  have ug := hul.trans (GR_piece hP a l).1
  have uq := ug.trans (G_piece hP a)
  suffices ∃ i : EndIndex, Tj W P a i.1 * u = point i.2 • u by
    obtain ⟨i,hi⟩ := this
    have h : atom W P a i * u = u := spectral_fix F (Tj_sa hP _ _) hi
    calc
      u = G W P a * (atom W P a i * u) := by rw [h,ug.left]
      _ = 0 := by rw [← mul_assoc,G_kill hP,zero_mul]
  cases l using Fin.cases with
  | zero =>
    cases k using Fin.cases with
    | zero => exact (hlk rfl).elim
    | succ j =>
      exact ⟨(j,true),by simp only [Tj_eq,sub_mul,add_mul,ul.left,uk.left,uq.left,
        add_sub_cancel_right,point,ite_true,one_smul]⟩
  | succ l =>
    cases k using Fin.cases with
    | zero =>
      exact ⟨(l,true),by simp only [Tj_eq,sub_mul,add_mul,ul.left,uk.left,uq.left,
        add_sub_cancel_right,point,ite_true,one_smul]⟩
    | succ k =>
      obtain ⟨j,hj,hjl,hjk⟩ := (show ∀ i k : Fin 3, i.succ ≠ k.succ →
        ∃ j : Fin 3, ({0,j.succ,i.succ,k.succ} : Finset (Fin 4)) = Finset.univ ∧
        j.succ ≠ i.succ ∧ j.succ ≠ k.succ by decide) l k hlk
      have hs := R_sum hP a
      rw [← hj,Finset.sum_insert (by simp [Ne.symm (Fin.succ_ne_zero j), Ne.symm (Fin.succ_ne_zero l), Ne.symm (Fin.succ_ne_zero k)]),Finset.sum_insert (by simp [hjl,hjk]),
        Finset.sum_insert (by simp [hlk]),Finset.sum_singleton] at hs
      have he := congrArg (· * u) hs
      simp only [add_mul,ul.left,uk.left,smul_mul_assoc,uq.left,two_smul] at he
      refine ⟨(j,false),?_⟩
      simp only [Tj_eq,sub_mul,add_mul,uq.left,point,Bool.false_eq_true,ite_false,neg_one_smul]
      linear_combination (norm := abel) he
end Ends

