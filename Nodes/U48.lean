import Approved
import Nodes.U01
import Nodes.U31
import Nodes.U36
import Nodes.U47

/-! U48 · 上册 §14.1–14.4。行质量 r 一律用全迹表示。 -/
open Compression Compression.Book Compression.Library Filter
open scoped Topology
namespace Compression.Work.U48
noncomputable section
set_option autoImplicit false
universe u
variable {M : Type u} [CStarAlgebra M]

section Algebra
variable {a b c p q x y Y : M}

private theorem perp (h : p * q = 0) (hx : x * p = x) (hy : q * y = y) :
    x * y = 0 := by
  rw [← hx, ← hy, mul_assoc, ← mul_assoc p, h, zero_mul, mul_zero]

private theorem summands (ha : Projection a) (hb : Projection b) (h : a * b = 0) :
    Piece a (a+b) ∧ Piece b (a+b) := by
  have k := rev_prod ha hb h
  exact ⟨⟨ha, by rw [mul_add, ha.sq, h, add_zero], by rw [add_mul, ha.sq, k, add_zero]⟩,
    ⟨hb, by rw [mul_add, k, hb.sq, zero_add], by rw [add_mul, h, hb.sq, zero_add]⟩⟩

private theorem shrink (h : Piece a p) (z : p * Y * b = 0) : a * Y * b = 0 := by
  rw [← h.right, mul_assoc a, mul_assoc a, z, mul_zero]

private theorem zero_subpiece (h : Piece a p) (z : comp p Y = 0) : comp a Y = 0 := by
  rw [← comp_in h.right h.left, z, comp, mul_zero, zero_mul]

private theorem zero_sum (hy : star Y = Y) (ha : Projection a) (hb : Projection b)
    (za : comp a Y = 0) (zb : comp b Y = 0) (ab : a * Y * b = 0) :
    comp (a+b) Y = 0 := by
  have ba : b * Y * a = 0 := by
    simpa only [star_mul, ha.sa, hb.sa, hy, star_zero, mul_assoc] using congrArg star ab
  unfold comp at *
  rw [add_mul, add_mul, mul_add, mul_add, za, ab, ba, zb, add_zero, add_zero]

private theorem triple (ha : Projection a) (hb : Projection b) (hc : Projection c)
    (ab : a*b = 0) (ac : a*c = 0) (bc : b*c = 0) (tot : a+b+c = p) :
    Partition p ![a,b,c] := by
  constructor
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · intro i j ne
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (ne rfl) | exact ab | exact ac | exact bc
            | exact rev_prod ha hb ab | exact rev_prod ha hc ac | exact rev_prod hb hc bc
  · simpa [Fin.sum_univ_succ, add_assoc] using tot

/-- 两个正交角逐色相加，所有跨角乘积均消失。 -/
private theorem join3 {d e f : M} (hp : Projection p) (hq : Projection q) (pq : p*q = 0)
    (A : Partition p ![a,b,c]) (B : Partition q ![d,e,f]) :
    Partition (p+q) ![a+d,b+e,c+f] := by
  let U : Fin 3 → M := ![a,b,c]
  let V : Fin 3 → M := ![d,e,f]
  have cross (i j) : U i * V j = 0 := perp pq (A.right i) (B.left j)
  have back (i j) : V i * U j = 0 := perp (rev_prod hp hq pq) (B.right i) (A.left j)
  have eq : ![a+d,b+e,c+f] = fun i => U i + V i := by
    funext i
    fin_cases i <;> rfl
  rw [eq]
  refine ⟨fun i => merge_proj (A.proj i) (B.proj i) (cross i i), ?_, ?_⟩
  · intro i j ne
    have uu : U i * U j = 0 := A.sep i j ne
    have vv : V i * V j = 0 := B.sep i j ne
    rw [add_mul, mul_add, mul_add, uu, vv, cross, back, add_zero, add_zero]
  · rw [Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) A.tot B.tot

private theorem remainder (hp : Projection p) (ha : Piece a p) (hb : Piece b p)
    (ab : a*b = 0) : Piece (p-a-b) (p-a) := by
  have k : Piece b (p-a) := ⟨hb.proj,
    by rw [mul_sub, hb.right, rev_prod ha.proj hb.proj ab, sub_zero],
    by rw [sub_mul, hb.left, ab, sub_zero]⟩
  exact k.compl (ha.compl hp).proj

end Algebra

variable [WStarAlgebra M] {F : II1 M} {X : Fin 3 → M}

/-! ### §14.3–14.4 在同一层中合并投影 -/

section Blocks
variable {P Q R L Y G RW LW : M} {W : Finset ℝ}

/-- 例外谱与整个 Q 的矩形为零，故可在前两色分别添回 RW、LW。 -/
private theorem add_exceptional {A B C : M}
    (hy : star Y = Y) (ex : U31.ExceptionalSplit F P Y G W RW LW)
    (eq : Q = P - (RW+LW)) (part : Partition Q ![A,B,C])
    (za : comp A Y = 0) (zb : comp B Y = 0) (zc : comp C Y = 0) :
    Partition P ![RW+A,LW+B,C] ∧ ∀ i, comp (![RW+A,LW+B,C] i) Y = 0 := by
  subst Q
  have hW := merge_proj ex.pieceR.proj ex.pieceL.proj ex.orth
  have h0 : Projection (0 : M) := ⟨zero_mul _, star_zero _⟩
  have ep := triple ex.pieceR.proj ex.pieceL.proj h0 ex.orth (mul_zero _) (mul_zero _)
    (add_zero (RW+LW))
  have orth : (RW+LW) * (P-(RW+LW)) = 0 := by
    rw [add_mul, ex.orthRQ, ex.orthLQ, add_zero]
  have pa : Piece A (P-(RW+LW)) := ⟨part.proj 0, part.right 0, part.left 0⟩
  have pb : Piece B (P-(RW+LW)) := ⟨part.proj 1, part.right 1, part.left 1⟩
  constructor
  · have h := join3 hW ex.pieceQ.proj orth ep part
    rw [zero_add, show RW+LW+(P-(RW+LW)) = P by abel] at h
    exact h
  · intro i
    fin_cases i
    · exact zero_sum hy ex.pieceR.proj pa.proj ex.zeroR za (pa.restrict ex.crossYQ_R)
    · exact zero_sum hy ex.pieceL.proj pb.proj ex.zeroL zb (pb.restrict ex.crossYQ_L)
    · exact zc

omit [WStarAlgebra M] in
/-- 先合并未用两排和下活动行，再逐色加上辅助分解。 -/
private theorem inner_blocks {Z V A B D N U₁ U₂ : M}
    (hR : Projection R) (hL : Projection L) (rl : R*L = 0) (hy : star Y = Y)
    (pz : Piece Z R) (pv : Piece V L) (pa : Piece A R) (pb : Piece B L)
    (old : (Z+V)*(A+B) = 0) (zr : comp (R-Z) Y = 0) (zl : comp L Y = 0)
    (pd : Projection D) (pn : Projection N) (pu : Projection U₁) (pt : Projection U₂)
    (dn : D*N = 0) (du : D*U₁ = 0) (dt : D*U₂ = 0)
    (nu : N*U₁ = 0) (nt : N*U₂ = 0) (ut : U₁*U₂ = 0)
    (cover : D+N+U₁+U₂ = A+B+Z)
    (zd : comp D Y = 0) (zn : comp N Y = 0) (zu : comp U₁ Y = 0) (zt : comp U₂ Y = 0)
    (outN : (R+L-(Z+V)-(A+B))*Y*N = 0)
    (out₁ : (R+L-(Z+V)-(A+B))*Y*U₁ = 0)
    (out₂ : (R+L-(Z+V)-(A+B))*Y*U₂ = 0)
    (ny : N*Y*U₁ = 0) (ody : (Z+V)*Y*D = 0) :
    let R₀ := R-Z-A
    let L₀ := L-V-B
    Partition (R+L) ![R₀+(N+U₁),L₀+U₂,V+D] ∧
      comp (R₀+(N+U₁)) Y = 0 ∧ comp (L₀+U₂) Y = 0 ∧ comp (V+D) Y = 0 := by
  have zv := perp rl pz.right pv.left
  have ab := perp rl pa.right pb.left
  obtain ⟨zo,vo⟩ := summands pz.proj pv.proj zv
  obtain ⟨ap,bp⟩ := summands pa.proj pb.proj ab
  have za := perp old zo.right ap.left
  have vb := perp old vo.right bp.left
  let R₀ := R-Z-A
  let L₀ := L-V-B
  have rr : Piece R₀ (R-Z) := remainder hR pz pa za
  have ll : Piece L₀ (L-V) := remainder hL pv pb vb
  have r := rr.trans (pz.compl hR)
  have l := ll.trans (pv.compl hL)
  have sep := perp rl r.right l.left
  have rv := perp rl r.right pv.left
  have lv : L₀*V = 0 := by
    rw [← ll.right, mul_assoc, sub_mul L V V, pv.left, pv.proj.sq, sub_self, mul_zero]
  have outside : R₀+L₀ = R+L-(Z+V)-(A+B) := by unfold R₀ L₀; abel
  obtain ⟨ro,lo⟩ := summands r.proj l.proj sep
  rw [outside] at ro lo
  have free := triple r.proj l.proj pv.proj sep rv lv (rfl : R₀+L₀+V = _)
  have freeP := merge_proj (merge_proj r.proj l.proj sep) pv.proj
    (by rw [add_mul, rv, lv, add_zero])
  have nup := merge_proj pn pu nu
  have ndu : D*(N+U₁) = 0 := by rw [mul_add, dn, du, add_zero]
  have aux := triple nup pt pd (by rw [add_mul, nt, ut, add_zero])
    (rev_prod pd nup ndu) (rev_prod pd pt dt)
    (show N+U₁+U₂+D = A+B+Z by rw [← cover]; abel)
  have zP : Z*(A+B) = 0 := by rw [← zo.right, mul_assoc, old, mul_zero]
  have abP := merge_proj pa.proj pb.proj ab
  have auxP := merge_proj abP pz.proj (rev_prod pz.proj abP zP)
  have total : R₀+L₀+V+(A+B+Z) = R+L := by rw [outside]; abel
  have inc : Piece (A+B+Z) (R+L) := by
    obtain ⟨rq,lq⟩ := summands hR hL rl
    have a := pa.trans rq
    have b := pb.trans lq
    have z := pz.trans rq
    exact ⟨auxP, by rw [add_mul, add_mul, a.right, b.right, z.right],
      by rw [mul_add, mul_add, a.left, b.left, z.left]⟩
  have orth : (R₀+L₀+V)*(A+B+Z) = 0 := by
    rw [show R₀+L₀+V = R+L-(A+B+Z) from eq_sub_of_add_eq total,
      sub_mul, inc.left, auxP.sq, sub_self]
  refine ⟨total ▸ join3 freeP auxP orth free aux, ?_, ?_, ?_⟩
  · exact zero_sum hy r.proj nup (zero_subpiece rr zr) (zero_sum hy pn pu zn zu ny)
      (by rw [mul_add, shrink ro outN, shrink ro out₁, add_zero])
  · exact zero_sum hy l.proj pt (zero_subpiece l zl) zt (shrink lo out₂)
  · exact zero_sum hy pv.proj pd (zero_subpiece pv zl) zd (shrink vo ody)


/-- 式 (14.1) 及第 105 页的迹复算。因 r 是全迹，半角的两等份各为 1/4。 -/
theorem three_blocks {a : U37.MomentData 3} {s : U37.ScalarModel a}
    {E p q e z w D U₁ U₂ : M} {r width loss : ℝ}
    (hy : star (comp P (X 2)) = comp P (X 2)) (tp : F.tr P = 1/2)
    (ex : U31.ExceptionalSplit F P (comp P (X 2)) G W RW LW)
    (eq : Q = P-(RW+LW))
    (rows : U35.Rows F (comp P (X 2)) Q R L width loss)
    (pair : U36.ActivePair F R L (comp P (X 2)) E p q) (te : F.tr E = r)
    (aux : U47.AuxLemmaOut s F R L (comp P (X 2))
      (p*star p + q*star q) 0 (p*star p) r e z w D U₁ U₂) :
    let T := L * comp P (X 2) * R
    let R₀ := R - p*star p - s.R_z R T z
    let L₀ := L - q*star q - s.L_z R T z
    let J₁ := RW + R₀ + U46.N_A s R T z + U₁
    let J₂ := LW + L₀ + U₂
    let d := q*star q + D
    Side X P ![J₁,J₂,d] ∧ F.tr J₁ = 1/4-2*r ∧ F.tr J₂ = 1/4-5*r ∧ F.tr d = 7*r := by
  have g := aux.rows.group.realization
  obtain ⟨part,za,zb,zc⟩ := inner_blocks rows.projR rows.projL rows.orth hy
    pair.pPiece pair.qPiece g.pieceR g.pieceL aux.oldP pair.unusedR rows.zero
    aux.projD aux.projN aux.proj₁ aux.proj₂ aux.orthDN aux.orthD₁ aux.orthD₂
    aux.orthN₁ aux.orthN₂ aux.orth₁₂ aux.cover aux.zeroD aux.zeroN aux.zero₁ aux.zero₂
    aux.outN aux.out₁ aux.out₂ aux.nY₁ aux.oldYd
  rw [rows.split] at part
  obtain ⟨all,kill⟩ := add_exceptional hy ex eq part za zb zc
  refine ⟨?_, ?_⟩
  · simp only [add_assoc] at all kill ⊢
    exact ⟨all,kill⟩
  · have hq := congrArg F.tr eq
    rw [map_sub, map_add] at hq
    obtain ⟨tr,tl,_⟩ := g.traces F
    simp only [map_add, map_sub, tr, tl, pair.trP, pair.trQ, te, aux.rows.traceSource,
      aux.traceN, aux.trace₁, aux.trace₂, aux.traceD, Nat.cast_ofNat]
    constructor
    · linarith only [hq, rows.half, ex.equal, tp]
    constructor
    · linarith only [hq, rows.half, rows.equal, ex.equal, tp]
    · ring

end Blocks


/-! ### §14.2–14.3 从全迹窗下界得到活动行和辅助行的全部输入 -/

/-- 选活动源并验证 (13.1)。旧组迹为 2r，外部投影为零。 -/
theorem active_inputs {Q R L Y : M} {width loss r δ ε : ℝ} {W : Fin 6 → M}
    {a : U37.MomentData 3} (rows : U35.Rows F Y Q R L width loss)
    (hy : star Y = Y) (hr : 0 < r) (rank : F.rk (comp R Y) < r)
    (small : ‖comp R Y‖ < δ) (win : ∀ i, Piece (W i) R)
    (sep : Pairwise fun i j => W i * W j = 0)
    (red : ∀ i, W i * U35.S R L Y = U35.S R L Y * W i)
    (narrow : ∀ i, ‖(U35.S R L Y - a.d i ^ 2 • R) * W i‖ ≤ ε)
    (tol : U40.windowError 3 ε ≤ U40.tolEps a)
    (mass : ∀ i, 27*r < F.tr (W i)) :
    ∃ E p q, U36.ActivePair F R L Y E p q ∧ F.tr E = r ∧
      U46.Windows F a R L Y (p*star p + q*star q) 0 r ε W ∧
      Piece (p*star p) (p*star p + q*star q) ∧ F.tr (p*star p) = r ∧
      F.tr (comp (p*star p) Y) = 0 ∧
      (R+L-(p*star p + q*star q))*Y*(p*star p) = 0 ∧ ‖comp (p*star p) Y‖ < δ := by
  have room : r < F.tr R :=
    (show r < 27*r by linarith).trans ((mass 0).trans_le (F.piece_trace (win 0) rows.projR))
  obtain ⟨E,hE,te⟩ := F.cuts rows.projR r hr.le room.le
  obtain ⟨p,q,pair,_⟩ := U36.of_rows F rows hE.proj (rank.le.trans_eq te.symm)
    (te.trans_le room.le)
  have hp := pair.pPiece.proj
  have hq := pair.qPiece.proj
  have zo := (summands hp hq pair.projOrth).1
  have hold : F.tr (p*star p + q*star q) = 2*r := by
    rw [map_add, pair.trP, pair.trQ, te, two_mul]
  have hz : comp (p*star p) Y = comp R Y := by
    calc
      _ = p * (star p * Y * p) * star p := by simp only [comp, mul_assoc]
      _ = comp R Y := by rw [← pair.hEqY, ← pair.recoverH]
  refine ⟨E,p,q,pair,te,?_,zo,pair.trP.trans te,?_,pair.externalQ.1,?_⟩
  · refine ⟨rows.projR, rows.projL, rows.orth, hy, by rw [rows.split, rows.reduce],
      rows.zero, rows.normS, merge_proj hp hq pair.projOrth, pair.coverH.trans zo,
      ⟨zero_mul _, star_zero _⟩, hr, win, sep, fun i => (red i).symm, narrow, tol, ?_⟩
    intro i
    rw [hold, map_zero]
    linarith only [mass i]
  · rw [hz]
    exact rows.trace
  · rwa [hz]

private theorem eventual_accuracy {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, 2 * (2:ℝ)^(-(k:ℤ)) + (2:ℝ)^(-(2*(k:ℤ))) + 2*(ε/4) ≤ ε := by
  have lim : Tendsto (fun k => 2 * U35.width k + (U35.width k)^2) atTop (𝓝 0) := by
    simpa using (U35.width_zero.const_mul 2).add (U35.width_zero.pow 2)
  filter_upwards [lim.eventually (gt_mem_nhds (half_pos he))] with k hk
  have pow : (2:ℝ)^(-(2*(k:ℤ))) = (U35.width k)^2 := by
    rw [U35.width, two_mul, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), sq]
  rw [pow]
  change 2 * U35.width k + (U35.width k)^2 + 2*(ε/4) ≤ ε
  change 2 * U35.width k + (U35.width k)^2 < ε/2 at hk
  linarith

section Sequence
variable {J₀ p U u : M} {cols : Fin 2 → M} {flag : Scale F p U}
  {Alg : NonUnitalStarSubalgebra ℂ M} {φ : ℕ → ℕ} {ν : (ℝ → ℝ) → ℝ}

/-- 先固定开窗与质量，再用同一个 k 同时实现秩、范数和六个窗口的要求。 -/
theorem select_layer {W : Finset ℝ} {vs : ℕ → ℝ → ℝ}
    {C : ∀ k, U35.CellGraphInput F X p u cols k W (vs k)}
    {d : Fin 6 → ℝ} {δ ε : ℝ}
    (seq : U35.Complete ν C) (hd : Function.Injective d) (int : U35.Interior ν W d)
    (hδ : 0 < δ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < 1/100 ∧ ∃ k : ℕ,
      F.rk (C k).error < r ∧ ‖(C k).error‖ < δ ∧
      ∃ D : Fin 6 → M,
        let S := U35.S (C k).R (C k).L (U34.Yv F X p u cols (vs k))
        (∀ i, Piece (D i) (C k).R) ∧ (Pairwise fun i j => D i * D j = 0) ∧
        (∀ i, D i * S = S * D i) ∧
        (∀ i, ‖(S - d i ^ 2 • (C k).R) * D i‖ ≤ ε) ∧
        (∀ i, 27*r < F.tr (D i)) := by
  obtain ⟨O,_,a,ha,usable⟩ := seq.windows_for hd int (show 0 < ε/4 by positivity)
  -- U35 的下界针对 2 * F.tr，换成全迹下界后才选 r。
  let a₀ := a/2
  let r := min (a₀/28) (1/200)
  have hr : 0 < r := by unfold r a₀; positivity
  have budget : 27*r < a₀ := by
    have upper : r ≤ a₀/28 := min_le_left _ _
    linarith only [hr,upper]
  have small : r < 1/100 := (min_le_right _ _).trans_lt (by norm_num)
  have rk := seq.errors.rank.eventually (gt_mem_nhds (show 0 < 2*r by positivity))
  have hn := seq.errors.norm.eventually (gt_mem_nhds hδ)
  obtain ⟨k,hk,herr,hwin,hacc⟩ :=
    (rk.and (hn.and (usable.and (eventual_accuracy he)))).exists
  change 2 * F.rk (C k).error < 2*r at hk
  refine ⟨r,hr,small,k,by linarith only [hk],herr,fun i => (C k).R_win (O i),
    fun i => (hwin.window i).pieceR, hwin.orth, fun i => (hwin.window i).commS,
    fun i => (hwin.estimate i).trans hacc, ?_⟩
  intro i
  exact budget.trans (by unfold a₀; linarith only [hwin.mass i])


variable (hX : SymInput F.tr X)
  (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)
include hX h

/-- 有限支撑时由 U31 的完整例外谱配对直接补一个零投影。 -/
theorem finite_support_rawSix (hφ : StrictMono φ) (lim : U30.GridLimit F X p u cols φ ν)
    (hs : (U30.supportSet ν).Finite) : RawSix X :=
  U31.finite_support_rawSix hX h hφ lim hs

/-- 无限支撑时，六点模型及其两个门槛均在选取实际层之前固定。 -/
theorem infinite_support_rawSix (hφ : StrictMono φ) (lim : U30.GridLimit F X p u cols φ ν)
    (hs : (U30.supportSet ν).Infinite) : RawSix X := by
  let W : Finset ℝ := {0,1}
  obtain ⟨d,hd,mem,_⟩ := U30.infinite_support hs W.finite_toSet 6
  have hb : ∀ i, 0 < d i ∧ d i < 1 := fun i => (mem i).1.2
  have int : U35.Interior ν W d :=
    fun i => ⟨(mem i).1.1,(hb i).1,(hb i).2,(mem i).2⟩
  obtain ⟨δ,ε,hδ,he,tol,solve⟩ := U47.aux_row_lemma_equal.{u} d hd hb
  obtain ⟨vs,C,seq⟩ := U35.complete_sequence hX h (show 0 ∈ W by simp [W]) hφ lim
  obtain ⟨r,hr,_,k,rk,small,D,win,sep,red,narrow,mass⟩ := select_layer seq hd int hδ he
  -- 以下所有对象均来自 k 层的同一个实际符号。
  obtain ⟨hv,exactLayer⟩ := seq.exactLayer k
  obtain ⟨w,G,chart⟩ := (U12.forVaryingHalf F hX h hv).1
  obtain ⟨RW,LW,ex⟩ := U31.exceptionalSplit_of_chart hX h hv exactLayer chart
  have assm := seq.assembly k
  have eq := assm.complement
  rw [U34.Yv, ← ex.sum] at eq
  have hy := chart.chart.y_sa (hX 2).1
  obtain ⟨E,P,Q,pair,te,windows,piece,tz,trace,external,norm⟩ :=
    active_inputs (a := U46.equalMomentData d hd hb) assm.rows hy hr rk small
      win sep red narrow tol mass
  obtain ⟨e,z,v,dA,U₁,U₂,aux⟩ := solve F windows piece tz trace external norm
  have side := (three_blocks (X := X) hy chart.halfTrace ex eq assm.rows pair te aux).1
  exact ⟨_,_,w,_,chart.chart,side⟩

end Sequence

/-- §14.1–14.4。任意迹零对称三元组都有一张镜像图和一侧三分解。 -/
theorem result (F : II1 M) : ∀ X : Fin 3 → M, SymInput F.tr X → RawSix X := by
  intro X hX
  obtain ⟨J₀,p,cols,U,flag,Alg,u,h,_⟩ := U12.result F hX
  obtain ⟨φ,_,ν,hφ,_,_,lim,_⟩ :=
    U30.result hX h (fun _ _ => 0) (fun _ => ⟨0, fun _ => by simp⟩)
  rcases (U30.supportSet ν).finite_or_infinite with hs | hs
  · exact finite_support_rawSix hX h hφ lim hs
  · exact infinite_support_rawSix hX h hφ lim hs

end
end Compression.Work.U48
