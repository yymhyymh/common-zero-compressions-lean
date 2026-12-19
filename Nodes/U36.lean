import Approved
import Nodes.U07
import Nodes.U35

/-! U36 · 上册 §11.2。先选覆盖 H 的 p，再在 L 中补齐 Tp 的极因子。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U36

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {R L Y e p q : M}

/-- 同源活动列。第二列的动作只在两行压缩内确定，外部矩形另列。 -/
structure ActivePair (F : II1 M) (R L Y e p q : M) : Prop where
  pIso : star p * p = e
  qIso : star q * q = e
  pSrc : p * e = p
  qSrc : q * e = q
  pPiece : Piece (p * star p) R
  qPiece : Piece (q * star q) L
  orth : star p * q = 0
  projOrth : (p * star p) * (q * star q) = 0
  frame : U07.ColFrame e ![p, q]
  frameProj : U07.frameProj ![p, q] = p * star p + q * star q
  trP : F.tr (p * star p) = F.tr e
  trQ : F.tr (q * star q) = F.tr e
  coverH : Piece (F.ls (comp R Y)) (p * star p)
  recoverH : comp R Y = p * (star p * comp R Y * p) * star p
  hCorner : InCorner e (star p * comp R Y * p)
  hSa : star (star p * comp R Y * p) = star p * comp R Y * p
  hEqY : star p * comp R Y * p = star p * Y * p
  hTrace : F.tr (star p * comp R Y * p) = 0
  hNorm : ‖star p * comp R Y * p‖ ≤ ‖comp R Y‖
  unusedR : comp (R - p * star p) Y = 0
  sCorner : InCorner e (F.modulus (L * Y * R * p))
  sSa : star (F.modulus (L * Y * R * p)) = F.modulus (L * Y * R * p)
  sPos : Library.Pos (F.modulus (L * Y * R * p))
  sLe : ‖L * Y * R‖ ≤ 1 → Library.Pos (e - F.modulus (L * Y * R * p))
  TpEq : L * Y * R * p = q * F.modulus (L * Y * R * p)
  qTpEq : star q * (L * Y * R) * p = F.modulus (L * Y * R * p)
  actP : (R + L) * Y * p =
    p * (star p * comp R Y * p) + q * F.modulus (L * Y * R * p)
  actP_of_reduce : (R + L) * Y = Y * (R + L) →
    Y * p = p * (star p * comp R Y * p) + q * F.modulus (L * Y * R * p)
  compQ : (p * star p + q * star q) * Y * q = p * F.modulus (L * Y * R * p)
  externalQ :
    (R + L - (p * star p + q * star q)) * Y * (p * star p) = 0 ∧
    (R + L - (p * star p + q * star q)) * Y * (p * star p + q * star q) =
      (R - p * star p) * Y * (q * star q)
  coordsY : U07.coords ![p, q] ![p, q] Y =
    ![![star p * comp R Y * p, F.modulus (L * Y * R * p)],
      ![F.modulus (L * Y * R * p), 0]]

section Algebra
omit [WStarAlgebra M]
variable {a b x y : M}

private theorem perp (h : a * b = 0) (hx : x * a = x) (hy : b * y = y) : x * y = 0 := by
  rw [← hx, ← hy, ← mul_assoc, mul_assoc x, h, mul_zero, zero_mul]

private theorem star_fix (ha : Projection a) (h : a * x = x) : star x * a = star x := by
  simpa only [star_mul, ha.sa] using congrArg star h

private theorem coord_comp (ha : Projection a) (hx : a * x = x) (hy : a * y = y) (z : M) :
    star x * comp a z * y = star x * z * y := by
  rw [comp, mul_assoc (star x), mul_assoc (a * z), hy, ← mul_assoc, ← mul_assoc, star_fix ha hx]

private theorem column_norm (he : Projection e) (hp : star p * p = e) : ‖p‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := p)
  rw [hp] at h
  nlinarith [U35.proj_norm he]

private theorem mul_contract (x : M) (hy : ‖y‖ ≤ 1) : ‖x * y‖ ≤ ‖x‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) hy)

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

private theorem corner_bound (he : Projection e) (hc : InCorner e x)
    (hs : star x = x) (hn : ‖x‖ ≤ 1) : Library.Pos (e - x) := by
  have h := CStarAlgebra.conjugate_le_norm_smul (a := e) (b := x) hs
  rw [he.sa, hc.1, hc.2, he.sq] at h
  have ne : 0 ≤ e := by simpa only [he.sa, he.sq] using star_mul_self_nonneg e
  have bound : 0 ≤ e - x := sub_nonneg.mpr (h.trans
    ((smul_le_smul_of_nonneg_right hn ne).trans_eq (one_smul ℝ e)))
  have sa : IsSelfAdjoint (CFC.sqrt (e - x)) := .of_nonneg CFC.sqrt_nonneg
  exact ⟨CFC.sqrt (e - x), by rw [sa, CFC.sqrt_mul_sqrt_self _ bound]⟩

end Algebra

/-- 把已有支撑 a 扩到指定迹，保留它在新投影中的包含关系。 -/
private theorem enlarge {a : M} (hR : Projection R) (ha : Piece a R)
    (lo : F.tr a ≤ F.tr e) (hi : F.tr e ≤ F.tr R) :
    ∃ P, Piece P R ∧ Piece a P ∧ F.tr P = F.tr e := by
  obtain ⟨b, hb, ht⟩ := F.cuts (ha.compl hR).proj (F.tr e - F.tr a)
    (sub_nonneg.mpr lo) (by rw [map_sub]; exact sub_le_sub hi le_rfl)
  have ab : a * b = 0 := by
    rw [← hb.left, ← mul_assoc, mul_sub, ha.right, ha.proj.sq, sub_self, zero_mul]
  have ba : b * a = 0 := by
    simpa only [star_mul, ha.proj.sa, hb.proj.sa, star_zero] using congrArg star ab
  exact ⟨a + b, ha.grow hb hR, ⟨ha.proj, by rw [mul_add, ha.proj.sq, ab, add_zero],
    by rw [add_mul, ha.proj.sq, ba, add_zero]⟩, by rw [map_add, ht, add_sub_cancel]⟩

/-- 补齐极因子。补列的源是 e - rs(x)，所以它乘 |x| 为零，包括 x = 0 时。 -/
theorem complete_polar {x : M} (he : Projection e) (hL : Projection L)
    (xe : x * e = x) (lx : L * x = x) (cap : F.tr e ≤ F.tr L) :
    ∃ q, EquivBy e (q * star q) q ∧ Piece (q * star q) L ∧
      InCorner e (F.modulus x) ∧ x = q * F.modulus x := by
  let v := (F.pol x).v
  have hr := (F.rs_spec x).least e he xe
  have hl := (F.ls_spec x).least L hL lx
  have rem := (hr.compl he).proj
  have budget : F.tr (e - F.rs x) ≤ F.tr (L - F.ls x) := by
    rw [map_sub, map_sub, show F.tr (F.ls x) = F.tr (F.rs x) from F.rk_right x]
    exact sub_le_sub cap le_rfl
  obtain ⟨b, hb, tb⟩ := F.cuts (hl.compl hL).proj _ (F.traceFacts.nonneg rem) budget
  obtain ⟨u, hu⟩ := F.equivOfTrace rem hb.proj tb.symm
  have lv : F.ls x * v = v := (F.pol x).unit
  have vr : v * F.rs x = v := (mul_assoc v (star v) v).symm.trans lv
  have lu : (L - F.ls x) * u = u := by
    rw [← hu.onDst, ← mul_assoc, hb.left]
  have vu : star v * u = 0 := perp
    (by rw [mul_sub, hl.right, hl.proj.sq, sub_self]) (star_fix hl.proj lv) lu
  have uv : star u * v = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star vu
  have ur : u * F.rs x = 0 := by
    rw [← hu.onSrc, mul_assoc, sub_mul, hr.left, hr.proj.sq, sub_self, mul_zero]
  have uv' : u * star v = 0 := by
    have rv : F.rs x * star v = star v := by
      simpa only [star_mul, hr.proj.sa] using congrArg star vr
    rw [← rv, ← mul_assoc, ur, zero_mul]
  have vu' : v * star u = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star uv'
  have src : star (v + u) * (v + u) = e := by
    rw [star_add, add_mul, mul_add, mul_add, vu, uv, add_zero, zero_add, hu.initial]
    exact add_sub_cancel _ _
  have dst : (v + u) * star (v + u) = F.ls x + b := by
    rw [star_add, add_mul, mul_add, mul_add, vu', uv', add_zero, zero_add, hu.final]
    rfl
  have ve : v * e = v := by rw [← vr, mul_assoc, hr.right]
  have ue : u * e = u := by rw [← hu.onSrc, mul_assoc, (hr.compl he).right]
  have onSrc : (v + u) * e = v + u := by rw [add_mul, ve, ue]
  have rs : F.rs x * F.modulus x = F.modulus x := (F.pol x).absSupport.fix
  have es : e * F.modulus x = F.modulus x := by rw [← rs, ← mul_assoc, hr.left]
  have us : u * F.modulus x = 0 := by rw [← rs, ← mul_assoc, ur, zero_mul]
  have sa : star (F.modulus x) = F.modulus x := (F.pol x).sa
  exact ⟨v + u, ⟨src, rfl, onSrc, by rw [mul_assoc, src, onSrc]⟩,
    by rw [dst]; exact hl.grow hb hL,
    ⟨es, by simpa only [star_mul, sa, he.sa] using congrArg star es⟩,
    by rw [add_mul, us, add_zero]; exact (F.pol x).fac.symm⟩

/-- 只需 Q = R + L 上的压缩自伴，故可直接使用 U35.Rows 的局部矩阵。 -/
private theorem pair_of_columns (hR : Projection R) (hL : Projection L) (rl : R * L = 0)
    (hQ : star (comp (R + L) Y) = comp (R + L) Y)
    (hH : star (comp R Y) = comp R Y) (lz : comp L Y = 0) (ht : F.tr (comp R Y) = 0)
    (he : Projection e) (hp : EquivBy e (p * star p) p) (hq : EquivBy e (q * star q) q)
    (pr : Piece (p * star p) R) (ql : Piece (q * star q) L)
    (cover : Piece (F.ls (comp R Y)) (p * star p))
    (sc : InCorner e (F.modulus (L * Y * R * p)))
    (tp : L * Y * R * p = q * F.modulus (L * Y * R * p)) :
    ActivePair F R L Y e p q := by
  have rp : R * p = p := by rw [← hp.onDst, ← mul_assoc, pr.left]
  have lq : L * q = q := by rw [← hq.onDst, ← mul_assoc, ql.left]
  have lr : L * R = 0 := by
    simpa only [star_mul, hR.sa, hL.sa, star_zero] using congrArg star rl
  have qp : (R + L) * p = p := by
    rw [add_mul, rp, perp lr hL.sq rp, add_zero]
  have qq : (R + L) * q = q := by
    rw [add_mul, lq, perp rl hR.sq lq, zero_add]
  have pq0 := perp rl (star_fix hR rp) lq
  have qp0 := perp lr (star_fix hL lq) rp
  have frame : U07.ColFrame e ![p, q] := by
    apply U07.ColFrame.of_gram he
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hp.initial, hq.initial, pq0, qp0]
  have ph : p * star p * comp R Y = comp R Y := by
    have fix := (F.ls_spec (comp R Y)).fix
    exact (congrArg (fun z => p * star p * z) fix.symm).trans
      (by rw [← mul_assoc, cover.left, fix])
  have hpr : comp R Y * (p * star p) = comp R Y := by
    simpa only [star_mul, star_star, hH] using congrArg star ph
  let h := star p * comp R Y * p
  let s := F.modulus (L * Y * R * p)
  have hY : h = star p * Y * p := coord_comp hR rp rp Y
  have php : p * h = comp R Y * p := by
    unfold h
    rw [← mul_assoc, ← mul_assoc, ph]
  have np := column_norm he hp.initial
  have sa : star s = s := (F.pol _).sa
  have qtp : star q * (L * Y * R) * p = s := by
    rw [mul_assoc, tp, ← mul_assoc, hq.initial, sc.1]
  have qyp : star q * Y * p = s := by
    rw [← qtp, ← mul_assoc (star q) _ R, ← mul_assoc (star q) L,
      star_fix hL lq, mul_assoc _ R, rp]
  have pyq : star p * Y * q = s := by
    have proj := merge_proj hR hL rl
    rw [← coord_comp proj qq qp] at qyp
    simpa only [star_mul, star_star, hQ, sa, ← mul_assoc, coord_comp proj qp qq]
      using congrArg star qyp
  have lyq : L * Y * q = 0 := by
    calc
      _ = comp L Y * q := by rw [comp, mul_assoc (L * Y), lq]
      _ = 0 := by rw [lz, zero_mul]
  have qyq : star q * Y * q = 0 := by
    rw [← coord_comp hL lq lq, lz, mul_zero, zero_mul]
  have act : (R + L) * Y * p = p * h + q * s := by
    rw [add_mul, add_mul, php, comp, mul_assoc (R * Y), rp,
      ← show L * Y * R * p = q * s from tp, mul_assoc (L * Y), rp]
  have ext : (R + L - (p * star p + q * star q)) * Y * (p * star p) = 0 := by
    have inside : (p * star p + q * star q) * Y * p = p * h + q * s := by
      rw [add_mul, add_mul, hY, ← qyp]
      simp only [mul_assoc]
    rw [← mul_assoc, sub_mul, sub_mul, act, inside, sub_self, zero_mul]
  refine {
    pIso := hp.initial, qIso := hq.initial, pSrc := hp.onSrc, qSrc := hq.onSrc
    pPiece := pr, qPiece := ql, orth := pq0, projOrth := perp rl pr.right ql.left
    frame := frame, frameProj := by rw [U07.frameProj, Fin.sum_univ_two]; rfl
    trP := (F.trace_equiv hp).symm, trQ := (F.trace_equiv hq).symm
    coverH := cover, recoverH := ?_, hCorner := U07.coords_inCorner frame frame (comp R Y) 0 0
    hSa := ?_, hEqY := hY, hTrace := ?_, hNorm := ?_, unusedR := ?_
    sCorner := sc, sSa := sa, sPos := (F.pol _).pos, sLe := ?_
    TpEq := tp, qTpEq := qtp, actP := act, actP_of_reduce := ?_
    compQ := ?_, externalQ := ⟨ext, ?_⟩, coordsY := ?_ }
  · change comp R Y = p * h * star p
    rw [php, mul_assoc, hpr]
  · rw [star_mul, star_mul, star_star, hH, ← mul_assoc]
  · rw [F.traceFacts.cyclic, ← mul_assoc, ph, ht]
  · refine (mul_contract _ np).trans ((norm_mul_le _ _).trans ?_)
    rw [norm_star]
    exact mul_le_of_le_one_left (norm_nonneg _) np
  · have rem := pr.compl hR
    rw [← comp_in rem.right rem.left, comp, sub_mul, ph,
      show R * comp R Y = comp R Y by rw [comp, ← mul_assoc, ← mul_assoc, hR.sq],
      sub_self, zero_mul]
  · intro hn
    apply corner_bound he sc sa
    exact (F.pol _).norm_eq.le.trans ((mul_contract _ np).trans hn)
  · intro red
    rw [red, mul_assoc, qp] at act
    exact act
  · rw [add_mul, add_mul, mul_assoc p, mul_assoc p, pyq,
      mul_assoc q, mul_assoc q, qyq, mul_zero, add_zero]
  · rw [mul_add, ext, zero_add, ← mul_assoc, ← mul_assoc ((R - p * star p) * Y)]
    have qzero : (q * star q) * Y * q = 0 := by
      rw [mul_assoc q, mul_assoc q, qyq, mul_zero]
    simp only [sub_mul, add_mul, lyq, qzero, add_zero]
  · ext i j
    fin_cases i <;> fin_cases j
    · exact hY.symm
    · exact pyq
    · exact qyp
    · exact qyq

private theorem exists_local (hR : Projection R) (hL : Projection L) (rl : R * L = 0)
    (hQ : star (comp (R + L) Y) = comp (R + L) Y)
    (hH : star (comp R Y) = comp R Y) (lz : comp L Y = 0) (ht : F.tr (comp R Y) = 0)
    (he : Projection e) (hr : F.rk (comp R Y) ≤ F.tr e)
    (er : F.tr e ≤ F.tr R) (el : F.tr e ≤ F.tr L) :
    ∃ p q, ActivePair F R L Y e p q := by
  have support := (F.ls_spec (comp R Y)).least R hR
    (by rw [comp, ← mul_assoc, ← mul_assoc, hR.sq])
  obtain ⟨P, pr, cover, tP⟩ := enlarge F hR support hr er
  obtain ⟨p, hp⟩ := F.equivOfTrace he pr.proj tP.symm
  have fin := hp.final
  subst P
  obtain ⟨q, hq, ql, sc, tp⟩ := complete_polar F (x := L * Y * R * p) he hL
    (by rw [mul_assoc, hp.onSrc])
    (by rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hL.sq]) el
  exact ⟨p, q, pair_of_columns F hR hL rl hQ hH lz ht he hp hq pr ql cover sc tp⟩

/-- 抽象版本允许秩等于源迹，也允许零源。 -/
theorem exists_activePair (hR : Projection R) (hL : Projection L) (rl : R * L = 0)
    (hy : star Y = Y) (lz : comp L Y = 0) (ht : F.tr (comp R Y) = 0)
    (he : Projection e) (hr : F.rk (comp R Y) ≤ F.tr e)
    (er : F.tr e ≤ F.tr R) (el : F.tr e ≤ F.tr L) :
    ∃ p q, ActivePair F R L Y e p q := by
  have sa {a : M} (ha : Projection a) : star (comp a Y) = comp a Y := by
    rw [comp, star_mul, star_mul, ha.sa, hy, ← mul_assoc]
  exact exists_local F hR hL rl (sa (merge_proj hR hL rl)) (sa hR) lz ht he hr er el

/-- 从两排的局部矩阵得到自伴性，从 S = T* T 得到 T 的范数界。 -/
theorem of_rows {Q : M} {w loss : ℝ} (rows : U35.Rows F Y Q R L w loss)
    (he : Projection e) (hr : F.rk (U35.H R Y) ≤ F.tr e) (er : F.tr e ≤ F.tr R) :
    ∃ p q, ActivePair F R L Y e p q ∧
      Y * p = p * (star p * U35.H R Y * p) + q * F.modulus (U35.T R L Y * p) ∧
      Library.Pos (F.modulus (U35.T R L Y * p)) ∧
      Library.Pos (e - F.modulus (U35.T R L Y * p)) := by
  have hQ : star (comp (R + L) Y) = comp (R + L) Y := by
    rw [rows.split, rows.matrix, star_add, star_add, star_star, rows.saH]
    ac_rfl
  have nt : ‖U35.T R L Y‖ ≤ 1 := by
    have ns := rows.normS
    rw [U35.S, CStarRing.norm_star_mul_self] at ns
    nlinarith
  obtain ⟨p, q, pair⟩ := exists_local F rows.projR rows.projL rows.orth hQ rows.saH
    rows.zero rows.trace he hr er (er.trans_eq rows.equal)
  exact ⟨p, q, pair, pair.actP_of_reduce (by rw [rows.split, rows.reduce]),
    pair.sPos, pair.sLe nt⟩

/-- 汇总抽象构造和 U35 两排的精确动作。 -/
theorem result {R L Y e : M} :
    (Projection R → Projection L → R * L = 0 → star Y = Y → comp L Y = 0 →
      F.tr (comp R Y) = 0 → Projection e → F.rk (comp R Y) ≤ F.tr e →
      F.tr e ≤ F.tr R → F.tr e ≤ F.tr L → ∃ p q, ActivePair F R L Y e p q) ∧
    (∀ {Q : M} {w loss : ℝ}, U35.Rows F Y Q R L w loss → Projection e →
      F.rk (U35.H R Y) ≤ F.tr e → F.tr e ≤ F.tr R →
      ∃ p q, ActivePair F R L Y e p q ∧
        Y * p = p * (star p * U35.H R Y * p) + q * F.modulus (U35.T R L Y * p) ∧
        Library.Pos (F.modulus (U35.T R L Y * p)) ∧
        Library.Pos (e - F.modulus (U35.T R L Y * p))) :=
  ⟨exists_activePair F, fun {_ _ _} => of_rows F⟩

end Compression.Work.U36
