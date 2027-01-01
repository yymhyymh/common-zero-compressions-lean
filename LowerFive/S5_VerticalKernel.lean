import LowerFive.S5_Projection
import LowerFive.S5_Diagonal

/-! Chapter 05.3. The two charged projection coordinates and the actual
kernel projection. The conditions on the original rows are kept explicit. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5

variable {p q L X : M} {z : T.A}

def Tangent (T : TensorOpData F) (p : M) (z : T.A) : Prop :=
  right T p * z + T.L p * z = z

theorem tangent_cross_zero (hp : Projection p) (h : Tangent T p z) :
    rect T p p * z = 0 := by
  have he := congrArg (fun a => T.L p * a) h
  dsimp only at he
  rwa [mul_add,← mul_assoc,← mul_assoc,(projL T hp).sq,add_eq_right] at he

theorem kernel_vertical_zero (_hp : Projection p) (hq : Projection q) (_hq' : Piece q p)
    (hx : star X = X) (hr : F.rs X = p-q)
    (hl : T.L p * z = z) (hr' : right T p * z = z)
    (hxl : T.L X * z = 0) (hxr : right T X * z = 0)
    (hd : Tangent T q z) : z = 0 := by
  have h1 := rs_kill T.FA hxl
  have h2 := rs_kill T.FA hxr
  rw [supportL T hx,hr,map_sub,sub_mul,hl,sub_eq_zero] at h1
  rw [supportR T hx,hr,right_sub,sub_mul,hr',sub_eq_zero] at h2
  have hh := tangent_cross_zero hq hd
  rwa [rect,mul_assoc,← h2,← h1] at hh

theorem pair_support (F : II1 M) {w a b f : M} (hw : Projection w) (ha : Piece a w)
    (hb : Piece b w) (hf : Piece f w) (h1 : a*f = 0) (h2 : b*f = 0)
    (hmax : ∀ u, Piece u w → a*u = 0 → b*u = 0 → Piece u f) :
    F.rs (a+b) = w-f := by
  have hu : (a+b)*w = a+b := by rw [add_mul,ha.right,hb.right]
  have hr := (F.rs_spec (a+b)).least w hw hu
  have hzero : (a+b) * (w-F.rs (a+b)) = 0 := by
    rw [mul_sub,hu,(F.rs_spec _).fix,sub_self]
  have hz : (star a*a + star b*b) * (w-F.rs (a+b)) = 0 := by
    rw [ha.proj.sa,ha.proj.sq,hb.proj.sa,hb.proj.sq,hzero]
  have he := positive_sum_kill F hz
  rw [ha.proj.sa,ha.proj.sq,hb.proj.sa,hb.proj.sq] at he
  have sub := hmax _ (hr.compl hw) he.1 he.2
  have hkill := rs_kill F (x := a+b) (y := f) (by rw [add_mul,h1,h2,add_zero])
  have le : Piece f (w-F.rs (a+b)) := by
    have hf' : (w-F.rs (a+b))*f = f := by rw [sub_mul,hf.left,hkill,sub_zero]
    exact ⟨hf.proj, by simpa only [star_mul,(hr.compl hw).proj.sa,hf.proj.sa] using congrArg star hf',hf'⟩
  have heq := sub.right.symm.trans le.left
  rw [← heq,sub_sub_cancel]

theorem pair_df_zero (W : CommonPieceWitness F e)
    (h1 : W.q 0 * W.f = 0) (h2 : W.q 1 * W.f = 0)
    (hl : T.L W.w * z = z) (hr : right T W.w * z = z)
    (hxl : T.L (W.q 0 + W.q 1) * z = 0) (hxr : right T (W.q 0 + W.q 1) * z = 0)
    (hd : Tangent T W.f z) : z = 0 := by
  have hq (j) : Piece (W.q j) W.w := by
    rw [W.w_def]
    exact ⟨W.projq j,by rw [mul_sub,mul_one,rev_prod W.projE (W.projq j) (W.orth_Eq j),sub_zero],
      by rw [sub_mul,one_mul,W.orth_Eq,sub_zero]⟩
  obtain ⟨f,hf,ht,_,_,hmax⟩ := W.pair_f 0 1 (by decide)
  have he := F.piece_eq (hmax _ W.f_in_w h1 h2) hf.proj (W.trf.trans ht.symm)
  have hs : star (W.q 0 + W.q 1) = W.q 0 + W.q 1 := by
    rw [star_add,(W.projq 0).sa,(W.projq 1).sa]
  have hsup := pair_support F (proj_w W) (hq 0) (hq 1) W.f_in_w h1 h2 (he.symm ▸ hmax)
  exact kernel_vertical_zero (proj_w W) W.projf W.f_in_w hs hsup hl hr hxl hxr hd

def off (T : TensorOpData F) (p q : M) := rect T p q + rect T q p
def diagPair (T : TensorOpData F) (p q : M) := rect T p p + rect T q q

theorem off_proj (T : TensorOpData F) (hp : Projection p) (hq : Projection q)
    (ho : p*q = 0) : Projection (off T p q) := by
  apply merge_proj (rect_proj T hp hq) (rect_proj T hq hp)
  rw [rect_mul,ho,rect,map_zero,zero_mul]

theorem off_trace (T : TensorOpData F) (hp : Projection p) (hq : Projection q) :
    T.FA.tr (off T p q) = 2 * F.tr p * F.tr q := by
  rw [off,map_add,rect_trace T hp hq,rect_trace T hq hp]
  ring

theorem diag_proj (T : TensorOpData F) (hp : Projection p) :
    Projection (diagPair T p (1-p)) := by
  have hq := compl_proj hp
  apply merge_proj (rect_proj T hp hp) (rect_proj T hq hq)
  rw [rect_mul,mul_sub,mul_one,hp.sq,sub_self,rect,map_zero,zero_mul]

theorem diag_trace (T : TensorOpData F) (hp : Projection p) (ht : F.tr p = 1/2) :
    T.FA.tr (diagPair T p (1-p)) = 1/2 := by
  have hq := compl_proj hp
  rw [diagPair,map_add,rect_trace T hp hp,rect_trace T hq hq,map_sub,F.traceFacts.one,ht]
  norm_num

theorem diag_fix (hp : Projection p) (h : Tied T p z) :
    diagPair T p (1-p) * z = z := by
  unfold Tied at h
  have he : T.L p * (right T p * z) = T.L p * z := by rw [← h,← mul_assoc,(projL T hp).sq]
  rw [diagPair,add_mul,rect,mul_assoc,he,rect,mul_assoc,right_sub,right_one,map_sub,map_one,
    sub_mul (1:T.A) (right T p),one_mul,← h,sub_mul,one_mul,mul_sub,← mul_assoc,(projL T hp).sq]
  abel

theorem off_fix (hp : Projection p) (_hq : Piece p L)
    (hl : T.L L * z = z) (hr : right T L * z = z) (hd : Tangent T p z) :
    off T p (L-p) * z = z := by
  have hh : T.L L * (right T p * z) = right T p * z := by
    rw [← mul_assoc,commute,mul_assoc,hl]
  have he := tangent_cross_zero hp hd
  rw [rect,mul_assoc] at he
  rw [off,add_mul,rect,rect,mul_assoc,mul_assoc,right_sub,map_sub,
    sub_mul (right T L),hr,mul_sub,he,sub_zero,sub_mul,hh,he,sub_zero,add_comm]
  exact hd

theorem sub_tangent (hp : Projection L) (hq : Projection p) (hc : L*p = p*L)
    (hl : T.L L * z = z) (hr : right T L * z = z) (hd : Tangent T p z) :
    Piece (p*L) L ∧ Tangent T (p*L) z := by
  refine ⟨⟨⟨?_,?_⟩,by rw [mul_assoc,hp.sq],by rw [← mul_assoc,hc,mul_assoc,hp.sq]⟩,?_⟩
  · rw [mul_assoc,← mul_assoc L,hc,mul_assoc,hp.sq,← mul_assoc,hq.sq]
  · rw [star_mul,hp.sa,hq.sa,hc]
  · unfold Tangent
    rw [map_mul,← hc,right_mul,mul_assoc,hr,mul_assoc,hl]
    exact hd

theorem B_supported (hL : Projection L) (hc : InCorner (1-L) X) (hx : star X = X)
    (hd : DiffuseOn F (1-L) X) (h : Tied T L z) (ht : Tied T X z) :
    T.L L * z = z ∧ right T L * z = z := by
  have he : Tied T (1-L) z := tied_sub (by simp [Tied]) h
  let y := T.L (1-L) * z
  have hy : rect T (1-L) (1-L) * y = y := by
    unfold y
    rw [rect,commute,mul_assoc,← mul_assoc (T.L (1-L)),(projL T (compl_proj hL)).sq,
      he,← mul_assoc,(projR T (compl_proj hL)).sq]
  have hy' : Tied T X y := by
    unfold y Tied
    rw [← mul_assoc,← map_mul,hc.2,← mul_assoc (right T X),← commute,mul_assoc,← ht,
      ← mul_assoc,← map_mul,hc.1]
  have hz := diagonal_zero (compl_proj hL) hc hx hd hy' hy
  unfold y at hz
  rw [map_sub,map_one,sub_mul,one_mul,sub_eq_zero] at hz
  unfold Tied at h
  exact ⟨hz.symm, h.symm.trans hz.symm⟩


/-- The central observable in the original-row constraints of Chapter 05.3. -/
def observable (W : CommonPieceWitness F e) :=
  let Z := 1 - (W.E + W.f)
  let a := (2:ℝ) • W.q 0 - W.w
  let b := (2:ℝ) • W.q 1 - W.w
  Z * ((1/2:ℝ) • (a*b + star (a*b))) * Z

theorem proj_L (W : CommonPieceWitness F e) : Projection (W.E + W.f) := by
  have h := W.f_in_w.left
  rw [W.w_def,sub_mul,one_mul,sub_eq_self] at h
  exact merge_proj W.projE W.projf h

theorem observable_spec (W : CommonPieceWitness F e) :
    InCorner (1-(W.E+W.f)) (observable W) ∧ star (observable W) = observable W := by
  have he := compl_proj (proj_L W)
  unfold observable
  dsimp only
  refine ⟨⟨by rw [← mul_assoc,← mul_assoc,he.sq],by rw [mul_assoc,he.sq]⟩,?_⟩
  rw [star_mul,star_mul,he.sa,star_smul,star_trivial,star_add,star_star,
    add_comm (star _),mul_assoc]

variable {k : ℕ} {V : (Fin k → T.A) → Prop} {f g : (Fin k → T.A) → T.A}
  {b : ℝ}

theorem off_cost {a d : M} (hd : Projection d) (ha : Piece a d)
    (hf : RowForm f) (hs : ∀ v, V v → T.L d * f v = f v ∧ right T d * f v = f v ∧
      Tangent T a (f v)) (next : Cost T.FA (fun v => V v ∧ f v = 0) b) :
    Cost T.FA V (2 * F.tr a * (F.tr d - F.tr a) + b) := by
  have he := (ha.compl hd).proj
  have ho : a * (d-a) = 0 := by rw [mul_sub,ha.right,ha.proj.sq,sub_self]
  rw [← map_sub,← off_trace T ha.proj he]
  apply Cost.step hf (off_proj T ha.proj he ho) _ next
  intro v hv
  obtain ⟨hl,hr,ht⟩ := hs v hv
  exact off_fix ha.proj ha hl hr ht

theorem B_cost (W : CommonPieceWitness F e) {B : M} (hp : Projection B)
    (hcomm : (W.E+W.f)*B = B*(W.E+W.f)) (htr : F.tr (B*(W.E+W.f)) = e)
    (hd : DiffuseOn F (1-(W.E+W.f)) (observable W))
    (hf : RowForm f)
    (hs : ∀ v, V v → Tangent T B (f v) ∧ Tied T (W.E+W.f) (f v) ∧ Tied T (observable W) (f v))
    (next : Cost T.FA (fun v => V v ∧ f v = 0) b) :
    Cost T.FA V (2*e^2 + b) := by
  have he := proj_L W
  have ha : Piece (B*(W.E+W.f)) (W.E+W.f) :=
    (sub_tangent (T := T) (z := 0) he hp hcomm (mul_zero _) (mul_zero _)
      (by simp [Tangent])).1
  have hh : 2*e^2 = 2 * F.tr (B*(W.E+W.f)) * (F.tr (W.E+W.f) - F.tr (B*(W.E+W.f))) := by
    rw [htr,map_add,W.trE,W.trf]; ring
  rw [hh]
  apply off_cost he ha hf _ next
  intro v hv
  obtain ⟨ht,hl,hx⟩ := hs v hv
  have ho := observable_spec W
  obtain ⟨hl',hr'⟩ := B_supported he ho.1 ho.2 hd hl hx
  exact ⟨hl',hr',(sub_tangent he hp hcomm hl' hr' ht).2⟩

theorem C_cost (W : CommonPieceWitness F e) {C : M} (hp : Projection C)
    (hc : Piece (W.q 2) C) (htr : F.tr C = 1/2) (hf : RowForm f)
    (hs : ∀ v, V v → Tangent T C (f v) ∧ T.L (W.q 2) * f v = 0 ∧ right T (W.q 2) * f v = 0)
    (next : Cost T.FA (fun v => V v ∧ f v = 0) b) :
    Cost T.FA V (e + b) := by
  let d := 1 - W.q 2
  have hd : Projection d := compl_proj (W.projq 2)
  have he : d*C = C*d := by rw [show d = 1 - W.q 2 from rfl,sub_mul,mul_sub,one_mul,
    mul_one,hc.left,hc.right]
  have ha : Piece (C*d) d :=
    (sub_tangent (T := T) (z := 0) hd hp he (mul_zero _) (mul_zero _) (by simp [Tangent])).1
  have hcost : e + b = 2 * F.tr (C*d) * (F.tr d - F.tr (C*d)) + b := by
    unfold d
    rw [mul_sub C,mul_one,hc.left,map_sub,map_sub,F.traceFacts.one,W.trq,htr]
    ring
  rw [hcost]
  apply off_cost hd ha hf _ next
  intro v hv
  obtain ⟨ht,hl,hr⟩ := hs v hv
  have hl' : T.L d * f v = f v := by unfold d; rw [map_sub,
    map_one,sub_mul,one_mul,hl,sub_zero]
  have hr' : right T d * f v = f v := by unfold d; rw [right_sub,
    right_one,sub_mul,one_mul,hr,sub_zero]
  exact ⟨hl',hr',(sub_tangent hd hp he hl' hr' ht).2⟩

theorem U_cost {A : M} (hp : Projection A) (htr : F.tr A = 1/2)
    (hf : RowForm f) (hs : ∀ v, V v → Tied T A (f v))
    (next : Cost T.FA (fun v => V v ∧ f v = 0) b) :
    Cost T.FA V (1/2 + b) := by
  rw [← diag_trace T hp htr]
  exact Cost.step hf (diag_proj T hp) (fun v hv => diag_fix hp (hs v hv)) next

end S5
end Compression.LowerFive
