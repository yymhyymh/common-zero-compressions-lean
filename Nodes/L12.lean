import Approved
import Nodes.L11
import Nodes.U15

/-! L12，§4.4–4.5。同一个 LayerMatch 给出任意逐格符号的两排。 -/
open Compression Compression.Book Compression.Library Set Filter
open scoped Topology NNReal
namespace Compression.Work.L12
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {M : Type*} [CStarAlgebra M]
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
variable {e z t r d : M}

private theorem contract (ht : ‖t‖ ≤ 1) (z : M) : ‖t*z‖ ≤ ‖z‖ :=
  (norm_mul_le _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ht)

private theorem col_norm (he : Projection e) (ht : star t*t = e) : ‖t‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := t)
  rw [ht] at h
  nlinarith [U35.proj_norm he]

/-! ### 角多项式与任意右限制 -/
abbrev spow (r z : M) (n : ℕ) := U35.rowPow r z n

def evalCorner (r z : M) (P : Polynomial ℝ) :=
  ∑ n ∈ P.support, P.coeff n • spow r z n

def weight (P : Polynomial ℝ) : ℝ :=
  ∑ n ∈ P.support, (n : ℝ) * |P.coeff n|

theorem spow_bound (hc : InCorner r z) (hn : ‖z‖ ≤ 1)
    {x b : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (he : ‖(z - x • r)*d‖ ≤ b) (n : ℕ) :
    ‖(spow r z n - x^n • r)*d‖ ≤ b * n := by
  induction n with
  | zero => simp [spow]
  | succ n ih =>
    have step : spow r z (n+1) = z * spow r z n := by
      rw [spow,U35.rowPow_succ hc,spow,U35.rowPow,← mul_assoc,hc.2,pow_succ']
    have aux : (spow r z (n+1) - x^(n+1) • r)*d =
        z*((spow r z n - x^n • r)*d) + x^n • ((z - x • r)*d) := by
      rw [step,← mul_assoc z,mul_sub,mul_smul_comm,hc.2,← smul_mul_assoc,
        smul_sub,smul_smul,← add_mul,sub_add_sub_cancel,pow_succ]
    rw [aux,Nat.cast_succ,mul_add,mul_one]
    refine (norm_add_le _ _).trans (add_le_add ((contract hn _).trans ih) ?_)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hx.1 _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hx.1 hx.2)).trans he

/-- 右限制 d 可取单位或窗口投影。 -/
theorem polynomial_columns (hc : InCorner r z) (hn : ‖z‖ ≤ 1) (nt : ‖t‖ ≤ 1)
    (src : t*r = t) {J : M} {x b f : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hs : ‖(z - x^2 • r)*d‖ ≤ b) (ht : ‖(t - x • (J*r))*d‖ ≤ f)
    (P : Polynomial ℝ) :
    ‖(evalCorner r z P - P.eval (x^2) • r)*d‖ ≤ b * weight P ∧
    ‖(t * evalCorner r z P - (x * P.eval (x^2)) • (J*r))*d‖ ≤
      b * weight P + f * |P.eval (x^2)| := by
  have h : ‖(evalCorner r z P - P.eval (x^2) • r)*d‖ ≤ b * weight P := by
    rw [evalCorner,Polynomial.eval_eq_sum,Polynomial.sum_def,Finset.sum_smul,
      ← Finset.sum_sub_distrib,Finset.sum_mul,weight,Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => ?_)
    rw [← smul_smul,← smul_sub,smul_mul_assoc,norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (spow_bound hc hn
      ⟨sq_nonneg x,pow_le_one₀ hx.1 hx.2⟩ hs n) (abs_nonneg _)).trans_eq (by ring)
  refine ⟨h,?_⟩
  have aux : (t * evalCorner r z P - (x * P.eval (x^2)) • (J*r))*d =
      t*((evalCorner r z P - P.eval (x^2) • r)*d) +
      P.eval (x^2) • ((t - x • (J*r))*d) := by
    rw [← mul_assoc t,mul_sub,mul_smul_comm,src,← smul_mul_assoc (P.eval (x^2)) (t - x • (J*r)),smul_sub,smul_smul,
      ← add_mul,sub_add_sub_cancel,mul_comm x]
  rw [aux]
  refine (norm_add_le _ _).trans (add_le_add ((contract nt _).trans h) ?_)
  rw [norm_smul,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)


private theorem normT {l y : M} (hr : Projection r) (hl : Projection l) (hy : ‖y‖ ≤ 1) :
    ‖U35.T r l y‖ ≤ 1 := by
  exact ((contract ((contract (U35.proj_norm hl) y).trans hy) r)).trans (U35.proj_norm hr)

variable [WStarAlgebra M] {F : II1 M} {X : Fin 3 → M} {p u : M} {cols : Fin 2 → M}
  {k : ℕ} {W : Finset ℝ} {v : ℝ → ℝ} {ζ : Fin (2^k) → ℝ}
  {c : U35.CellGraphInput F X p u cols k W v}

local notation "E" => U11.half F p u cols v
local notation "Y₀" => U34.Yv F X p u cols v
local notation "G₀" => CFC.sqrt (E - Y₀ * Y₀)
local notation "A" => U34.posProj F X p u cols k W v
local notation "D" => U34.negProj F X p u cols k W v
local notation "P₀" => U34.posAmp F X p u cols k W v
local notation "q" => U35.Qj F X p u cols k W v
local notation "Jₛ" => U35.Jj F X p u cols k W v
local notation "w" => U35.width k
local notation "S₀" => U35.S c.R c.L Y₀
local notation "T₀" => U35.T c.R c.L Y₀

theorem restrict_cell (a : U35.Assembly c) (i : Fin (2^k)) :
    T₀*c.Rj i = U35.T (c.Rj i) (c.Lj i) Y₀ ∧ S₀*c.Rj i = U35.S (c.Rj i) (c.Lj i) Y₀ := by
  have b := a.block
  have fr : c.R*q i = c.Rj i := (b.fixR i).2
  have fl : c.L*q i = c.Lj i := (b.fixL i).2
  have ht : T₀*q i = U35.T (c.Rj i) (c.Lj i) Y₀ := by
    change c.L*Y₀*c.R*q i = c.Lj i*Y₀*c.Rj i
    rw [mul_assoc,fr,← fl,mul_assoc c.L (q i),b.reduce i,← mul_assoc c.L Y₀,
      mul_assoc _ (q i),(b.right i).left]
  constructor
  · nth_rw 1 [← fr]
    rw [← mul_assoc,a.rows.sourceT,ht]
  · nth_rw 1 [← fr]
    rw [← mul_assoc,a.rows.cornerS.2]
    change star T₀*T₀*q i = star (U35.T (c.Rj i) (c.Lj i) Y₀)*U35.T (c.Rj i) (c.Lj i) Y₀
    rw [← ht,star_mul,(b.proj i).sa,← mul_assoc,mul_assoc (q i)]
    change S₀*q i = q i*S₀*q i
    have cs : q i * S₀ = S₀ * q i := (b.commuteS i).eq
    rw [cs,mul_assoc,(b.proj i).sq]

structure CellLabel (c : U35.CellGraphInput F X p u cols k W v)
    (i : Fin (2^k)) (x : ℝ) : Prop where
  square : ‖U35.S (c.Rj i) (c.Lj i) Y₀ - x^2 • c.Rj i‖ ≤ 2*w+w^2
  rect : ‖U35.T (c.Rj i) (c.Lj i) Y₀ - x • (Jₛ i*c.Rj i)‖ ≤ 2*w
  poly : ∀ P : Polynomial ℝ,
    ‖evalCorner (c.Rj i) (U35.S (c.Rj i) (c.Lj i) Y₀) P - P.eval (x^2) • c.Rj i‖ ≤ (2*w+w^2)*weight P ∧
    ‖U35.T (c.Rj i) (c.Lj i) Y₀ * evalCorner (c.Rj i) (U35.S (c.Rj i) (c.Lj i) Y₀) P - (x*P.eval (x^2)) • (Jₛ i*c.Rj i)‖ ≤
      (2*w+w^2)*weight P + 2*w*|P.eval (x^2)|

theorem cell_label (a : U35.Assembly c) (i : Fin (2^k)) {x : ℝ}
    (hx : x ∈ Icc (U34.lo k i) (U34.hi k i)) : CellLabel c i x := by
  obtain ⟨ht,hs⟩ := restrict_cell a i
  have lab := a.label i x hx
  rw [ht,hs] at lab
  refine ⟨lab.1,lab.2,fun P => ?_⟩
  have hr := (a.cell i).right.proj
  have nt := normT hr (a.cell i).left.proj a.block.norm
  have ns : ‖U35.S (c.Rj i) (c.Lj i) Y₀‖ ≤ 1 := (contract (by rw [norm_star]; exact nt) _).trans nt
  have src : U35.T (c.Rj i) (c.Lj i) Y₀ * c.Rj i = U35.T (c.Rj i) (c.Lj i) Y₀ := by simp only [U35.T,mul_assoc,hr.sq]
  have dst : c.Rj i * star (U35.T (c.Rj i) (c.Lj i) Y₀) = star (U35.T (c.Rj i) (c.Lj i) Y₀) := by
    simpa only [star_mul,hr.sa] using congrArg star src
  have hc : InCorner (c.Rj i) (U35.S (c.Rj i) (c.Lj i) Y₀) :=
    ⟨by rw [U35.S,← mul_assoc,dst],by rw [U35.S,mul_assoc,src]⟩
  simpa only [mul_one] using polynomial_columns hc ns nt src (d := 1) (J := Jₛ i)
    (b := 2*w+w^2) (f := 2*w) (U35.unit_label hx) (by rw [mul_one]; exact lab.1)
    (by rw [mul_one]; exact lab.2) P


variable (m : L11.LayerMatch F X p u cols k W v ζ)

structure Sign (j : Fin (2^k)) : Prop where
  sa : star (Jₛ j) = Jₛ j
  sq : Jₛ j ^ 2 = q j
  corner : InCorner (q j) (Jₛ j)

include m in
theorem sign_cell (j : Fin (2^k)) : Sign (F := F) (X := X) (p := p) (u := u)
    (cols := cols) (W := W) (v := v) j := by
  have a := (m.cell j).posPiece.proj
  have b := (m.cell j).negPiece.proj
  have o := (m.cell j).orth
  have o' : D j * A j = 0 := by
    simpa only [star_mul,a.sa,b.sa,star_zero] using congrArg star o
  constructor
  · rw [U35.Jj,star_sub,a.sa,b.sa]
  · simp [U35.Jj,U35.Qj,sq,sub_mul,mul_sub,a.sq,b.sq,o,o']
  · constructor <;> simp [U35.Jj,U35.Qj,add_mul,mul_add,sub_mul,mul_sub,a.sq,b.sq,o,o',sub_eq_add_neg]

def Jwin (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (k : ℕ) (W : Finset ℝ) (v : ℝ → ℝ) (s : Finset (Fin (2^k))) :=
  ∑ j ∈ s, U35.Jj F X p u cols k W v j
local notation "Jw" => Jwin F X p u cols k W v

/-- 任意整格子集，标签不必选中点。 -/
structure WindowLabel (g : U35.CellGraphInput F X p u cols k W v)
    (s : Finset (Fin (2^k))) (x η : ℝ) : Prop where
  window : U35.Window F Y₀ (U35.Q F X p u cols k W v) g.R g.L
    (U35.Pwin F X p u cols k W v s) (g.Rwin s)
  square : ‖(U35.S g.R g.L Y₀ - x^2 • g.R)*g.Rwin s‖ ≤ 2*w+w^2+2*η
  rect : ‖(U35.T g.R g.L Y₀ - x • (Jw s*g.R))*g.Rwin s‖ ≤ 2*w+η
  poly : ∀ P : Polynomial ℝ,
    ‖(evalCorner g.R (U35.S g.R g.L Y₀) P - P.eval (x^2) • g.R)*g.Rwin s‖ ≤
      (2*w+w^2+2*η)*weight P ∧
    ‖(U35.T g.R g.L Y₀ * evalCorner g.R (U35.S g.R g.L Y₀) P -
      (x*P.eval (x^2)) • (Jw s*g.R))*g.Rwin s‖ ≤
      (2*w+w^2+2*η)*weight P + (2*w+η)*|P.eval (x^2)|

variable {J₀ U : M} {flag : Scale F p U} {Alg : NonUnitalStarSubalgebra ℂ M}
  (hX : SymInput F.tr X) (h : U11.VaryingHalf F (X 0) (X 1) J₀ p cols U flag Alg u)
  (hv : U11.SignFun v) (hex : U25.LayerExact F X p u cols k W v)

include m hX h hv in
theorem window_label (a : U35.Assembly c) (s : Finset (Fin (2^k)))
    (tag : Fin (2^k) → ℝ) (mem : ∀ i, tag i ∈ Icc (U34.lo k i) (U34.hi k i))
    {x η : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hη : 0 ≤ η) (near : ∀ i ∈ s, |tag i-x| ≤ η) :
    WindowLabel c s x η := by
  have b := a.block
  have hw := (U35.width_pos k).le
  have hs : ‖(S₀ - x^2 • c.R)*c.Rwin s‖ ≤ 2*w+w^2+2*η :=
    b.window_bound hw s tag (fun i => U35.unit_label (mem i))
      (fun i => U35.cell_error hX h hv i (mem i)) hx hη near
  have ht : ‖(T₀ - x • (Jw s*c.R))*c.Rwin s‖ ≤ 2*w+η := by
    let f := fun i => T₀*c.Rj i - x • (Jₛ i*c.Rj i)
    have diag : (T₀ - x • (Jw s*c.R))*c.Rwin s = ∑ i ∈ s, f i := by
      rw [U35.CellGraphInput.Rwin,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have fix : c.R*c.Rj i = c.Rj i := by
        have fr : c.R*q i = c.Rj i := (b.fixR i).2
        rw [← fr,← mul_assoc,a.rows.projR.sq]
      have jj : Jw s*c.Rj i = Jₛ i*c.Rj i := by
        rw [Jwin,Finset.sum_mul]
        refine Finset.sum_eq_single_of_mem i hi fun j _ ne => ?_
        rw [← (sign_cell m j).corner.2,← (b.right i).left,mul_assoc,← mul_assoc (q j),
          b.orth ne,zero_mul,mul_zero]
      rw [sub_mul,smul_mul_assoc,mul_assoc,fix,jj]
    rw [diag]
    refine U35.norm_sum_orth_le s b.proj b.orth (fun i => ?_) (by positivity) (fun i hi => ?_)
    · have ct : Commute (q i) T₀ :=
        ((show Commute (q i) c.L from (b.fixL i).1.trans (b.fixL i).2.symm).mul_right
          (show Commute (q i) Y₀ from b.reduce i)).mul_right
          (show Commute (q i) c.R from (b.fixR i).1.trans (b.fixR i).2.symm)
      exact ⟨by simp only [f,mul_sub,mul_smul_comm,← mul_assoc,ct.eq,(sign_cell m i).corner.1,
                  mul_assoc T₀,(b.right i).left],
        by simp only [f,sub_mul,smul_mul_assoc,mul_assoc,(b.right i).right]⟩
    · refine (norm_sub_le_norm_sub_add_norm_sub _ (tag i • (Jₛ i*c.Rj i)) _).trans
        (add_le_add (a.label i _ (mem i)).2 ?_)
      rw [← sub_smul,norm_smul,Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _)
        ((contract (col_norm (b.proj i) (b.signSq i)) _).trans
          (U35.proj_norm (b.right i).proj))).trans (near i hi)
  exact ⟨a.window s,hs,ht,polynomial_columns a.rows.cornerS a.rows.normS
    (normT a.rows.projR a.rows.projL b.norm) a.rows.sourceT hx hs ht⟩


/-! ### 极分解的符号交换，包括首格 -/

private theorem cancel_root {B : M} (he : Projection e) (hb : InCorner e B)
    (hr : F.rs B = e) (sa : star B = B) (hz : z*e = z) (zero : z*B = 0) : z = 0 := by
  have dst : e*star z = star z := by
    simpa only [star_mul,he.sa] using congrArg star hz
  have kill : B*star z = 0 := by
    simpa only [star_mul,sa,star_zero] using congrArg star zero
  exact (CStarRing.star_mul_self_eq_zero_iff _).mp
    ((U33.rs_iff F he hb).mp hr _ ⟨by rw [← mul_assoc,dst],by rw [mul_assoc,hz]⟩
      (by rw [← mul_assoc,kill,zero_mul]))

def graphW (g : U35.CellGraphInput F X p u cols k W v) (i : Fin (2^k)) :=
  U33.W (g.frame i) (P₀ i) (g.neg i) (g.eps i)

local notation "g₊" => m.graph (fun _ => true)
local notation "g₋" => m.graph (fun _ => false)

structure Exchange (m : L11.LayerMatch F X p u cols k W v ζ) (i : Fin (2^k)) : Prop where
  sign : Sign (F := F) (X := X) (p := p) (u := u) (cols := cols) (W := W) (v := v) i
  flipW : Jₛ i * graphW (m.graph (fun _ => true)) i = graphW (m.graph (fun _ => false)) i
  flipV : ∀ b : Bool, Jₛ i * L11.graphV (m.graph (fun _ => b)) i =
    L11.graphV (m.graph (fun _ => !b)) i
  flipR : ∀ b : Bool, Jₛ i * (m.graph (fun _ => b)).Rj i * Jₛ i =
    (m.graph (fun _ => !b)).Rj i
  flipL : ∀ b : Bool, Jₛ i * (m.graph (fun _ => b)).Lj i * Jₛ i =
    (m.graph (fun _ => !b)).Lj i

theorem exchange (i : Fin (2^k)) : Exchange m i := by
  let f := U34.v_cell (A i) (m.V i)
  let p₁ := P₀ i
  let p₂ := g₊.neg i
  have mc := m.cell i
  have sg := sign_cell m i
  have frame : U07.ColFrame (A i) f := mc.columns
  have eqJ : Jₛ i = f 0 * star (f 0) - f 1 * star (f 1) := by
    simp [U35.Jj,f,U34.v_cell,frame.proj.sa,frame.proj.sq,mc.equiv.initial]
  have zero : Jₛ i * f 0 = f 0 := by
    rw [eqJ,sub_mul,mul_assoc,mul_assoc]
    simp [frame.gram,frame.onSrc]
  have one : Jₛ i * f 1 = -f 1 := by
    rw [eqJ,sub_mul,mul_assoc,mul_assoc]
    simp [frame.gram,frame.onSrc]
  let g := fun b : Bool => m.graph (fun _ => b)
  have spec (b : Bool) : U33.Graph F (A i) f p₁ p₂ ((g b).eps i) :=
    U33.graph_spec frame (U34.endpoints k i).1 mc.posBand mc.band
      (by cases b <;> simp [g,L11.LayerMatch.graph,U35.CellGraphInput.eps])
  have flip (b : Bool) : Jₛ i * graphW (g b) i = graphW (g (!b)) i := by
    change Jₛ i * U33.W f p₁ p₂ ((g b).eps i) = U33.W f p₁ p₂ ((g (!b)).eps i)
    rw [U33.W,U33.W,mul_add,← mul_assoc,zero,← mul_assoc,mul_smul_comm,one]
    cases b <;> simp [g,L11.LayerMatch.graph,U35.CellGraphInput.eps]
  have bs := U33.base_spec frame.proj (U34.endpoints k i).1 mc.posBand mc.band
  have fv (b : Bool) : Jₛ i * L11.graphV (g b) i = L11.graphV (g (!b)) i := by
    have src (b : Bool) : L11.graphV (g b) i * A i = L11.graphV (g b) i := (spec b).onSrc
    have fac (b : Bool) : L11.graphV (g b) i * U33.B_sqrt p₁ p₂ = graphW (g b) i :=
      (spec b).factor.symm
    apply sub_eq_zero.mp
    apply cancel_root frame.proj bs.rootCorner bs.rootRs bs.rootSa
    · rw [sub_mul,mul_assoc,src,src]
    · change (_ - _) * U33.B_sqrt p₁ p₂ = 0
      rw [sub_mul,mul_assoc,fac,fac,flip,sub_self]
  have fr (b : Bool) : Jₛ i * (g b).Rj i * Jₛ i = (g (!b)).Rj i := by
    change Jₛ i * (L11.graphV (g b) i * star (L11.graphV (g b) i)) * Jₛ i =
      L11.graphV (g (!b)) i * star (L11.graphV (g (!b)) i)
    rw [← fv,star_mul,sg.sa,mul_assoc,mul_assoc,mul_assoc]
  refine ⟨sg,flip true,fv,fr,fun b => ?_⟩
  have ll (b : Bool) : (g b).Lj i = q i - (g b).Rj i := by
    rw [← mc.projection]
    rfl
  change Jₛ i * (g b).Lj i * Jₛ i = (g (!b)).Lj i
  rw [ll,ll,mul_sub,sub_mul,fr,sg.corner.2,← sq,sg.sq]


/-! ### 离零的显式界

以格左端 l 作标量比较。先乘 √(2l) 再比较极分解列，
只需对 √z + √l · 1 使用 U15 的逆估计。 -/
section Estimates
omit [WStarAlgebra M]

private theorem nonneg_pos (hz : Library.Pos z) : 0 ≤ z := by
  obtain ⟨y,rfl⟩ := hz
  exact star_mul_self_nonneg _

private theorem root_error (he : Projection e) (hc : InCorner e z)
    {l u' : ℝ} (hl : 0 < l) (hu : l ≤ u') (lo : l • e ≤ z) (hi : z ≤ u' • e) :
    ‖CFC.sqrt z - Real.sqrt l • e‖ ≤ (u'-l) / Real.sqrt l := by
  have hz := (smul_nonneg hl.le (show 0 ≤ e from
    nonneg_pos ⟨e,by rw [he.sa,he.sq]⟩)).trans lo
  have sa : star (CFC.sqrt z) = CFC.sqrt z :=
    (IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq
  have sqz := CFC.sqrt_mul_sqrt_self z hz
  have fix : e * CFC.sqrt z = CFC.sqrt z := by
    have h : CFC.sqrt z * e = CFC.sqrt z := by
      apply sub_eq_zero.mp
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      have h : CFC.sqrt z * (CFC.sqrt z*e - CFC.sqrt z) = 0 := by
        rw [mul_sub,← mul_assoc,sqz,hc.2,sub_self]
      rw [star_sub,star_mul,sa,sub_mul,mul_assoc,h,mul_zero,sub_zero]
    simpa only [star_mul,he.sa,sa] using congrArg star h
  have diff : ‖z - l • e‖ ≤ u'-l := by
    have le : z - l • e ≤ (u'-l) • e := by rw [sub_smul]; exact sub_le_sub hi le_rfl
    refine (CStarAlgebra.norm_le_norm_of_nonneg_of_le (sub_nonneg.mpr lo) le).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hu) (U35.proj_norm he)
  let y := CFC.sqrt z + Real.sqrt l • (1:M)
  obtain ⟨unit,bound⟩ := U15.positive_inverse (Real.sqrt_pos.2 hl)
    (show Real.sqrt l • (1:M) ≤ y from le_add_of_nonneg_left CFC.sqrt_nonneg)
  have eq : (CFC.sqrt z - Real.sqrt l • e)*y = z - l • e := by
    simp only [y,sub_mul,mul_add,smul_mul_assoc,mul_smul_comm,mul_one,sqz,fix,
      smul_add,smul_sub,smul_smul,Real.mul_self_sqrt hl.le]
    abel
  calc
    _ = ‖(z-l • e)*Ring.inverse y‖ := by rw [← eq,mul_assoc,Ring.mul_inverse_cancel _ unit,mul_one]
    _ ≤ _ := by rw [div_eq_mul_inv]; exact (norm_mul_le _ _).trans
                  (mul_le_mul diff bound (norm_nonneg _) (sub_nonneg.mpr hu))

def flat (f : Fin 2 → M) (s : ℝ) := (1 / Real.sqrt 2) • (f 0 + s • f 1)

private theorem flat_initial {f : Fin 2 → M} (hf : U07.ColFrame e f)
    {s : ℝ} (hs : s = 1 ∨ s = -1) : star (flat f s) * flat f s = e := by
  rcases hs with rfl|rfl <;>
    simp [flat,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul,add_mul,mul_add,
      sub_mul,mul_sub,hf.gram,← two_smul ℝ,← sq,one_div,inv_pow,Real.sq_sqrt]

private theorem flat_total (f : Fin 2 → M) :
    flat f 1 * star (flat f 1) + flat f (-1) * star (flat f (-1)) = U33.Q_cell f := by
  let a : ℝ := 1 / Real.sqrt 2
  have half : a*a = (2:ℝ)⁻¹ := by
    unfold a
    rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2),one_mul,one_div]
  change (a • _) * star (a • _) + (a • _) * star (a • _) = _
  simp only [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,smul_smul,half,
    neg_smul,one_smul,← smul_add]
  rw [U33.Q_eq,show (f 0 + f 1)*star (f 0 + f 1) + (f 0 + -f 1)*star (f 0 + -f 1) =
      (2:ℝ) • (f 0 * star (f 0) + f 1 * star (f 1)) by
        simp only [star_add,star_neg,add_mul,mul_add,neg_mul,mul_neg,two_smul]; abel,
      inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
end Estimates


theorem column_bound {l h' s : ℝ} {f : Fin 2 → M} {P N : M}
    (hf : U07.ColFrame e f) (hl : 0 < l) (hu : l ≤ h')
    (hp : U33.Band F e P l h') (hn : U33.Band F e N l h')
    (hs : s = 1 ∨ s = -1) :
    ‖U33.V F f P N s - flat f s‖ ≤ 4*(h'-l)/l := by
  let V := U33.V F f P N s
  let B := U33.B_sqrt P N
  let C := U33.W f P N s
  have g := U33.graph_spec hf hl.le hp hn hs
  have nv : ‖V‖ ≤ 1 := col_norm hf.proj g.initial
  have nf (i : Fin 2) : ‖f i‖ ≤ 1 := col_norm hf.proj (by simp [hf.gram])
  have ns : ‖s • f 1‖ ≤ 1 := by rcases hs with rfl|rfl <;> simpa using nf 1
  have pL := sub_nonneg.mp (nonneg_pos hp.lower)
  have nL := sub_nonneg.mp (nonneg_pos hn.lower)
  have pU := sub_nonneg.mp (nonneg_pos hp.upper)
  have nU := sub_nonneg.mp (nonneg_pos hn.upper)
  have rp := root_error hf.proj hp.corner hl hu pL pU
  have rn := root_error hf.proj hn.corner hl hu nL nU
  have hb := U33.base_spec hf.proj hl.le hp hn
  have rb : ‖B - Real.sqrt (2*l) • e‖ ≤ 2*(h'-l)/Real.sqrt l := by
    have H := root_error hf.proj hb.corner (show 0 < 2*l by positivity)
      (show 2*l ≤ 2*h' by linarith)
      (by rw [two_mul,add_smul]; exact add_le_add pL nL)
      (by rw [two_mul,add_smul]; exact add_le_add pU nU)
    rw [← mul_sub] at H
    exact H.trans (div_le_div_of_nonneg_left (by have := sub_nonneg.mpr hu; positivity)
      (Real.sqrt_pos.mpr hl) (Real.sqrt_le_sqrt (by linarith)))
  have hw : ‖C - Real.sqrt (2*l) • flat f s‖ ≤ 2*(h'-l)/Real.sqrt l := by
    have sc : Real.sqrt (2*l) * (1 / Real.sqrt 2) = Real.sqrt l := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
      field_simp
    have eq : C - Real.sqrt (2*l) • flat f s =
        f 0 * (CFC.sqrt P - Real.sqrt l • e) +
        (s • f 1) * (CFC.sqrt N - Real.sqrt l • e) := by
      unfold C U33.W flat
      rw [smul_smul,sc,smul_add,mul_sub,mul_sub,mul_smul_comm,hf.onSrc,
        mul_smul_comm,smul_mul_assoc s,smul_mul_assoc s,hf.onSrc]
      abel
    rw [eq,two_mul,add_div]
    exact (norm_add_le _ _).trans (add_le_add ((contract (nf 0) _).trans rp)
      ((contract ns _).trans rn))
  have hV : ‖Real.sqrt (2*l) • V - C‖ ≤ 2*(h'-l)/Real.sqrt l := by
    rw [norm_sub_rev,show C = V*B from g.factor,
      show Real.sqrt (2*l) • V = V*(Real.sqrt (2*l) • e) by
        rw [mul_smul_comm,show V*e = V from g.onSrc],← mul_sub]
    exact (contract nv _).trans rb
  have bound := (norm_sub_le_norm_sub_add_norm_sub _ C _).trans (add_le_add hV hw)
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    ← add_div,show 2*(h'-l)+2*(h'-l) = 4*(h'-l) by ring] at bound
  have t' := (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (show l ≤ 2*l by linarith))
    (norm_nonneg _)).trans bound
  apply (le_div_iff₀ hl).mpr
  have hb' := (le_div_iff₀ (Real.sqrt_pos.mpr hl)).mp t'
  rwa [mul_comm (Real.sqrt l),mul_assoc,Real.mul_self_sqrt hl.le] at hb'

private theorem range_bound {l h' s : ℝ} {f : Fin 2 → M} {P N : M}
    (hf : U07.ColFrame e f) (hl : 0 < l) (hu : l ≤ h')
    (hp : U33.Band F e P l h') (hn : U33.Band F e N l h')
    (hs : s = 1 ∨ s = -1) :
    ‖U33.R F f P N s - flat f s * star (flat f s)‖ ≤ 2 * (4*(h'-l)/l) := by
  have nv := col_norm hf.proj (U33.graph_spec hf hl.le hp hn hs).initial
  have nf := col_norm hf.proj (flat_initial hf hs)
  exact (U15.gram_sub_le _ _).trans
    (mul_le_mul (by linarith only [nv,nf]) (column_bound hf hl hu hp hn hs)
      (norm_nonneg _) (by norm_num))


def gap (i : Fin (2^k)) := g₊.Rj i + g₋.Rj i - q i

def colError (ori : Fin (2^k) → Bool) (i : Fin (2^k)) :=
  L11.graphV (m.graph ori) i - flat ((m.graph ori).frame i) ((m.graph ori).eps i)

theorem away_column {a : ℝ} (ha : 0 < a) (i : Fin (2^k)) (hi : a ≤ U34.lo k i)
    (ori : Fin (2^k) → Bool) : ‖colError m ori i‖ ≤ 4*w/a := by
  have mc := m.cell i
  have sg : (m.graph ori).eps i = 1 ∨ (m.graph ori).eps i = -1 := by
    unfold U35.CellGraphInput.eps
    split <;> simp
  have h₁ := column_bound mc.columns (ha.trans_le hi) (U34.endpoints k i).2.1
    mc.posBand mc.band sg
  rw [U34.cell_width] at h₁
  exact h₁.trans (div_le_div_of_nonneg_left (by positivity) ha hi)

theorem away_gap {a : ℝ} (ha : 0 < a) (i : Fin (2^k)) (hi : a ≤ U34.lo k i) :
    ‖gap m i‖ ≤ 16*w/a := by
  have mc := m.cell i
  let f := U34.v_cell (A i) (m.V i)
  let H := fun s => flat f s * star (flat f s)
  have both (s : ℝ) := range_bound (s := s) mc.columns (ha.trans_le hi) (U34.endpoints k i).2.1
    mc.posBand mc.band
  have top : ‖g₊.Rj i - H 1‖ ≤ 2 * (4*w/U34.lo k i) := by
    have ht := both (s := 1) (.inl rfl)
    rw [U34.cell_width] at ht
    exact ht
  have bot : ‖g₋.Rj i - H (-1)‖ ≤ 2 * (4*w/U34.lo k i) := by
    have ht := both (s := -1) (.inr rfl)
    rw [U34.cell_width] at ht
    exact ht
  have eq : H 1 + H (-1) = q i := (flat_total f).trans mc.projection
  rw [gap,← eq,add_sub_add_comm]
  refine (norm_add_le _ _).trans ((add_le_add top bot).trans ?_)
  have hw := U35.width_pos k
  exact (le_of_eq (by ring : 2*(4*w/U34.lo k i)+2*(4*w/U34.lo k i) =
    16*w/U34.lo k i)).trans (div_le_div_of_nonneg_left (by positivity) ha hi)

theorem away_left {a : ℝ} (ha : 0 < a) (i : Fin (2^k)) (hi : a ≤ U34.lo k i)
    (b : Bool) : ‖(m.graph (fun _ => b)).Lj i - (m.graph (fun _ => !b)).Rj i‖ ≤
      16*w/a := by
  have ll (s : Bool) : (m.graph (fun _ => s)).Lj i =
      q i - (m.graph (fun _ => s)).Rj i := by rw [← (m.cell i).projection]; rfl
  have eq : (m.graph (fun _ => b)).Lj i - (m.graph (fun _ => !b)).Rj i = -gap m i := by
    rw [ll,gap]
    cases b <;> simp only [Bool.not_true,Bool.not_false] <;> abel
  rw [eq,norm_neg]
  exact away_gap m ha i hi

/-- 同一阈值适用于所有层、识别、格和取向。 -/
theorem uniform_away {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ {k : ℕ} {v : ℝ → ℝ} {ζ : Fin (2^k) → ℝ}
      (m : L11.LayerMatch F X p u cols k W v ζ), U35.width k < δ →
      ∀ i : Fin (2^k), a ≤ U34.lo k i →
        (∀ ori, ‖colError m ori i‖ < ε) ∧ ‖gap m i‖ < ε ∧
        ∀ b : Bool, ‖(m.graph (fun _ => b)).Lj i - (m.graph (fun _ => !b)).Rj i‖ < ε := by
  refine ⟨ε*a/16,by positivity,?_⟩
  intro n v' ζ' m' hw i hi
  have h₁ : 16*U35.width n/a < ε := (div_lt_iff₀ ha).mpr (by linarith)
  exact ⟨fun ori => (away_column m' ha i hi ori).trans_lt
    ((div_lt_iff₀ ha).mpr (by linarith [U35.width_pos n])),
    (away_gap m' ha i hi).trans_lt h₁,fun b => (away_left m' ha i hi b).trans_lt h₁⟩


/-! ### 直和与一致收敛。用非负实数的有限上确界，空集取零。 -/

omit [WStarAlgebra M] in
theorem norm_direct_sum {ι : Type*} (s : Finset ι) {p' f : ι → M}
    (hp : ∀ i, Projection (p' i)) (ho : Pairwise fun i j => p' i*p' j = 0)
    (hc : ∀ i, InCorner (p' i) (f i)) :
    ‖∑ i ∈ s, f i‖ = ↑(s.sup fun i => ‖f i‖₊) := by
  refine le_antisymm (U35.norm_sum_orth_le s hp ho hc (NNReal.coe_nonneg _)
    (fun i hi => NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun j => ‖f j‖₊) hi))) ?_
  change (↑(s.sup fun i => ‖f i‖₊) : ℝ) ≤ ↑‖∑ i ∈ s, f i‖₊
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun i hi => NNReal.coe_le_coe.mp ?_)
  have eq : p' i * (∑ j ∈ s, f j) = f i := by
    rw [Finset.mul_sum,Finset.sum_eq_single_of_mem i hi _ ,(hc i).1]
    intro j _ ne
    rw [← (hc j).1,← mul_assoc,ho ne.symm,zero_mul]
  exact (congrArg norm eq.symm).le.trans (contract (U35.proj_norm (hp i)) _)

def farCells (k : ℕ) (a : ℝ) := Finset.univ.filter fun i : Fin (2^k) => a ≤ U34.lo k i

def gapSup (s : Finset (Fin (2^k))) : ℝ := ↑(s.sup fun i => ‖gap m i‖₊)

theorem gap_sup_le {a : ℝ} (ha : 0 < a) (s : Finset (Fin (2^k)))
    (hs : ∀ i ∈ s, a ≤ U34.lo k i) : gapSup m s ≤ 16*w/a := by
  have hw := U35.width_pos k
  let b : ℝ≥0 := ⟨16*w/a,by positivity⟩
  change (↑(s.sup fun i => ‖gap m i‖₊) : ℝ) ≤ ↑b
  exact NNReal.coe_le_coe.mpr (Finset.sup_le fun i hi =>
    NNReal.coe_le_coe.mp (away_gap m ha i (hs i hi)))

include hX h hv hex in
theorem gap_sum_norm (s : Finset (Fin (2^k))) :
    ‖∑ i ∈ s, gap m i‖ = gapSup m s := by
  have b := U35.blocks hX h hv hex g₊
  have b' := U35.blocks hX h hv hex g₋
  apply norm_direct_sum s b.proj b.orth
  intro i
  constructor <;> simp only [gap,mul_sub,mul_add,sub_mul,add_mul,(b.proj i).sq,
    (b.right i).left,(b.right i).right,(b'.right i).left,(b'.right i).right]

section Sequence
variable {vs : ℕ → ℝ → ℝ} {tol : ∀ n : ℕ, Fin (2^n) → ℝ}
  (ms : ∀ n, L11.LayerMatch F X p u cols n W (vs n) (tol n))

theorem gap_sup_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun n => gapSup (ms n) (farCells n a)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => 16*U35.width n/a) atTop (𝓝 0) := by
    simpa using ((U35.width_zero.const_mul (16:ℝ)).div_const a)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => NNReal.coe_nonneg _) (fun n =>
      gap_sup_le (ms n) ha _ (fun _ hi => (Finset.mem_filter.mp hi).2))

include hX h in
theorem gap_sum_tendsto (hs : ∀ n, U11.SignFun (vs n) ∧
    U25.LayerExact F X p u cols n W (vs n)) {a : ℝ} (ha : 0 < a)
    (s : ∀ n : ℕ, Finset (Fin (2^n))) (far : ∀ n i, i ∈ s n → a ≤ U34.lo n i) :
    Tendsto (fun n => ‖∑ i ∈ s n, gap (ms n) i‖) atTop (𝓝 0) := by
  have lim : Tendsto (fun n => 16*U35.width n/a) atTop (𝓝 0) := by
    simpa using ((U35.width_zero.const_mul (16:ℝ)).div_const a)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
    (fun _ => norm_nonneg _) (fun n => ?_)
  exact (gap_sum_norm (ms n) hX h (hs n).1 (hs n).2 _).le.trans
    (gap_sup_le (ms n) ha _ (far n))
end Sequence


/-! ### 左右取向与同向子区域 -/

def sameCells (l r : Fin (2^k) → Bool) := Finset.univ.filter fun i => l i = r i
def diffCells (l r : Fin (2^k) → Bool) := Finset.univ.filter fun i => l i ≠ r i

def Lwin (g : U35.CellGraphInput F X p u cols k W v) (s : Finset (Fin (2^k))) :=
  ∑ i ∈ s, g.Lj i

/-- 在异向格上只给出交换等式。 -/
theorem different (l r : Fin (2^k) → Bool) {i : Fin (2^k)} (hi : i ∈ diffCells l r) :
    Jₛ i * (m.graph l).Rj i * Jₛ i = (m.graph r).Rj i ∧
    Jₛ i * (m.graph l).Lj i * Jₛ i = (m.graph r).Lj i := by
  have ne := (Finset.mem_filter.mp hi).2
  have hne : (!(l i)) = r i := by revert ne; cases l i <;> cases r i <;> simp
  have aux := exchange m i
  have rr := aux.flipR (l i)
  have ll := aux.flipL (l i)
  rw [hne] at rr ll
  exact ⟨rr,ll⟩

private theorem left_window (a : U35.Assembly c) (s : Finset (Fin (2^k))) :
    Lwin c s = c.L * U35.Pwin F X p u cols k W v s ∧ Piece (Lwin c s) c.L := by
  have eq : Lwin c s = c.L * U35.Pwin F X p u cols k W v s := by
    rw [U35.Pwin,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (a.block.fixL i).2.symm
  have win := a.window s
  have pl := a.rows.projL
  have pw := win.pieceP.proj
  refine ⟨eq,?_⟩
  rw [eq]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [← mul_assoc,mul_assoc c.L _ c.L,win.commL,← mul_assoc,pl.sq,mul_assoc,pw.sq]
  · rw [star_mul,pl.sa,pw.sa,win.commL]
  · rw [mul_assoc,win.commL,← mul_assoc,pl.sq]
  · rw [← mul_assoc,pl.sq]

/-- 右侧 R 与左侧 L 可以来自不同的全层选择，但在 s 上必须逐格相同。 -/
theorem same_rank (l r : Fin (2^k) → Bool) (a : L11.LayerDecomposition (m.graph l))
    (s : Finset (Fin (2^k))) (hs : ∀ i ∈ s, l i = r i) :
    F.rk ((m.graph r).Rwin s * G₀ * Lwin (m.graph l) s) ≤ 2 * m.sumRank := by
  have eq : (m.graph r).Rwin s = (m.graph l).Rwin s := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [U35.CellGraphInput.Rj,U35.CellGraphInput.eps,L11.LayerMatch.graph,hs i hi]
    rfl
  rw [eq,← (a.assembly.window s).mul,(left_window a.assembly s).1,
    mul_assoc _ _ G₀,mul_assoc,← mul_assoc _ _ (U35.Pwin F X p u cols k W v s)]
  exact (F.rk_mul_right _ _).trans ((F.rk_mul_left _ _).trans a.rankG)


/-! ### 与 U35 固定窗和实际层序列对接 -/

include hX h in
theorem usable_windows {vs : ℕ → ℝ → ℝ} {ν : (ℝ → ℝ) → ℝ}
    (hs : ∀ n, U11.SignFun (vs n) ∧ U25.LayerExact F X p u cols n W (vs n))
    (conv : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
      Tendsto (fun n => U30.nuSign F X p u cols (vs n) f) atTop (𝓝 (ν f)))
    (hW : 0 ∈ W) {n : ℕ} {x : Fin n → ℝ} {η : ℝ}
    (inj : Function.Injective x) (inside : U35.Interior ν W x) (hη : 0 < η) :
    ∃ O, U35.Fixed W x η O ∧ ∃ a > (0:ℝ), ∀ᶠ k in atTop,
      ∀ {ζ : Fin (2^k) → ℝ} (m : L11.LayerMatch F X p u cols k W (vs k) ζ)
        (ori : Fin (2^k) → Bool), U35.Usable (m.graph ori) x η a O ∧
          ∀ i, WindowLabel (m.graph ori) (U35.winCells k (O i)) (x i) η := by
  obtain ⟨O,fix,a,ha,mass⟩ := U35.usable_windows hX h hs conv hW inj inside hη
  refine ⟨O,fix,a,ha,?_⟩
  filter_upwards [mass] with k hm
  intro ζ m ori
  refine ⟨hm _,fun i => ?_⟩
  have xi := (fix.near i (fix.center i)).2
  have ass := U35.assemble hX h (hs k).1 (hs k).2 hW (m.graph ori)
  refine window_label m hX h (hs k).1 ass _ (U35.cellLabel k)
    (U35.label_mem k) ⟨xi.1.le,xi.2.le⟩ hη.le fun j hj => ?_
  rw [← Real.dist_eq]
  exact (Metric.mem_ball.mp (fix.near i (U35.mem_win.mp hj)).1).le

/-- 序列量词不约束各层识别的选法。 -/
structure Convergence (F : II1 M) (X : Fin 3 → M) (p u : M) (cols : Fin 2 → M)
    (W : Finset ℝ) : Prop where
  uniform : ∀ a ε : ℝ, 0 < a → 0 < ε →
    ∃ δ > (0:ℝ), ∀ {n : ℕ} {v : ℝ → ℝ} {ζ : Fin (2^n) → ℝ}
      (m : L11.LayerMatch F X p u cols n W v ζ), U35.width n < δ →
      ∀ i : Fin (2^n), a ≤ U34.lo n i →
        (∀ ori, ‖colError m ori i‖ < ε) ∧ ‖gap m i‖ < ε ∧
        ∀ b : Bool, ‖(m.graph (fun _ => b)).Lj i - (m.graph (fun _ => !b)).Rj i‖ < ε
  limits : ∀ {vs : ℕ → ℝ → ℝ} {tol : ∀ n : ℕ, Fin (2^n) → ℝ}
    (ms : ∀ n, L11.LayerMatch F X p u cols n W (vs n) (tol n)),
    (∀ n, U11.SignFun (vs n) ∧ U25.LayerExact F X p u cols n W (vs n)) →
    ∀ a : ℝ, 0 < a →
      Tendsto (fun n => gapSup (ms n) (farCells n a)) atTop (𝓝 0) ∧
      ∀ s : ∀ n : ℕ, Finset (Fin (2^n)), (∀ n i, i ∈ s n → a ≤ U34.lo n i) →
        Tendsto (fun n => ‖∑ i ∈ s n, gap (ms n) i‖) atTop (𝓝 0)

structure Conclusion (m : L11.LayerMatch F X p u cols k W v ζ) : Prop where
  rows : ∀ ori, L11.LayerDecomposition (m.graph ori)
  cell : ∀ ori i, ∀ x ∈ Icc (U34.lo k i) (U34.hi k i), CellLabel (m.graph ori) i x
  window : ∀ ori s (tag : Fin (2^k) → ℝ),
    (∀ i, tag i ∈ Icc (U34.lo k i) (U34.hi k i)) →
    ∀ x ∈ Icc (0:ℝ) 1, ∀ η : ℝ, 0 ≤ η → (∀ i ∈ s, |tag i-x| ≤ η) →
      WindowLabel (m.graph ori) s x η
  swap : ∀ i, Exchange m i
  column : ∀ a : ℝ, 0 < a → ∀ i, a ≤ U34.lo k i → ∀ ori, ‖colError m ori i‖ ≤ 4*w/a
  away : ∀ a : ℝ, 0 < a → ∀ i, a ≤ U34.lo k i → ‖gap m i‖ ≤ 16*w/a
  direct : ∀ s, ‖∑ i ∈ s, gap m i‖ = gapSup m s
  convergence : Convergence F X p u cols W
  same : ∀ l r : Fin (2^k) → Bool,
    Piece ((m.graph r).Rwin (sameCells l r)) (m.graph r).R ∧
    Piece (Lwin (m.graph l) (sameCells l r)) (m.graph l).L ∧
    F.rk ((m.graph r).Rwin (sameCells l r) * G₀ * Lwin (m.graph l) (sameCells l r)) ≤
      2*m.sumRank
  opposite : ∀ l r : Fin (2^k) → Bool, ∀ i ∈ diffCells l r,
    Jₛ i * (m.graph l).Rj i * Jₛ i = (m.graph r).Rj i ∧
    Jₛ i * (m.graph l).Lj i * Jₛ i = (m.graph r).Lj i

include hX h hv hex in
/-- L12。(4.4) 从 rows 读取，(4.5) 及多项式列从 cell 和 window 读取，
(4.6) 与 (4.7) 分别由 swap 和 convergence 给出。 -/
theorem result (hW : 0 ∈ W) (matchData : L11.LayerMatch F X p u cols k W v ζ) :
    Conclusion matchData := by
  have dec := L11.decompose hX h hv hex hW matchData
  refine ⟨dec,fun ori i _ hx => cell_label (dec ori).assembly i hx,
    fun ori s tag mem _ hx _ hη near =>
      window_label matchData hX h hv (dec ori).assembly s tag mem hx hη near,
    exchange matchData,fun _ ha => away_column matchData ha,fun _ ha => away_gap matchData ha,
    gap_sum_norm matchData hX h hv hex,?_,?_,fun l r _ hi => different matchData l r hi⟩
  · refine ⟨fun _ _ ha hε => uniform_away ha hε,?_⟩
    intro vs tol ms hs a ha
    exact ⟨gap_sup_tendsto ms ha,gap_sum_tendsto hX h ms hs ha⟩
  · intro l r
    exact ⟨((dec r).assembly.window _).pieceR,(left_window (dec l).assembly _).2,
      same_rank matchData l r (dec l) _ (fun _ hi => (Finset.mem_filter.mp hi).2)⟩

end
end Compression.Work.L12
