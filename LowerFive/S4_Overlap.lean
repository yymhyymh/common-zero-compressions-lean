import LowerFive.S4_Words

/-! A recursion for two alternating series. A centered separator at each
junction kills the trace. A scalar junction yields the strict angle multiplier. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work
open scoped ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} {T : Pullback W}
variable {ι : Type} {a b d x y z : ι → M} {r : ι → ℂ} {m n : ℕ}

variable {d' : ι → M}
def varF (W : CommonPieceWitness F e) : ι → ℂ := fixed (variance W : ℂ)
def coefF (W : CommonPieceWitness F e) : ι → ℂ := fixed ((2*s W:ℝ) : ℂ)

structure Wave (T : Pullback W) (d y : ι → M) : Prop where
  coeff : T.Ctr d
  eqn : ∀ i, T.Series (d i) (y i)

theorem Sep.kill (ha : T.Sep a) (i : ι) {u : M} (hu : T.Run u) :
    ν W (u*a i) = 0 := by
  cases ha with
  | first h => rw [ν_cyc]; exact hu.good.test (h.val i)
  | snoc h k =>
    simp only [Pi.mul_apply,fixed,← mul_assoc]
    rw [ν_cyc]
    exact (h.join i hu .single).good.test (k.val i)

namespace Wave
variable (h : T.Wave d y)

theorem left (h : T.Wave d y) : y = fixed T.X₀ + fixed T.X₀*d*y :=
  funext fun i => (h.eqn i).xleft
theorem right (h : T.Wave d y) : y = fixed T.X₀ + y*d*fixed T.X₀ :=
  funext fun i => (h.eqn i).xright
theorem wl (h : T.Wave d y) : fixed W.w*y = y := by
  conv => lhs; rw [h.left]
  rw [mul_add,X_left,← mul_assoc,← mul_assoc,X_left,← h.left]
theorem wr (h : T.Wave d y) : y*fixed W.w = y := by
  conv => lhs; rw [h.right]
  rw [add_mul,X_right,mul_assoc,X_right,← h.right]

theorem peel_right (h : T.Wave d y) : y*fixed T.X₀ =
    varF (ι:=ι) W • fixed (ι:=ι) W.w + coefF (ι:=ι) W • y + varF (ι:=ι) W • (y*d) := by
  conv => lhs; rw [h.right]
  conv => rhs; arg 1; arg 2; rw [h.right]
  rw [add_mul,mul_assoc (y*d),X_square,mul_add,mul_smul_comm,mul_smul_comm,
    mul_assoc y d,h.coeff.toCol.right,smul_add]
  unfold varF coefF
  abel

theorem peel_left (h : T.Wave d y) : fixed T.X₀*y =
    varF (ι:=ι) W • fixed (ι:=ι) W.w + coefF (ι:=ι) W • y + varF (ι:=ι) W • (d*y) := by
  conv => lhs; rw [h.left]
  conv => rhs; arg 1; arg 2; rw [h.left]
  rw [mul_add,← mul_assoc,← mul_assoc,X_square,add_mul,smul_mul_assoc,smul_mul_assoc,
    h.coeff.toCol.left,add_mul,smul_mul_assoc,smul_mul_assoc,smul_add]
  unfold varF coefF
  abel

theorem one (h : T.Wave d y) (ha : T.Poly a) : Bd (av W (y*a)) := by
  suffices k : T.Test (fun x : ι → M => Bd (av W (y*x))) from k.poly ha
  have hα : Bd (varF (ι:=ι) W) := .const _
  have hβ : Bd (coefF (ι:=ι) W) := .const _
  constructor
  · intro x z hx hz
    rw [mul_add,av_add]; exact hx.add hz
  · intro r x hr hx
    rw [mul_smul_comm,av_smul]; exact hr.mul hx
  · refine ⟨0,le_rfl,fun i => ?_⟩
    change ‖ν W (y i*W.w)‖ ≤ 0
    rw [ν_cyc,(h.eqn i).first T.color_w,norm_zero]
  · intro x hsep
    refine ⟨0,le_rfl,fun i => ?_⟩
    change ‖ν W (y i*x i)‖ ≤ 0
    rw [ν_cyc,(h.eqn i).test _ (fun u hu => by rw [ν_cyc]; exact hsep.kill i hu),norm_zero]
  · intro x hx ih
    have k := ih T.unit_col
    rw [← mul_assoc,h.wr] at k
    rw [← mul_assoc,h.peel_right,add_mul,add_mul,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,
      av_add,av_add,av_smul,av_smul,av_smul,mul_assoc y d]
    exact ((hα.mul (T.unit_col.bd.mul hx.bd |>.av_bd W)).add (hβ.mul k)).add
      (hα.mul (ih h.coeff.toCol))
  · intro x hx ih
    have k := ih T.unit_col
    rw [av_mul W y,mul_assoc,h.wl,av_mul W x] at k
    rw [← mul_assoc,av_mul W (y*x),← mul_assoc,h.peel_left,add_mul,add_mul,smul_mul_assoc,
      smul_mul_assoc,smul_mul_assoc,av_add,av_add,av_smul,av_smul,av_smul]
    have v := ih h.coeff.toCol
    rw [← mul_assoc,av_mul W (y*x),← mul_assoc] at v
    exact ((hα.mul (T.unit_col.bd.mul hx.bd |>.av_bd W)).add (hβ.mul k)).add (hα.mul v)

theorem separated (h : T.Wave d y) (k : T.Wave d' z) (ha : T.Sep a) (hb : T.Sep b) :
    Bd (av W (y*a*z*b)) := by
  refine ⟨0,le_rfl,fun i => ?_⟩
  simp only [av,Pi.mul_apply]
  apply norm_le_zero_iff.mpr
  rw [ν_cyc,← mul_assoc]
  apply (k.eqn i).test
  intro u hu
  rw [mul_assoc,ν_cyc W (b i),mul_assoc (y i),mul_assoc (y i),ν_cyc W (y i)]
  apply (h.eqn i).test
  intro v hv
  rw [ν_cyc W _ v,← mul_assoc,← mul_assoc]
  exact hb.kill i (ha.join i hv hu)

theorem reduce (h : T.Wave d y) (k : T.Wave d' z) (hb : T.Poly b)
    (hu : Bd (av W (y*z*b)))
    (hs : ∀ {x}, T.Sep x → Bd (av W (y*x*z*b))) (ha : T.Poly a) :
    Bd (av W (y*a*z*b)) := by
  suffices ht : T.Test (fun x : ι → M => Bd (av W (y*x*z*b))) from ht.poly ha
  have hα : Bd (varF (ι:=ι) W) := .const _
  have hβ : Bd (coefF (ι:=ι) W) := .const _
  constructor
  · intro x x' hx hx'
    rw [mul_add,add_mul,add_mul,av_add]; exact hx.add hx'
  · intro r x hr hx
    rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,av_smul]; exact hr.mul hx
  · rw [h.wr]; exact hu
  · exact fun hx => hs hx
  · intro x hx ih
    have k₀ := ih T.unit_col
    rw [← mul_assoc y,h.wr] at k₀
    have single : Bd (av W (fixed W.w*x*z*b)) := by
      rw [mul_assoc _ z,av_mul, mul_assoc z]
      simpa only [mul_assoc] using k.one ((hb.mul T.unit_col.poly).mul hx)
    rw [← mul_assoc y,h.peel_right]
    simp only [add_mul,smul_mul_assoc,av_add,av_smul]
    rw [mul_assoc y d]
    exact ((hα.mul single).add (hβ.mul k₀)).add (hα.mul (ih h.coeff.toCol))
  · intro x hx ih
    have k₀ := ih T.unit_col
    rw [mul_assoc y _ z, mul_assoc x,k.wl,← mul_assoc y] at k₀
    have single := h.one ((hx.mul T.unit_col.poly).mul hb)
    rw [mul_assoc y _ z,mul_assoc x,k.peel_left]
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,av_add,av_smul]
    have v := ih k.coeff.toCol
    simp only [mul_assoc] at single k₀ v ⊢
    exact ((hα.mul single).add (hβ.mul k₀)).add (hα.mul v)
end Wave

def Angle (W : CommonPieceWitness F e) (d d' : ι → M) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ i, ‖(varF (ι:=ι) W * av W (d*d')) i‖ ≤ 1-δ

theorem Angle.flip (h : Angle W d d') : Angle W d' d := by
  unfold Angle
  rw [av_mul]
  exact h

theorem Angle.absorb (h : Angle W d d') {f : ι → ℂ}
    (hf : Bd (f - varF (ι:=ι) W * (av W (d*d') * f))) : Bd f := by
  obtain ⟨δ,hδ,h⟩ := h
  obtain ⟨C,hc,k⟩ := hf
  refine ⟨C/δ,by positivity,fun i => (le_div_iff₀ hδ).mpr ?_⟩
  rw [← mul_assoc] at k
  have l := k i
  simp only [Pi.sub_apply] at l
  let r := (varF (ι:=ι) W * av W (d*d')) i
  change ‖f i - r*f i‖ ≤ C at l
  have b : ‖r‖ ≤ 1-δ := h i
  have v := norm_sub_norm_le (f i) (r*f i)
  rw [norm_mul] at v
  nlinarith only [v,l,mul_le_mul_of_nonneg_right b (norm_nonneg (f i))]

namespace Wave

theorem contact (h : T.Wave d y) (k : T.Wave d' z) (ang : Angle W d d')
    (hb : T.Poly b) (hs : ∀ {x}, T.Sep x → Bd (av W (y*x*z*b))) :
    Bd (av W (y*z*b)) := by
  have id : y*z = y*fixed T.X₀ + varF (ι:=ι) W • (d'*z) +
      coefF (ι:=ι) W • (y*d'*z) + varF (ι:=ι) W • (y*(d*d')*z) := by
    calc
      _ = y*fixed T.X₀ + y*fixed T.X₀*d'*z := by
        conv => lhs; rw [k.left]
        simp only [mul_add,mul_assoc]
      _ = _ := by
        conv => lhs; arg 2; rw [h.peel_right]
        simp only [add_mul,smul_mul_assoc,k.coeff.toCol.left,mul_assoc]
        abel
  have hα : Bd (varF (ι:=ι) W) := .const _
  have hβ : Bd (coefF (ι:=ι) W) := .const _
  have first : Bd (av W (y*fixed T.X₀*b)) := by
    rw [mul_assoc]; exact h.one (T.poly_X.mul hb)
  have second : Bd (av W (d'*z*b)) := by
    rw [mul_assoc,av_mul W d',mul_assoc]
    exact k.one (hb.mul k.coeff.toCol.poly)
  have third := hs (.first k.coeff)
  have rest := hs (.first (h.coeff.toCol.mul k.coeff.toCol).ctr)
  rw [mul_sub,mul_smul_comm,h.wr,sub_mul,smul_mul_assoc,sub_mul,smul_mul_assoc,
    av_sub,av_smul] at rest
  apply ang.absorb
  have comb := ((first.add (hα.mul second)).add (hβ.mul third)).add (hα.mul rest)
  conv => arg 1; lhs; rw [id]
  simp only [add_mul,smul_mul_assoc,av_add,av_smul,add_assoc]
  rw [mul_sub] at comb
  simpa only [add_sub_assoc,add_assoc] using comb

theorem both (h : T.Wave d y) (k : T.Wave d' z) (ang : Angle W d d')
    (ha : T.Poly a) (hb : T.Poly b) : Bd (av W (y*a*z*b)) := by
  have sep {x} (hx : T.Sep x) : Bd (av W (y*x*z*b)) := by
    rw [mul_assoc (y*x),av_mul W (y*x),← mul_assoc]
    exact k.reduce h hx.poly
      (k.contact h ang.flip hx.poly (fun hy => k.separated h hy hx))
      (fun hy => k.separated h hy hx) hb
  exact h.reduce k hb (h.contact k ang hb sep) sep ha

end Wave
end Pullback
end Compression.LowerFive.Ch12_14
