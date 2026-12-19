import Facts.Limits
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Ambient spectral calculus. All laws are guarded by self-adjointness.
Functions may be unbounded away from the closed norm interval. -/
noncomputable section
namespace Compression.Library
open Compression.Book MeasureTheory
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

def ValidBorel (x : M) (f : ℝ → ℂ) : Prop :=
  Measurable f ∧ ∃ R : ℝ, ∀ t : ℝ, |t| ≤ ‖x‖ → ‖f t‖ ≤ R

def chi (S : Set ℝ) (t : ℝ) : ℂ := by
  classical
  exact if t ∈ S then 1 else 0

/-- The usual bounded Borel spectral theorem in an ambient finite algebra.
No choice is asserted for a pair of equidistributed operators. -/
structure BorelModel (F : II1 M) where
  val : M → (ℝ → ℂ) → M
  μ : M → Measure ℝ
  scalar : ∀ {x : M}, star x = x → ∀ c : ℂ, val x (fun _ => c) = c • (1 : M)
  coord : ∀ {x : M}, star x = x → val x (fun s => (s : ℂ)) = x
  agree : ∀ {x : M} {f g : ℝ → ℂ}, star x = x → ValidBorel x f → ValidBorel x g →
    (∀ t, |t| ≤ ‖x‖ → f t = g t) → val x f = val x g
  sum : ∀ {x : M} {f g : ℝ → ℂ}, star x = x → ValidBorel x f → ValidBorel x g →
    val x (fun t => f t + g t) = val x f + val x g
  prod : ∀ {x : M} {f g : ℝ → ℂ}, star x = x → ValidBorel x f → ValidBorel x g →
    val x (fun t => f t * g t) = val x f * val x g
  adj : ∀ {x : M} {f : ℝ → ℂ}, star x = x → ValidBorel x f →
    val x (fun t => star (f t)) = star (val x f)
  bound : ∀ {x : M} {f : ℝ → ℂ} {c : ℝ}, star x = x → ValidBorel x f →
    (∀ t, |t| ≤ ‖x‖ → ‖f t‖ ≤ c) → ‖val x f‖ ≤ c
  pos : ∀ {x : M} {f : ℝ → ℂ}, star x = x → ValidBorel x f →
    (∀ t, |t| ≤ ‖x‖ → (f t).im = 0 ∧ 0 ≤ (f t).re) → Pos (val x f)
  intertwine : ∀ {x y v : M} {f : ℝ → ℂ}, star x = x → star y = y →
    x*v = v*y → ValidBorel x f → ValidBorel y f → val x f * v = v * val y f
  proj : ∀ {x : M} {S : Set ℝ}, star x = x → MeasurableSet S → Projection (val x (chi S))
  mono : ∀ {x : M} {S T : Set ℝ}, star x = x → MeasurableSet S → MeasurableSet T →
    S ⊆ T → Piece (val x (chi S)) (val x (chi T))
  prob : ∀ {x : M}, star x = x → IsProbabilityMeasure (μ x)
  support : ∀ {x : M}, star x = x → μ x {t : ℝ | ‖x‖ < |t|} = 0
  mass : ∀ {x : M} {S : Set ℝ}, star x = x → MeasurableSet S →
    F.tr (val x (chi S)) = (μ x).real S
  trace : ∀ {x : M} {f : ℝ → ℂ}, star x = x → ValidBorel x f →
    Integrable f (μ x) ∧ F.tau (val x f) = ∫ t, f t ∂(μ x)

namespace II1
/-- S01. Self-adjoint spectral theorem with the scalar trace measure. -/
axiom borelExists (F : II1 M) : Nonempty (BorelModel F)

variable (F : II1 M)
def borel : BorelModel F := Classical.choice F.borelExists
def fc (x : M) (f : ℝ → ℂ) : M := F.borel.val x f
def spectral (x : M) (S : Set ℝ) : M := F.fc x (chi S)
def tail (x : M) (t : ℝ) : ℝ := F.tr (F.spectral x (Set.Ioi t))
def fcCorner (p x : M) (f : ℝ → ℂ) : M := comp p (F.fc x f)

theorem spectral_proj {x : M} {S : Set ℝ} (hx : star x=x) (hS : MeasurableSet S) :
    Projection (F.spectral x S) := F.borel.proj hx hS

theorem spectral_mass {x : M} {S : Set ℝ} (hx : star x=x) (hS : MeasurableSet S) :
    F.tr (F.spectral x S) = (F.borel.μ x).real S := F.borel.mass hx hS

theorem fc_zero {f : ℝ → ℂ} (h : Measurable f) :
    F.fc 0 f = f 0 • (1:M) := by
  have hz : ValidBorel (0:M) f := by
    refine ⟨h, ‖f 0‖, ?_⟩
    intro t ht
    have e : t=0 := abs_nonpos_iff.mp (by simpa only [norm_zero] using ht)
    rw [e]
  have hk : ValidBorel (0:M) (fun _ => f 0) :=
    ⟨measurable_const, ‖f 0‖, fun _ _ => le_rfl⟩
  have hc := F.borel.agree (star_zero M) hz hk (by
    intro t ht
    have e : t=0 := abs_nonpos_iff.mp (by simpa only [norm_zero] using ht)
    exact congrArg f e)
  exact hc.trans (F.borel.scalar (star_zero M) (f 0))

theorem fc_commute {x a : M} {f : ℝ → ℂ} (hx : star x=x)
    (hxa : x*a=a*x) (hf : ValidBorel x f) : F.fc x f*a=a*F.fc x f :=
  F.borel.intertwine hx hx hxa hf hf

/-- In a zero corner the ambient value still has its f(0) contribution. -/
theorem fc_corner {p x : M} {f : ℝ → ℂ} (hp : Projection p) (hc : InCorner p x)
    (hx : star x=x) (hf : ValidBorel x f) :
    F.fc x f = F.fcCorner p x f + f 0 • ((1:M)-p) := by
  have hv : x*(1-p)=(1-p)*0 := by rw [mul_sub,mul_one,hc.2,sub_self,mul_zero]
  have hz : ValidBorel (0:M) f := by
    refine ⟨hf.1, ‖f 0‖, ?_⟩
    intro t ht
    have e : t=0 := abs_nonpos_iff.mp (by simpa only [norm_zero] using ht)
    rw [e]
  have h0 : F.fc x f*(1-p)=(1-p)*F.fc 0 f :=
    F.borel.intertwine hx (star_zero M) hv hf hz
  rw [F.fc_zero hf.1,mul_smul_comm,mul_one] at h0
  have hk := F.fc_commute hx (hc.2.trans hc.1.symm) hf
  have he : F.fcCorner p x f = F.fc x f*p := by
    rw [fcCorner,comp,← hk,mul_assoc,hp.sq]
  rw [he,← h0,← mul_add, add_sub_cancel,mul_one]

theorem fc_corner_zero {p x : M} {f : ℝ → ℂ} (hp : Projection p) (hc : InCorner p x)
    (hx : star x=x) (hf : ValidBorel x f) (h0 : f 0 = 0) :
    F.fc x f = F.fcCorner p x f := by
  have h := F.fc_corner hp hc hx hf
  rwa [h0,zero_smul,add_zero] at h
end II1
end Compression.Library
end
