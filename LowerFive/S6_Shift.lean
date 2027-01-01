import LowerFive.S6_Haar

/-! Differentiate in the Banach space of continuous functions on the
compact ensemble. The expectation is a bounded linear functional. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
open MeasureTheory
open scoped Matrix.L2OpNorm ComplexConjugate
variable {ι : Type u} {n : ℕ}

def fixed (ι : Type u) : Mat n →L[ℂ] Obs ι n :=
  LinearMap.toContinuousLinearMap
    { toFun := ContinuousMap.const _
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

def obsEntry (i j : Fin n) : Obs ι n →L[ℂ] Func ι n :=
  ContinuousLinearMap.compLeftContinuousCompact _
    (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap

def nt : Mat n →ₗ[ℂ] ℂ where
  toFun := trn
  map_add' x y := by simp [trn, add_div]
  map_smul' c x := by simp [trn,mul_div_assoc]

def obsTrace : Obs ι n →L[ℂ] Func ι n :=
  ContinuousLinearMap.compLeftContinuousCompact _ nt.toContinuousLinearMap

@[simp] theorem fixed_eval (H : Mat n) (q : Ensemble ι n) : fixed ι H q = H := rfl
@[simp] theorem obsEntry_eval (i j : Fin n) (X : Obs ι n) (q : Ensemble ι n) :
    obsEntry i j X q = X q i j := rfl
@[simp] theorem obsTrace_eval (X : Obs ι n) (q : Ensemble ι n) :
    obsTrace X q = trn (X q) := rfl

def Moves (s : Shift ι n) (X D : Obs ι n) : Prop :=
  HasDerivAt (fun t => X.comp (s.act t)) D 0

variable {s : Shift ι n} {X Y D E : Obs ι n}

@[simp] theorem shift_zero {A : Type*} [TopologicalSpace A]
    (s : Shift ι n) (X : C(Ensemble ι n,A)) : X.comp (s.act 0) = X := by
  ext q
  simp [s.zero]

theorem Moves.mul (h : Moves s X D) (g : Moves s Y E) :
    Moves s (X*Y) (D*Y+X*E) := by
  unfold Moves at *
  have hh := h.mul g
  rw [shift_zero,shift_zero] at hh
  exact hh

theorem Moves.constant (s : Shift ι n) (X : Mat n) :
    Moves s (Ch06.fixed ι X) 0 := by
  unfold Moves
  exact hasDerivAt_const 0 (fixed ι X)

theorem Moves.adjoint (h : Moves s X D) : Moves s (star X) (star D) :=
  (starL' ℝ (A := Obs ι n)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

theorem Moves.unique (h : Moves s X D) (g : Moves s X E) : D = E := by
  unfold Moves at *
  exact h.unique g

theorem shift_one (s : Shift ι n) : Moves s 1 0 := by
  have he : (fun t => (1 : Obs ι n).comp (s.act t)) = (fun _ : ℝ => (1 : Obs ι n)) :=
    funext fun t => ContinuousMap.ext fun q => rfl
  unfold Moves
  rw [he]
  exact hasDerivAt_const 0 (1 : Obs ι n)

theorem adjoint_rule {R : Type*} [Ring R] [StarRing R] {x d : R}
    (h : star d * x + star x * d = 0) (hy : x * star x = 1) :
    star d = -(star x * d * star x) := by
  calc
    star d = star d * x * star x := by rw [mul_assoc,hy,mul_one]
    _ = -(star x * d * star x) := by rw [eq_neg_of_add_eq_zero_left h,neg_mul]

theorem Moves.dstar (h : Moves s X D) (hx : star X * X = 1) (hy : X * star X = 1) :
    Moves s (star X) (-(star X * D * star X)) := by
  have h₁ := h.adjoint.mul h
  rw [hx] at h₁
  have hh := h₁.unique (shift_one s)
  rw [← adjoint_rule hh hy]
  exact h.adjoint

def diffTest (i j : Fin n) (X D : Obs ι n) : Func ι n :=
  obsEntry i j D * obsTrace (star X) -
    obsEntry i j X * obsTrace (star X * D * star X)

theorem Moves.evalCLM (h : Moves s X D) (L : Mat n →L[ℂ] ℂ) :
    let G := ContinuousLinearMap.compLeftContinuousCompact (Ensemble ι n) L
    HasDerivAt (fun t => (G X).comp (s.act t)) (G D) 0 := by
  let G := ContinuousLinearMap.compLeftContinuousCompact (Ensemble ι n) L
  have he : (fun t => (G X).comp (s.act t)) =
      (G.restrictScalars ℝ) ∘ (fun t => X.comp (s.act t)) :=
    funext fun t => ContinuousMap.ext fun q => rfl
  dsimp only
  rw [he]
  exact (G.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h

theorem Shift.product (s : Shift ι n) {a b c d : Func ι n}
    (ha : HasDerivAt (fun t => a.comp (s.act t)) c 0)
    (hb : HasDerivAt (fun t => b.comp (s.act t)) d 0) :
    expect ι n (c * b + a * d) = 0 := by
  have h := ha.mul hb
  rw [shift_zero,shift_zero] at h
  exact s.vanish (f := a * b) h

theorem Moves.cancel (h : Moves s X D) (hx : star X * X = 1) (hy : X * star X = 1)
    (i j : Fin n) : expect ι n (diffTest i j X D) = 0 := by
  have he : HasDerivAt (fun t => (obsEntry i j X).comp (s.act t)) (obsEntry i j D) 0 :=
    h.evalCLM (Matrix.entryLinearMap ℂ ℂ i j).toContinuousLinearMap
  have ht : HasDerivAt (fun t => (obsTrace (star X)).comp (s.act t))
      (obsTrace (-(star X * D * star X))) 0 :=
    (h.dstar hx hy).evalCLM nt.toContinuousLinearMap
  have hh := s.product he ht
  rw [map_neg,mul_neg,← sub_eq_add_neg] at hh
  exact hh

def turn {H : Mat n} (hh : star H = -H) (t : ℝ) : U n :=
  ⟨NormedSpace.exp ℝ (t • H), NormedSpace.exp_mem_unitary_of_mem_skewAdjoint ℝ
    (skewAdjoint.mem_iff.mpr (by simp [star_smul,hh]))⟩

@[simp] theorem turn_zero {H : Mat n} (hh : star H = -H) : turn hh 0 = 1 := by
  apply Subtype.ext
  change NormedSpace.exp ℝ ((0:ℝ) • H) = 1
  simp

theorem turn_deriv {H : Mat n} (hh : star H = -H) :
    HasDerivAt (fun t => fixed ι (turn hh t).val) (fixed ι H) 0 := by
  have h := hasDerivAt_exp_smul_const H (0:ℝ)
  rw [zero_smul,NormedSpace.exp_zero,one_mul] at h
  exact ((fixed ι).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 h


end Compression.LowerFive.Ch06
