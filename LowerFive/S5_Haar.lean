import LowerFive.S5_Diagonal

/-! Chapter 17.2. Orthogonal powers eliminate both the diagonal and the
antidiagonal for a Haar unitary without a choice of argument function. -/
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

def Haar (F : II1 M) (u : M) : Prop :=
  star u * u = 1 ∧ u * star u = 1 ∧ ∀ k : ℕ, 0 < k → F.tau (u^k) = 0

theorem haar_orth {u : M} (h : Haar F u) {i j : ℕ} (hij : i < j) :
    F.tau (star (u^i) * u^j) = 0 := by
  have hi (k : ℕ) : star (u^k) * u^k = 1 := by
    induction k with
    | zero => simp
    | succ n ih => rw [pow_succ,star_mul,mul_assoc,← mul_assoc (star (u^n)),ih,one_mul,h.1]
  rw [show j = i + (j-i) by omega,pow_add,← mul_assoc,hi,one_mul]
  exact h.2.2 _ (by omega)

theorem haar_energy {u : M} (h : Haar F u) (n : ℕ) :
    F.n2sq (∑ i : Fin n, u^i.val) = n := by
  have hterm (i j : Fin n) :
      F.tr (star (u^i.val) * u^j.val) = if i = j then 1 else 0 := by
    split
    · subst j
      have he (k : ℕ) : star (u^k) * u^k = 1 := by
        induction k with
        | zero => simp
        | succ l ih => rw [pow_succ,star_mul,mul_assoc,← mul_assoc (star (u^l)),ih,one_mul,h.1]
      rw [he,F.traceFacts.one]
    · rename_i hij
      rw [F.tr_eq_re]
      rcases lt_or_gt_of_ne hij with lt|lt
      · rw [haar_orth h lt]; rfl
      · have he := F.star_eq (star (u^j.val) * u^i.val)
        rw [star_mul,star_star,haar_orth h lt,star_zero] at he
        rw [he]; rfl
  simp only [II1.n2sq,star_sum,Finset.sum_mul,Finset.mul_sum,map_sum,hterm]
  simp

theorem haar_fixed_zero {u y : M} (h : Haar F u) (hy : u*y = y) : y = 0 := by
  let p := F.ls y
  have hp : Projection p := (F.ls_spec _).proj
  have hu : u*p = p := by
    have he := left_fixed F (x := u-1) (y := y) (by rw [sub_mul,hy,one_mul,sub_self])
    rw [sub_mul,one_mul,sub_eq_zero] at he
    exact he
  have hpow (k : ℕ) : u^k*p = p := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ,mul_assoc,hu,ih]
  have bound (n : ℕ) : ((n:ℝ) * F.tr p)^2 ≤ (n:ℝ) * F.tr p := by
    let s := ∑ i : Fin n, u^i.val
    have hh : s * p = (n:ℝ) • p := by
      simp only [s,Finset.sum_mul,hpow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        Nat.cast_smul_eq_nsmul]
    have he : F.tr (star p*s) = n * F.tr p := by
      rw [hp.sa,F.traceFacts.cyclic,hh,map_smul,smul_eq_mul]
    have hn : (n:ℝ) * F.tr p ≤ ‖F.tau (star p*s)‖ := by
      rw [← he]
      exact Complex.re_le_norm _
    have hcs := F.traceCS p s
    rw [show F.n2sq p = F.tr p by rw [II1.n2sq,hp.sa,hp.sq],
      show F.n2sq s = n from haar_energy h n,mul_comm (F.tr p)] at hcs
    exact (pow_le_pow_left₀ (mul_nonneg (by positivity) (F.traceFacts.nonneg hp)) hn 2).trans hcs
  apply Classical.byContradiction
  intro hn
  have hpos : 0 < F.tr p := F.proj_pos hp (by
    intro h0
    have he : p*y=y := (F.ls_spec _).fix
    rw [h0,zero_mul] at he
    exact hn he.symm)
  obtain ⟨n,hn'⟩ := exists_nat_gt (1/F.tr p)
  have hg := (div_lt_iff₀ hpos).mp hn'
  nlinarith only [bound n, hg]

theorem rect_haar {u v : M} (T : TensorOpData F) (h : Haar F u)
    (hv : star v * v = 1) (hv' : v * star v = 1) : Haar T.FA (rect T u v) := by
  have hs : star (rect T u v) = rect T (star u) (star v) := by
    rw [rect,star_mul,← right_star,← map_star,rect,commute]
  have hpow (k : ℕ) : rect T u v ^ k = rect T (u^k) (v^k) := by
    induction k with
    | zero => simp [rect]
    | succ k ih => rw [pow_succ,ih,rect_mul,pow_succ,pow_succ' v]
  refine ⟨?_,?_,?_⟩
  · rw [hs,rect_mul,h.1,hv',rect,map_one,right_one,mul_one]
  · rw [hs,rect_mul,h.2.1,hv,rect,map_one,right_one,mul_one]
  · intro k hk
    rw [hpow,rect,right,T.prod_tau,h.2.2 _ hk,zero_mul]

theorem haar_intertwine {u v : M} (hu : Haar F u) (hv : star v * v = 1)
    (hv' : v * star v = 1) {z : T.A} (h : T.L u * z = right T v * z) : z = 0 := by
  apply haar_fixed_zero (rect_haar (v := star v) T hu (by rw [star_star,hv']) (by rw [star_star,hv]))
  rw [rect,commute,mul_assoc,h,← mul_assoc,← right_mul,hv',right_one,one_mul]

theorem haar_tied {u : M} (hu : Haar F u) {z : T.A} (h : Tied T u z) : z = 0 :=
  haar_intertwine hu hu.1 hu.2.1 h

theorem haar_anti {u : M} (hu : Haar F u) {z : T.A}
    (h : right T u * z + T.L u * z = 0) : z = 0 := by
  apply haar_intertwine (T := T) hu (v := -u) (by simp [hu.1]) (by simp [hu.2.1])
  have he : right T (-u) = -right T u := by simp [right]
  rw [he,neg_mul]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

/-- Differential of the square and the two commutation relations for its
logarithmic derivative. The argument needs only the Haar law of B v A v*. -/
theorem square_vertical_zero {V B A : M} (hv : Haar F V)
    (hprod : Haar F (B * (V^2 * A * star (V^2)))) {d : T.A}
    (hB : Tied T B (right T (star (V^2)) * (right T V * d + T.L V * d)))
    (hA : Tied T (V^2 * A * star (V^2))
      (right T (star (V^2)) * (right T V * d + T.L V * d))) : d = 0 := by
  have hz := haar_tied hprod (tied_mul hB hA)
  have he := congrArg (right T (V^2) * ·) hz
  dsimp only at he
  have hh : star (V^2) * V^2 = 1 := by
    rw [sq,star_mul,mul_assoc,← mul_assoc (star V) V V,hv.1,one_mul,hv.1]
  rw [← mul_assoc,← right_mul,hh,right_one,one_mul,mul_zero] at he
  exact haar_anti hv he


theorem unitary_sq {u : M} (h : star u * u = 1) :
    star (u^2) * u^2 = 1 := by
  rw [sq,star_mul,mul_assoc,← mul_assoc (star u) u u,h,one_mul,h]

theorem tied_right {x y : M} (h : x*y = y*x) {d : T.A} (hd : Tied T x d) :
    Tied T x (right T y * d) := by
  unfold Tied at *
  rw [← mul_assoc,commute,mul_assoc,hd,← mul_assoc,← right_mul,h,right_mul,mul_assoc]

theorem tied_left {x y : M} (h : x*y = y*x) {d : T.A} (hd : Tied T x d) :
    Tied T x (T.L y * d) := by
  unfold Tied at *
  rw [← mul_assoc,← map_mul,h,map_mul,mul_assoc,hd,← mul_assoc,commute,mul_assoc]

theorem tied_square {x y : M} (h : x*y = y*x) {d : T.A} (hd : Tied T x d) :
    Tied T x (right T y * d + T.L y * d) := by
  rw [Tied,mul_add,mul_add,tied_right h hd,tied_left h hd]

/-- With dU=dA=dC=0 the differentiated identity C U² V² = U² V² A
is precisely the third equation below. It avoids differentiating an inverse. -/
theorem V_vertical_zero {U V A B C : M} (hu : star U * U = 1) (hv : Haar F V)
    (hb : star B = B) (hc : B * V = V * B)
    (hC : C = U^2 * (V^2 * A * star (V^2)) * star (U^2))
    (hprod : Haar F (B * (V^2 * A * star (V^2)))) {d : T.A}
    (hd : Tied T B d)
    (hrel :
      T.L C * (T.L (U^2) * (right T V * d + T.L V * d)) =
      right T A * (T.L (U^2) * (right T V * d + T.L V * d))) :
    d = 0 := by
  let v := V^2
  let u := U^2
  let D := v * A * star v
  let w := right T V * d + T.L V * d
  have hu' : star u * u = 1 := unitary_sq hu
  have hv' : star v * v = 1 := unitary_sq hv.1
  have hc' : B * star v = star v * B := by
    have hh : B * (V*V) = V*V*B := by rw [← mul_assoc,hc,mul_assoc,hc,mul_assoc]
    unfold v
    rw [sq]
    simpa only [star_mul,hb] using congrArg star hh.symm
  apply square_vertical_zero hv hprod
  · exact tied_right hc' (tied_square hc hd)
  · have he : C * u = u * D := by
      rw [hC,mul_assoc,hu',mul_one]
    have ha : T.L D * w = right T A * w := by
      change T.L C * (T.L u * w) = right T A * (T.L u * w) at hrel
      rw [← mul_assoc,← map_mul,he,map_mul,mul_assoc,← mul_assoc (right T A),← commute,
        mul_assoc] at hrel
      have hh := congrArg (T.L (star u) * ·) hrel
      dsimp only at hh
      rwa [← mul_assoc,← map_mul,hu',map_one,one_mul,← mul_assoc,← map_mul,hu',map_one,one_mul] at hh
    have hh : star v * D = A * star v := by
      unfold D
      rw [← mul_assoc,← mul_assoc,hv',one_mul]
    change T.L D * (right T (star v) * w) = right T D * (right T (star v) * w)
    rw [← mul_assoc,commute,mul_assoc,ha,← mul_assoc,← right_mul,← hh,right_mul,mul_assoc]

theorem adjoint_fixed {U : M} (hu : star U * U = 1) {d ds : T.A}
    (hd : d = 0) (h : right T (star U) * d + T.L U * ds = 0) : ds = 0 := by
  rw [hd,mul_zero,zero_add] at h
  have he := congrArg (T.L (star U) * ·) h
  dsimp only at he
  rwa [← mul_assoc,← map_mul,hu,map_one,one_mul,mul_zero] at he

end S5
end Compression.LowerFive
