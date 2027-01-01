import LowerFive.Spec

/-! V01. Spatial tensor product with the opposite factor
(Anantharaman–Popa §5.1, Props. 5.1.2–5.1.3, and §13.1). -/
noncomputable section
namespace Compression.LowerFive
open Book Library MulOpposite

universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

axiom FactsV2.tensorOpExists (F : II1 M) : Nonempty (TensorOpData F)

namespace TensorOpData
variable {F : II1 M} (T : TensorOpData F) {p q x : M}

theorem L_star (a : M) : T.L (star a) = star (T.L a) := map_star _ _
theorem R_star (a : M) : T.R (op (star a)) = star (T.R (op a)) := map_star T.R (op a)

theorem R_mul (a b : M) : T.R (op (a * b)) = T.R (op b) * T.R (op a) :=
  map_mul T.R (op b) (op a)

theorem L_proj (h : Projection p) : Projection (T.L p) :=
  ⟨by rw [← map_mul, h.sq], by rw [← T.L_star, h.sa]⟩

theorem R_proj (h : Projection p) : Projection (T.R (op p)) :=
  ⟨by rw [← T.R_mul, h.sq], by rw [← T.R_star, h.sa]⟩

theorem L_piece (h : Piece p q) : Piece (T.L p) (T.L q) :=
  ⟨T.L_proj h.proj, by rw [← map_mul, h.right], by rw [← map_mul, h.left]⟩

theorem R_piece (h : Piece p q) : Piece (T.R (op p)) (T.R (op q)) :=
  ⟨T.R_proj h.proj, by rw [← T.R_mul, h.left], by rw [← T.R_mul, h.right]⟩

theorem L_corner (h : InCorner p x) : InCorner (T.L p) (T.L x) :=
  ⟨by rw [← map_mul, h.1], by rw [← map_mul, h.2]⟩

theorem R_corner (h : InCorner p x) : InCorner (T.R (op p)) (T.R (op x)) :=
  ⟨by rw [← T.R_mul, h.2], by rw [← T.R_mul, h.1]⟩

theorem prod_tr (a b : M) :
    T.FA.tr (T.L a * T.R (op b)) = (F.tau a * F.tau b).re := by
  rw [II1.tr_eq_re, T.prod_tau]

theorem L_tau (a : M) : T.FA.tau (T.L a) = F.tau a := by
  simpa only [op_one, map_one, F.one, mul_one] using T.prod_tau a 1

theorem R_tau (a : M) : T.FA.tau (T.R (op a)) = F.tau a := by
  simpa only [map_one, F.one, one_mul] using T.prod_tau 1 a

theorem L_tr (a : M) : T.FA.tr (T.L a) = F.tr a := congrArg Complex.re (T.L_tau a)
theorem R_tr (a : M) : T.FA.tr (T.R (op a)) = F.tr a := congrArg Complex.re (T.R_tau a)

theorem prod_proj (hp : Projection p) (hq : Projection q) :
    Projection (T.L p * T.R (op q)) := by
  have a := T.L_proj hp
  have b := T.R_proj hq
  constructor
  · rw [mul_assoc, ← mul_assoc (T.R _), ← T.comm, mul_assoc, b.sq, ← mul_assoc, a.sq]
  · rw [star_mul, a.sa, b.sa, T.comm]

theorem prod_tr_of_sa (hp : star p = p) (q : M) :
    T.FA.tr (T.L p * T.R (op q)) = F.tr p * F.tr q := by
  have h := congrArg Complex.im (F.star_eq p)
  rw [hp, Complex.star_def, Complex.conj_im] at h
  have hi : (F.tau p).im = 0 := by linarith
  rw [T.prod_tr, Complex.mul_re, hi, zero_mul, sub_zero]
  rfl

theorem prod_rk (hp : Projection p) (hq : Projection q) :
    T.FA.rk (T.L p * T.R (op q)) = F.tr p * F.tr q := by
  rw [T.FA.rk_proj (T.prod_proj hp hq), T.prod_tr_of_sa hp.sa]

end TensorOpData
end Compression.LowerFive
