import LowerFive.S6_Interface
import Mathlib.Analysis.CStarAlgebra.Matrix

/-! The action on matrix coordinates uses (row, column) in that order. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Idx (n : ℕ) := Fin n × Fin n
abbrev Op (n : ℕ) := Matrix (Idx n) (Idx n) ℂ
abbrev Amp (N n : ℕ) := Matrix (Fin N × Idx n) (Fin N × Idx n) ℂ

scoped instance matrixCStar (n : ℕ) : CStarAlgebra (Mat n) where

def trn (x : Mat n) := x.trace / (n : ℂ)

def lr (x y : Mat n) : Op n :=
  Matrix.of fun a b => x a.1 b.1 * y b.2 a.2

theorem lr_trace (x y : Mat n) : (lr x y).trace = x.trace * y.trace := by
  simp [Matrix.trace, lr, Fintype.sum_prod_type, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem lr_mul (x y z w : Mat n) : lr x y * lr z w = lr (x*z) (w*y) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp only [lr, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem lr_star (x y : Mat n) : star (lr x y) = lr (star x) (star y) := by
  ext ⟨a,b⟩ ⟨c,d⟩
  simp [lr, Matrix.star_eq_conjTranspose, mul_comm]

theorem lr_one : lr (1 : Mat n) 1 = 1 := by
  ext ⟨a,b⟩ ⟨c,d⟩
  by_cases h : b = d <;> simp [lr, Matrix.one_apply, h, @eq_comm _ d b]

theorem lr_apply (x y z : Mat n) :
    (lr x y).mulVec (fun i => z i.1 i.2) = fun i => (x*z*y) i.1 i.2 := by
  funext ⟨a,b⟩
  simp only [lr, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def tile (i j : Fin N) (a : Op n) : Amp N n :=
  Matrix.of fun x y => if x.1 = i then if y.1 = j then a x.2 y.2 else 0 else 0

theorem tile_mul (i j k l : Fin N) (a b : Op n) :
    tile i j a * tile k l b = if j = k then tile i l (a*b) else 0 := by
  ext ⟨s,x⟩ ⟨t,y⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  by_cases h : j = k <;> by_cases hi : s = i <;> by_cases hl : t = l <;>
    simp [tile, Matrix.mul_apply, hi, hl, h, ite_mul, mul_ite, @eq_comm _ k j]
  exact (Fintype.sum_prod_type (fun v : Idx n => a x v * b v y)).symm

theorem tile_star (i j : Fin N) (a : Op n) : star (tile i j a) = tile j i (star a) := by
  ext ⟨s,x⟩ ⟨t,y⟩
  simp only [tile, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp

theorem tile_trace (i j : Fin N) (a : Op n) :
    (tile i j a).trace = if i = j then a.trace else 0 := by
  simp only [Matrix.trace, Fintype.sum_prod_type, Matrix.diag_apply]
  rw [Finset.sum_comm]
  by_cases h : i = j <;> simp [tile, h]

theorem tile_id : ∑ i : Fin N, tile i i (1 : Op n) = 1 := by
  ext ⟨i,x⟩ ⟨j,y⟩
  simp [Matrix.sum_apply, tile, Matrix.one_apply, Prod.mk.injEq, @eq_comm _ j i, ite_and]

@[simp] theorem tile_zero (i j : Fin N) : tile i j (0 : Op n) = 0 := by
  ext
  simp [tile]

theorem tile_add (i j : Fin N) (a b : Op n) : tile i j (a+b) = tile i j a + tile i j b := by
  ext
  simp only [tile, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem tile_neg (i j : Fin N) (a : Op n) : tile i j (-a) = -tile i j a := by
  ext
  simp [tile]
  split_ifs <;> simp

def adj : StarPoly m → StarPoly m
  | .const c => .const (star c)
  | .var i => .varStar i
  | .varStar i => .var i
  | .add p q => .add (adj p) (adj q)
  | .neg p => .neg (adj p)
  | .mul p q => .mul (adj q) (adj p)

omit [WStarAlgebra M] in
@[simp] theorem eval_adj (x : Fin m → M) (p : StarPoly m) :
    eval x (adj p) = star (eval x p) := by
  induction p <;> simp_all only [adj, eval, star_smul, star_one, star_star, star_add,
    star_neg, star_mul]

def jac (x : Fin m → Mat n) : StarPoly m → Fin (2*m) → Op n
  | .const _, _ => 0
  | .var i, k => if k.val = 2*i.val then 1 else 0
  | .varStar i, k => if k.val = 2*i.val+1 then 1 else 0
  | .add p q, k => jac x p k + jac x q k
  | .neg p, k => -jac x p k
  | .mul p q, k => lr 1 (eval x q) * jac x p k + lr (eval x p) 1 * jac x q k

def padded (x : Fin m → Mat n) (ps : List (StarPoly m))
    (hm : ps.length ≤ N) (hk : 2*m ≤ N) : Amp N n :=
  ∑ i, ∑ j, tile (Fin.castLE hm i) (Fin.castLE hk j) (jac x (ps.get i) j)

def liftJac (T : TensorOpData F) (x : Fin m → M) (ps : List (StarPoly m))
    (B : MatrixFactorData T.FA N hN) (hm : ps.length ≤ N) (hk : 2*m ≤ N) : B.MN :=
  encodeMatrix B hm hk fun i => dEval T x (ps.get i)

end Compression.LowerFive.Ch06
