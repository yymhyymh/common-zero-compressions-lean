import Approved
import Nodes.L15
import Nodes.U39

/-! L16 · 预定标架附近的合格标架，§§5.8–5.9。 -/
open Matrix Filter Topology
namespace Compression.Work.L16
open L14
open L15 (RVec mat proj normal distTo coord)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000
variable {n p : ℕ} {m : DiagModel n}

abbrev Rect (n p : ℕ) := Matrix (Fin n) (Fin p) ℝ
abbrev Top4 (n : ℕ) := Rect n 4

section Gram
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
variable {R : Type} [CommRing R]

def d (X : Matrix I J R) := (Xᵀ * X).det
def num (X : Matrix I J R) := X * adjugate (Xᵀ * X) * Xᵀ
def Q [DecidableEq I] (X : Matrix I J R) := d X • (1 : Matrix I I R) - num X

theorem gram_pos {X : Matrix I J ℝ} (h : Function.Injective X.mulVec) : 0 < d X := by
  have hp : (Xᵀ * X).PosDef := by
    refine ⟨by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul,
      transpose_transpose], ?_⟩
    intro x hx
    rw [star_trivial, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    exact lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg _) (Ne.symm fun he =>
      hx (h (by rw [dotProduct_self_eq_zero.mp he, mulVec_zero])))
  exact hp.det_pos

theorem gram_inj {X : Matrix I J ℝ} (h : d X ≠ 0) : Function.Injective X.mulVec := by
  intro x y he
  apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det (Xᵀ * X)).mpr (isUnit_iff_ne_zero.mpr h))
  rw [← mulVec_mulVec, ← mulVec_mulVec, he]

theorem gram_unit {X : Matrix I J ℝ} (h : Xᵀ * X = 1) : d X = 1 := by
  rw [d,h,det_one]

theorem gram_map {S : Type} [CommRing S] (f : R →+* S) (X : Matrix I J R) :
    f (d X) = d (X.map f) := by
  rw [d, f.map_det, RingHom.mapMatrix_apply, Matrix.map_mul]
  rfl

end Gram

theorem gram_D (m : DiagModel n) {X : Rect n p} (h : d X ≠ 0) : 0 < d (m.D * X) := by
  apply gram_pos
  intro x y e
  rw [← mulVec_mulVec, ← mulVec_mulVec] at e
  apply gram_inj h
  funext i
  have hi := congrFun e i
  rw [DiagModel.D, mulVec_diagonal, mulVec_diagonal] at hi
  exact mul_left_cancel₀ (m.pos i).ne' hi

def space (X : Rect n p) := LinearMap.range X.mulVecLin
def P (X : Rect n p) := X * (Xᵀ * X)⁻¹ * Xᵀ

theorem rational (X : Rect n p) : P X = (d X)⁻¹ • num X := by
  rw [P, inv_def, Ring.inverse_eq_inv, Matrix.mul_smul, Matrix.smul_mul]
  rfl

theorem num_eq {X : Rect n p} (h : d X ≠ 0) : num X = d X • P X := by
  rw [rational, smul_inv_smul₀ h]

theorem Q_eq {X : Rect n p} (h : d X ≠ 0) : Q X = d X • (1 - P X) := by
  rw [Q, num_eq h, smul_sub]

theorem P_unit {X : Rect n p} (h : Xᵀ * X = 1) : P X = X * Xᵀ := by
  rw [P, h, inv_one, Matrix.mul_one]

theorem P_mem (X : Rect n p) (x : RVec n) : P X *ᵥ x ∈ space X := by
  rw [P, Matrix.mul_assoc, ← mulVec_mulVec]
  exact ⟨_,rfl⟩

theorem P_fix {X : Rect n p} (h : d X ≠ 0) {x : RVec n} (hx : x ∈ space X) :
    P X *ᵥ x = x := by
  obtain ⟨a,rfl⟩ := hx
  rw [mulVecLin_apply, mulVec_mulVec, P, Matrix.mul_assoc, Matrix.mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h), Matrix.mul_one]

theorem P_orth {X : Rect n p} (h : d X ≠ 0) (x : RVec n) {y} (hy : y ∈ space X) :
    (x - P X *ᵥ x) ⬝ᵥ y = 0 := by
  have ht : (P X)ᵀ = P X := by
    simp only [P, transpose_mul, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]
  rw [sub_dotProduct, dotProduct_comm (P X *ᵥ x), dotProduct_mulVec, ← mulVec_transpose,
    ht, P_fix h hy, dotProduct_comm, sub_self]

theorem P_proj {X : Rect n p} (h : d X ≠ 0) (x : RVec n) :
    P X *ᵥ x = proj (space X) x := by
  have hm := (space X).sub_mem (P_mem X x) (L15.proj_mem (space X) x)
  have a := P_orth h x hm
  have b := L15.residual_orth (space X) x hm
  rw [sub_dotProduct, sub_eq_zero] at a b
  rw [← sub_eq_zero, ← dotProduct_self_eq_zero, sub_dotProduct, ← a, b, sub_self]

theorem P_same {X Y : Rect n p} (hx : d X ≠ 0) (hy : d Y ≠ 0) (he : space X = space Y) :
    P X = P Y := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [P_proj hx, P_proj hy, he]

theorem orth_dot {X : Rect n p} {g : RVec n} (h : g ᵥ* X = 0) {x} (hx : x ∈ space X) :
    g ⬝ᵥ x = 0 := by
  obtain ⟨a,rfl⟩ := hx
  rw [mulVecLin_apply, dotProduct_mulVec, h, zero_dotProduct]

theorem P_zero {X : Rect n p} {g : RVec n} (h : g ᵥ* X = 0) : P X *ᵥ g = 0 := by
  rw [P, ← mulVec_mulVec, mulVec_transpose, h, mulVec_zero]


/- The coefficient matrix is defined over an arbitrary commutative ring.
   In particular we can evaluate it over ℝ[X], ℝ and ℂ with exactly the same indices. -/
abbrev ColI (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin n ⊕ Fin n
abbrev RowI (n : ℕ) := (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ Fin 3 ⊕ Fin 3 ⊕
  (Fin n × Fin 3) ⊕ (Fin 3 × Fin n) ⊕ Unit
section Coeff
variable {R S : Type} [CommRing R] [CommRing S]
abbrev Mat (n p : ℕ) (R : Type) := Matrix (Fin n) (Fin p) R

def last3 (X : Mat n 4 R) : Mat n 3 R := X.submatrix id Fin.succ

def pack (A B : Mat n n R) (u v : Fin n → R) : ColI n → R :=
  Sum.elim (fun ij => A ij.1 ij.2) (Sum.elim (fun ij => B ij.1 ij.2) (Sum.elim u v))

def lhs (x : ColI n → R) : Mat n n R := Matrix.of fun i j => x (.inl (i,j))
def rhs (x : ColI n → R) : Mat n n R := Matrix.of fun i j => x (.inr (.inl (i,j)))
def ucol (x : ColI n → R) (i : Fin n) := x (.inr (.inr (.inl i)))
def vrow (x : ColI n → R) (i : Fin n) := x (.inr (.inr (.inr i)))

omit [CommRing R] in
theorem unpack (x : ColI n → R) : pack (lhs x) (rhs x) (ucol x) (vrow x) = x := by
  funext i
  rcases i with i|i|i|i <;> rfl

theorem pack_zero {A B : Mat n n R} {u v : Fin n → R} :
    pack A B u v = 0 ↔ A = 0 ∧ B = 0 ∧ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    exact ⟨congrArg lhs h, congrArg rhs h, congrArg ucol h, congrArg vrow h⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact unpack 0

def outputs (A B : Mat n n R) (u v : Fin 3 → R) (Y : Mat n 3 R) (Z : Mat 3 n R)
    (t : R) : RowI n → R :=
  Sum.elim (fun ij => A ij.1 ij.2) (Sum.elim (fun ij => B ij.1 ij.2)
    (Sum.elim u (Sum.elim v (Sum.elim (fun ij => Y ij.1 ij.2)
      (Sum.elim (fun ij => Z ij.1 ij.2) (fun _ => t))))))

theorem outputs_zero {A B : Mat n n R} {u v : Fin 3 → R} {Y : Mat n 3 R} {Z : Mat 3 n R}
    {t : R} : outputs A B u v Y Z t = 0 ↔
    A = 0 ∧ B = 0 ∧ u = 0 ∧ v = 0 ∧ Y = 0 ∧ Z = 0 ∧ t = 0 := by
  simp only [funext_iff, outputs, Sum.forall, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply,
    Prod.forall, Matrix.ext_iff, Matrix.zero_apply, forall_const]
  rfl

variable (D : Mat n n R) (b : Fin n → R) (H : Mat n 3 R) (T : Mat n n R)

def equations (x : ColI n → R) : RowI n → R :=
  outputs (lhs x * D - D * rhs x - vecMulVec (ucol x) b)
    (D * lhs x - rhs x * D - vecMulVec b (vrow x))
    (Hᵀ *ᵥ ucol x) (Hᵀ *ᵥ vrow x) (T * lhs x * H) (Hᵀ * lhs x * T) (lhs x).trace

def equationMap : (ColI n → R) →ₗ[R] (RowI n → R) where
  toFun := equations D b H T
  map_add' x y := by
    have h1 : lhs (x+y) = lhs x + lhs y := rfl
    have h2 : rhs (x+y) = rhs x + rhs y := rfl
    have h3 : ucol (x+y) = ucol x + ucol y := rfl
    have h4 : vrow (x+y) = vrow x + vrow y := rfl
    funext i
    rcases i with i|i|i|i|i|i|i <;>
      simp only [equations, outputs, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, h1,h2,h3,h4,
        Matrix.add_mul, Matrix.mul_add, trace_add, mulVec_add, Matrix.sub_apply,
        Matrix.add_apply, vecMulVec_apply, Pi.add_apply, add_mul, mul_add] <;> abel
  map_smul' a x := by
    have h1 : lhs (a • x) = a • lhs x := rfl
    have h2 : rhs (a • x) = a • rhs x := rfl
    have h3 : ucol (a • x) = a • ucol x := rfl
    have h4 : vrow (a • x) = a • vrow x := rfl
    funext i
    rcases i with i|i|i|i|i|i|i <;>
      simp only [equations, outputs, Pi.smul_apply, Sum.elim_inl, Sum.elim_inr, h1,h2,h3,h4,
        Matrix.smul_mul, Matrix.mul_smul, trace_smul, mulVec_smul, Matrix.sub_apply,
        Matrix.smul_apply, vecMulVec_apply, RingHom.id_apply, smul_eq_mul] <;> ring

def coeff := LinearMap.toMatrix' (equationMap D b H T)

theorem coeff_apply (x : ColI n → R) :
    coeff D b H T *ᵥ x = equations D b H T x := by
  rw [← Matrix.toLin'_apply, coeff, Matrix.toLin'_toMatrix']
  rfl

theorem coeff_map (f : R →+* S) :
    (coeff D b H T).map f = coeff (D.map f) (f ∘ b) (H.map f) (T.map f) := by
  ext i j
  rw [Matrix.map_apply, coeff, coeff, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  rcases i with i|i|i|i|i|i|i <;>
    simp only [equationMap, LinearMap.coe_mk, AddHom.coe_mk, equations, outputs,
      Sum.elim_inl, Sum.elim_inr, Matrix.sub_apply, Matrix.mul_apply, vecMulVec_apply,
      Matrix.mulVec, dotProduct, trace, diag_apply, transpose_apply, lhs, rhs, ucol, vrow,
      Matrix.of_apply, map_sub, map_sum, map_mul, apply_ite f, map_one, map_zero,
      Matrix.map_apply, Function.comp_apply]

def pA (X : Mat n 4 R) := d (coeff D b (last3 X) (Q X))

end Coeff


theorem gram_complex {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    (X : Matrix I J ℝ) :
    d X ≠ 0 ↔ Function.Injective (X.map Complex.ofRealHom).mulVec := by
  constructor
  · intro h x y he
    have hc : d (X.map Complex.ofRealHom) ≠ 0 := by
      rw [← gram_map]
      exact Complex.ofReal_ne_zero.mpr h
    let Y := X.map Complex.ofRealHom
    apply mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det (Yᵀ * Y)).mpr
      (isUnit_iff_ne_zero.mpr hc))
    rw [← mulVec_mulVec, ← mulVec_mulVec, he]
  · intro h
    apply ne_of_gt
    apply gram_pos
    intro x y e
    have hc : Complex.ofRealHom ∘ x = Complex.ofRealHom ∘ y := by
      apply h
      funext i
      rw [← RingHom.map_mulVec, ← RingHom.map_mulVec, e]
    exact funext fun i => Complex.ofReal_injective (congrFun hc i)

theorem clean_of_good (fr : RealFrame m) (ha : CondA fr) {x : Unknown n}
    (hx : system fr x = 0) (ht : x.1.trace = 0) : x = 0 := by
  obtain ⟨A,B,u,v⟩ := x
  have hy := (mem_kernel fr A B u (star v)).mp (by rw [star_star]; exact hx)
  obtain ⟨a,rfl,rfl,rfl,hv⟩ := ha A B u _ hy.1 hy.2.1 hy.2.2
  obtain rfl := star_eq_zero.mp hv
  have hn : n ≠ 0 := by
    rintro rfl
    have := m.unit
    simp at this
  change (a • (1 : Sq n)).trace = 0 at ht
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at ht
  rw [(mul_eq_zero.mp ht).resolve_right (Nat.cast_ne_zero.mpr hn)]
  simp

theorem good_of_clean (fr : RealFrame m)
    (h : ∀ x : Unknown n, system fr x = 0 → x.1.trace = 0 → x = 0) : CondA fr := by
  intro A B u v h₁ h₂ hs
  have hn : (n : ℂ) ≠ 0 := by
    apply Nat.cast_ne_zero.mpr
    rintro rfl
    have := m.unit
    simp at this
  let x : Unknown n := (A,B,u,star v)
  let t := A.trace / (n : ℂ)
  have hx : system fr x = 0 := (mem_kernel fr A B u v).mpr ⟨h₁,h₂,hs⟩
  have hz := h (x - t • scalarPoint n) (by
    rw [map_sub, map_smul, hx, show system fr (scalarPoint n) = 0 from scalar_mem_kernel fr,
      smul_zero, sub_self]) (by
    change (A - t • (1 : Sq n)).trace = 0
    rw [trace_sub, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, div_mul_cancel₀ _ hn,
      sub_self])
  rw [sub_eq_zero] at hz
  simp only [x, scalarPoint, Prod.smul_mk, smul_zero, Prod.mk.injEq, star_eq_zero] at hz
  exact ⟨t,hz⟩

abbrev cc := Complex.ofRealHom
theorem coeff_kernel (fr : RealFrame m) (A B : Sq n) (u v : Vec n) :
    (coeff m.D m.b fr.Hstar (1 - fr.P_V)).map cc *ᵥ pack A B u v = 0 ↔
    system fr (A,B,u,v) = 0 ∧ A.trace = 0 := by
  have hh : fr.Hstarℂᴴ = fr.Hstarℂᵀ := by ext; simp [RealFrame.Hstarℂ]
  rw [coeff_map, coeff_apply, equations, outputs_zero, Matrix.map_sub cc (map_sub cc),
    Matrix.map_one cc (map_zero cc) (map_one cc), ← fr.proj_complex, ← m.complex_coords.1]
  simp only [system, LinearMap.coe_mk, AddHom.coe_mk, Prod.mk_eq_zero, m.star_b, hh, and_assoc]
  rfl

theorem pA_good (fr : RealFrame m) (ha : CondA fr) : 0 < pA m.D m.b fr.V := by
  have hv := gram_unit fr.gram
  rw [pA, Q_eq (by rw [hv]; exact one_ne_zero : d fr.V ≠ 0), hv, one_smul, P_unit fr.gram]
  let M := coeff m.D m.b fr.Hstar (1 - fr.P_V)
  have hi : Function.Injective (M.map cc).mulVec := by
    intro x y e
    have he : M.map cc *ᵥ (x-y) = 0 := by rw [mulVec_sub, e, sub_self]
    rw [← sub_eq_zero, ← unpack (x-y)]
    unfold M at he
    rw [← unpack (x-y)] at he
    rw [coeff_kernel] at he
    have hz := clean_of_good fr ha (x := (lhs (x-y),rhs (x-y),ucol (x-y),vrow (x-y))) he.1 he.2
    rw [pack_zero]
    simpa only [Prod.mk_eq_zero] using hz
  exact gram_pos (gram_inj ((gram_complex M).mpr hi))

theorem factor_of_space {X Y : Rect n p} (hy : Yᵀ * Y = 1) (h : space X = space Y) :
    X = Y * (Yᵀ * X) := by
  rw [← Matrix.mul_assoc, ← P_unit hy]
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec]
  exact (P_fix (by rw [gram_unit hy]; exact one_ne_zero)
    (by rw [← h]; exact ⟨_, rfl⟩ : X *ᵥ Pi.single i 1 ∈ space Y)).symm

theorem condA_of_pA (fr : RealFrame m) {X : Top4 n} (hv : d X ≠ 0)
    (he : space X = space fr.V) (hh : space (last3 X) = space fr.Hstar)
    (ha : pA m.D m.b X ≠ 0) : CondA fr := by
  have hp : P X = fr.P_V :=
    (P_same hv (by rw [gram_unit fr.gram]; exact one_ne_zero) he).trans (P_unit fr.gram)
  let C := (fr.Hstarᵀ * last3 X).map cc
  have hc : (last3 X).map cc = fr.Hstarℂ * C := by
    have h := congrArg (fun M => M.map cc) (factor_of_space fr.Hstar_gram hh)
    dsimp only at h
    rw [Matrix.map_mul] at h
    exact h
  apply good_of_clean
  rintro ⟨A,B,u,v⟩ hx ht
  have hy := (coeff_kernel fr A B u v).mpr ⟨hx,ht⟩
  rw [coeff_map, coeff_apply, equations, outputs_zero] at hy
  change _ ∧ _ ∧ fr.Hstarℂᵀ *ᵥ u = 0 ∧ fr.Hstarℂᵀ *ᵥ v = 0 ∧
    (1 - fr.P_V).map cc * A * fr.Hstarℂ = 0 ∧
    fr.Hstarℂᵀ * A * (1 - fr.P_V).map cc = 0 ∧ A.trace = 0 at hy
  obtain ⟨a,b,c,e,f,g,j⟩ := hy
  have hz : (coeff m.D m.b (last3 X) (Q X)).map cc *ᵥ pack A B u v = 0 := by
    have hq : (Q X).map cc = cc (d X) • (1 - fr.P_V).map cc := by
      rw [Q_eq hv,hp]
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]
    rw [coeff_map, coeff_apply, equations, outputs_zero, hc, hq]
    refine ⟨a,b,?_,?_,?_,?_,j⟩
    · change (fr.Hstarℂ * C)ᵀ *ᵥ u = 0
      rw [transpose_mul, ← mulVec_mulVec, c, mulVec_zero]
    · change (fr.Hstarℂ * C)ᵀ *ᵥ v = 0
      rw [transpose_mul, ← mulVec_mulVec, e, mulVec_zero]
    · change (_ • _) * A * (fr.Hstarℂ * C) = 0
      rw [Matrix.smul_mul, Matrix.smul_mul, ← Matrix.mul_assoc, f, Matrix.zero_mul, smul_zero]
    · change (fr.Hstarℂ * C)ᵀ * A * (_ • _) = 0
      rw [transpose_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.mul_assoc,
        ← Matrix.mul_assoc fr.Hstarℂᵀ, g, Matrix.mul_zero, smul_zero]
  have hk := (gram_complex _).mp ha (hz.trans (mulVec_zero _).symm)
  simpa only [Prod.mk_eq_zero] using (pack_zero.mp hk)


section TestsB
variable {R : Type} [CommRing R]

def pB1 (c : Fin n → R) (H : Mat n 3 R) := c ⬝ᵥ (num H *ᵥ c)
def Knum (c : Fin n → R) (H : Mat n 3 R) :=
  pB1 c H • num H - num H * vecMulVec c c * num H
def Lnum (D E : Mat n n R) (c : Fin n → R) (X : Mat n 4 R) :=
  Q (D * X) * E * Knum c (last3 X)
def frobSq (L : Mat n n R) := ∑ i, ∑ j, (L i j)^2
def pB2 (D E : Mat n n R) (c : Fin n → R) (X : Mat n 4 R) :=
  frobSq (Lnum D E c X)

theorem frob_pos {L : Rect n n} (h : L ≠ 0) : 0 < frobSq L := by
  obtain ⟨i,j,hij⟩ : ∃ i j, L i j ≠ 0 := by
    by_contra! e
    exact h (Matrix.ext e)
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    ⟨i,Finset.mem_univ _,Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j,Finset.mem_univ _,sq_pos_of_ne_zero hij⟩⟩

theorem K_apply (c : RVec n) (H : Rect n 3) (x : RVec n) :
    Knum c H *ᵥ x = pB1 c H • (num H *ᵥ x) - (c ⬝ᵥ (num H *ᵥ x)) • (num H *ᵥ c) := by
  have he (y : RVec n) : vecMulVec c c *ᵥ y = (c ⬝ᵥ y) • c := by
    funext i
    simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum]
    rw [mul_comm]
  rw [Knum, sub_mulVec, smul_mulVec_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    he, mulVec_smul]

theorem K_spec (c : RVec n) {H : Rect n 3} (hh : d H ≠ 0) (x : RVec n) :
    Knum c H *ᵥ x ∈ space H ∧ c ⬝ᵥ (Knum c H *ᵥ x) = 0 := by
  rw [K_apply]
  constructor
  · rw [num_eq hh, smul_mulVec_assoc, smul_mulVec_assoc]
    exact (space H).sub_mem ((space H).smul_mem _ ((space H).smul_mem _ (P_mem _ _)))
      ((space H).smul_mem _ ((space H).smul_mem _ (P_mem _ _)))
  · rw [dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      pB1, mul_comm, sub_self]

theorem K_fix (c : RVec n) {H : Rect n 3} (hh : d H ≠ 0) {x : RVec n}
    (hx : x ∈ space H) (hc : c ⬝ᵥ x = 0) :
    Knum c H *ᵥ x = (pB1 c H * d H) • x := by
  rw [K_apply, num_eq hh, smul_mulVec_assoc, P_fix hh hx, dotProduct_smul, hc,
    smul_zero, zero_smul, sub_zero, MulAction.mul_smul]

theorem pB1_eq (c : RVec n) {H : Rect n 3} (hh : d H ≠ 0) :
    pB1 c H = d H * ((P H *ᵥ c) ⬝ᵥ (P H *ᵥ c)) := by
  have he := P_orth hh c (P_mem H c)
  rw [sub_dotProduct, sub_eq_zero] at he
  rw [pB1, num_eq hh, smul_mulVec_assoc, dotProduct_smul, smul_eq_mul, he]

theorem pB1_pos {H : Rect n 3} {c : RVec n} (hh : d H ≠ 0) (h : pB1 c H ≠ 0) :
    0 < pB1 c H := by
  apply lt_of_le_of_ne _ h.symm
  rw [pB1_eq c hh]
  exact mul_nonneg (gram_pos (gram_inj hh)).le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)

theorem pB1_good (fr : RealFrame m) (hb : CondB fr) : 0 < pB1 m.c fr.Hstar := by
  have hu := gram_unit fr.Hstar_gram
  have hh : d fr.Hstar ≠ 0 := by rw [hu]; exact one_ne_zero
  apply pB1_pos hh
  rw [pB1, num_eq hh, hu, one_smul, P_unit fr.Hstar_gram, ← mulVec_mulVec,
    dotProduct_mulVec, ← mulVec_transpose]
  exact mt dotProduct_self_eq_zero.mp hb.1

theorem pB2_good (fr : RealFrame m) (hb : CondB fr) :
    0 < pB2 m.D m.D⁻¹ m.c fr.V := by
  have h1 := pB1_good fr hb
  obtain ⟨_,k,hk,hc,hg⟩ := hb
  have hh : d fr.Hstar ≠ 0 := by rw [gram_unit fr.Hstar_gram]; exact one_ne_zero
  have hd := (gram_D m (by rw [gram_unit fr.gram]; exact one_ne_zero : d fr.V ≠ 0)).ne'
  apply frob_pos
  intro he
  have hz := congrArg (fun L => fr.g' ⬝ᵥ (L *ᵥ k)) he
  change fr.g' ⬝ᵥ ((Q (m.D * fr.V) * m.D⁻¹ * Knum m.c fr.Hstar) *ᵥ k) =
    fr.g' ⬝ᵥ ((0 : Rect n n) *ᵥ k) at hz
  rw [zero_mulVec, dotProduct_zero, ← mulVec_mulVec, K_fix m.c hh hk hc, mulVec_smul,
    dotProduct_smul, smul_eq_mul, ← mulVec_mulVec, Q_eq hd, smul_mulVec_assoc,
    dotProduct_smul, smul_eq_mul, sub_mulVec, one_mulVec, dotProduct_sub,
    orth_dot fr.orth_DV (P_mem _ _), sub_zero] at hz
  exact mul_ne_zero (mul_ne_zero h1.ne' hh) (mul_ne_zero hd hg) hz

theorem direction_of_tests {X : Top4 n} (m : DiagModel n) (hv : d X ≠ 0)
    (hh : d (last3 X) ≠ 0) (h2 : pB2 m.D m.D⁻¹ m.c X ≠ 0) :
    ∃ k ∈ space (last3 X), m.c ⬝ᵥ k = 0 ∧ m.D⁻¹ *ᵥ k ∉ space (m.D * X) := by
  by_contra! he
  have hd := (gram_D m hv).ne'
  have hz : Lnum m.D m.D⁻¹ m.c X = 0 := by
    apply Matrix.ext_of_mulVec_single
    intro i
    obtain ⟨hk,hc⟩ := K_spec m.c hh (Pi.single i 1)
    rw [Lnum, ← mulVec_mulVec, ← mulVec_mulVec, Q_eq hd, smul_mulVec_assoc, sub_mulVec,
      one_mulVec, P_fix hd (he _ hk hc), sub_self, smul_zero, zero_mulVec]
  exact h2 (by simp [pB2,hz,frobSq])

end TestsB


section PolynomialTests
variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)

theorem num_map (X : Mat n p R) : (num X).map f = num (X.map f) := by
  have ha := f.map_adjugate (Xᵀ * X)
  simp only [RingHom.mapMatrix_apply, Matrix.map_mul, transpose_map] at ha
  rw [num, Matrix.map_mul, Matrix.map_mul, ha, transpose_map, num]

theorem Q_map (X : Mat n p R) : (Q X).map f = Q (X.map f) := by
  rw [Q, Matrix.map_sub f (map_sub f), num_map, Q, ← gram_map]
  congr 1
  ext i j
  simp [Matrix.one_apply,apply_ite f]

theorem last3_map (X : Mat n 4 R) : (last3 X).map f = last3 (X.map f) := rfl

theorem pA_map (D : Mat n n R) (b : Fin n → R) (X : Mat n 4 R) :
    f (pA D b X) = pA (D.map f) (f ∘ b) (X.map f) := by
  rw [pA, gram_map, coeff_map, last3_map, Q_map, pA]

theorem pB1_map (c : Fin n → R) (H : Mat n 3 R) :
    f (pB1 c H) = pB1 (f ∘ c) (H.map f) := by
  rw [pB1, f.map_dotProduct, pB1]
  congr 1
  funext i
  rw [Function.comp_apply, f.map_mulVec, num_map]

theorem K_map (c : Fin n → R) (H : Mat n 3 R) :
    (Knum c H).map f = Knum (f ∘ c) (H.map f) := by
  have he : (vecMulVec c c).map f = vecMulVec (f ∘ c) (f ∘ c) := by
    ext; simp [vecMulVec_apply]
  rw [Knum, Matrix.map_sub f (map_sub f), Matrix.map_mul, Matrix.map_mul, he, num_map, Knum]
  congr 1
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, pB1_map]
  rw [← num_map]; rfl

theorem pB2_map (D E : Mat n n R) (c : Fin n → R) (X : Mat n 4 R) :
    f (pB2 D E c X) = pB2 (D.map f) (E.map f) (f ∘ c) (X.map f) := by
  have he : (Lnum D E c X).map f = Lnum (D.map f) (E.map f) (f ∘ c) (X.map f) := by
    rw [Lnum, Matrix.map_mul, Matrix.map_mul, Q_map, Matrix.map_mul, K_map, last3_map, Lnum]
  rw [pB2, pB2, ← he]
  simp only [frobSq, map_sum, map_pow, Matrix.map_apply]

def line (V W : Top4 n) (t : ℝ) := (1 - t) • V + t • W
@[simp] theorem line_zero (V W : Top4 n) : line V W 0 = V := by simp [line]
@[simp] theorem line_one (V W : Top4 n) : line V W 1 = W := by simp [line]

open Polynomial in
def polyLine (V W : Top4 n) : Mat n 4 (Polynomial ℝ) :=
  ((1 : ℝ[X]) - X) • V.map C + (X : ℝ[X]) • W.map C

open Polynomial in
theorem eval_line (V W : Top4 n) (t : ℝ) :
    (polyLine V W).map (evalRingHom t) = line V W t := by
  ext i j
  simp only [polyLine, line, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_add, map_mul, map_sub, map_one]
  change (1 - eval t X) * eval t (C _) + eval t X * eval t (C _) = _
  simp

theorem avoid {F : ℝ → ℝ} (p : Polynomial ℝ)
    (he : ∀ t, Polynomial.evalRingHom t p = F t) (h : 0 < F 1) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), F t ≠ 0 := by
  have hn : p ≠ 0 := by
    intro e
    rw [← he, e, map_zero] at h
    exact lt_irrefl _ h
  have hs : ({x | p.IsRoot x} \ {(0 : ℝ)}).Finite := (Polynomial.finite_setOf_isRoot hn).diff
  have hc := hs.isClosed.isOpen_compl.mem_nhds (show (0 : ℝ) ∈
    ({x | p.IsRoot x} \ {0})ᶜ by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hc, self_mem_nhdsWithin] with t ht ht0
  rw [← he]
  exact fun e => ht ⟨e,ne_of_gt ht0⟩

structure Tests (m : DiagModel n) (X : Top4 n) : Prop where
  V : 0 < d X
  H : 0 < d (last3 X)
  DV : 0 < d (m.D * X)
  A : 0 < pA m.D m.b X
  B₁ : 0 < pB1 m.c (last3 X)
  B₂ : 0 < pB2 m.D m.D⁻¹ m.c X

theorem denominators (fr : RealFrame m) :
    0 < d fr.V ∧ 0 < d (last3 fr.V) ∧ 0 < d (m.D * fr.V) := by
  have hv : 0 < d fr.V := by rw [gram_unit fr.gram]; exact zero_lt_one
  exact ⟨hv,by change 0 < d fr.Hstar; rw [gram_unit fr.Hstar_gram]; exact zero_lt_one,
    gram_D m hv.ne'⟩

open Polynomial in
theorem tests_near (fr₀ fr₁ : RealFrame m) (hg : FrameGood fr₁) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Tests m (line fr₀.V fr₁.V t) := by
  let W := polyLine fr₀.V fr₁.V
  have ev (t : ℝ) : W.map (evalRingHom t) = line fr₀.V fr₁.V t := eval_line _ _ t
  have ec (t : ℝ) (v : RVec n) : (evalRingHom t) ∘ (C ∘ v) = v := by
    funext i; exact eval_C
  have em (t : ℝ) (D : Rect n n) : (D.map C).map (evalRingHom t) = D := by
    ext i j; exact eval_C
  obtain ⟨hV,hH,_⟩ := denominators fr₁
  have hv := avoid (F := fun t => d (line fr₀.V fr₁.V t)) (d W)
    (fun t => by rw [gram_map,ev]) (by simp only [line_one]; exact hV)
  have hh := avoid (F := fun t => d (last3 (line fr₀.V fr₁.V t))) (d (last3 W))
    (fun t => by rw [gram_map,last3_map,ev]) (by simp only [line_one]; exact hH)
  have ha := avoid (F := fun t => pA m.D m.b (line fr₀.V fr₁.V t))
    (pA (m.D.map C) (C ∘ m.b) W)
    (fun t => by rw [pA_map,em,ec,ev]) (by simp only [line_one]; exact pA_good fr₁ hg.condA)
  have hb := avoid (F := fun t => pB1 m.c (last3 (line fr₀.V fr₁.V t)))
    (pB1 (C ∘ m.c) (last3 W))
    (fun t => by rw [pB1_map,ec,last3_map,ev]) (by simp only [line_one]; exact pB1_good fr₁ hg.condB)
  have hc := avoid (F := fun t => pB2 m.D m.D⁻¹ m.c (line fr₀.V fr₁.V t))
    (pB2 (m.D.map C) (m.D⁻¹.map C) (C ∘ m.c) W)
    (fun t => by rw [pB2_map,em,em,ec,ev]) (by simp only [line_one]; exact pB2_good fr₁ hg.condB)
  filter_upwards [hv,hh,ha,hb,hc] with t v h a b c
  refine ⟨gram_pos (gram_inj v),gram_pos (gram_inj h),gram_D m v,gram_pos (gram_inj a),
    pB1_pos h b, frob_pos ?_⟩
  intro e
  exact c (by simp [pB2,e,frobSq])

theorem exists_parameter (fr₀ fr₁ : RealFrame m) (hg : FrameGood fr₁) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t ∈ Set.Ioo (0 : ℝ) δ, Tests m (line fr₀.V fr₁.V t) :=
  ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hδ)).and (tests_near fr₀ fr₁ hg)).exists

end PolynomialTests


section Limits
variable {ι : Type} {l : Filter ι}

theorem mm_lim {q : ℕ} {A : ι → Rect n p} {B : ι → Rect p q} {X : Rect n p} {Y : Rect p q}
    (ha : Tendsto A l (𝓝 X)) (hb : Tendsto B l (𝓝 Y)) :
    Tendsto (fun t => A t * B t) l (𝓝 (X * Y)) :=
  (continuous_fst.matrix_mul continuous_snd).continuousAt.tendsto.comp (ha.prodMk_nhds hb)

theorem mv_lim {A : ι → Rect n p} {B : ι → RVec p} {X : Rect n p} {Y : RVec p}
    (ha : Tendsto A l (𝓝 X)) (hb : Tendsto B l (𝓝 Y)) :
    Tendsto (fun t => A t *ᵥ B t) l (𝓝 (X *ᵥ Y)) :=
  (continuous_fst.matrix_mulVec continuous_snd).continuousAt.tendsto.comp (ha.prodMk_nhds hb)

theorem inv_lim {A : ι → Rect n n} {X : Rect n n} (ha : Tendsto A l (𝓝 X)) (hd : X.det ≠ 0) :
    Tendsto (fun t => (A t)⁻¹) l (𝓝 X⁻¹) := by
  apply (continuousAt_matrix_inv X _).tendsto.comp ha
  simp_rw [show (Ring.inverse : ℝ → ℝ) = Inv.inv from funext Ring.inverse_eq_inv]
  exact continuousAt_inv₀ hd

theorem P_lim {A : ι → Rect n p} {X : Rect n p} (ha : Tendsto A l (𝓝 X)) (hd : d X ≠ 0) :
    Tendsto (fun t => P (A t)) l (𝓝 (P X)) := by
  have ht : Tendsto (fun t => (A t)ᵀ) l (𝓝 Xᵀ) :=
    continuous_id.matrix_transpose.continuousAt.tendsto.comp ha
  exact mm_lim (mm_lim ha (inv_lim (mm_lim ht ha) hd)) ht

theorem euclid_unit {x : RVec n} (h : x ⬝ᵥ x = 1) : ‖(coord n).symm x‖ = 1 := by
  have he : ‖(coord n).symm x‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq,L15.inner_coord,LinearEquiv.apply_symm_apply,h]
  nlinarith [norm_nonneg ((coord n).symm x)]

theorem norm_lim {v : ι → RVec n} {x : RVec n}
    (hv : Tendsto v l (𝓝 x)) (hu : x ⬝ᵥ x = 1) :
    Tendsto (fun t => ‖(coord n).symm (v t)‖) l (𝓝 1) := by
  have hc : Continuous (coord n).symm :=
    (coord n).symm.toLinearMap.continuous_of_finiteDimensional
  simpa only [Function.comp_def,euclid_unit hu] using (hc.continuousAt.tendsto.comp hv).norm

theorem normal_lim {A : ι → Rect n p} {X : Rect n p} {v : ι → RVec n} {x : RVec n}
    (ha : Tendsto A l (𝓝 X)) (hd : d X ≠ 0)
    (hv : Tendsto v l (𝓝 x)) (hu : x ⬝ᵥ x = 1) (ho : x ᵥ* X = 0) :
    Tendsto (fun t => normal (space (A t)) (v t)) l (𝓝 x) ∧
    ∀ᶠ t in l, v t ∉ space (A t) := by
  have he : ∀ᶠ t in l, d (A t) ≠ 0 :=
    (((continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det).continuousAt.tendsto.comp
      ha).eventually_ne hd
  have hr : Tendsto (fun t => v t - proj (space (A t)) (v t)) l (𝓝 x) := by
    have h := hv.sub (mv_lim (P_lim ha hd) hv)
    rw [P_zero ho, sub_zero] at h
    apply h.congr'
    filter_upwards [he] with t ht
    simp only [P_proj ht]
  have hn := norm_lim hr hu
  constructor
  · have h := (hn.inv₀ one_ne_zero).smul hr
    rw [inv_one,one_smul] at h
    exact h
  · filter_upwards [he,hn.eventually_ne one_ne_zero] with t ht ht' hm
    apply ht'
    rw [← P_proj ht, P_fix ht hm, sub_self,map_zero,norm_zero]

theorem gs_lim {A : ι → Rect n p} {X : Rect n p} (ha : Tendsto A l (𝓝 X))
    (hg : Xᵀ * X = 1) (j : Fin p) :
    Tendsto (fun t => L15.gs (A t).col j) l (𝓝 (X.col j)) := by
  let v := fun t => (coord n).symm ∘ (A t).col
  let w := (coord n).symm ∘ X.col
  have hv (i) : Tendsto (fun t => v t i) l (𝓝 (w i)) := by
    have hc : Continuous (coord n).symm :=
      (coord n).symm.toLinearMap.continuous_of_finiteDimensional
    apply hc.continuousAt.tendsto.comp
    exact (continuous_pi fun k => continuous_id.matrix_elem k i).continuousAt.tendsto.comp ha
  have hw (i k) : inner (w i) (w k) = if k = i then (1 : ℝ) else 0 := by
    simp only [w,Function.comp_apply,L15.inner_coord,LinearEquiv.apply_symm_apply]
    exact (congrArg (fun M => M k i) hg).trans Matrix.one_apply
  have hu (i) : ‖w i‖ = 1 := by
    apply euclid_unit
    simpa only [w,Function.comp_apply,L15.inner_coord,LinearEquiv.apply_symm_apply,if_true]
      using hw i i
  have hs (i : Fin p) : Tendsto (fun t => gramSchmidt ℝ (v t) i) l (𝓝 (w i)) := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hz : Tendsto (fun t => ∑ k ∈ Finset.Iio i,
          ((Submodule.span ℝ {gramSchmidt ℝ (v t) k}).orthogonalProjection (v t i) : L15.E n))
          l (𝓝 0) := by
        rw [← Finset.sum_const_zero (s := Finset.Iio i) (β := L15.E n)]
        apply tendsto_finset_sum
        intro k hk
        have hki := Finset.mem_Iio.mp hk
        have h := ih k hki
        simp only [Submodule.orthogonalProjection_singleton, RCLike.ofReal_real_eq_id, id_eq]
        have he := ((h.inner (𝕜 := ℝ) (hv i)).div (h.norm.pow 2)
          (by rw [hu]; norm_num)).smul h
        rw [hw,if_neg hki.ne',zero_div,zero_smul] at he
        exact he
      have h := (hv i).sub hz
      rw [sub_zero] at h
      simp_rw [gramSchmidt_def ℝ _ i]
      exact h
  have ht := ((hs j).norm.inv₀ (by rw [hu]; exact one_ne_zero)).smul (hs j)
  rw [hu,inv_one,one_smul] at ht
  have hc : Continuous (coord n) := (coord n).toLinearMap.continuous_of_finiteDimensional
  have hf := hc.continuousAt.tendsto.comp ht
  rw [show coord n (w j) = X.col j from (coord n).apply_symm_apply _] at hf
  exact hf

end Limits


/-- Gram–Schmidt on the last three columns, followed by the first. -/
def ordered (X : Top4 n) : Fin 4 → RVec n :=
  Fin.cons (normal (space (last3 X)) (X.col 0)) (L15.gs (last3 X).col)

def orthTop (X : Top4 n) := mat (ordered X)

theorem split (X : Top4 n) : X.col = Fin.cons (X.col 0) (last3 X).col := by
  funext i
  induction i using Fin.cases <;> rfl

theorem split_inj {X : Top4 n} (h : d X ≠ 0) :
    LinearIndependent ℝ (last3 X).col ∧ X.col 0 ∉ space (last3 X) := by
  have hi := mulVec_injective_iff.mp (gram_inj h)
  rw [split,linearIndependent_fin_cons] at hi
  rw [space,range_mulVecLin]
  exact hi

theorem orthTop_spec {X : Top4 n} (h : d X ≠ 0) :
    (orthTop X)ᵀ * orthTop X = 1 ∧ space (orthTop X) = space X ∧
    space (last3 (orthTop X)) = space (last3 X) := by
  obtain ⟨hi,hf⟩ := split_inj h
  have hh : (last3 (orthTop X)).col = L15.gs (last3 X).col := by
    funext i j
    simp [last3,orthTop,mat,ordered,Matrix.col]
  have hs : space (last3 (orthTop X)) = space (last3 X) := by
    rw [space,space,range_mulVecLin,range_mulVecLin,hh,L15.gs_span]
  have hm (i : Fin 3) : L15.gs (last3 X).col i ∈ space (last3 X) := by
    rw [space,range_mulVecLin,← L15.gs_span]
    exact Submodule.subset_span ⟨i,rfl⟩
  refine ⟨?_,?_,hs⟩
  · ext i j
    rw [Matrix.one_apply]
    change ordered X i ⬝ᵥ ordered X j = _
    induction i using Fin.cases <;> induction j using Fin.cases
    · simpa only [ordered,Fin.cons_zero,if_true] using (L15.normal_spec hf).2.1
    · rename_i j
      simpa only [ordered,Fin.cons_zero,Fin.cons_succ,Ne.symm (Fin.succ_ne_zero _),if_false]
        using L15.normal_orth _ (X.col 0) (hm j)
    · rename_i i
      rw [dotProduct_comm]
      simpa only [ordered,Fin.cons_zero,Fin.cons_succ,Fin.succ_ne_zero,if_false]
        using L15.normal_orth _ (X.col 0) (hm i)
    · rename_i i j
      simpa only [ordered,Fin.cons_succ,Fin.succ_inj] using L15.gs_gram hi i j
  · have he : (orthTop X).col = ordered X := rfl
    rw [space,space,range_mulVecLin,range_mulVecLin,he,ordered,split X,
      Fin.range_cons,Fin.range_cons,Submodule.span_insert,Submodule.span_insert,L15.gs_span]
    have ht := (L15.normal_spec hf).2.2.2
    simp only [space,range_mulVecLin,Fin.cons_zero] at ht ⊢
    exact ht

theorem orthTop_lim {ι : Type} {l : Filter ι} {A : ι → Top4 n} (fr : RealFrame m)
    (ha : Tendsto A l (𝓝 fr.V)) : Tendsto (fun t => orthTop (A t)) l (𝓝 fr.V) := by
  have hh : Tendsto (fun t => last3 (A t)) l (𝓝 fr.Hstar) := by
    have hc : Continuous (last3 (n := n) (R := ℝ)) :=
      continuous_matrix fun i j => continuous_id.matrix_elem i j.succ
    exact hc.continuousAt.tendsto.comp ha
  have hf : Tendsto (fun t => (A t).col 0) l (𝓝 fr.f') :=
    (continuous_pi fun i => continuous_id.matrix_elem i 0).continuousAt.tendsto.comp ha
  have hu : fr.f' ⬝ᵥ fr.f' = 1 :=
    (congrArg (fun M => M 0 0) fr.gram).trans (Matrix.one_apply_eq _)
  have ho := fr.Hstar_orth
  rw [mulVec_transpose] at ho
  have h0 := (normal_lim hh (denominators fr).2.1.ne' hf hu ho).1
  have hc (j) : Tendsto (fun t => ordered (A t) j) l (𝓝 (fr.V.col j)) := by
    induction j using Fin.cases
    · exact h0
    · rename_i i
      simp only [ordered, Fin.cons_succ]
      exact gs_lim hh fr.Hstar_gram i
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  exact tendsto_pi_nhds.mp (hc j) i


/-- A perturbation inside the orthogonal complement. The direction is the
    unit residual of y, so its pairing with y is strictly positive. -/
theorem nudge (K : Submodule ℝ (RVec n)) {g y : RVec n} (hu : g ⬝ᵥ g = 1)
    (ho : ∀ z ∈ K, g ⬝ᵥ z = 0) (hy : y ∉ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : RVec n, w ⬝ᵥ w = 1 ∧ (∀ z ∈ K, w ⬝ᵥ z = 0) ∧ w ⬝ᵥ y ≠ 0 ∧ dist w g < ε := by
  by_cases h : g ⬝ᵥ y = 0
  · let u := normal K y
    let v (s : ℝ) := g + s • u
    let r (s : ℝ) := ‖(coord n).symm (v s)‖
    let w (s : ℝ) := (r s)⁻¹ • v s
    have hv : Tendsto v (𝓝[>] 0) (𝓝 g) := by
      have hc : Continuous v := continuous_const.add (continuous_id.smul continuous_const)
      simpa only [v,zero_smul,add_zero] using (hc.continuousWithinAt
        (x := 0) (s := Set.Ioi 0)).tendsto
    have hr : Tendsto r (𝓝[>] 0) (𝓝 1) := norm_lim hv hu
    have hw : Tendsto w (𝓝[>] 0) (𝓝 g) := by
      simpa only [inv_one,one_smul] using (hr.inv₀ one_ne_zero).smul hv
    obtain ⟨s,hs,hsr,hsw⟩ := ((eventually_mem_set.mpr (self_mem_nhdsWithin
      (a := (0 : ℝ)) (s := Set.Ioi 0))).and
      ((hr.eventually_ne one_ne_zero).and (Metric.tendsto_nhds.mp hw ε hε))).exists
    refine ⟨w s,?_,?_,?_,hsw⟩
    · have he : v s ⬝ᵥ v s = r s ^ 2 := by
        rw [show r s = ‖(coord n).symm (v s)‖ from rfl, ← real_inner_self_eq_norm_sq,
          L15.inner_coord,LinearEquiv.apply_symm_apply]
      rw [show w s = (r s)⁻¹ • v s from rfl, smul_dotProduct,dotProduct_smul,he,smul_eq_mul,smul_eq_mul]
      field_simp
      ring
    · intro z hz
      simp only [w,v,u,smul_dotProduct,add_dotProduct,ho z hz,L15.normal_orth K y hz,
        smul_zero,add_zero]
    · obtain ⟨hp,_,he,_⟩ := L15.normal_spec hy
      simp only [w,v,u,smul_dotProduct,add_dotProduct,h,zero_add,he,smul_eq_mul]
      exact mul_ne_zero (inv_ne_zero hsr) (mul_ne_zero (ne_of_gt hs) hp.ne')
  · exact ⟨g,hu,ho,h,by rwa [dist_self]⟩

theorem space_D (D : Rect n n) (X : Top4 n) :
    space (D * X) = (space X).map D.mulVecLin := by
  rw [space,space,mulVecLin_mul,LinearMap.range_comp]

def makeFrame (m : DiagModel n) (V : Top4 n) (hv : Vᵀ * V = 1) (g : RVec n)
    (hu : g ⬝ᵥ g = 1) (ho : ∀ z ∈ space (m.D * V), g ⬝ᵥ z = 0) : RealFrame m where
  V := V
  gram := hv
  g' := g
  unit := by simpa only [sq,dotProduct] using hu
  orth j := by
    have h := ho _ ⟨Pi.single j 1,rfl⟩
    simpa only [mulVecLin_apply,mulVec_single_one,dotProduct,transpose_apply,
      DiagModel.D,diagonal_mul] using h

theorem frame_unit (fr : RealFrame m) : fr.g' ⬝ᵥ fr.g' = 1 := by
  simpa only [sq,dotProduct] using fr.unit

theorem complete_top (m : DiagModel n) {X : Top4 n} (ht : Tests m X)
    {g : RVec n} (hu : g ⬝ᵥ g = 1) (ho : ∀ z ∈ space (m.D * X), g ⬝ᵥ z = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ fr : RealFrame m, FrameGood fr ∧ fr.V = orthTop X ∧ dist fr.g' g < ε := by
  obtain ⟨hg,hv,hh⟩ := orthTop_spec ht.V.ne'
  obtain ⟨k,hk,hc,hout⟩ := direction_of_tests m ht.V.ne' ht.H.ne' ht.B₂.ne'
  obtain ⟨w,hw,hwo,hwk,hd⟩ := nudge _ hu ho hout hε
  have he : space (m.D * orthTop X) = space (m.D * X) := by
    rw [space_D,space_D,hv]
  let fr := makeFrame m (orthTop X) hg w hw (by rwa [he])
  have hH : space (last3 X) = space fr.Hstar := hh.symm
  refine ⟨fr,⟨condA_of_pA fr ht.V.ne' hv.symm hH ht.A.ne',?_⟩,rfl,hd⟩
  refine ⟨?_,k,show k ∈ space fr.Hstar by rwa [← hH],hc,hwk⟩
  intro hzero
  rw [mulVec_transpose] at hzero
  have hz := P_same ht.H.ne' (by rw [gram_unit fr.Hstar_gram]; exact one_ne_zero) hH
  have hb := ht.B₁
  rw [pB1_eq _ ht.H.ne',hz,P_zero hzero,zero_dotProduct,mul_zero] at hb
  exact lt_irrefl _ hb


/-- The product topology form allows different continuous error tests on the two blocks. -/
theorem exists_in_nhds (fr₀ fr₁ : RealFrame m) (hg : FrameGood fr₁)
    {U : Set (Top4 n)} {W : Set (RVec n)} (hU : U ∈ 𝓝 fr₀.V) (hW : W ∈ 𝓝 fr₀.g') :
    ∃ fr : RealFrame m, FrameGood fr ∧ fr.V ∈ U ∧ fr.g' ∈ W := by
  let A := line fr₀.V fr₁.V
  have ha : Tendsto A (𝓝[>] 0) (𝓝 fr₀.V) := by
    have hc : Continuous A :=
      ((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const)
    simpa only [A,line_zero] using (hc.continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have hd : Tendsto (fun t => m.D * A t) (𝓝[>] 0) (𝓝 (m.D * fr₀.V)) :=
    mm_lim tendsto_const_nhds ha
  obtain ⟨hl,hn⟩ := normal_lim hd (denominators fr₀).2.2.ne' tendsto_const_nhds
    (frame_unit fr₀) fr₀.orth_DV
  obtain ⟨ε,hε,hw⟩ := Metric.mem_nhds_iff.mp hW
  have he := half_pos hε
  obtain ⟨t,ht,hu,hout,hclose⟩ := ((tests_near fr₀ fr₁ hg).and
    (((orthTop_lim fr₀ ha).eventually (eventually_mem_set.mpr hU)).and
    (hn.and (Metric.tendsto_nhds.mp hl _ he)))).exists
  have hunit := (L15.normal_spec hout).2.1
  obtain ⟨fr,hgood,hV,hg'⟩ := complete_top m ht hunit
    (fun _ hy => L15.normal_orth _ _ hy) he
  refine ⟨fr,hgood,hV.symm ▸ hu,hw ?_⟩
  exact lt_of_le_of_lt (dist_triangle _ _ _) ((add_lt_add hg' hclose).trans_eq (add_halves ε))

section SupNorm
attribute [local instance] Matrix.seminormedAddCommGroup

theorem exists_near_of_witness_norm (fr₀ fr₁ : RealFrame m) (hg : FrameGood fr₁)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ fr : RealFrame m, FrameGood fr ∧ ‖fr.V - fr₀.V‖ < ε ∧ ‖fr.g' - fr₀.g'‖ < ε := by
  obtain ⟨fr,hf,hv,hw⟩ := exists_in_nhds fr₀ fr₁ hg
    (Metric.ball_mem_nhds _ hε) (Metric.ball_mem_nhds _ hε)
  exact ⟨fr,hf,by rwa [← dist_eq_norm],by rwa [← dist_eq_norm]⟩

theorem exists_near_of_witness (fr₀ fr₁ : RealFrame m) (hg : FrameGood fr₁)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ fr : RealFrame m, FrameGood fr ∧
      (∀ i j, |fr.V i j - fr₀.V i j| < ε) ∧ ∀ i, |fr.g' i - fr₀.g' i| < ε := by
  obtain ⟨fr,hf,hv,hw⟩ := exists_near_of_witness_norm fr₀ fr₁ hg ε hε
  rw [Matrix.norm_lt_iff hε] at hv
  rw [pi_norm_lt_iff hε] at hw
  exact ⟨fr,hf,by simpa only [Matrix.sub_apply,Real.norm_eq_abs] using hv,
    by simpa only [Pi.sub_apply,Real.norm_eq_abs] using hw⟩
end SupNorm

section Euclidean
attribute [local instance] Matrix.frobeniusSeminormedAddCommGroup

theorem exists_near_of_witness_frobenius (fr₀ fr₁ : RealFrame m) (hg : FrameGood fr₁)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ fr : RealFrame m, FrameGood fr ∧ ‖fr.V - fr₀.V‖ < ε ∧
      ‖(coord n).symm (fr.g' - fr₀.g')‖ < ε := by
  have hc : Continuous (coord n).symm :=
    (coord n).symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨fr,hf,hv,hw⟩ := exists_in_nhds fr₀ fr₁ hg (Metric.ball_mem_nhds _ hε)
    (hc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε))
  exact ⟨fr,hf,by rwa [← dist_eq_norm],by rwa [map_sub,← dist_eq_norm]⟩
end Euclidean

/-- §§5.8–5.9 with the explicit witness from L15. -/
theorem result (hn : 8 ≤ n) (m : DiagModel n) (z_f : Fin n → ℝ)
    (hz : ∀ i, z_f i ≠ 0)
    (hb : ∀ j : ℕ, j + 1 < n →
      ∑ i, m.b i * m.δ i * (m.δ i ^ 2) ^ j * z_f i = 0)
    (fr₀ : RealFrame m) (ε : ℝ) (hε : 0 < ε) :
    ∃ fr : RealFrame m, FrameGood fr ∧
      (∀ i j, |fr.V i j - fr₀.V i j| < ε) ∧ ∀ i, |fr.g' i - fr₀.g' i| < ε := by
  obtain ⟨fr₁,hg⟩ := L15.result hn m z_f hz hb
  exact exists_near_of_witness fr₀ fr₁ hg ε hε

theorem exists_near_of_scalarModel (hn : 8 ≤ n) {a : U37.MomentData n}
    (s : U37.ScalarModel a) (fr₀ : RealFrame (DiagModel.ofScalarModel s))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ fr : RealFrame (DiagModel.ofScalarModel s), FrameGood fr ∧
      (∀ i j, |fr.V i j - fr₀.V i j| < ε) ∧ ∀ i, |fr.g' i - fr₀.g' i| < ε := by
  obtain ⟨fr₁,hg⟩ := L15.exists_good_frame_of_scalarModel hn s
  exact exists_near_of_witness fr₀ fr₁ hg ε hε


/- Openness for variable models. Only δ and b are needed from a continuous model. -/
set_option maxHeartbeats 400000
theorem coeff_continuous (X : Top4 n) :
    Continuous (fun y : RVec n × RVec n =>
      coeff (diagonal y.1) y.2 (last3 X) (Q X)) := by
  have hc : Continuous (fun y : RVec n × RVec n =>
      coeff (diagonal y.1) y.2 (last3 X) (Q X)) := by
    apply continuous_matrix
    intro i j
    let x : ColI n → ℝ := fun k => if k = j then 1 else 0
    simp only [coeff,LinearMap.toMatrix'_apply]
    rcases i with i|i|i|i|i|i|i <;>
      simp only [equationMap,LinearMap.coe_mk,AddHom.coe_mk,equations,outputs,
        Sum.elim_inl,Sum.elim_inr]
    · exact (((continuous_const (y := lhs x)).matrix_mul continuous_fst.matrix_diagonal).sub
        (continuous_fst.matrix_diagonal.matrix_mul (continuous_const (y := rhs x))) |>.sub
        ((continuous_const (y := ucol x)).matrix_vecMulVec continuous_snd)).matrix_elem i.1 i.2
    · exact ((continuous_fst.matrix_diagonal.matrix_mul (continuous_const (y := lhs x))).sub
        ((continuous_const (y := rhs x)).matrix_mul continuous_fst.matrix_diagonal) |>.sub
        (continuous_snd.matrix_vecMulVec (continuous_const (y := vrow x)))).matrix_elem i.1 i.2
    all_goals exact continuous_const
  exact hc

theorem d_lim {I J ι : Type} [Fintype I] [Fintype J] [DecidableEq J]
    {l : Filter ι} {A : ι → Matrix I J ℝ} {X : Matrix I J ℝ}
    (ha : Tendsto A l (𝓝 X)) : Tendsto (fun t => d (A t)) l (𝓝 (d X)) :=
  (continuous_id.matrix_transpose.matrix_mul continuous_id).matrix_det.continuousAt.tendsto.comp ha

theorem condB_gram (fr : RealFrame m) : CondB fr ↔ d (rows fr)ᵀ ≠ 0 := by
  rw [condB_iff_independent, ← col_transpose, ← mulVec_injective_iff]
  exact ⟨fun h => (gram_pos h).ne',gram_inj⟩

def moved (fr : RealFrame m) (m' : DiagModel n) : RVec n :=
  normal (space (m'.D * fr.V)) fr.g'

theorem moved_formula (fr : RealFrame m) (m' : DiagModel n) :
    let w := (1 - P (m'.D * fr.V)) *ᵥ fr.g'
    moved fr m' = ‖(coord n).symm w‖⁻¹ • w := by
  have hd := (gram_D m' (denominators fr).1.ne').ne'
  simp only [moved,normal,distTo,sub_mulVec,one_mulVec,P_proj hd]

def variedRows (fr : RealFrame m) (m' : DiagModel n) : Rect 2 3 :=
  Matrix.of ![fr.Hstarᵀ *ᵥ m'.c,fr.Hstarᵀ *ᵥ (m'.D⁻¹ *ᵥ moved fr m')]

theorem moved_good (fr : RealFrame m) (m' : DiagModel n)
    (ht : fr.g' ∉ space (m'.D * fr.V)) (ha : pA m'.D m'.b fr.V ≠ 0)
    (hb : d (variedRows fr m')ᵀ ≠ 0) :
    0 < distTo (space (m'.D * fr.V)) fr.g' ∧
      ∃ fr' : RealFrame m', fr'.V = fr.V ∧ fr'.g' = moved fr m' ∧ FrameGood fr' := by
  obtain ⟨hp,hu,_⟩ := L15.normal_spec ht
  let fr' := makeFrame m' fr.V fr.gram (moved fr m') hu
    (fun _ hz => L15.normal_orth _ _ hz)
  have hrow : rows fr' = variedRows fr m' := rfl
  refine ⟨hp,fr',rfl,rfl,?_,(condB_gram fr').mpr (by rw [hrow]; exact hb)⟩
  exact condA_of_pA fr' (X := fr.V) (denominators fr).1.ne' rfl rfl ha

theorem variedRows_lim {ι : Type} {l : Filter ι} {M : ι → DiagModel n}
    (fr : RealFrame m) (hc : Tendsto (fun t => (M t).c) l (𝓝 m.c))
    (hI : Tendsto (fun t => (M t).D⁻¹) l (𝓝 m.D⁻¹))
    (hw : Tendsto (fun t => moved fr (M t)) l (𝓝 fr.g')) :
    Tendsto (fun t => variedRows fr (M t)) l (𝓝 (rows fr)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact mv_lim (tendsto_const_nhds (x := fr.Hstarᵀ)) hc
  · exact mv_lim (tendsto_const_nhds (x := fr.Hstarᵀ)) (mv_lim hI hw)

theorem continuous_comp_lim {α β γ : Type} [TopologicalSpace β] [TopologicalSpace γ]
    {g : β → γ} {f : α → β} {l : Filter α} {x : β}
    (hg : Continuous g) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun t => g (f t)) l (𝓝 (g x)) := hg.continuousAt.tendsto.comp hf

theorem pA_lim {ι : Type} {l : Filter ι} {M : ι → DiagModel n}
    (X : Top4 n) (hδ : Tendsto (fun t => (M t).δ) l (𝓝 m.δ))
    (hb : Tendsto (fun t => (M t).b) l (𝓝 m.b)) :
    Tendsto (fun t => pA (M t).D (M t).b X) l (𝓝 (pA m.D m.b X)) := by
  have h := (coeff_continuous X).continuousAt.tendsto.comp (hδ.prodMk_nhds hb)
  simp only [Function.comp_def] at h
  unfold pA DiagModel.D
  exact d_lim h

theorem rowGram_lim {ι : Type} {l : Filter ι} {A : ι → Rect 2 3} {X : Rect 2 3}
    (ha : Tendsto A l (𝓝 X)) :
    Tendsto (fun t => d (A t)ᵀ) l (𝓝 (d Xᵀ)) := by
  have hc : Continuous (fun B : Rect 2 3 => d Bᵀ) :=
    (continuous_id.matrix_transpose.matrix_transpose.matrix_mul
      continuous_id.matrix_transpose).matrix_det
  exact continuous_comp_lim (g := fun B : Rect 2 3 => d Bᵀ) hc ha

theorem model_limits {ι : Type} {l : Filter ι} {M : ι → DiagModel n}
    (fr : RealFrame m) (hg : FrameGood fr)
    (hδ : Tendsto (fun t => (M t).δ) l (𝓝 m.δ))
    (hb : Tendsto (fun t => (M t).b) l (𝓝 m.b)) :
    Tendsto (fun t => moved fr (M t)) l (𝓝 fr.g') ∧
    ∀ᶠ t in l, 0 < distTo (space ((M t).D * fr.V)) fr.g' ∧
      ∃ fr' : RealFrame (M t), fr'.V = fr.V ∧ fr'.g' = moved fr (M t) ∧ FrameGood fr' := by
  have hD : Tendsto (fun t => (M t).D) l (𝓝 m.D) :=
    continuous_id.matrix_diagonal.continuousAt.tendsto.comp hδ
  have hI : Tendsto (fun t => (M t).D⁻¹) l (𝓝 m.D⁻¹) := by
    apply inv_lim hD
    rw [DiagModel.D,det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => (m.pos i).ne')
  have hc : Tendsto (fun t => (M t).c) l (𝓝 m.c) := by
    simp_rw [DiagModel.c_eq]
    exact mv_lim hI hb
  obtain ⟨hw,hn⟩ := normal_lim (mm_lim hD (tendsto_const_nhds (x := fr.V)))
    (denominators fr).2.2.ne' tendsto_const_nhds (frame_unit fr) fr.orth_DV
  have hA := pA_lim (m := m) (M := M) fr.V hδ hb
  have hr := variedRows_lim (M := M) fr hc hI hw
  have hB := rowGram_lim hr
  refine ⟨hw,?_⟩
  filter_upwards [hn,hA.eventually_ne (pA_good fr hg.condA).ne',
    hB.eventually_ne ((condB_gram fr).mp hg.condB)] with t ht ha hb'
  exact moved_good fr (M t) ht ha hb'


/-- Uniform entrywise control for all admissible models in the indicated box.
    The projected column is specified by equality, with a positive denominator. -/
theorem good_open_under_model_perturbation (fr : RealFrame m) (hg : FrameGood fr)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ m' : DiagModel n,
      (∀ r, |m'.δ r - m.δ r| < η ∧ |m'.b r - m.b r| < η) →
      ∃ fr' : RealFrame m', fr'.V = fr.V ∧ fr'.g' = moved fr m' ∧ FrameGood fr' ∧
        (∀ i, |fr'.g' i - fr.g' i| < ε) ∧ 0 < distTo (space (m'.D * fr.V)) fr.g' := by
  let F := fun a : DiagModel n => (a.δ,a.b)
  let l := comap F (𝓝 (F m))
  have hf : Tendsto F l (𝓝 (F m)) := tendsto_comap
  obtain ⟨hw,he⟩ := model_limits (M := id) fr hg hf.fst_nhds hf.snd_nhds
  obtain ⟨η,hη,hbox⟩ := Metric.eventually_nhds_iff.mp
    (eventually_comap.mp (he.and (Metric.tendsto_nhds.mp hw ε hε)))
  refine ⟨η,hη,?_⟩
  intro m' hm'
  have hd : dist (F m') (F m) < η := by
    rw [Prod.dist_eq, max_lt_iff, dist_eq_norm,dist_eq_norm,pi_norm_lt_iff hη,pi_norm_lt_iff hη]
    simp only [F,Pi.sub_apply,Real.norm_eq_abs]
    exact ⟨fun i => (hm' i).1,fun i => (hm' i).2⟩
  obtain ⟨⟨hp,fr',hv,hw',hg'⟩,hd'⟩ := hbox hd m' rfl
  refine ⟨fr',hv,hw',hg',?_,hp⟩
  rw [hw']
  simpa only [dist_eq_norm,pi_norm_lt_iff hε,Pi.sub_apply,Real.norm_eq_abs] using hd'


/-- Direct specialization to the two coordinate limits supplied by U39. -/
theorem of_modelLimits {f : U39.Time → U37.MomentData n} {x : U39.Time}
    {a : U37.MomentData n} {s : ∀ t, U37.ScalarModel (f t)} {q : U37.ScalarModel a}
    (h : U39.ModelLimits s x q) (fr : RealFrame (DiagModel.ofScalarModel q))
    (hg : FrameGood fr) :
    Tendsto (fun t => moved fr (DiagModel.ofScalarModel (s t))) (𝓝 x) (𝓝 fr.g') ∧
    ∀ᶠ t in 𝓝 x, ∃ fr' : RealFrame (DiagModel.ofScalarModel (s t)),
      fr'.V = fr.V ∧ fr'.g' = moved fr (DiagModel.ofScalarModel (s t)) ∧ FrameGood fr' := by
  obtain ⟨hw,he⟩ := model_limits (M := fun t => DiagModel.ofScalarModel (s t))
    fr hg h.delta h.boundary
  exact ⟨hw,he.mono fun _ ht => ht.2⟩

end
end Compression.Work.L16
