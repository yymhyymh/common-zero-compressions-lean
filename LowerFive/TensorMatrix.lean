import LowerFive.TensorLegs
import LowerFive.Transfer

/-! Rank calculus for sum-trace dimensions. All statements are polymorphic
in the coefficient factor and hence apply to the tensor factor as well. -/
noncomputable section
namespace Compression.LowerFive
open Book Library MulOpposite
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

namespace StarPoly



/-- Multiplication by x kills the entire closed range of y. -/
theorem mul_ls_zero (G : II1 M) {x y : M} (h : x * y = 0) : x * G.ls y = 0 := by
  let a := star x * x
  have ha : star a = a := by simp [a]
  have hay : a * y = y * 0 := by unfold a; rw [mul_assoc, h, mul_zero, mul_zero]
  let p := G.spectral a {0}
  have hp : Projection p := G.spectral_proj ha (measurableSet_singleton 0)
  have v := Diagonal.vi a (measurableSet_singleton 0)
  have hpy : p * y = y := by
    have hh : p * y = y * G.fc 0 (chi {0}) :=
      G.borel.intertwine ha (star_zero M) hay v (Diagonal.vi 0 (measurableSet_singleton 0))
    simpa [G.fc_zero v.1,chi] using hh
  have hap : a * p = 0 := by
    have hh := G.borel.prod ha (Diagonal.vx a) v
    rw [G.borel.coord ha] at hh
    have he : (fun t : ℝ => (t:ℂ) * chi {0} t) = fun _ => 0 := by
      funext t
      by_cases ht : t = 0 <;> simp [chi, ht]
    rw [he, G.borel.scalar ha, zero_smul] at hh
    exact hh.symm
  have hxp : x*p = 0 := by
    apply G.faithful
    rw [star_mul, mul_assoc, ← mul_assoc (star x), hap, mul_zero, map_zero]
    rfl
  have hsub := (G.ls_spec y).least p hp hpy
  calc
    x * G.ls y = x * (p * G.ls y) := by rw [hsub.left]
    _ = 0 := by rw [← mul_assoc, hxp, zero_mul]

/-- Diagonal-block lower bound for the rank of a block triangular operator.
p and q can be the row and column cuts of any encoded rectangular matrix. -/
theorem block_triangular (G : II1 M) (x p q : M) (h : (1-p)*x*q = 0) :
    G.rk (x*q) + G.rk ((1-p)*x) ≤ G.rk x := by
  have hx := G.ls_spec x
  have hq := G.ls_spec (x*q)
  have hsub := hq.least _ hx.proj (by rw [← mul_assoc, hx.fix])
  rw [mul_assoc] at h
  obtain ⟨k,hk,_,ht,hm⟩ := G.kernelIn hx.proj (1-p)
  have hlo := G.piece_trace (hm _ hsub (mul_ls_zero G h)) hk.proj
  have he := G.rk_mul_left ((1-p) * G.ls x) x
  rw [mul_assoc, hx.fix] at he
  change G.tr (G.ls (x*q)) + _ ≤ G.tr (G.ls x)
  linarith

theorem rank_subadditive (G : II1 M) (x y : M) :
    G.rk (x+y) ≤ G.rk x + G.rk y := G.rk_add x y

variable {F : II1 M} {N m k r : ℕ} {hN : 0 < N} (MF : MatrixFactorData F N hN)
  (hm : m ≤ N) (hk : k ≤ N) (hr : r ≤ N) (hs : m + r ≤ N)

def stack (D : Fin m → Fin k → M) (B : Fin r → Fin k → M) := Fin.append D B

omit [WStarAlgebra M] in
theorem mmul_stack (D : Fin m → Fin k → M) (B : Fin r → Fin k → M)
    (A : Fin k → Fin k → M) :
    mmul (stack D B) A = 0 ↔ mmul D A = 0 ∧ mmul B A = 0 := by
  constructor
  · intro h
    constructor
    · funext i j
      simpa [mmul,stack] using congrFun (congrFun h (Fin.castAdd r i)) j
    · funext i j
      simpa [mmul,stack] using congrFun (congrFun h (Fin.natAdd m i)) j
  · rintro ⟨h,g⟩
    funext i j
    cases i using Fin.addCases with
    | left i => simpa [mmul,stack] using congrFun (congrFun h i) j
    | right i => simpa [mmul,stack] using congrFun (congrFun g i) j

theorem stack_kill_proj (D : Fin m → Fin k → M) (B : Fin r → Fin k → M)
    {p : MF.MN} (hp : Piece p (domProj MF hk)) :
    encodeMatrix MF hs hk (stack D B) * p = 0 ↔
      encodeMatrix MF hm hk D * p = 0 ∧ encodeMatrix MF hr hk B * p = 0 := by
  obtain ⟨A,rfl⟩ := decodeMatrix MF hk hk _ hp.left hp.right
  have hz {l : ℕ} (hl : l ≤ N) (X : Fin l → Fin k → M) :
      encodeMatrix MF hl hk X = 0 ↔ X = 0 :=
    ⟨encode_eq_zero MF hl hk, fun h => h ▸ encodeMatrix_zero MF hl hk⟩
  simp only [encodeMatrix_mul, hz, mmul_stack]

theorem stack_kernel (D : Fin m → Fin k → M) (B : Fin r → Fin k → M) (u : MF.MN) :
    encodeMatrix MF hs hk (stack D B) * u = 0 ↔
      encodeMatrix MF hm hk D * u = 0 ∧ encodeMatrix MF hr hk B * u = 0 := by
  let v := domProj MF hk * u
  have hv := (MF.FN.ls_spec v).least _ (domProj_proj MF hk)
    (by unfold v; rw [← mul_assoc, (domProj_proj MF hk).sq])
  have hz {l : ℕ} (hl : l ≤ N) (X : Fin l → Fin k → M) :
      encodeMatrix MF hl hk X * MF.FN.ls v = 0 ↔ encodeMatrix MF hl hk X * u = 0 := by
    have e : encodeMatrix MF hl hk X * v = encodeMatrix MF hl hk X * u :=
      by rw [show v = domProj MF hk * u from rfl, ← mul_assoc, encodeMatrix_dom]
    rw [← e]
    exact ⟨fun h => by
      calc
        _ = encodeMatrix MF hl hk X * (MF.FN.ls v * v) := by rw [(MF.FN.ls_spec v).fix]
        _ = 0 := by rw [← mul_assoc, h, zero_mul], mul_ls_zero MF.FN⟩
  simpa only [hz] using stack_kill_proj MF hm hk hr hs D B hv

theorem stack_lower_bound (D : Fin m → Fin k → M) (B : Fin r → Fin k → M) {δ : ℝ}
    (h : (N:ℝ) * MF.FN.rk (encodeMatrix MF hr hk B) ≤ δ) :
    matrixKerDim MF hm hk D - δ ≤ matrixKerDim MF hs hk (stack D B) := by
  obtain ⟨hp,hz,_⟩ := kerProj_spec MF hm hk D
  obtain ⟨q,hq,hb,ht,_⟩ := MF.FN.kernelIn hp.proj (encodeMatrix MF hr hk B)
  have hd : encodeMatrix MF hm hk D * q = 0 := by
    calc
      _ = encodeMatrix MF hm hk D * (kerProj MF hm hk D * q) := by rw [hq.left]
      _ = 0 := by rw [← mul_assoc, hz, zero_mul]
  have h' := kerProj_spec MF hs hk (stack D B)
  have hs' := h'.2.2 q (hq.trans hp) ((stack_kernel MF hm hk hr hs D B q).mpr ⟨hd,hb⟩)
  have hl := mul_le_mul_of_nonneg_left (MF.FN.piece_trace hs' h'.1.proj) (Nat.cast_nonneg (α := ℝ) N)
  rw [ht, mul_sub, tr_kerProj, tr_kerProj] at hl
  exact (sub_le_sub_left ((mul_le_mul_of_nonneg_left (MF.FN.rk_mul_left _ _)
    (Nat.cast_nonneg N)).trans h) _).trans hl


theorem cut_mul_iff (G : II1 M) {p : M} (hp : Projection p) (x u : M) :
    cut G p x * u = u ↔ p*u = u ∧ x*u = 0 := by
  obtain ⟨hk,hx,hmax⟩ := cut_spec G hp x
  constructor
  · intro h
    exact ⟨by rw [← h,← mul_assoc,hk.left],by rw [← h,← mul_assoc,hx,zero_mul]⟩
  · rintro ⟨hp',hx'⟩
    have he := hmax _ ((G.ls_spec u).least _ hp hp') (mul_ls_zero G hx')
    calc
      cut G p x * u = cut G p x * (G.ls u * u) := by rw [(G.ls_spec u).fix]
      _ = u := by rw [← mul_assoc,he.left,(G.ls_spec u).fix]

theorem vertProj_mul_iff (D : Fin m → Fin k → M) (S : Finset (Fin k)) (u : MF.MN) :
    vertProj MF hm hk D S * u = u ↔
      kerProj MF hm hk D * u = u ∧ coordProj MF hk S * u = 0 :=
  cut_mul_iff MF.FN (kerProj_spec MF hm hk D).1.proj _ _

theorem matrixRank_independent {N' : ℕ} {hN' : 0 < N'} (Q : MatrixFactorData F N' hN')
    (hm' : m ≤ N') (hk' : k ≤ N') (D : Fin m → Fin k → M) :
    (N:ℝ) * MF.FN.rk (encodeMatrix MF hm hk D) =
      (N':ℝ) * Q.FN.rk (encodeMatrix Q hm' hk' D) :=
  by
    have hh := matrixKerDim_independent MF hm hk Q hm' hk' D
    unfold matrixKerDim at hh
    linarith only [hh]

theorem stack_meet (D : Fin m → Fin k → M) (B : Fin r → Fin k → M) (u : MF.MN) :
    kerProj MF hs hk (stack D B) * u = u ↔
      kerProj MF hm hk D * u = u ∧ kerProj MF hr hk B * u = u := by
  simp only [kerProj,cut_mul_iff MF.FN (domProj_proj MF hk),stack_kernel MF hm hk hr hs]
  tauto

theorem stack_row_bound (D : Fin m → Fin k → M) (B : Fin r → Fin k → M) :
    matrixKerDim MF hm hk D - r ≤ matrixKerDim MF hs hk (stack D B) := by
  have hr : r ≤ N := by omega
  apply stack_lower_bound MF hm hk hr hs
  have h := MF.FN.rk_mul_left (domProj MF hr) (encodeMatrix MF hr hk B)
  rw [dom_encodeMatrix,MF.FN.rk_proj (domProj_proj MF hr)] at h
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg N)).trans_eq (tr_domProj MF hr)

theorem stack_projected_bound (D : Fin m → Fin k → M) (B : Fin r → Fin k → M)
    (S : Finset (Fin k)) {δ : ℝ} (h : (N:ℝ) * MF.FN.rk (encodeMatrix MF hr hk B) ≤ δ) :
    matrixProjKerDim MF hm hk D S - δ ≤ matrixProjKerDim MF hs hk (stack D B) S := by
  have hz := (vert_joint MF hs hk (stack D B) S).1
  have he := (vert_joint MF hm hk D S).2 _
    ⟨hz.1,((stack_kernel MF hm hk hr hs D B _).mp hz.2.1).1,hz.2.2⟩
  have hi := mul_le_mul_of_nonneg_left
    (MF.FN.piece_trace he (vertProj_spec MF hm hk D S).1.proj) (Nat.cast_nonneg (α := ℝ) N)
  have h1 := matrixProjKerDim_add_vert MF hm hk D S
  have h2 := matrixProjKerDim_add_vert MF hs hk (stack D B) S
  rw [MF.FN.rk_proj (vertProj_spec MF hm hk D S).1.proj] at h1
  rw [MF.FN.rk_proj (vertProj_spec MF hs hk (stack D B) S).1.proj] at h2
  linarith only [hi,h1,h2,stack_lower_bound MF hm hk hr hs D B h]

theorem stack_rank_subadd (D : Fin m → Fin k → M) (B : Fin r → Fin k → M) :
    MF.FN.rk (encodeMatrix MF hs hk (stack D B)) ≤
    MF.FN.rk (encodeMatrix MF hm hk D) + MF.FN.rk (encodeMatrix MF hr hk B) := by
  have h := stack_lower_bound MF hm hk hr hs D B le_rfl
  unfold matrixKerDim at h
  apply le_of_mul_le_mul_left _ (show 0 < (N:ℝ) by exact_mod_cast hN)
  rw [mul_add]
  linarith

theorem kerProj_eq_of_iff {D : Fin m → Fin k → M} {B : Fin r → Fin k → M}
    (h : ∀ u, encodeMatrix MF hm hk D * u = 0 ↔ encodeMatrix MF hr hk B * u = 0) :
    kerProj MF hm hk D = kerProj MF hr hk B := by
  obtain ⟨a,b,c⟩ := kerProj_spec MF hm hk D
  obtain ⟨x,y,z⟩ := kerProj_spec MF hr hk B
  exact (z _ a ((h _).mp b)).right.symm.trans (c _ x ((h _).mpr y)).left

/-- Left inverse on the row corner suffices for arbitrary row operations. -/
theorem row_invariance (D : Fin m → Fin k → M) (A : Fin r → Fin m → M)
    (B : Fin m → Fin r → M)
    (hinv : encodeMatrix MF hm hr B * encodeMatrix MF hr hm A = domProj MF hm)
    (S : Finset (Fin k)) :
    matrixKerDim MF hr hk (mmul A D) = matrixKerDim MF hm hk D ∧
    matrixProjKerDim MF hr hk (mmul A D) S = matrixProjKerDim MF hm hk D S := by
  have he : kerProj MF hr hk (mmul A D) = kerProj MF hm hk D := by
    apply kerProj_eq_of_iff
    intro u
    rw [← encodeMatrix_mul MF hr hm hk, mul_assoc]
    constructor
    · intro h
      have e := congrArg (encodeMatrix MF hm hr B * ·) h
      simpa only [← mul_assoc, hinv, dom_encodeMatrix, mul_zero] using e
    · intro h; rw [h, mul_zero]
  constructor
  · rw [← tr_kerProj, ← tr_kerProj, he]
  · change (N:ℝ)*MF.FN.rk (_ * kerProj MF hr hk (mmul A D)) =
      (N:ℝ)*MF.FN.rk (_ * kerProj MF hm hk D)
    rw [he]

theorem col_invariance (D : Fin m → Fin k → M) (A B : Fin k → Fin k → M)
    (hinv : encodeMatrix MF hk hk A * encodeMatrix MF hk hk B = domProj MF hk) :
    matrixKerDim MF hm hk (mmul D A) = matrixKerDim MF hm hk D := by
  unfold matrixKerDim
  rw [← encodeMatrix_mul MF hm hk hk]
  have hrk := MF.FN.rk_mul_left (encodeMatrix MF hm hk D * encodeMatrix MF hk hk A)
    (encodeMatrix MF hk hk B)
  rw [mul_assoc, hinv, encodeMatrix_dom] at hrk
  rw [le_antisymm (MF.FN.rk_mul_left _ _) hrk]

/-- Projecting a closed image after an invertible change of variables. -/
theorem image_rank_le {D B : Fin m → Fin k → M} (a p q : MF.MN)
    (ha : domProj MF hk * a = a)
    (hd : encodeMatrix MF hm hk D * a = encodeMatrix MF hm hk B)
    (u : MF.MN) (hu : u * (p * a) = q) :
    MF.FN.rk (q * kerProj MF hm hk B) ≤ MF.FN.rk (p * kerProj MF hm hk D) := by
  have h := kerProj_spec MF hm hk B
  have hh : Piece (MF.FN.ls (a * kerProj MF hm hk B)) (domProj MF hk) :=
    (MF.FN.ls_spec _).least _ (domProj_proj MF hk) (by rw [← mul_assoc, ha])
  have hsub := (kerProj_spec MF hm hk D).2.2 _ hh (mul_ls_zero MF.FN (by
    rw [← mul_assoc, hd, h.2.1]))
  have he : kerProj MF hm hk D * (a * kerProj MF hm hk B) = a * kerProj MF hm hk B := by
    let x := a * kerProj MF hm hk B
    calc
      _ = kerProj MF hm hk D * (MF.FN.ls x * x) := by rw [(MF.FN.ls_spec x).fix]
      _ = x := by rw [← mul_assoc, hsub.left, (MF.FN.ls_spec x).fix]
  have hq : q * kerProj MF hm hk B =
      u * ((p * kerProj MF hm hk D) * (a * kerProj MF hm hk B)) := by
    rw [mul_assoc p, he, ← mul_assoc p, ← mul_assoc, hu]
  rw [hq]
  exact (MF.FN.rk_mul_right _ _).trans (MF.FN.rk_mul_left _ _)

theorem col_observation (D : Fin m → Fin k → M) (A B : Fin k → Fin k → M)
    (ha : encodeMatrix MF hk hk A * encodeMatrix MF hk hk B = domProj MF hk)
    (p : MF.MN) (hp : p * domProj MF hk = p) :
    MF.FN.rk (p * encodeMatrix MF hk hk A * kerProj MF hm hk (mmul D A)) =
      MF.FN.rk (p * kerProj MF hm hk D) := by
  apply le_antisymm
  · exact image_rank_le MF hm hk (encodeMatrix MF hk hk A) _ _ (dom_encodeMatrix _ _ _ _)
      (encodeMatrix_mul MF hm hk hk _ _) 1 (one_mul _)
  · refine image_rank_le MF hm hk (encodeMatrix MF hk hk B) _ _ (dom_encodeMatrix _ _ _ _) ?_ 1 ?_
    · rw [← encodeMatrix_mul MF hm hk hk, mul_assoc, ha, encodeMatrix_dom]
    · rw [one_mul, mul_assoc, ha, hp]

/-- With a fixed coordinate set the changes of variables must preserve its
vertical kernel in both directions. Block diagonal changes are a special case. -/
theorem col_projected (D : Fin m → Fin k → M) (A B : Fin k → Fin k → M)
    (ha : encodeMatrix MF hk hk A * encodeMatrix MF hk hk B = domProj MF hk)
    (hb : encodeMatrix MF hk hk B * encodeMatrix MF hk hk A = domProj MF hk)
    (S : Finset (Fin k))
    (hA : coordProj MF hk S * encodeMatrix MF hk hk A * coordProj MF hk S =
      coordProj MF hk S * encodeMatrix MF hk hk A)
    (hB : coordProj MF hk S * encodeMatrix MF hk hk B * coordProj MF hk S =
      coordProj MF hk S * encodeMatrix MF hk hk B) :
    matrixProjKerDim MF hm hk (mmul D A) S = matrixProjKerDim MF hm hk D S := by
  let p := coordProj MF hk S
  have hp := (coordProj_piece_domProj MF hk S).right
  change (N:ℝ)*MF.FN.rk (p * kerProj MF hm hk (mmul D A)) =
    (N:ℝ)*MF.FN.rk (p * kerProj MF hm hk D)
  congr 1
  apply le_antisymm
  · refine image_rank_le MF hm hk (encodeMatrix MF hk hk A) p p (dom_encodeMatrix _ _ _ _)
      (encodeMatrix_mul MF hm hk hk _ _) (p * encodeMatrix MF hk hk B) ?_
    unfold p
    rw [← mul_assoc, hB, mul_assoc, hb, hp]
  · refine image_rank_le MF hm hk (encodeMatrix MF hk hk B) p p (dom_encodeMatrix _ _ _ _) ?_
      (p * encodeMatrix MF hk hk A) ?_
    · rw [← encodeMatrix_mul MF hm hk hk, mul_assoc, ha, encodeMatrix_dom]
    · unfold p
      rw [← mul_assoc, hA, mul_assoc, ha, hp]

section Swap

/-- Swapping the columns of a two-by-two matrix with first row (1,0) and
second row zero changes the dimension seen in the first coordinate from
zero to one. The swap is its own inverse. -/
theorem swap_counterexample (Q : MatrixFactorData F 2 (by decide)) :
    ∃ D A : Fin 2 → Fin 2 → M,
      encodeMatrix Q le_rfl le_rfl A * encodeMatrix Q le_rfl le_rfl A = domProj Q le_rfl ∧
      matrixProjKerDim Q le_rfl le_rfl D {0} = 0 ∧
      matrixProjKerDim Q le_rfl le_rfl (mmul D A) {0} = 1 := by
  let D : Fin 2 → Fin 2 → M := mask {0}
  let A : Fin 2 → Fin 2 → M := fun i j => if i = j then 0 else 1
  have hA : mmul A A = mask Finset.univ := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mmul,A,mask,Fin.sum_univ_two]
  have hD : mmul (mmul D A) D = 0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [mmul,A,D,mask,Fin.sum_univ_two]
  have hd : encodeMatrix Q le_rfl le_rfl D = coordProj Q le_rfl {0} :=
    encode_mask Q le_rfl _
  have hq := coordProj_piece_domProj Q le_rfl {0}
  have he : encodeMatrix Q le_rfl le_rfl (mmul D A) * coordProj Q le_rfl {0} = 0 := by
    rw [← hd,encodeMatrix_mul,hD,encodeMatrix_zero]
  have hp := (kerProj_spec Q le_rfl le_rfl _).2.2 _ hq he
  refine ⟨D,A,?_,?_,?_⟩
  · rw [encodeMatrix_mul,hA,encode_mask]
    rfl
  · change (2:ℕ) * Q.FN.rk (coordProj Q le_rfl {0} * kerProj Q le_rfl le_rfl D) = 0
    rw [← hd,(kerProj_spec Q le_rfl le_rfl D).2.1,
      Q.FN.rk_proj (p := 0) ⟨zero_mul _,star_zero _⟩,map_zero,mul_zero]
  · change (2:ℕ) * Q.FN.rk (coordProj Q le_rfl {0} * kerProj Q le_rfl le_rfl (mmul D A)) = 1
    rw [hp.right,Q.FN.rk_proj hq.proj]
    simp [coordProj,tr_e]

end Swap

end StarPoly

namespace TensorOpData
variable {F : II1 M} (T : TensorOpData F) {S : M}

/-- The projection onto the zero spectral slice annihilates every nonzero
spectral slice. -/
theorem spectral_separation (hS : star S = S) {U V : Set ℝ} (hu : MeasurableSet U)
    (hv : MeasurableSet V) (h : Disjoint U V) :
    F.spectral S U * F.spectral S V = 0 := by
  have he : (fun t => chi U t * chi V t) = fun _ => 0 := by
    funext t
    by_cases ht : t ∈ U
    · have hn : t ∉ V := Set.disjoint_left.mp h ht
      simp [chi,hn]
    · simp [chi,ht]
  have eq := F.borel.prod hS (Diagonal.vi S hu) (Diagonal.vi S hv)
  rw [he, F.borel.scalar hS, zero_smul] at eq
  exact eq.symm

def difference (S : M) := T.R (op S) - T.L S

theorem difference_sa (hS : star S = S) : star (T.difference S) = T.difference S := by
  rw [difference,star_sub,← T.R_star,← T.L_star,hS]

theorem difference_cut (hS : star S = S) {I : Set ℝ} (hI : MeasurableSet I)
    (ha : ∀ t ∈ I, F.tr (F.spectral S {t}) = 0) {z : T.A}
    (hz : T.difference S * z = 0) : T.L (F.spectral S I) * z = 0 := by
  rw [difference,sub_mul,sub_eq_zero] at hz
  apply ι_injective T.FA
  rw [map_zero, ← L_op_ι]
  exact tensor_diagonal_zero T hS hS hI ha _ (by rw [L_op_ι, L_op_ι,hz])

theorem spectral_truncation (hS : star S = S) {U : Set ℝ} (hu : MeasurableSet U)
    (hn : 0 ∉ U) {z : T.A} (hz : T.difference S * z = 0) :
    T.FA.spectral (T.difference S) U * z = 0 := by
  have h := Diagonal.vi (T.difference S) hu
  have he : T.FA.spectral (T.difference S) U * z = z * T.FA.fc 0 (chi U) :=
    T.FA.borel.intertwine (T.difference_sa hS) (star_zero _)
      (hz.trans (mul_zero _).symm) h (Diagonal.vi _ hu)
  simpa [T.FA.fc_zero h.1,chi,hn] using he


/-- Equality on the two legs for S extends to each of its Borel projections. -/
theorem spectral_intertwine (hS : star S = S) {U : Set ℝ} (hu : MeasurableSet U)
    {z : T.A} (hz : T.difference S * z = 0) :
    T.L (F.spectral S U) * z = T.R (op (F.spectral S U)) * z := by
  let B : Set M := {x | T.L x * z = T.R (op x) * z}
  have hB : MultiplicativeSet B := by
    refine ⟨by simp [B],?_⟩
    intro x hx y hy
    simp only [B,Set.mem_setOf_eq] at *
    rw [map_mul,T.R_mul,mul_assoc,hy,← mul_assoc,T.comm,mul_assoc,hx,mul_assoc]
  have hs : S ∈ B := by
    rw [difference,sub_mul,sub_eq_zero] at hz
    exact hz.symm
  have h := SpectralClosure.spectral_cl hB hS (Semicircle.member (F := F) hs) hu
  obtain ⟨l,hl⟩ := T.tensor_left
  obtain ⟨r,hr⟩ := T.tensor_right
  have he (a : M) :
      (R_op T.FA z).comp (l-r) (ι F a) = 0 ↔ T.L a * z = T.R (op a) * z := by
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.sub_apply,hl,hr,map_sub,
      R_op_ι,R_op_ι,sub_eq_zero,(ι_injective T.FA).eq_iff]
  apply (he _).mp
  exact h.test ((R_op T.FA z).comp (l-r)) ⊥ isClosed_singleton
    (fun a ha => (he a).mpr ha)

/-- Off-diagonal rectangles have zero intersection with the zero spectral slice
of the difference, even when S has atoms. -/
theorem off_diagonal_zero (hS : star S = S) {U V : Set ℝ}
    (hu : MeasurableSet U) (hv : MeasurableSet V) (hd : Disjoint U V) :
    T.L (F.spectral S U) * T.R (op (F.spectral S V)) *
      T.FA.spectral (T.difference S) {0} = 0 := by
  have hz := spectral_point T.FA (T.difference_sa hS) 0
  rw [Complex.ofReal_zero,zero_smul] at hz
  rw [T.comm,mul_assoc,T.spectral_intertwine hS hu hz,← mul_assoc,← T.R_mul,
    spectral_separation hS hu hv hd,op_zero,map_zero,zero_mul]

theorem zero_slice_off_diagonal (hS : star S = S) {U V : Set ℝ}
    (hu : MeasurableSet U) (hv : MeasurableSet V) (hd : Disjoint U V) :
    T.FA.spectral (T.difference S) {0} *
      (T.L (F.spectral S U) * T.R (op (F.spectral S V))) = 0 := by
  have he := congrArg star (T.off_diagonal_zero hS hu hv hd)
  have h1 := F.spectral_proj hS hu
  have h2 := F.spectral_proj hS hv
  have h3 := T.FA.spectral_proj (T.difference_sa hS) (measurableSet_singleton 0)
  rwa [star_mul,star_mul,h3.sa,← T.R_star,← T.L_star,h1.sa,h2.sa,← T.comm,star_zero] at he

end TensorOpData
end Compression.LowerFive
