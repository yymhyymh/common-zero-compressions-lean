import Approved
import Nodes.U06
import Nodes.U07

open Compression Compression.Book Compression.Library
namespace Compression.Work.U17
noncomputable section
set_option autoImplicit false
open Matrix Polynomial Finset Filter Topology
open scoped Matrix

variable {N : ℕ}
local notation "Vec" => Fin N → ℝ
local notation "Mat" => Matrix (Fin N) (Fin N) ℝ

/-! §6.3. 在每个插值点用第 i 行消去其余各行的秩一项。 -/

private theorem eval_cp (A : Mat) (t : ℝ) :
    eval t A.charpoly = (t • (1 : Mat) - A).det := by
  rw [charpoly, ← coe_evalRingHom, RingHom.map_det, smul_one_eq_diagonal]
  congr 1
  ext i j
  change eval t (A.charmatrix i j) = _
  simp [charmatrix_apply, diagonal_apply, apply_ite (eval t)]

private theorem diag_cp (y : Vec) :
    (diagonal y).charpoly = ∏ i, (X - C (y i)) := by
  apply Polynomial.funext
  intro t
  rw [eval_cp, smul_one_eq_diagonal, diagonal_sub, det_diagonal]
  simp [eval_prod]

private theorem orth_cp (A O : Mat) (ho : Oᵀ * O = 1) :
    (Oᵀ * A * O).charpoly = A.charpoly := by
  apply Polynomial.funext
  intro t
  have h : Oᵀ * (t • (1 : Mat) - A) * O = t • (1 : Mat) - Oᵀ * A * O := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, ho]
  rw [eval_cp, eval_cp, ← h, det_mul, det_mul, mul_right_comm, ← det_mul, ho,
    det_one, one_mul]

private theorem diag_roots (y : Vec) :
    (diagonal y).charpoly.roots = univ.val.map y := by
  have hn := (diagonal y).charpoly_monic.ne_zero
  rw [diag_cp] at hn ⊢
  rw [roots_prod _ _ hn]
  simp only [roots_X_sub_C, Multiset.bind_singleton]

/-- 逐根匹配重数，按纤维等势重排正交特征基。 -/
private theorem orth_diag (A : Mat) (y : Vec) (ha : Aᵀ = A)
    (hc : A.charpoly = (diagonal y).charpoly) :
    ∃ O : Mat, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ Oᵀ * A * O = diagonal y := by
  have hs : A.IsHermitian := by rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, ha]
  let O : Mat := hs.eigenvectorUnitary
  let d := hs.eigenvalues
  have ho : Oᵀ * O = 1 := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      using hs.eigenvectorUnitary.property.1
  have hd : Oᵀ * A * O = diagonal d := by
    simpa only [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id, Function.id_comp] using hs.star_mul_self_mul_eq_diagonal
  have hm : univ.val.map y = univ.val.map d := by
    rw [← diag_roots, ← diag_roots, ← hd, orth_cp A O ho, hc]
  have counts (t : ℝ) : Fintype.card {i // y i = t} = Fintype.card {i // d i = t} := by
    have h := congrArg (Multiset.count t) hm
    simp only [Multiset.count_map, eq_comm (a := t)] at h
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact h
  let E := fun t => Fintype.equivOfCardEq (counts t)
  let σ := Equiv.ofFiberEquiv E
  have he : d ∘ σ = y := funext (Equiv.ofFiberEquiv_map E)
  have hu : (O.submatrix id σ)ᵀ * O.submatrix id σ = 1 := by
    rw [transpose_submatrix, ← submatrix_mul _ _ _ id _ Function.bijective_id, ho,
      submatrix_one_equiv]
  refine ⟨_, hu, Matrix.mul_eq_one_comm.mp hu, ?_⟩
  rw [transpose_submatrix]
  calc
    _ = (Oᵀ * A * O).submatrix σ σ := by
      rw [submatrix_mul _ _ _ id _ Function.bijective_id,
        submatrix_mul _ _ _ id _ Function.bijective_id, submatrix_id_id]
    _ = _ := by rw [hd, submatrix_diagonal d σ σ.injective, he]

private theorem eval_update (x v : Vec) (i : Fin N) (hi : v i ≠ 0) :
    eval (x i) (diagonal x + vecMulVec v v).charpoly =
      -(v i ^ 2) * ∏ j ∈ univ.erase i, (x i - x j) := by
  let d := fun j => x i - x j
  let D := diagonal d
  rw [eval_cp, smul_one_eq_diagonal, ← sub_sub, diagonal_sub]
  calc
    _ = (D.updateRow i ((-v i) • v)).det := by
      apply det_eq_of_forall_row_eq_smul_add_const
        (fun k => if k = i then 0 else v k / v i) i (by simp)
      intro k j
      by_cases hk : k = i
      · subst k
        simp [updateRow_self, diagonal_apply, vecMulVec_apply]
      · rw [updateRow_ne hk, updateRow_self, if_neg hk, Pi.smul_apply, smul_eq_mul,
          Matrix.sub_apply, vecMulVec_apply]
        change D k j - v k * v j = _
        field_simp
        ring
    _ = _ := by
      rw [det_updateRow_smul, ← det_transpose (D.updateRow i v), ← updateCol_transpose,
        ← cramer_apply, cramer_eq_adjugate_mulVec]
      unfold D
      rw [diagonal_transpose, adjugate_diagonal, mulVec_diagonal]
      unfold d
      ring

def residue (x y : Vec) (i : Fin N) : ℝ :=
  -(∏ j, (x i - y j)) / (∏ j ∈ univ.erase i, (x i - x j))

def updateVec (x y : Vec) : Vec := fun i => Real.sqrt (residue x y i)

private theorem update_symm (x v : Vec) :
    (diagonal x + vecMulVec v v)ᵀ = diagonal x + vecMulVec v v := by
  rw [transpose_add, diagonal_transpose]
  congr 1
  ext i j
  exact mul_comm _ _

theorem rankOne_update_strict (x y : Vec) (hxy : ∀ i, x i < y i)
    (hyx : ∀ i j, i < j → y i < x j) :
    let v := updateVec x y
    let T := diagonal x + vecMulVec v v
    (∀ i, v i ^ 2 = residue x y i ∧ 0 < residue x y i) ∧
    Tᵀ = T ∧ T.charpoly = ∏ j, (X - C (y j)) ∧
    ∃ O : Mat, Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧ Oᵀ * T * O = diagonal y := by
  intro v T
  have hx : StrictMono x := fun i j h => (hxy i).trans (hyx i j h)
  have pos (i : Fin N) : 0 < residue x y i := by
    unfold residue
    rw [← mul_prod_erase univ (fun j => x i - y j) (mem_univ i),
      ← neg_mul, neg_sub, mul_div_assoc, ← prod_div_distrib]
    refine mul_pos (sub_pos.mpr (hxy i)) (Finset.prod_pos fun j hj => ?_)
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with h | h
    · exact div_pos (sub_pos.mpr (hyx j i h)) (sub_pos.mpr (hx h))
    · exact div_pos_of_neg_of_neg (sub_neg.mpr ((hx h).trans (hxy j))) (sub_neg.mpr (hx h))
  have vs (i : Fin N) : v i ^ 2 = residue x y i := Real.sq_sqrt (pos i).le
  have symm : Tᵀ = T := update_symm x v
  have cp : T.charpoly = (diagonal y).charpoly := by
    apply sub_eq_zero.mp
    by_contra hne
    have hd := Polynomial.degree_sub_lt
      (T.charpoly_degree_eq_dim.trans (diagonal y).charpoly_degree_eq_dim.symm)
      T.charpoly_monic.ne_zero (T.charpoly_monic.trans (diagonal y).charpoly_monic.symm)
    rw [degree_eq_natDegree hne, charpoly_degree_eq_dim, Nat.cast_lt] at hd
    apply hne
    refine eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hx.injective (fun i => ?_) hd
    have hv : v i ≠ 0 := (Real.sqrt_pos.2 (pos i)).ne'
    have den : (∏ j ∈ univ.erase i, (x i - x j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj =>
        sub_ne_zero.mpr (hx.injective.ne (mem_erase.mp hj).1.symm)
    rw [eval_sub, diag_cp, eval_prod, eval_update x v i hv, vs, residue,
      neg_div, neg_neg, div_mul_cancel₀ _ den]
    simp
  exact ⟨fun i => ⟨vs i, pos i⟩, symm, cp.trans (diag_cp y), orth_diag T y symm cp⟩

private theorem sum_sq (x y v : Vec) (O : Mat) (ho : O * Oᵀ = 1)
    (hd : Oᵀ * (diagonal x + vecMulVec v v) * O = diagonal y) :
    ∑ i, v i ^ 2 = ∑ i, (y i - x i) := by
  have h := congrArg Matrix.trace hd
  rw [trace_mul_cycle, ho, Matrix.one_mul, trace_add, trace_diagonal, trace_diagonal] at h
  rw [Finset.sum_sub_distrib, ← h, add_sub_cancel_left]
  simp [Matrix.trace, Matrix.diag_apply, vecMulVec_apply, sq]

private theorem limit_cp {X₁ Y₁ V : ℕ → (Fin N → ℝ)} {x y v : Vec}
    (hx : Tendsto X₁ atTop (𝓝 x)) (hy : Tendsto Y₁ atTop (𝓝 y))
    (hv : Tendsto V atTop (𝓝 v))
    (h : ∀ m, (diagonal (X₁ m) + vecMulVec (V m) (V m)).charpoly =
      (diagonal (Y₁ m)).charpoly) :
    (diagonal x + vecMulVec v v).charpoly = (diagonal y).charpoly := by
  apply Polynomial.funext
  intro t
  have ct : Continuous (fun z : (Fin N → ℝ) × (Fin N → ℝ) =>
      (t • (1 : Mat) - (diagonal z.1 + vecMulVec z.2 z.2)).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, diagonal_apply, vecMulVec_apply]
    split <;> fun_prop
  have cy : Continuous (fun z : Fin N → ℝ => (t • (1 : Mat) - diagonal z).det) := by
    apply Continuous.matrix_det
    apply continuous_matrix
    intro i j
    simp only [Matrix.sub_apply, diagonal_apply]
    split <;> fun_prop
  rw [eval_cp, eval_cp]
  apply tendsto_nhds_unique (ct.continuousAt.tendsto.comp (hx.prodMk_nhds hv))
  refine (cy.continuousAt.tendsto.comp hy).congr' (Eventually.of_forall fun m => ?_)
  simpa only [eval_cp, Function.comp_apply] using congrArg (eval t) (h m).symm

private def perturb (x : Vec) (k : ℝ) (m : ℕ) : Vec :=
  fun i => x i + (2 * (i.val : ℝ) + k) / ((m : ℝ) + 1)

private theorem perturb_lim (x : Vec) (k : ℝ) :
    Tendsto (perturb x k) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [perturb, mul_one_div, mul_zero, add_zero] using
    (tendsto_const_nhds (x := x i)).add
      ((tendsto_const_nhds (x := 2 * (i.val : ℝ) + k)).mul
        tendsto_one_div_add_atTop_nhds_zero_nat)

/-- 弱交错，包括重根与空表。平方和控制有限维坐标空间的上确界范数。 -/
theorem rankOne_update (x y : Vec) (hx : Monotone x) (_hy : Monotone y)
    (hxy : ∀ i, x i ≤ y i)
    (hyx : ∀ (i : Fin N) (h : i.val + 1 < N), y i ≤ x ⟨i.val + 1, h⟩) :
    ∃ (v : Vec) (O : Mat), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
      Oᵀ * (diagonal x + vecMulVec v v) * O = diagonal y := by
  let a := perturb x 1
  let b := perturb y 2
  let V := fun m => updateVec (a m) (b m)
  have strict (m : ℕ) := rankOne_update_strict (a m) (b m)
    (fun i => add_lt_add_of_le_of_lt (hxy i)
      (div_lt_div_of_pos_right (by linarith) (by positivity)))
    (fun i j hij => by
      have hij' : i.val < j.val := hij
      have h : i.val + 1 < N := by omega
      refine add_lt_add_of_le_of_lt ((hyx i h).trans (hx (b := j) ?_))
        (div_lt_div_of_pos_right ?_ (by positivity))
      · exact hij'
      · have ht : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij'
        linarith)
  let B := ∑ i, (y i - x i + 1)
  have bound (m : ℕ) : V m ∈ Metric.closedBall 0 (Real.sqrt B) := by
    obtain ⟨O, _, ho, hd⟩ := (strict m).2.2.2
    have hsq : ∑ i, V m i ^ 2 ≤ B := by
      rw [sum_sq (a m) (b m) (V m) O ho hd]
      apply Finset.sum_le_sum
      intro i _
      dsimp [a, b, perturb]
      have h : 1 / ((m : ℝ) + 1) ≤ 1 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [(Nat.cast_nonneg (α := ℝ) m)]
      linear_combination h
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro i
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (Finset.single_le_sum (f := fun j => V m j ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)).trans hsq
  obtain ⟨v, _, φ, hφ, hv⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  have hcp := limit_cp ((perturb_lim x 1).comp hφ.tendsto_atTop)
    ((perturb_lim y 2).comp hφ.tendsto_atTop) hv
    (fun m => (strict (φ m)).2.2.1.trans (diag_cp _).symm)
  exact ⟨v, orth_diag _ _ (update_symm x v) hcp⟩

/-! §6.4. 严格尾计数与移位。 -/

def tailCount (a : Vec) (t : ℝ) := (univ.filter fun i => t < a i).card

def TailBound (a b : Vec) (p : ℕ) : Prop :=
  ∀ t, tailCount a t ≤ tailCount b t + p

def maxTailDiff (a b : Vec) : ℕ :=
  sSup (Set.range fun t => tailCount a t - tailCount b t)

variable {a b c : Fin N → ℝ} {p q : ℕ}

private theorem bounded_diff (a b : Vec) :
    BddAbove (Set.range fun t => tailCount a t - tailCount b t) := by
  refine ⟨N, ?_⟩
  rintro _ ⟨t, rfl⟩
  apply (Nat.sub_le _ _).trans
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)

theorem maxTailDiff_attained (a b : Vec) :
    ∃ t, tailCount a t - tailCount b t = maxTailDiff a b :=
  Nat.sSup_mem (Set.range_nonempty _) (bounded_diff a b)

theorem maxTailDiff_le : maxTailDiff a b ≤ p ↔ TailBound a b p := by
  constructor
  · intro h t
    exact Nat.sub_le_iff_le_add'.mp
      ((le_csSup (bounded_diff a b) (Set.mem_range_self t)).trans h)
  · intro h
    obtain ⟨t, ht⟩ := maxTailDiff_attained a b
    rw [← ht]
    exact Nat.sub_le_iff_le_add'.mpr (h t)

theorem shift_le (ha : Monotone a) (hb : Monotone b) (hp : TailBound a b p)
    (i : Fin N) (h : i.val + p < N) : a i ≤ b ⟨i.val + p, h⟩ := by
  let j : Fin N := ⟨i.val + p, h⟩
  change a i ≤ b j
  by_contra! bad
  have lower : (Ici i).card ≤ tailCount a (b j) := by
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _, bad.trans_le (ha (mem_Ici.mp hk))⟩
  have upper : tailCount b (b j) ≤ (Ioi j).card := by
    apply card_le_card
    intro k hk
    exact mem_Ioi.mpr (lt_of_not_ge fun hkj =>
      (not_lt_of_ge (hb hkj)) (mem_filter.mp hk).2)
  rw [Fin.card_Ici] at lower
  rw [Fin.card_Ioi] at upper
  have := hp (b j)
  have hj : j.val = i.val + p := rfl
  omega

theorem zero_tail_iff (ha : Monotone a) (hb : Monotone b) :
    maxTailDiff a b = 0 ∧ maxTailDiff b a = 0 ↔ a = b := by
  constructor
  · rintro ⟨h, k⟩
    exact funext fun i => le_antisymm
      (shift_le ha hb (maxTailDiff_le.mp h.le) i i.isLt)
      (shift_le hb ha (maxTailDiff_le.mp k.le) i i.isLt)
  · rintro rfl
    have h : maxTailDiff a a ≤ 0 := maxTailDiff_le.mpr fun _ => le_rfl
    exact ⟨Nat.eq_zero_of_le_zero h, Nat.eq_zero_of_le_zero h⟩

def common (a b : Vec) : Vec := fun i => min (a i) (b i)

theorem common_shift (ha : Monotone a) (hb : Monotone b) (hp : TailBound a b p) :
    common a b ≤ a ∧ ∀ (i : Fin N) (h : i.val + p < N),
      a i ≤ common a b ⟨i.val + p, h⟩ :=
  ⟨fun _ => min_le_left _ _, fun i h =>
    le_min (ha (show i ≤ (⟨i.val + p, h⟩ : Fin N) from Nat.le_add_right _ _))
      (shift_le ha hb hp i h)⟩

def stage (a c : Vec) (k : ℕ) : Vec := fun i =>
  if h : i.val + k < N then min (a i) (c ⟨i.val + k, h⟩) else a i

theorem stage_zero (h : c ≤ a) : stage a c 0 = c := by
  funext i
  simpa [stage, i.isLt] using h i

theorem stage_end (h : ∀ (i : Fin N) (hi : i.val + p < N),
    a i ≤ c ⟨i.val + p, hi⟩) : stage a c p = a := by
  funext i
  unfold stage
  split
  · exact min_eq_left (h i _)
  · rfl

private theorem stage_le (ha : Monotone a) (hc : Monotone c)
    {i j : Fin N} {k l : ℕ} (h : i ≤ j) (hl : i.val + k ≤ j.val + l) :
    stage a c k i ≤ stage a c l j := by
  unfold stage
  split <;> split
  · exact min_le_min (ha h) (hc hl)
  · exact (min_le_left _ _).trans (ha h)
  · omega
  · exact ha h

theorem stage_interlace (ha : Monotone a) (hc : Monotone c) (k : ℕ) :
    Monotone (stage a c k) ∧ Monotone (stage a c (k+1)) ∧
    (∀ i, stage a c k i ≤ stage a c (k+1) i) ∧
    ∀ (i : Fin N) (h : i.val + 1 < N),
      stage a c (k+1) i ≤ stage a c k ⟨i.val + 1, h⟩ := by
  refine ⟨fun _ _ h => stage_le ha hc h (Nat.add_le_add_right h _),
    fun _ _ h => stage_le ha hc h (Nat.add_le_add_right h _),
    fun i => stage_le ha hc (i := i) (k := k) (l := k+1) le_rfl (by omega), fun i h => ?_⟩
  apply stage_le ha hc <;> simp only [Fin.le_def] <;> omega

/-! 把每一步的更新向量运回共同坐标。 -/

private def rotate (P A : Mat) : Mat := P * A * Pᵀ

private theorem rotate_mul (P Q A : Mat) :
    rotate (P * Q) A = rotate P (rotate Q A) := by
  simp only [rotate, transpose_mul, Matrix.mul_assoc]

private theorem rotate_add (P A B : Mat) :
    rotate P (A + B) = rotate P A + rotate P B := by
  rw [rotate, rotate, rotate, Matrix.mul_add, Matrix.add_mul]

private theorem rotate_cancel {P : Mat} (h : Pᵀ * P = 1) (A : Mat) :
    rotate Pᵀ (rotate P A) = A := by
  rw [← rotate_mul, h]
  simp [rotate]

private theorem rotate_outer (P : Mat) (v : Vec) :
    rotate P (vecMulVec v v) = vecMulVec (P *ᵥ v) (P *ᵥ v) := by
  have h : P * vecMulVec v v = vecMulVec (P *ᵥ v) v := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct,
      Finset.sum_mul, mul_assoc]
  rw [rotate, h]
  ext i j
  simp only [Matrix.mul_apply, vecMulVec_apply, transpose_apply, mulVec, dotProduct,
    Finset.mul_sum, mul_assoc, mul_comm (v _)]

private theorem rotate_sum {k : ℕ} (P : Mat) (v : Fin k → (Fin N → ℝ)) :
    rotate P (∑ i, vecMulVec (v i) (v i)) =
      ∑ i, vecMulVec (P *ᵥ v i) (P *ᵥ v i) := by
  simp only [← rotate_outer, rotate, Matrix.mul_sum, Matrix.sum_mul]

private theorem orth_mul {P Q : Mat} (h : Pᵀ * P = 1) (k : Qᵀ * Q = 1) :
    (P * Q)ᵀ * (P * Q) = 1 := by
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Pᵀ, h, Matrix.one_mul, k]

private theorem walk (ha : Monotone a) (hc : Monotone c) (hca : c ≤ a) (k : ℕ) :
    ∃ (P : Mat) (v : Fin k → (Fin N → ℝ)), Pᵀ * P = 1 ∧ (k = 0 → P = 1) ∧
      rotate P (diagonal (stage a c k)) =
        diagonal c + ∑ i, vecMulVec (v i) (v i) := by
  induction k with
  | zero =>
    exact ⟨1, Fin.elim0, by simp, fun _ => rfl, by simp [stage_zero hca, rotate]⟩
  | succ k ih =>
    obtain ⟨P, v, hP, _, hv⟩ := ih
    obtain ⟨hm, hn, hl, hr⟩ := stage_interlace ha hc k
    obtain ⟨w, Q, hQ, hQ', hw⟩ := rankOne_update _ _ hm hn hl hr
    have hstep : rotate Q (diagonal (stage a c (k+1))) =
        diagonal (stage a c k) + vecMulVec w w := by
      rw [← hw, rotate, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQ', Matrix.one_mul,
        Matrix.mul_assoc, hQ', Matrix.mul_one]
    refine ⟨P * Q, Fin.cons (P *ᵥ w) v, orth_mul hP hQ, by simp, ?_⟩
    rw [rotate_mul, hstep, rotate_add, hv, rotate_outer, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    abel

private theorem endpoint (ha : Monotone a) (hb : Monotone b) (hp : TailBound a b p) :
    ∃ (P : Mat) (v : Fin p → (Fin N → ℝ)), Pᵀ * P = 1 ∧ (p = 0 → P = 1) ∧
      rotate P (diagonal a) = diagonal (common a b) + ∑ i, vecMulVec (v i) (v i) := by
  obtain ⟨h, h'⟩ := common_shift ha hb hp
  have H := walk (c := common a b) ha (ha.min hb) h p
  rw [stage_end h'] at H
  exact H

/-- 两个方向分别使用 p 个正号和 q 个负号，允许零向量。 -/
def ScalarMatch (a b : Vec) (p q : ℕ) (U : Mat) : Prop :=
  Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧ (p = 0 → q = 0 → U = 1) ∧
  ∃ (w : Fin (p+q) → (Fin N → ℝ)) (ε : Fin (p+q) → ℝ),
    (∀ r, ε r = 1 ∨ ε r = -1) ∧
    diagonal a - Uᵀ * diagonal b * U =
      ∑ r, ε r • vecMulVec (w r) (w r)

theorem scalar_match (ha : Monotone a) (hb : Monotone b)
    (hp : TailBound a b p) (hq : TailBound b a q) :
    ∃ U : Mat, ScalarMatch a b p q U := by
  obtain ⟨P, v, hP, hP0, hv⟩ := endpoint ha hb hp
  obtain ⟨Q, w, hQ, hQ0, hw⟩ := endpoint hb ha hq
  rw [show common b a = common a b from funext fun i => min_comm _ _] at hw
  let U := Qᵀ * P
  have hu : Uᵀ * U = 1 := orth_mul (by rw [transpose_transpose, Matrix.mul_eq_one_comm.mpr hQ]) hP
  refine ⟨U, hu, Matrix.mul_eq_one_comm.mp hu, fun h k => by simp [U, hP0 h, hQ0 k],
    Fin.append (fun i => Pᵀ *ᵥ v i) (fun i => Pᵀ *ᵥ w i),
    Fin.append (fun _ : Fin p => (1 : ℝ)) (fun _ : Fin q => (-1 : ℝ)), ?_, ?_⟩
  · intro i
    cases i using Fin.addCases <;> simp [Fin.append_left, Fin.append_right]
  · have he : Uᵀ * diagonal b * U = rotate Pᵀ (rotate Q (diagonal b)) := by
      rw [← rotate_mul, rotate, transpose_mul, transpose_transpose]
      simp [U]
    rw [he, ← rotate_cancel hP (diagonal a), hv, hw, rotate_add, rotate_add,
      rotate_sum, rotate_sum, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, one_smul, neg_one_smul, Finset.sum_neg_distrib]
    abel

theorem zero_match (ha : Monotone a) (hb : Monotone b)
    (hp : TailBound a b 0) (hq : TailBound b a 0) :
    a = b ∧ ScalarMatch a b 0 0 1 ∧
      diagonal a - (1 : Mat)ᵀ * diagonal b * 1 = 0 := by
  have h := (zero_tail_iff ha hb).mp
    ⟨Nat.eq_zero_of_le_zero (maxTailDiff_le.mpr hp),
     Nat.eq_zero_of_le_zero (maxTailDiff_le.mpr hq)⟩
  obtain ⟨U, hu⟩ := scalar_match ha hb hp hq
  have hu' := hu.2.2.1 rfl rfl
  rw [hu'] at hu
  exact ⟨h, hu, by simp [h]⟩

/-! §6.4. 用同源列组在原代数中实现实矩阵。 -/

open U07
variable {M : Type*} [CStarAlgebra M] {e : M} {u v : Fin N → M}

def realBlock (e : M) (A : Mat) : Matrix (Fin N) (Fin N) M :=
  Matrix.of fun i j => A i j • e

def liftMatrix (e : M) (u v : Fin N → M) : (Matrix (Fin N) (Fin N) ℝ) →ₗ[ℝ] M where
  toFun A := assemble u v (realBlock e A)
  map_add' A B := by
    simp only [assemble, realBlock, of_apply, Matrix.add_apply, add_smul, mul_add, add_mul,
      Finset.sum_add_distrib]
  map_smul' t A := by
    simp only [assemble, realBlock, of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      MulAction.mul_smul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum]

theorem lift_apply (e : M) (u v : Fin N → M) (A : Mat) :
    liftMatrix e u v A = assemble u v (Matrix.of fun i j => A i j • e) := rfl

private theorem lift_mul (u v : Fin N → M) {w : Fin N → M}
    (hw : ColFrame e w) (A B : Mat) :
    liftMatrix e u w A * liftMatrix e w v B = liftMatrix e u v (A * B) := by
  have hb (i j : Fin N) : InCorner e (realBlock e B i j) := by
    simp only [InCorner, realBlock, of_apply, mul_smul_comm, smul_mul_assoc, hw.proj.sq, and_self]
  change assemble u w (realBlock e A) * assemble w v (realBlock e B) =
    assemble u v (realBlock e (A * B))
  rw [assemble_mul u v hw _ hb]
  congr 1
  ext i j
  simp only [Matrix.mul_apply, realBlock, of_apply, smul_mul_assoc, mul_smul_comm,
    hw.proj.sq, Finset.sum_smul, smul_smul, mul_comm]

private theorem lift_star (he : Projection e) (u v : Fin N → M) (A : Mat) :
    star (liftMatrix e u v A) = liftMatrix e v u Aᵀ := by
  rw [lift_apply, lift_apply, star_assemble]
  congr 1
  ext i j
  simp [star_smul, he.sa]

private theorem lift_one (hv : ColFrame e v) :
    liftMatrix e v v 1 = frameProj v := by
  rw [lift_apply, ← assemble_diagonal hv]
  congr 1
  ext i j
  simp [Matrix.one_apply, diagonal_apply, ite_smul]

def rowSum (a : Vec) (r : Fin N → M) : M := ∑ i, a i • r i

def frameDiag (v : Fin N → M) (a : Vec) : M :=
  rowSum a fun i => v i * star (v i)

theorem lift_diagonal (hv : ColFrame e v) (a : Vec) :
    liftMatrix e v v (diagonal a) = assemble v v (diagonal fun i => a i • e) ∧
    liftMatrix e v v (diagonal a) = frameDiag v a := by
  have h : liftMatrix e v v (diagonal a) = assemble v v (diagonal fun i => a i • e) := by
    rw [lift_apply]
    congr 1
    ext i j
    simp [diagonal_apply, ite_smul]
  refine ⟨h, ?_⟩
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · rw [diagonal_apply_eq, mul_smul_comm, hv.onSrc, smul_mul_assoc]
  · intro j hj
    rw [diagonal_apply_ne _ (Ne.symm hj), mul_zero, zero_mul]

theorem lift_orthogonal (hv : ColFrame e v) {U : Mat} (hu : Uᵀ * U = 1) :
    let W := liftMatrix e v v U
    InCorner (frameProj v) W ∧ W * star W = frameProj v ∧ star W * W = frameProj v := by
  intro W
  refine ⟨assemble_support hv hv (realBlock e U), ?_, ?_⟩
  · unfold W
    rw [lift_star hv.proj, lift_mul v v hv,
      Matrix.mul_eq_one_comm.mp hu, lift_one hv]
  · unfold W
    rw [lift_star hv.proj, lift_mul v v hv,
      hu, lift_one hv]


variable [WStarAlgebra M] (F : II1 M)

theorem lift_rankOne (hv : ColFrame e v) (w : Vec) :
    let z := ∑ i, w i • v i
    z = z * e ∧ liftMatrix e v v (vecMulVec w w) = z * star z ∧
      F.rk (z * star z) ≤ F.tr e ∧ ∀ t : ℝ, F.rk (t • (z * star z)) ≤ F.tr e := by
  intro z
  have hz : z * e = z := by
    simp only [z, Finset.sum_mul, smul_mul_assoc, hv.onSrc]
  have hr : F.rk z ≤ F.tr e := calc
    _ = F.rk (z * e) := congrArg F.rk hz.symm
    _ ≤ F.rk e := F.rk_mul_right _ _
    _ = _ := F.rk_proj hv.proj
  refine ⟨hz.symm, ?_, (F.rk_mul_left _ _).trans hr, fun t => ?_⟩
  · rw [lift_apply]
    simp only [assemble, of_apply, vecMulVec_apply, z, star_sum, star_smul,
      star_trivial, Finset.sum_mul_sum, mul_smul_comm, hv.onSrc, smul_mul_assoc, smul_smul,
      mul_comm]
  · rw [← smul_mul_assoc]
    exact (F.rk_mul_right _ _).trans ((F.rk_star z).le.trans hr)

private theorem rk_sum {k : ℕ} (x : Fin k → M) (r : ℝ) (hx : ∀ i, F.rk (x i) ≤ r) :
    F.rk (∑ i, x i) ≤ (k : ℝ) * r := by
  induction k with
  | zero =>
    have h0 : Projection (0 : M) := ⟨zero_mul _, star_zero _⟩
    simp [F.rk_proj h0]
  | succ k ih =>
    rw [Fin.sum_univ_succ, Nat.cast_succ, add_mul, one_mul, add_comm ((k : ℝ) * r)]
    exact (U06.rk_add F _ _).trans
      (add_le_add (hx 0) (ih (fun i => x i.succ) (fun i => hx i.succ)))

def cornerRk (h x : M) : ℝ := F.cornerTr h (F.ls x)

private theorem lifted_bound (hv : ColFrame e v) {U : Mat} (hm : ScalarMatch a b p q U) :
    F.rk (liftMatrix e v v (diagonal a - Uᵀ * diagonal b * U)) ≤
      ((p + q : ℕ) : ℝ) * F.tr e := by
  obtain ⟨w, ε, _, hw⟩ := hm.2.2.2
  rw [hw, map_sum]
  apply rk_sum
  intro i
  obtain ⟨_, h, _, ht⟩ := lift_rankOne F hv (w i)
  rw [map_smul, h]
  exact ht (ε i)

/-- 同一列组中的酉识别，包含环境秩与任意非零大角中的归一秩。 -/
def FrameMatch (e : M) (v : Fin N → M) (a b : Vec) (p q : ℕ) (W : M) : Prop :=
  let f := frameProj v
  let D := frameDiag v a - star W * frameDiag v b * W
  InCorner f W ∧ W * star W = f ∧ star W * W = f ∧
  InCorner f D ∧ F.rk D ≤ ((p + q : ℕ) : ℝ) * F.tr e ∧
  ∀ h : M, Projection h → h ≠ 0 → Piece f h →
    InCorner h D ∧ cornerRk F h D ≤ ((p + q : ℕ) : ℝ) * F.cornerTr h e

theorem lift_match (hv : ColFrame e v) {U : Mat} (hm : ScalarMatch a b p q U) :
    FrameMatch F e v a b p q (liftMatrix e v v U) := by
  have h := lift_orthogonal hv hm.1
  have hd : frameDiag v a - star (liftMatrix e v v U) * frameDiag v b * liftMatrix e v v U =
      liftMatrix e v v (diagonal a - Uᵀ * diagonal b * U) := by
    rw [← (lift_diagonal hv a).2, ← (lift_diagonal hv b).2, lift_star hv.proj,
      lift_mul v v hv, lift_mul v v hv, map_sub]
  refine ⟨h.1, h.2.1, h.2.2, ?_⟩
  dsimp only
  rw [hd]
  have hs := assemble_support hv hv (realBlock e (diagonal a - Uᵀ * diagonal b * U))
  have hr := lifted_bound F hv hm
  refine ⟨hs, hr, fun g hg hg0 hf => ⟨?_, ?_⟩⟩
  · rw [lift_apply]
    change InCorner g (assemble v v (realBlock e _))
    constructor
    · exact (congrArg (g * ·) hs.1.symm).trans
        (by rw [← mul_assoc, hf.left, hs.1])
    · exact (congrArg (· * g) hs.2.symm).trans
        (by rw [mul_assoc, hf.right, hs.2])
  · rw [cornerRk, F.cornerTr_apply, F.cornerTr_apply, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hr (F.proj_pos hg hg0).le

theorem frame_match (hv : ColFrame e v) (ha : Monotone a) (hb : Monotone b)
    (hp : TailBound a b p) (hq : TailBound b a q) :
    ∃ U : Mat, ScalarMatch a b p q U ∧ FrameMatch F e v a b p q (liftMatrix e v v U) := by
  obtain ⟨U, h⟩ := scalar_match ha hb hp hq
  exact ⟨U, h, lift_match F hv h⟩


/-- 从第二组行到第一组行，使用 U 的转置以保持共轭的方向。 -/
theorem between_frames (hu : ColFrame e u) (hv : ColFrame e v)
    {U : Mat} (hm : ScalarMatch a b p q U) :
    let V := liftMatrix e u v Uᵀ
    EquivBy (frameProj v) (frameProj u) V ∧
    F.rk (frameDiag u a - V * frameDiag v b * star V) ≤ ((p + q : ℕ) : ℝ) * F.tr e := by
  intro V
  have hs := assemble_support hu hv (realBlock e Uᵀ)
  refine ⟨⟨?_, ?_, hs.2, hs.1⟩, ?_⟩
  · unfold V
    rw [lift_star hu.proj, transpose_transpose, lift_mul v v hu, hm.2.1, lift_one hv]
  · unfold V
    rw [lift_star hu.proj, transpose_transpose, lift_mul u u hv, hm.1, lift_one hu]
  · unfold V
    rw [← (lift_diagonal hu a).2, ← (lift_diagonal hv b).2, lift_star hu.proj,
      transpose_transpose, lift_mul u v hv, lift_mul u u hv, ← map_sub]
    exact lifted_bound F hu hm

/-- U21 可直接使用的等质量正交行版本。无需假定两组行之间正交。 -/
theorem rows_match (he : Projection e) {r s : Fin N → M}
    (hr : Compression.Library.OrthogonalFamily r) (hs : Compression.Library.OrthogonalFamily s)
    (tr : ∀ i, F.tr (r i) = F.tr e) (ts : ∀ i, F.tr (s i) = F.tr e)
    (ha : Monotone a) (hb : Monotone b) (hp : TailBound a b p) (hq : TailBound b a q) :
    ∃ V : M, EquivBy (∑ i, s i) (∑ i, r i) V ∧
      F.rk ((∑ i, a i • r i) - V * (∑ i, b i • s i) * star V) ≤
        ((p + q : ℕ) : ℝ) * F.tr e := by
  obtain ⟨u, hu, ru⟩ := exists_colFrame F he hr tr
  obtain ⟨v, hv, sv⟩ := exists_colFrame F he hs ts
  obtain ⟨U, hm⟩ := scalar_match ha hb hp hq
  refine ⟨liftMatrix e u v Uᵀ, ?_⟩
  simpa only [frameDiag, rowSum, frameProj, ru, sv] using between_frames F hu hv hm

theorem rows_match_optimal (he : Projection e) {r s : Fin N → M}
    (hr : Compression.Library.OrthogonalFamily r) (hs : Compression.Library.OrthogonalFamily s)
    (tr : ∀ i, F.tr (r i) = F.tr e) (ts : ∀ i, F.tr (s i) = F.tr e)
    (ha : Monotone a) (hb : Monotone b) :
    ∃ V : M, star V * V = ∑ i, s i ∧ V * star V = ∑ i, r i ∧
      F.rk ((∑ i, a i • r i) - V * (∑ i, b i • s i) * star V) ≤
        ((maxTailDiff a b + maxTailDiff b a : ℕ) : ℝ) * F.tr e := by
  obtain ⟨V, hV, h⟩ := rows_match F he hr hs tr ts ha hb
    (maxTailDiff_le.mp le_rfl) (maxTailDiff_le.mp le_rfl)
  exact ⟨V, hV.initial, hV.final, h⟩

/-- U17 汇总。标量匹配可在任意同源列组上实现，任意两组给定行可独立选列。 -/
theorem result :
    (∀ x y : Fin N → ℝ, Monotone x → Monotone y → (∀ i, x i ≤ y i) →
      (∀ (i : Fin N) (h : i.val + 1 < N), y i ≤ x ⟨i.val + 1, h⟩) →
      ∃ (z : Vec) (O : Mat), Oᵀ * O = 1 ∧ O * Oᵀ = 1 ∧
        Oᵀ * (diagonal x + vecMulVec z z) * O = diagonal y) ∧
    (∀ {a b : Fin N → ℝ} {p q : ℕ}, Monotone a → Monotone b →
      TailBound a b p → TailBound b a q →
      ∃ U : Mat, ScalarMatch a b p q U ∧
        ∀ {e : M} {v : Fin N → M}, ColFrame e v →
          FrameMatch F e v a b p q (liftMatrix e v v U)) ∧
    (∀ {e : M} {r s : Fin N → M} {a b : Fin N → ℝ} {p q : ℕ},
      Projection e → Compression.Library.OrthogonalFamily r →
      Compression.Library.OrthogonalFamily s →
      (∀ i, F.tr (r i) = F.tr e) → (∀ i, F.tr (s i) = F.tr e) →
      Monotone a → Monotone b → TailBound a b p → TailBound b a q →
      ∃ V : M, EquivBy (∑ i, s i) (∑ i, r i) V ∧
        F.rk ((∑ i, a i • r i) - V * (∑ i, b i • s i) * star V) ≤
          ((p + q : ℕ) : ℝ) * F.tr e) := by
  refine ⟨rankOne_update, ?_, fun he hr hs tr ts ha hb hp hq =>
    rows_match F he hr hs tr ts ha hb hp hq⟩
  intro a b p q ha hb hp hq
  obtain ⟨U, hm⟩ := scalar_match ha hb hp hq
  exact ⟨U, hm, fun hv => lift_match F hv hm⟩

end
end Compression.Work.U17

