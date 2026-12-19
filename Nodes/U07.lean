import Approved

/-! U07  行坐标与矩阵单位（上册第 16 页）。
矩形坐标的两个列组同源，所有乘法和有限和均在原代数中进行。
只有从给定的等迹正交行选列时才需 P02。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U07
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] {e : M} {m k l : ℕ}
  {w : Fin k → M} {v : Fin l → M}

/-- 即使列数为零，也指定源投影。 -/
structure ColFrame (e : M) (v : Fin l → M) : Prop where
  proj : Projection e
  gram : ∀ i j, star (v i) * v j = if i = j then e else 0
  onSrc : ∀ i, v i * e = v i

/-- 在 C* 代数中由 Gram 等式即可恢复右支撑。 -/
theorem ColFrame.of_gram (he : Projection e)
    (h : ∀ i j, star (v i) * v j = if i = j then e else 0) : ColFrame e v := by
  refine ⟨he, h, fun i => ?_⟩
  have hi : star (v i) * v i = e := by simp only [h, if_true]
  have hz : star (v i) * (v i * e - v i) = 0 := by
    rw [mul_sub, ← mul_assoc, hi, he.sq, sub_self]
  apply sub_eq_zero.mp
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  rw [star_sub, star_mul, sub_mul, mul_assoc, hz, mul_zero, sub_zero]

/-- 列组的终投影之和。 -/
def frameProj (v : Fin l → M) : M := ∑ i, v i * star (v i)

theorem ColFrame.equivBy (hv : ColFrame e v) (i : Fin l) :
    EquivBy e (v i * star (v i)) (v i) := by
  have hi : star (v i) * v i = e := by simp only [hv.gram, if_true]
  exact ⟨hi, rfl, hv.onSrc i, by rw [mul_assoc, hi, hv.onSrc]⟩

theorem ColFrame.matrix_units (hv : ColFrame e v) (i j a b : Fin l) :
    (v i * star (v j)) * (v a * star (v b)) =
      (if j = a then v i * star (v b) else 0) ∧
    star (v i * star (v j)) = v j * star (v i) := by
  constructor
  · rw [← mul_assoc, mul_assoc (v i) (star (v j)), hv.gram]
    split <;> simp only [hv.onSrc, mul_zero, zero_mul]
  · rw [star_mul, star_star]

theorem ColFrame.orthogonal (hv : ColFrame e v) :
    Compression.Library.OrthogonalFamily (fun i => v i * star (v i)) := by
  constructor
  · intro i
    exact ⟨by simpa only [if_true] using (hv.matrix_units i i i i).1,
      (hv.matrix_units i i i i).2⟩
  · intro i j hij
    simpa only [if_neg hij] using (hv.matrix_units i i j j).1

theorem ColFrame.fix (hv : ColFrame e v) (j : Fin l) : frameProj v * v j = v j := by
  rw [frameProj, Finset.sum_mul, Fintype.sum_eq_single j]
  · exact (hv.equivBy j).onDst
  · intro i h
    rw [mul_assoc, hv.gram, if_neg h, mul_zero]

theorem ColFrame.projection (hv : ColFrame e v) : Projection (frameProj v) := by
  constructor
  · change frameProj v * (∑ i, v i * star (v i)) = _
    rw [Finset.mul_sum]
    simp only [← mul_assoc, hv.fix]
    rfl
  · simp only [frameProj, star_sum, star_mul, star_star]

section Trace
variable [WStarAlgebra M] (F : II1 M)

theorem ColFrame.tr_row (hv : ColFrame e v) (i : Fin l) :
    F.tr (v i * star (v i)) = F.tr e :=
  (F.trace_equiv (hv.equivBy i)).symm

theorem ColFrame.tr_frameProj (hv : ColFrame e v) :
    F.tr (frameProj v) = (l : ℝ) * F.tr e := by
  simp [frameProj, map_sum, hv.tr_row F, nsmul_eq_mul]

theorem exists_colFrame (he : Projection e) {q : Fin l → M}
    (hq : Compression.Library.OrthogonalFamily q) (ht : ∀ i, F.tr (q i) = F.tr e) :
    ∃ v : Fin l → M, ColFrame e v ∧ ∀ i, v i * star (v i) = q i := by
  choose v h using fun i => F.equivOfTrace he (hq.proj i) (ht i).symm
  refine ⟨v, ⟨he, ?_, fun i => (h i).onSrc⟩, fun i => (h i).final⟩
  intro i j
  split
  · subst j
    exact (h i).initial
  · rename_i hij
    have hi : star (v i) * q i = star (v i) := by
      simpa only [star_mul, (hq.proj i).sa] using congrArg star (h i).onDst
    rw [← hi, ← (h j).onDst, mul_assoc, ← mul_assoc (q i), hq.sep i j hij,
      zero_mul, mul_zero]

end Trace

/-- 输出列组 w 和输入列组 v 的矩形坐标。 -/
def coords (w : Fin k → M) (v : Fin l → M) (X : M) : Matrix (Fin k) (Fin l) M :=
  Matrix.of fun i j => star (w i) * X * v j

def assemble (w : Fin k → M) (v : Fin l → M) (Z : Matrix (Fin k) (Fin l) M) : M :=
  ∑ i, ∑ j, w i * Z i j * star (v j)

theorem coords_inCorner (hw : ColFrame e w) (hv : ColFrame e v) (X : M)
    (i : Fin k) (j : Fin l) : InCorner e (coords w v X i j) := by
  have hi : e * star (w i) = star (w i) := by
    simpa only [star_mul, hw.proj.sa] using congrArg star (hw.onSrc i)
  unfold coords
  rw [Matrix.of_apply]
  exact ⟨by rw [← mul_assoc, ← mul_assoc, hi], by rw [mul_assoc, hv.onSrc]⟩

theorem assemble_support (hw : ColFrame e w) (hv : ColFrame e v)
    (Z : Matrix (Fin k) (Fin l) M) :
    frameProj w * assemble w v Z = assemble w v Z ∧
    assemble w v Z * frameProj v = assemble w v Z := by
  have hj (j : Fin l) : star (v j) * frameProj v = star (v j) := by
    simpa only [star_mul, hv.projection.sa] using congrArg star (hv.fix j)
  constructor
  · simp only [assemble, Finset.mul_sum, ← mul_assoc, hw.fix]
  · simp only [assemble, Finset.sum_mul, mul_assoc, hj]

theorem assemble_coords (w : Fin k → M) (v : Fin l → M) {X : M}
    (h : frameProj w * X = X ∧ X * frameProj v = X) :
    assemble w v (coords w v X) = X := by
  calc
    _ = frameProj w * X * frameProj v := by
      simp only [assemble, coords, Matrix.of_apply, frameProj, Finset.sum_mul,
        Finset.mul_sum, mul_assoc]
      exact Finset.sum_comm
    _ = X := by rw [h.1, h.2]

variable {Z : Matrix (Fin k) (Fin l) M}

private theorem star_mul_assemble (hw : ColFrame e w) (hZ : ∀ i j, InCorner e (Z i j))
    (i : Fin k) : star (w i) * assemble w v Z = ∑ j, Z i j * star (v j) := by
  rw [assemble, Finset.mul_sum, Fintype.sum_eq_single i]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← mul_assoc, ← mul_assoc, (hw.equivBy i).initial, (hZ i j).1]
  · intro a ha
    simp only [Finset.mul_sum, ← mul_assoc, hw.gram, if_neg (Ne.symm ha),
      zero_mul, Finset.sum_const_zero]

theorem coords_assemble (hw : ColFrame e w) (hv : ColFrame e v)
    (hZ : ∀ i j, InCorner e (Z i j)) : coords w v (assemble w v Z) = Z := by
  apply Matrix.ext
  intro i j
  rw [coords, Matrix.of_apply, star_mul_assemble hw hZ, Finset.sum_mul,
    Fintype.sum_eq_single j]
  · rw [mul_assoc, (hv.equivBy j).initial, (hZ i j).2]
  · intro a ha
    rw [mul_assoc, hv.gram, if_neg ha, mul_zero]

/-- 只需中间列组正交，且右矩阵在源角内。取 u = w = v 即为方阵乘法。 -/
theorem assemble_mul (u : Fin m → M) (v : Fin l → M) (hw : ColFrame e w)
    (A : Matrix (Fin m) (Fin k) M) {B : Matrix (Fin k) (Fin l) M}
    (hB : ∀ i j, InCorner e (B i j)) :
    assemble u w A * assemble w v B = assemble u v (A * B) := by
  rw [assemble, Finset.sum_mul]
  conv_rhs => unfold assemble
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  simp only [mul_assoc, star_mul_assemble hw hB, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]

/-- 一般矩形乘积必须插入中间投影。 -/
theorem coords_mul (u : Fin m → M) (w : Fin k → M) (v : Fin l → M) (X Y : M) :
    coords u v (X * frameProj w * Y) = coords u w X * coords w v Y := by
  apply Matrix.ext
  intro i j
  simp only [coords, Matrix.of_apply, Matrix.mul_apply, frameProj, Finset.mul_sum,
    Finset.sum_mul, mul_assoc]

theorem star_assemble (w : Fin k → M) (v : Fin l → M) (Z : Matrix (Fin k) (Fin l) M) :
    star (assemble w v Z) = assemble v w Z.conjTranspose := by
  simp only [assemble, star_sum, star_mul, star_star, Matrix.conjTranspose_apply, mul_assoc]
  exact Finset.sum_comm

theorem coords_star (w : Fin k → M) (v : Fin l → M) (X : M) :
    coords v w (star X) = (coords w v X).conjTranspose := by
  apply Matrix.ext
  intro i j
  simp only [coords, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul, star_star, mul_assoc]

theorem assemble_diagonal (hv : ColFrame e v) :
    assemble v v (Matrix.diagonal (fun _ => e)) = frameProj v := by
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, hv.onSrc]
  · intro j h
    rw [Matrix.diagonal_apply_ne _ (Ne.symm h), mul_zero, zero_mul]

theorem coords_frameProj (hv : ColFrame e v) :
    coords v v (frameProj v) = Matrix.diagonal (fun _ => e) := by
  apply Matrix.ext
  intro i j
  rw [coords, Matrix.of_apply, mul_assoc, hv.fix, hv.gram, Matrix.diagonal_apply]

theorem coords_sq_sub (v : Fin l → M) (X : M) :
    coords v v (X * X) - coords v v X * coords v v X =
      coords v v (X * (1 - frameProj v) * X) := by
  rw [← coords_mul, mul_sub, mul_one, sub_mul]
  apply Matrix.ext
  intro i j
  simp only [Matrix.sub_apply, coords, Matrix.of_apply, mul_sub, sub_mul]

/-! ### 右系数列组合 -/

theorem column_star_mul (hv : ColFrame e v) {a : Fin l → M}
    (ha : ∀ j, InCorner e (a j)) :
    star (∑ j, v j * a j) * (∑ j, v j * a j) = ∑ j, star (a j) * a j := by
  rw [star_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [star_mul, Finset.mul_sum, Fintype.sum_eq_single i]
  · rw [mul_assoc, ← mul_assoc (star (v i)), (hv.equivBy i).initial, (ha i).1]
  · intro j h
    rw [mul_assoc, ← mul_assoc (star (v i)), hv.gram, if_neg (Ne.symm h), zero_mul, mul_zero]

theorem column_compression (v a : Fin l → M) (X : M) :
    star (∑ j, v j * a j) * X * (∑ j, v j * a j) =
      ∑ i, ∑ j, star (a i) * (star (v i) * X * v j) * a j := by
  rw [star_sum, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, star_mul, mul_assoc]

theorem norm_column (hv : ColFrame e v) {a : Fin l → M} (ha : ∀ j, InCorner e (a j)) :
    ‖∑ j, v j * a j‖ = Real.sqrt ‖∑ j, star (a j) * a j‖ := by
  rw [← column_star_mul hv ha, CStarRing.norm_star_mul_self, ← sq, Real.sqrt_sq (norm_nonneg _)]

private theorem norm_output (hw : ColFrame e w) {w' : Fin k → M} (hw' : ColFrame e w')
    (v : Fin l → M) (hZ : ∀ i j, InCorner e (Z i j)) :
    ‖assemble w v Z‖ = ‖assemble w' v Z‖ := by
  have h : star (assemble w v Z) * assemble w v Z =
      star (assemble w' v Z) * assemble w' v Z := by
    rw [star_assemble, star_assemble, assemble_mul v v hw _ hZ, assemble_mul v v hw' _ hZ]
  have hs := congrArg norm h
  rw [CStarRing.norm_star_mul_self, CStarRing.norm_star_mul_self, ← sq, ← sq] at hs
  simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hs

/-- 任意两对同源列组实现同一矩形矩阵时，算子范数相等。 -/
theorem norm_assemble (hw : ColFrame e w) (hv : ColFrame e v)
    {w' : Fin k → M} {v' : Fin l → M} (hw' : ColFrame e w') (hv' : ColFrame e v')
    (hZ : ∀ i j, InCorner e (Z i j)) :
    ‖assemble w v Z‖ = ‖assemble w' v' Z‖ := by
  have ht (i : Fin l) (j : Fin k) : InCorner e (Z.conjTranspose i j) := by
    rw [Matrix.conjTranspose_apply]
    exact ⟨by simpa only [star_mul, hw.proj.sa] using congrArg star (hZ j i).2,
      by simpa only [star_mul, hw.proj.sa] using congrArg star (hZ j i).1⟩
  rw [norm_output hw hw' v hZ, ← norm_star (assemble w' v Z),
    ← norm_star (assemble w' v' Z), star_assemble, star_assemble]
  exact norm_output hv hv' w' ht

/-- 单列矩形的精确算子范数，右侧只涉及系数。 -/
theorem norm_assemble_column (hw : ColFrame e w) {s : Fin 1 → M} (hs : ColFrame e s)
    {A : Matrix (Fin k) (Fin 1) M} (hA : ∀ i j, InCorner e (A i j)) :
    ‖assemble w s A‖ = Real.sqrt ‖∑ i, star (A i 0) * A i 0‖ := by
  let z := ∑ i, w i * A i 0
  have hz : z * e = z := by
    unfold z
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, (hA i 0).2]
  have eq : assemble w s A = z * star (s 0) := by
    simp only [assemble, Fin.sum_univ_one, z, Finset.sum_mul]
  have h : assemble w s A * star (assemble w s A) = z * star z := by
    rw [eq, star_mul, star_star, ← mul_assoc, mul_assoc z (star (s 0)),
      (hs.equivBy 0).initial, hz]
  have hn := congrArg norm h
  rw [CStarRing.norm_self_mul_star, CStarRing.norm_self_mul_star, ← sq, ← sq] at hn
  calc
    _ = ‖z‖ := by simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt hn
    _ = _ := norm_column hw (a := fun i => A i 0) (fun i => hA i 0)

/-! ### 复迹、实迹、角迹和二范数 -/

variable [WStarAlgebra M] (F : II1 M) {D : Matrix (Fin l) (Fin l) M}

theorem tau_assemble (hv : ColFrame e v) (hD : ∀ i j, InCorner e (D i j)) :
    F.tau (assemble v v D) = ∑ i, F.tau (D i i) := by
  simp only [assemble, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i]
  · rw [F.cyclic, ← mul_assoc, (hv.equivBy i).initial, (hD i i).1]
  · intro j h
    rw [F.cyclic, ← mul_assoc, hv.gram, if_neg h, zero_mul, map_zero]

theorem tr_assemble (hv : ColFrame e v) (hD : ∀ i j, InCorner e (D i j)) :
    F.tr (assemble v v D) = ∑ i, F.tr (D i i) := by
  simp only [F.tr_eq_re, tau_assemble F hv hD, Complex.re_sum]

/-- 线性等式对所有 p 成立。在非零投影 p 的角内解释为归一迹。 -/
theorem cornerTr_assemble (p : M) (hv : ColFrame e v) (hD : ∀ i j, InCorner e (D i j)) :
    F.cornerTr p (assemble v v D) = ∑ i, F.cornerTr p (D i i) := by
  simp only [F.cornerTr_apply, tr_assemble F hv hD, Finset.sum_div]

/-- 行质量为 F.cornerTr p e。用普通对角和，不除以行数。 -/
theorem cornerTr_assemble_scaled (p : M) (hv : ColFrame e v) (hne : e ≠ 0)
    (hD : ∀ i j, InCorner e (D i j)) :
    F.cornerTr p (assemble v v D) = F.cornerTr p e * ∑ i, F.cornerTr e (D i i) := by
  rw [cornerTr_assemble F p hv hD, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [F.cornerTr_apply]
  rw [div_mul_eq_mul_div, mul_div_cancel₀ _ (F.proj_pos hv.proj hne).ne']

theorem n2sq_assemble (hw : ColFrame e w) (hv : ColFrame e v)
    (hZ : ∀ i j, InCorner e (Z i j)) :
    F.n2sq (assemble w v Z) = ∑ i, ∑ j, F.n2sq (Z i j) := by
  have h (i j : Fin l) : InCorner e ((Z.conjTranspose * Z) i j) := by
    rw [Matrix.mul_apply]
    constructor
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      have he : e * star (Z a i) = star (Z a i) := by
        simpa only [star_mul, hw.proj.sa] using congrArg star (hZ a i).2
      rw [Matrix.conjTranspose_apply, ← mul_assoc, he]
    · rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro a _
      rw [mul_assoc, (hZ a j).2]
  rw [II1.n2sq, star_assemble, assemble_mul v v hw _ hZ, tr_assemble F hv h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, II1.n2sq]
  exact Finset.sum_comm

/-- U07。由给定行选出同源列组。矩形部分取 w = v 就给出方阵情形。
其余引理可直接用于任意给定的列组，无须重新选列。 -/
theorem result (he : Projection e) {q : Fin l → M}
    (hq : Compression.Library.OrthogonalFamily q) (ht : ∀ i, F.tr (q i) = F.tr e) :
    ∃ v : Fin l → M, ColFrame e v ∧ (∀ i, v i * star (v i) = q i) ∧
      (∀ i, EquivBy e (q i) (v i)) ∧
      Projection (frameProj v) ∧ F.tr (frameProj v) = (l : ℝ) * F.tr e ∧
      assemble v v (Matrix.diagonal (fun _ => e)) = frameProj v ∧
      coords v v (frameProj v) = Matrix.diagonal (fun _ => e) ∧
      (∀ X Y, coords v v (X * frameProj v * Y) = coords v v X * coords v v Y) ∧
      (∀ X, coords v v (X * X) - coords v v X * coords v v X =
        coords v v (X * (1 - frameProj v) * X)) ∧
      (∀ D : Matrix (Fin l) (Fin l) M, (∀ i j, InCorner e (D i j)) →
        F.tau (assemble v v D) = ∑ i, F.tau (D i i) ∧
        F.tr (assemble v v D) = ∑ i, F.tr (D i i) ∧
        ∀ p, F.cornerTr p (assemble v v D) = ∑ i, F.cornerTr p (D i i)) ∧
      (∀ a : Fin l → M, (∀ j, InCorner e (a j)) →
        let z := ∑ j, v j * a j
        star z * z = ∑ j, star (a j) * a j ∧
        ∀ X, star z * X * z = ∑ i, ∑ j, star (a i) * (star (v i) * X * v j) * a j) ∧
      (∀ (k : ℕ) (w : Fin k → M), ColFrame e w →
        (∀ X, frameProj w * X = X ∧ X * frameProj v = X → assemble w v (coords w v X) = X) ∧
        (∀ X, coords v w (star X) = (coords w v X).conjTranspose) ∧
        (∀ Z : Matrix (Fin k) (Fin l) M, star (assemble w v Z) = assemble v w Z.conjTranspose) ∧
        ∀ Z : Matrix (Fin k) (Fin l) M, (∀ i j, InCorner e (Z i j)) →
          coords w v (assemble w v Z) = Z ∧
          F.n2sq (assemble w v Z) = ∑ i, ∑ j, F.n2sq (Z i j) ∧
          ∀ (m : ℕ) (u : Fin m → M) (A : Matrix (Fin m) (Fin k) M),
            assemble u w A * assemble w v Z = assemble u v (A * Z)) := by
  obtain ⟨v, hv, hqv⟩ := exists_colFrame F he hq ht
  refine ⟨v, hv, hqv, fun i => ?_, hv.projection, hv.tr_frameProj F,
    assemble_diagonal hv, coords_frameProj hv, coords_mul v v v, coords_sq_sub v,
    fun _ hD => ⟨tau_assemble F hv hD, tr_assemble F hv hD, fun p => cornerTr_assemble F p hv hD⟩,
    fun a ha => ⟨column_star_mul hv ha, column_compression v a⟩, ?_⟩
  · rw [← hqv i]
    exact hv.equivBy i
  · intro k w hw
    exact ⟨fun _ => assemble_coords w v, coords_star w v, star_assemble w v,
      fun _ hZ => ⟨coords_assemble hw hv hZ, n2sq_assemble F hw hv hZ,
        fun _ u A => assemble_mul u v hw A hZ⟩⟩

end
end Compression.Work.U07
