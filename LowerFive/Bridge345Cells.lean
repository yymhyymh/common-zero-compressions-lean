import LowerFive.Bridge345Finite
import LowerFive.S3_SquareCut
import LowerFive.TensorMatrix

/-! On the kernel of the sum of squared differences the spectral projections
agree on the two tensor legs. Only joint point atoms enter the finite list of
relations. All other cells are used solely for their small box estimates. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Bridge345
open Ch07_11 StarPoly
open scoped Classical
universe u
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N}

open MulOpposite
variable {x : M} {z : T.A}

/-- A point spectral projection is the whole kernel of the scalar shift. -/
theorem Gen.point (hg : Gen W P x) (hs : star x=x) (t : ℝ) :
    Gen W P (F.spectral x {t}) := by
  let a := x-t • (1:M)
  let p := F.spectral x {t}
  have hp : Projection p := F.spectral_proj hs (measurableSet_singleton t)
  have h : a*p=0 := by
    unfold a p
    rw [sub_mul,spectral_eigen F hs,smul_mul_assoc,one_mul,sub_self]
  have h₁ : (1-F.rs a)*p=p := by rw [sub_mul,one_mul,cancelRS F h,sub_zero]
  have h₂ : p*(1-F.rs a)=1-F.rs a := by
    apply spectral_fix F hs
    have hu : a*(1-F.rs a)=0 := by rw [mul_sub,mul_one,(F.rs_spec a).fix,sub_self]
    rwa [show a = x-t • (1:M) from rfl,sub_mul,smul_mul_assoc,one_mul,sub_eq_zero] at hu
  have he : p=1-F.rs a := by
    have hh := congrArg star h₁
    rw [star_mul,hp.sa,(complP (F.rs_spec a).proj).sa,h₂] at hh
    exact hh.symm
  change Gen W P p
  rw [he]
  exact (hg.sub (Gen.one.scale t)).compl_rs

theorem windows (hg : Gen W P x) (hs : star x=x) (hz : S5.Tied T x z)
    {δ : ℝ} (hd : 0 < δ) :
    ∃ n : ℕ, ∃ p : Fin n → M, Partition 1 p ∧
      (∀ y, x*y=y*x → ∀ i, p i*y=y*p i) ∧
      (∀ i, S5.Tied T (p i) z) ∧
      ∀ i, ((∃ t : ℝ, x*p i=t • p i) ∧ Gen W P (p i)) ∨ F.tr (p i) ≤ δ := by
  letI := F.borel.prob hs
  obtain ⟨n,s,hm,hdis,hcov,hf⟩ := small_cells (F.borel.μ x) (F.borel.μ x)
    _ (isCompact_Icc (a := -‖x‖) (b := ‖x‖)) hd
  refine ⟨n,fun i => F.spectral x (s i),
    spectral_partition F hs hm hdis (fun _ h => hcov (abs_le.mp h)),
    fun _ h i => F.fc_commute hs h (chi_ok _ (hm i)),?_,?_⟩
  · intro i
    apply T.spectral_intertwine hs (hm i)
    rw [TensorOpData.difference,sub_mul,sub_eq_zero]
    exact hz.symm
  · intro i
    dsimp only
    rcases hf i with ⟨t,ht⟩|h
    · by_cases h : t ∈ s i
      · have he : s i={t} := Set.Subset.antisymm ht (Set.singleton_subset_iff.mpr h)
        rw [he]
        exact .inl ⟨⟨t,spectral_eigen F hs t⟩,hg.point hs t⟩
      · have he : s i=∅ := by
          apply Set.Subset.antisymm _ (Set.empty_subset _)
          exact fun u hu => (h ((Set.mem_singleton_iff.mp (ht hu)) ▸ hu)).elim
        right
        rw [he,F.spectral_mass hs MeasurableSet.empty]
        simpa using hd.le
    · exact .inr ((F.spectral_mass hs (hm i)).le.trans h.1)

theorem spectral_cells (T : TensorOpData F) (A : Finset M) (z : T.A)
    (hg : ∀ x ∈ A, Gen W P x) (hz : ∀ x ∈ A, S5.Tied T (x*x) z)
    (sa : ∀ x ∈ A, star x=x) (rel : ∀ x ∈ A, ∀ y ∈ A, x*y=y*x ∨ x*y= -(y*x))
    {δ : ℝ} (hd : 0<δ) (S : Finset M) (sub : S ⊆ A) :
    ∃ n : ℕ, ∃ p : Fin n → M, Partition 1 p ∧ (∀ i, ∀ y ∈ A,p i*y=y*p i) ∧
      (∀ i, S5.Tied T (p i) z) ∧
      ∀ i, (ScalarSquares S (p i) ∧ Gen W P (p i)) ∨ F.tr (p i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,fun _ => 1,⟨fun _ => oneP,fun i j h => (h (Subsingleton.elim i j)).elim,by simp⟩,by simp,
      fun _ => by simp [S5.Tied,S5.right],fun _ => .inl ⟨by simp [ScalarSquares],.one⟩⟩
  | @insert x s h ih =>
    have ax := sub (Finset.mem_insert_self _ _)
    obtain ⟨n,p,hp,cp,zp,sp⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) sub)
    obtain ⟨m,q,hq,cq,zq,sq⟩ := windows (hg x ax |>.mul (hg x ax))
      (show star (x*x)=x*x by rw [star_mul,sa x ax]) (hz x ax) hd
    have qc (j) (y : M) (hy : y ∈ A) : q j*y=y*q j :=
      cq y (right_square (rel x ax y hy)) j
    have pq (i j) : q j*p i=p i*q j := cq (p i) (by
      rw [mul_assoc,← cp i x ax,← mul_assoc,← cp i x ax,mul_assoc]) j
    let f := (Fintype.equivFin (Fin n × Fin m)).symm
    let r (a : Fin n × Fin m) := p a.1 * q a.2
    have ps (i j) : Projection (p i*q j) := by
      constructor
      · rw [mul_assoc,← mul_assoc (q j),pq,mul_assoc (p i) (q j),(hq.proj j).sq,
          ← mul_assoc,(hp.proj i).sq]
      · rw [star_mul,(hp.proj i).sa,(hq.proj j).sa,pq]
    refine ⟨_,fun a => r (f a),⟨fun _ => ps _ _,?_,?_⟩,?_,
      fun _ => S5.tied_mul (zp _) (zq _),?_⟩
    · intro a b ab
      have neq : f a ≠ f b := fun h => ab (f.injective h)
      unfold r
      rw [mul_assoc,← mul_assoc (q _),pq,← mul_assoc,← mul_assoc]
      by_cases e : (f a).1=(f b).1
      · have e' : (f a).2≠(f b).2 := fun he => neq (Prod.ext e he)
        rw [mul_assoc _ (q _) (q _),hq.sep _ _ e',mul_zero]
      · rw [hp.sep _ _ e,zero_mul,zero_mul]
    · rw [Equiv.sum_comp f r,Fintype.sum_prod_type]
      simp only [r,← Finset.mul_sum,hq.tot,mul_one,hp.tot]
    · intro a y hy
      unfold r
      rw [mul_assoc,qc _ y hy,← mul_assoc,cp _ y hy,mul_assoc]
    · intro a
      dsimp only
      generalize f a = v
      obtain ⟨i,j⟩ := v
      change (ScalarSquares (insert x s) (p i*q j) ∧ Gen W P (p i*q j)) ∨ F.tr (p i*q j) ≤ δ
      rcases sp i with ⟨s1,g1⟩|s1
      · rcases sq j with ⟨s2,g2⟩|s2
        · refine .inl ⟨?_,g1.mul g2⟩
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl|hy
          · obtain ⟨t,ht⟩ := s2
            exact ⟨t,by rw [← pq,← mul_assoc,ht,smul_mul_assoc]⟩
          · obtain ⟨t,ht⟩ := s1 _ hy
            exact ⟨t,by rw [← mul_assoc,ht,smul_mul_assoc]⟩
        · exact .inr ((F.piece_trace (subOfFix (ps i j) (hq.proj j)
            (by rw [← mul_assoc,pq,mul_assoc,(hq.proj j).sq])) (hq.proj j)).trans s2)
      · exact .inr ((F.piece_trace (subOfFix (ps i j) (hp.proj i)
          (by rw [← mul_assoc,(hp.proj i).sq])) (hp.proj i)).trans s1)

/-- Faithfulness detects every summand in a finite sum of squares. -/
theorem gram_zero {ι : Type*} (F : II1 M) (s : Finset ι) (f : ι → M) {y : M}
    (h : (∑ i ∈ s, star (f i)*f i)*y=0) : ∀ i ∈ s, f i*y=0 := by
  have eq : ∑ i ∈ s, F.tr (star (f i*y)*(f i*y)) = 0 := by
    have hh := congrArg (fun w => F.tr (star y * w)) h
    simpa only [Finset.sum_mul,Finset.mul_sum,map_sum,star_mul,mul_assoc,mul_zero,map_zero]
      using hh
  intro i hi
  exact F.faithful _ ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => F.positive _)).mp eq i hi)

theorem tied_lap {S : Finset M} (sa : ∀ x ∈ S, star x=x)
    (hz : lap T S*z=0) : ∀ x ∈ S, S5.Tied T (x*x) z := by
  have hs (x) (hx : x ∈ S) : star (gap T x)=gap T x := by
    rw [gap,star_sub,← map_star,← op_star,← map_star,star_mul,sa _ hx]
  have h : (∑ x ∈ S, star (gap T x)*gap T x)*z=0 := by
    rw [Finset.sum_congr (rfl : S = S)
      (fun x hx => congrArg (· * gap T x) (hs x hx))]
    exact hz
  intro x hx
  have t := gram_zero T.FA S (gap T) h x hx
  rw [gap,sub_mul,sub_eq_zero] at t
  exact t.symm

theorem boxes_on_lap (B : MatrixFactorData T.FA N hn) {n : ℕ} {p : Fin n → M}
    (hp : Partition 1 p) (hz : ∀ i, S5.Tied T (p i) z) (X : B.MN) :
    ∑ i, box B (p i) (p i)*(B.ι z * X) = B.ι z * X := by
  have h (i) : Rop B (p i)*B.ι z=L B (p i)*B.ι z := by
    rw [Rop,L,← map_mul,← map_mul]
    exact congrArg B.ι (hz i).symm
  have hh (i) : box B (p i) (p i)*(B.ι z * X) = L B (p i)*(B.ι z * X) := by
    rw [box,mul_assoc,← mul_assoc (Rop _ _),h,mul_assoc,← mul_assoc,← l_mul,(hp.proj i).sq]
  simp_rw [hh]
  rw [← Finset.sum_mul]
  simp only [L,← map_sum,hp.tot,map_one,one_mul]

end Compression.LowerFive.Bridge345
