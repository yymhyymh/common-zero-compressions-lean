import LowerFive.Semicircle

/-! The bounded part of a closed tracial span is closed under spectral cuts.
The proof uses one-variable iteration and the pi-system of open rays. -/
noncomputable section
namespace Compression.LowerFive
open Library Semicircle Diagonal Filter Topology MeasureTheory
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M}
   {S : Set M} {H : M}

theorem cl_iff_inL2Closure (F : II1 M) (C : StarSubalgebra ℂ M) (x : M) :
    Cl F (C : Set M) x ↔ InL2Closure F (C : Set M) x := by
  have he : (Submodule.span ℂ (ι F '' (C : Set M)) : Set (L2 F)) = ι F '' (C : Set M) := by
    ext z
    constructor
    · intro h
      refine Submodule.span_induction (p := fun y _ => y ∈ ι F '' (C : Set M)) ?_
        ⟨0,C.zero_mem,map_zero _⟩ ?_ ?_ h
      · exact fun x hx => hx
      · rintro _ _ _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
        exact ⟨a+b,C.add_mem ha hb,map_add _ _ _⟩
      · rintro c _ _ ⟨a,ha,rfl⟩
        exact ⟨c • a,C.smul_mem ha c,map_smul _ _ _⟩
    exact fun h => Submodule.subset_span h
  change ι F x ∈ closure (Submodule.span ℂ (ι F '' (C : Set M)) : Set (L2 F)) ↔ _
  rw [he,Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := h ε hε
    rw [dist_eq_norm,← map_sub,norm_ι] at hd
    exact ⟨y,hy,hd⟩
  · intro h ε hε
    obtain ⟨y,hy,hd⟩ := h ε hε
    exact ⟨ι F y,⟨y,hy,rfl⟩,by rwa [dist_eq_norm,← map_sub,norm_ι]⟩

def MultiplicativeSet (S : Set M) : Prop :=
  (1:M) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x*y ∈ S

theorem cl_mul (hs : MultiplicativeSet S) {x y : M} (hx : Cl F S x) (hy : Cl F S y) :
    Cl F S (x*y) := hx.mul hy (fun a ha b hb => member (hs.2 a ha b hb))

theorem cl_idem {x : M} (hx : Cl F {z | Cl F S z} x) : Cl F S x :=
  hx.bind (fun _ h => h)

namespace SpectralClosure
def Good (F : II1 M) (S : Set M) (H : M) (f : ℝ → ℂ) :=
  ValidBorel H f ∧ Cl F S (F.borel.val H f)

variable {f g : ℝ → ℂ} (hs : MultiplicativeSet S) (hH : star H = H)

theorem Good.add (hH : star H = H) (hf : Good F S H f) (hg : Good F S H g) :
    Good F S H (fun t => f t + g t) :=
  ⟨va hf.1 hg.1, by rw [F.borel.sum hH hf.1 hg.1]; exact hf.2.add hg.2⟩

theorem Good.mul (hs : MultiplicativeSet S) (hH : star H = H)
    (hf : Good F S H f) (hg : Good F S H g) : Good F S H (fun t => f t * g t) :=
  ⟨vm hf.1 hg.1, by rw [F.borel.prod hH hf.1 hg.1]; exact cl_mul hs hf.2 hg.2⟩

include hs hH in
theorem constant (c : ℂ) : Good F S H (fun _ => c) := by
  refine ⟨vc H _,?_⟩
  rw [F.borel.scalar hH]
  exact (member hs.1).smul c

include hH in
theorem limit {I : Set ℝ} (hi : MeasurableSet I) (p : ℕ → ℝ → ℂ)
    (hp : ∀ n, Good F S H (p n))
    (hb : ∀ n t, |t| ≤ ‖H‖ → ‖p n t‖ ≤ 1)
    (ht : ∀ t, |t| ≤ ‖H‖ → Tendsto (fun n => p n t) atTop (𝓝 (chi I t))) :
    Good F S H (chi I) := by
  letI := F.borel.prob hH
  let z := fun n => F.borel.val H (p n)
  let d := fun n s => p n s + -1 * chi I s
  let k := fun n s => star (d n s) * d n s
  have hv := vi H hi
  have e (n : ℕ) : Integrable (k n) (F.borel.μ H) ∧
      F.tau (star (z n - F.spectral H I) * (z n - F.spectral H I)) =
        ∫ s, k n s ∂(F.borel.μ H) := by
    have hd : ValidBorel H (d n) := va (hp n).1 (vm (vc H (-1)) hv)
    have hed : F.borel.val H (d n) = z n - F.spectral H I := by
      unfold d
      rw [F.borel.sum hH (hp n).1 (vm (vc H (-1)) hv),
        F.borel.prod hH (vc H (-1)) hv,F.borel.scalar hH,smul_mul_assoc,
        one_mul,neg_one_smul,sub_eq_add_neg]
      rfl
    have hh := F.borel.trace hH (vm (vs hd) hd)
    rw [F.borel.prod hH (vs hd) hd,F.borel.adj hH hd,hed] at hh
    exact hh
  have hb' (n : ℕ) : ∀ᵐ t ∂(F.borel.μ H), ‖k n t‖ ≤ 4 := by
    filter_upwards [supported (F := F) hH] with t h
    have h' : ‖d n t‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      have hc : ‖chi I t‖ ≤ 1 := by unfold chi; split <;> simp
      rw [norm_mul,norm_neg,norm_one,one_mul]
      linarith [hb n t h]
    dsimp only [k]
    rw [norm_mul,norm_star]
    nlinarith [norm_nonneg (d n t)]
  have ht' : ∀ᵐ t ∂(F.borel.μ H), Tendsto (fun n => k n t) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [supported (F := F) hH] with t h
    have hd : Tendsto (fun n => d n t) atTop (𝓝 0) := by
      simpa [d] using (ht t h).add_const (-1 * chi I t)
    simpa only [star_zero,zero_mul] using hd.star.mul hd
  have hu := tendsto_integral_of_dominated_convergence (μ := F.borel.μ H)
    (F := k) (f := fun _ => 0) (fun _ => 4)
    (fun n => (e n).1.aestronglyMeasurable) (integrable_const _) hb' ht'
  rw [integral_zero] at hu
  have hh : Tendsto (fun n => ι F (z n)) atTop (𝓝 (ι F (F.spectral H I))) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [← map_sub,norm_ι,II1.n2,II1.n2sq,II1.tr_eq_re,(e _).2]
    simpa only [Function.comp_def,Complex.zero_re,Real.sqrt_zero] using
      (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp hu
  exact ⟨hv,(Submodule.isClosed_topologicalClosure _).mem_of_tendsto hh
    (Eventually.of_forall fun n => (hp n).2)⟩

include hs hH in
theorem ray (hm : Cl F S H) (r : ℝ) : Good F S H (chi (Set.Ioi r)) := by
  let c := (‖H‖ + |r| + 1)⁻¹
  have hc : 0 < c := by unfold c; positivity
  let q := fun n t => (iter n (c*(t-r)) : ℂ)
  have hq (n : ℕ) : Good F S H (q n) := by
    induction n with
    | zero =>
      have hx : Good F S H (fun t => (t:ℂ)) :=
        ⟨vx H, by rw [F.borel.coord hH]; exact hm⟩
      simpa only [q,iter,Complex.ofReal_mul,Complex.ofReal_add,Complex.ofReal_neg,sub_eq_add_neg] using
        (constant (F := F) hs hH (c:ℂ)).mul hs hH (hx.add hH (constant hs hH (-(r:ℂ))))
    | succ n ih =>
      simpa only [q,iter,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat] using
        ih.add hH (((constant hs hH (1/2)).mul hs hH ih).mul hs hH
          ((constant hs hH 1).add hH ((constant hs hH (-1)).mul hs hH (ih.mul hs hH ih))))
  let p := fun n t => (1/2:ℂ) * (q n t * q n t + q n t)
  have hb {t} (h : |t| ≤ ‖H‖) : |c * (t-r)| ≤ 1 := by
    rw [abs_mul,abs_of_pos hc]
    unfold c
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith [abs_sub t r]
  apply limit hH measurableSet_Ioi p
  · exact fun n => (constant hs hH (1/2)).mul hs hH
      (((hq n).mul hs hH (hq n)).add hH (hq n))
  · intro n t ht
    have hk : ‖q n t‖ ≤ 1 := by
      rw [show q n t = (iter n (c*(t-r)) : ℂ) from rfl,Complex.norm_real,Real.norm_eq_abs]
      exact iter_bound (hb ht) n
    unfold p
    rw [norm_mul,norm_div,norm_one]
    norm_num
    have h := norm_add_le (q n t*q n t) (q n t)
    rw [norm_mul] at h
    nlinarith [norm_nonneg (q n t),mul_le_one₀ hk (norm_nonneg _) hk]
  · intro t ht
    rcases lt_trichotomy t r with h|h|h
    · have hx : 0 < -(c*(t-r)) := neg_pos.mpr (mul_neg_of_pos_of_neg hc (sub_neg.mpr h))
      have hl := (iter_limit hx (by linarith [(abs_le.mp (hb ht)).1])).neg
      have hq' : Tendsto (fun n => q n t) atTop (𝓝 (-1)) := by
        simpa [q,iter_neg,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hl
      simpa [p,chi,not_lt.mpr h.le] using (((hq'.mul hq').add hq').const_mul (1/2:ℂ))
    · subst t
      have he (n : ℕ) : iter n 0 = 0 := by induction n <;> simp [iter, *]
      simp [p,q,he,chi,tendsto_const_nhds]
    · have hl := iter_limit (mul_pos hc (sub_pos.mpr h)) (abs_le.mp (hb ht)).2
      have hq' : Tendsto (fun n => q n t) atTop (𝓝 1) := by
        simpa [q,Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hl
      have he := ((hq'.mul hq').add hq').const_mul (1/2:ℂ)
      norm_num [p,chi,h] at he ⊢
      exact he

include hs hH in
theorem good_empty : Good F S H (chi ∅) := by
  have e : chi ∅ = fun _ => 0 := by funext t; simp [chi]
  rw [e]; exact constant hs hH _

include hs hH in
theorem good_union {I J : Set ℝ} (hi : Good F S H (chi I)) (hj : Good F S H (chi J)) :
    Good F S H (chi (I ∪ J)) := by
  have e : chi (I ∪ J) = fun s => chi I s + chi J s + (-1:ℂ)*(chi I s * chi J s) := by
    funext s
    by_cases a : s ∈ I <;> by_cases b : s ∈ J <;> simp [chi,a,b]
  rw [e]
  exact (hi.add hH hj).add hH ((constant hs hH (-1)).mul hs hH (hi.mul hs hH hj))

include hs hH in
theorem spectral_cl (hm : Cl F S H) {I : Set ℝ} (hi : MeasurableSet I) :
    Cl F S (F.spectral H I) := by
  suffices Good F S H (chi I) from this.2
  refine MeasurableSpace.induction_on_inter (C := fun s _ => Good F S H (chi s))
    (borel_eq_generateFrom_Ioi ℝ) isPiSystem_Ioi (good_empty hs hH) ?_ ?_ ?_ I hi
  · rintro _ ⟨r,rfl⟩
    exact ray hs hH hm r
  · intro t _ ht
    have e : chi tᶜ = fun s => 1 + (-1:ℂ)*chi t s := by
      funext s
      by_cases h : s ∈ t <;> simp [chi,h]
    rw [e]
    exact (constant hs hH 1).add hH ((constant hs hH (-1)).mul hs hH ht)
  · intro f _ hf hg
    let u := fun n => ⋃ i ∈ Finset.range n, f i
    have hu (n : ℕ) : Good F S H (chi (u n)) := by
      induction n with
      | zero => simpa [u] using (good_empty (F := F) hs hH)
      | succ n ih =>
        have e : u (n+1) = f n ∪ u n := by
          ext t
          simp only [u,Finset.range_succ,Set.mem_iUnion,Finset.mem_insert,Set.mem_union]
          aesop
        rw [e]
        exact good_union hs hH (hg n) ih
    refine limit hH (MeasurableSet.iUnion hf) (fun n => chi (u n)) hu ?_ ?_
    · intro n t _
      dsimp only [chi]; split <;> simp
    · intro t _
      apply tendsto_const_nhds.congr'
      by_cases h : t ∈ ⋃ i, f i
      · obtain ⟨i,hi⟩ := Set.mem_iUnion.mp h
        filter_upwards [eventually_gt_atTop i] with n hn
        have ht : t ∈ u n := Set.mem_iUnion.mpr
          ⟨i, Set.mem_iUnion.mpr ⟨Finset.mem_range.mpr hn,hi⟩⟩
        simp [chi,h,ht]
      · exact Eventually.of_forall fun n => by
          have ht : t ∉ u n := by
            intro he
            obtain ⟨i,h'⟩ := Set.mem_iUnion.mp he
            obtain ⟨_,hi'⟩ := Set.mem_iUnion.mp h'
            exact h (Set.mem_iUnion.mpr ⟨i,hi'⟩)
          simp [chi,h,ht]

end SpectralClosure

omit [WStarAlgebra M] in
theorem star_multiplicative (C : StarSubalgebra ℂ M) :
    MultiplicativeSet (C : Set M) :=
  ⟨C.one_mem,fun _ ha _ hb => C.mul_mem ha hb⟩

theorem spectral_inL2Closure (hH : star H = H) (C : StarSubalgebra ℂ M)
    (hm : InL2Closure F (C : Set M) H) {I : Set ℝ} (hi : MeasurableSet I) :
    InL2Closure F (C : Set M) (F.spectral H I) :=
  (cl_iff_inL2Closure F C _).mp (SpectralClosure.spectral_cl (star_multiplicative C)
    hH ((cl_iff_inL2Closure F C H).mpr hm) hi)

end Compression.LowerFive
