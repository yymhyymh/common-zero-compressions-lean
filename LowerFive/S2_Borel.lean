import LowerFive.S2_Rows

/-! Borel functional calculus preserves any star subalgebra closed
for the tracial two-norm. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {A : StarSubalgebra ℂ M} {H : M}

def Closed₂ (F : II1 M) (A : StarSubalgebra ℂ M) :=
  ∀ ⦃x : M⦄, InL2Closure F A x → x ∈ A

theorem D₀_closed (FT : FreeTriple F) : Closed₂ F (D₀ FT) :=
  fun _ hx => traceSpan_closed hx (fun _ hy => hy)

theorem Closed₂.limit (h : Closed₂ F A) {x : M} {y : ℕ → M} (hy : ∀ n, y n ∈ A)
    (ht : Tendsto (fun n => F.n2 (x-y n)) atTop (𝓝 0)) : x ∈ A := by
  apply h
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  exact ⟨y n,hy n,hn⟩

theorem Closed₂.open_ray (h : Closed₂ F A) (hH : H ∈ A) (hs : star H=H) (s : ℝ) :
    F.spectral H (Ioi s) ∈ A := by
  let f := fun (n : ℕ) t => min 1 ((n:ℝ)*max 0 (t-s))
  have hc (n : ℕ) : Continuous (f n) := by unfold f; fun_prop
  refine h.limit (y:=fun n => F.fc H (fun t => (f n t:ℂ)))
    (fun n => h (fc_continuous_mem F A hH hs (hc n))) ?_
  apply fc_limit F hs (validChi H measurableSet_Ioi) (fun n => validContinuous H (hc n))
  · intro n t
    have hb : ‖(f n t:ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg]
      · exact min_le_left _ _
      · unfold f; positivity
    exact (norm_sub_le _ _).trans (by linarith [valid_chi_bound (Ioi s) t])
  intro t
  apply tendsto_const_nhds.congr'
  rcases le_or_gt t s with ht|ht
  · exact Eventually.of_forall fun n => by simp [chi,f,max_eq_left (sub_nonpos.mpr ht),not_lt.mpr ht]
  have hd := sub_pos.mpr ht
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop
    (1 / (t-s)))] with n hn
  simp [chi,f,ht,max_eq_right hd.le,min_eq_left ((div_le_iff₀ hd).mp hn)]

theorem spectral_compl (F : II1 M) (hs : star H=H) {S : Set ℝ} (hm : MeasurableSet S) :
    F.spectral H Sᶜ = 1 - F.spectral H S := by
  have he : chi Sᶜ = fun t => (1:ℂ)-chi S t := by
    funext t; by_cases ht : t ∈ S <;> simp [chi,ht]
  rw [II1.spectral,he,fc_sub F hs ⟨measurable_const,_,fun _ _ => le_rfl⟩ (validChi H hm),
    II1.fc,F.borel.scalar hs,one_smul]
  rfl

theorem spectral_union (F : II1 M) (hs : star H=H) {S T : Set ℝ} (hm : MeasurableSet S)
    (hn : MeasurableSet T) (hd : Disjoint S T) :
    F.spectral H (S ∪ T) = F.spectral H S + F.spectral H T := by
  have he : chi (S ∪ T) = fun t => chi S t + chi T t := by
    funext t
    by_cases ht : t ∈ S
    · simp [chi,ht,Set.disjoint_left.mp hd ht]
    by_cases ht' : t ∈ T
    · simp [chi,ht,ht',show t ∈ S ∪ T from Or.inr ht']
    simp [chi,ht,ht',show t ∉ S ∪ T from fun h => h.elim ht ht']
  rw [II1.spectral,he,II1.fc,F.borel.sum hs (validChi H hm) (validChi H hn)]
  rfl

theorem Closed₂.spectral (h : Closed₂ F A) (hH : H ∈ A) (hs : star H=H)
    {S : Set ℝ} (hm : MeasurableSet S) : F.spectral H S ∈ A := by
  have hz : F.spectral H ∅ ∈ A := by
    rw [II1.spectral,show chi ∅ = fun _ => 0 by ext1; simp [chi],II1.fc,F.borel.scalar hs,zero_smul]
    exact A.zero_mem
  refine MeasurableSpace.induction_on_inter (C:=fun s _ => F.spectral H s ∈ A)
    (borel_eq_generateFrom_Ioi ℝ) isPiSystem_Ioi hz ?_ ?_ ?_ S hm
  · rintro _ ⟨s,rfl⟩
    exact h.open_ray hH hs s
  · intro T hm' hT
    rw [spectral_compl F hs hm']
    exact A.sub_mem A.one_mem hT
  intro f hd hm' hmem
  let T := fun n : ℕ => ⋃ i < n, f i
  have hT (n : ℕ) : MeasurableSet (T n) := MeasurableSet.iUnion fun _ =>
    MeasurableSet.iUnion fun _ => hm' _
  have hg (n : ℕ) : F.spectral H (T n) ∈ A := by
    induction n with
    | zero => simpa [T] using hz
    | succ n ih =>
      have he : T (n+1) = T n ∪ f n := by
        ext1 x; simp [T,Nat.lt_succ_iff,le_iff_lt_or_eq,or_and_right,exists_or]
      have hdis : Disjoint (T n) (f n) := by
        apply Set.disjoint_left.mpr
        intro x hx
        obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hx
        exact Set.disjoint_left.mp (hd (ne_of_lt hi)) hi'
      rw [he,spectral_union F hs (hT n) (hm' n) hdis]
      exact A.add_mem ih (hmem n)
  apply h.limit hg
  apply fc_limit F hs (validChi H (MeasurableSet.iUnion hm')) (fun n => validChi H (hT n))
  · intro n t
    exact (norm_sub_le _ _).trans (by linarith [valid_chi_bound (⋃ i, f i) t,valid_chi_bound (T n) t])
  intro t
  apply tendsto_const_nhds.congr'
  by_cases ht : t ∈ ⋃ i, f i
  · obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    filter_upwards [eventually_gt_atTop i] with n hn
    have hn' : t ∈ T n := mem_iUnion₂.mpr ⟨i,hn,hi⟩
    simp [chi,ht,hn']
  exact Eventually.of_forall fun n => by
    have hn : t ∉ T n := by
      intro h'
      obtain ⟨i,_,hi⟩ := mem_iUnion₂.mp h'
      exact ht (mem_iUnion.mpr ⟨i,hi⟩)
    simp [chi,ht,hn]

theorem Closed₂.simple (h : Closed₂ F A) (hH : H ∈ A) (hs : star H=H)
    (g : SimpleFunc ℝ ℝ) : F.fc H (fun t => (g t:ℂ)) ∈ A := by
  classical
  let f := fun (v t : ℝ) => (v:ℂ)*chi (g ⁻¹' {v}) t
  have hh (v) : ValidBorel H (f v) ∧ F.fc H (f v) ∈ A := by
    have hm := g.measurableSet_fiber v
    have hg := validChi H hm
    refine ⟨⟨measurable_const.mul hg.1,‖(v:ℂ)‖,fun t _ => ?_⟩,?_⟩
    · unfold f; rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (valid_chi_bound _ _)
    · rw [II1.fc,F.borel.prod hs (f:=fun _ => (v:ℂ))
        ⟨measurable_const,_,fun _ _ => le_rfl⟩ hg,F.borel.scalar hs,smul_mul_assoc,one_mul]
      exact A.smul_mem (h.spectral hH hs hm) _
  have hsum (s : Finset ℝ) :
      ValidBorel H (fun t => ∑ v ∈ s, f v t) ∧ F.fc H (fun t => ∑ v ∈ s, f v t) ∈ A := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      rw [II1.fc,F.borel.scalar hs,zero_smul]
      exact ⟨⟨measurable_const,_,fun _ _ => le_rfl⟩,A.zero_mem⟩
    | @insert v s hv ih =>
      simp only [Finset.sum_insert hv]
      refine ⟨?_,?_⟩
      · obtain ⟨a,ha⟩ := (hh v).1.2
        obtain ⟨b,hb⟩ := ih.1.2
        exact ⟨(hh v).1.1.add ih.1.1,a+b,fun t ht => (norm_add_le _ _).trans
          (add_le_add (ha t ht) (hb t ht))⟩
      · rw [II1.fc,F.borel.sum hs (hh v).1 ih.1]
        exact A.add_mem (hh v).2 ih.2
  have he : (fun t => (g t:ℂ)) = (fun t => ∑ v ∈ g.range, f v t) := by
    funext t
    rw [Finset.sum_eq_single (g t)]
    · simp [f,chi]
    · intro v _ hv; simp [f,chi,hv.symm]
    · exact fun hn => (hn (g.mem_range_self t)).elim
  rw [he]
  exact (hsum _).2

theorem Closed₂.unit_fc (h : Closed₂ F A) (hH : H ∈ A) (hs : star H=H)
    {f : ℝ → ℝ} (hf : Measurable f) (hr : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    F.fc H (fun t => (f t:ℂ)) ∈ A := by
  have hz : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  let g := SimpleFunc.approxOn f hf (Icc 0 1) 0 hz
  have hg (n : ℕ) t : g n t ∈ Icc (0:ℝ) 1 := SimpleFunc.approxOn_mem hf hz n t
  apply h.limit (fun n => h.simple hH hs (g n))
  refine fc_limit F hs ((unit_bounded hf hr).valid H)
    (fun n => (unit_bounded (g n).measurable (hg n)).valid H) ?_ ?_
  · intro n t
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(hr t).1,(hg n t).2],by linarith [(hr t).2,(hg n t).1]⟩
  intro t
  exact (Complex.continuous_ofReal.tendsto _).comp
    (SimpleFunc.tendsto_approxOn hf hz (subset_closure (hr t)))

theorem Closed₂.read (h : Closed₂ F A) {b : M} (hb : b ∈ A) (hH : H ∈ A)
    (hs : star H=H) {f : ℝ → ℝ} (hf : Measurable f) (hr : ∀ t, f t ∈ Icc (0:ℝ) 1) :
    readReal F b H f ∈ A := A.mul_mem (A.mul_mem hb (h.unit_fc hH hs hf hr)) hb

end Compression.LowerFive.Ch02_03_04
