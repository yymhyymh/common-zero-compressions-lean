import LowerFive.S2_Bisection

/-! A diffuse intertwiner must belong to the small algebra whenever
the remaining vectors are spanned by elementary correlations. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {A B : StarSubalgebra ℂ M} {p x y H K : M}

theorem Generated.left (h : Generated F A x) (hy : y ∈ A) : Generated F A (y*x) :=
  closure₂_mul_left (S:=(rankSpan F A:Set M)) h
    (fun _ hx => mem_closure₂ F (rank_left hy hx))

theorem Generated.right (h : Generated F A x) (hy : y ∈ A) : Generated F A (x*y) :=
  closure₂_mul_right (S:=(rankSpan F A:Set M)) h
    (fun _ hx => mem_closure₂ F (rank_right hy hx))

theorem rank_span_approx {T : ℕ → M →ₗ[ℂ] M}
    (hT : ∀ n, Pinch F A p 1 y (F.tr p*(1/2)^n) (T n))
    (hx : x ∈ rankSpan F A) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ a ∈ A, F.n2 (T n x-a) < ε := by
  unfold rankSpan at hx
  induction hx using Submodule.span_induction generalizing ε with
  | mem x hx =>
    rcases hx with h|h
    · exact Eventually.of_forall fun n =>
        ⟨_,(hT n).2.1 _ h,(n2_sub_zero F _).trans_lt he⟩
    by_cases hz : F.n2 x = 0
    · rw [F.n2_zero hz]
      exact Eventually.of_forall fun n => ⟨0,A.zero_mem,by
        rw [map_zero,n2_sub_zero];exact he⟩
    have hδ : Tendsto (fun n : ℕ => F.tr p * (1/2:ℝ)^n * ‖x‖^2) atTop (𝓝 0) := by
      simpa only [mul_zero,zero_mul] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
          (by norm_num : (1:ℝ)/2 < 1)).const_mul (F.tr p)).mul_const (‖x‖^2)
    filter_upwards [hδ.eventually (gt_mem_nhds (sq_pos_of_pos he))] with n hn
    have h' := (hT n).2.2.2.2 x h
    rw [mul_one] at h'
    have hle := le_of_mul_le_mul_right h' (sq_pos_of_ne_zero hz)
    refine ⟨0,A.zero_mem,?_⟩
    rw [sub_zero]
    exact lt_of_not_ge fun hge =>
      (not_le.mpr (hle.trans_lt hn)) (pow_le_pow_left₀ he.le hge 2)
  | zero =>
    exact Eventually.of_forall fun n => ⟨0,A.zero_mem,by rw [map_zero,n2_sub_zero];exact he⟩
  | add x z _ _ ih ik =>
    filter_upwards [ih _ (half_pos he),ik _ (half_pos he)] with n hn hn'
    obtain ⟨a,ha,h₁⟩ := hn
    obtain ⟨b,hb,h₂⟩ := hn'
    refine ⟨_,A.add_mem ha hb,?_⟩
    rw [map_add,show T n x+T n z-(a+b)=T n x-a+(T n z-b) by abel]
    exact (n2_add F _ _).trans_lt (by linarith)
  | smul c x _ ih =>
    let d := algebraMap ℂ M c
    have hd : 0 < ‖d‖+1 := by positivity
    filter_upwards [ih _ (div_pos he hd)] with n hn
    obtain ⟨a,ha,h₁⟩ := hn
    refine ⟨_,A.smul_mem ha c,?_⟩
    rw [map_smul,← smul_sub,Algebra.smul_def]
    exact (n2_mul F d _).trans_lt (by
      nlinarith [(lt_div_iff₀ hd).mp h₁,show 0 ≤ F.n2 (T n x-a) from Real.sqrt_nonneg _])

theorem diffuse_intertwiner (hA : Closed₂ F A)
    (hp : Projection p) (h₁ : p ∈ A) (hs : star H=H) (ht : star K=K)
    (hm : H ∈ A) (hn : K ∈ A) (hc : p*H=H*p) (h : DiffuseOn p H)
    (hy : p*y=y) (hI : H*y=y*K) (hgen : Generated F A y) : y ∈ A := by
  choose T hT using fun n : ℕ =>
    spectral_pinch hA hs ht hm hn n hp proj_one h₁ A.one_mem hc
      (by rw [mul_one,one_mul]) h hy (mul_one _) hI
  apply hA
  intro ε he
  obtain ⟨x,hx,hε⟩ := hgen _ (half_pos he)
  obtain ⟨n,a,ha,h'⟩ := (rank_span_approx hT hx _ (half_pos he)).exists
  refine ⟨a,ha,?_⟩
  have hc' := (hT n).2.2.2.1 (y-x)
  rw [map_sub,(hT n).2.2.1,mul_one] at hc'
  have hle : F.n2 (y-T n x) ≤ F.n2 (y-x) :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).mp hc'
  have hadd := n2_add F (y-T n x) (T n x-a)
  rw [sub_add_sub_cancel] at hadd
  linarith

theorem spectral_diffuse (F : II1 M) (hs : star H=H) {I : Set ℝ} (hI : MeasurableSet I)
    (ha : ∀ t ∈ I, F.tr (F.spectral H {t})=0) :
    DiffuseOn (F.spectral H I) H := by
  intro t x hx he
  by_cases ht : t ∈ I
  · have h0 := F.proj_zero (F.spectral_proj hs (measurableSet_singleton t)) (ha _ ht)
    have h := spectral_fixes F hs t he
    rwa [h0,zero_mul,eq_comm] at h
  have hm : F.spectral H I * F.spectral H {t} = 0 := by
    unfold II1.spectral II1.fc
    rw [← F.borel.prod hs (validChi _ hI) (validChi _ (measurableSet_singleton t))]
    have hz : (fun s => chi I s * chi {t} s) = fun _ => 0 := by
      funext s
      by_cases h' : s=t <;> simp [chi,h',ht]
    rw [hz,F.borel.scalar hs,zero_smul]
  rw [← hx,← spectral_fixes F hs t he,← mul_assoc,hm,zero_mul]

theorem antidiagonal_zero {I : Set ℝ} (hI : MeasurableSet I)
    (hs : star H=H) (hH : H ∈ closureAlg F A)
    (ha : ∀ t ∈ I, F.tr (F.spectral H {t}) = 0)
    (hgen : Generated F (closureAlg F A) y) (hy : L2OrthogonalTo F A y)
    (he : H*y = -y*H) : F.spectral H I*y = 0 := by
  let B := closureAlg F A
  let p := F.spectral H I
  have hB := closureAlg_closed F A
  have hp : Projection p := F.spectral_proj hs hI
  have hm : p ∈ B := hB.spectral hH hs hI
  have hc : p*H=H*p := F.fc_commute hs rfl (validChi H hI)
  have hx : p*y ∈ B := diffuse_intertwiner hB hp hm hs
    (show star (-H) = -H by rw [star_neg,hs]) hH (B.neg_mem hH) hc
    (spectral_diffuse F hs hI ha) (by rw [← mul_assoc,hp.sq])
    (by rw [← mul_assoc,← hc,mul_assoc,he,neg_mul,mul_neg,mul_neg,mul_assoc])
    (hgen.left hm)
  have h := trace_test_limit (S:=(A:Set M)) (x:=star (p*y)) (B.star_mem' hx) y
    (fun a h => by simpa only [star_star] using hy _ (A.star_mem' h))
  apply F.faithful
  change (F.tau (star (p*y)*(p*y))).re=0
  rw [star_mul,hp.sa,mul_assoc,← mul_assoc p,hp.sq,← mul_assoc,
    ← hp.sa,← star_mul,h,Complex.zero_re]

end Compression.LowerFive.Ch02_03_04
