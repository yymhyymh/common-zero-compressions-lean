import LowerFive.S2_Membership

/-! The two-norm closure of a star subalgebra, taken within the factor. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable (F : II1 M)

theorem n2_star (x : M) : F.n2 (star x) = F.n2 x := by
  unfold II1.n2 II1.n2sq
  rw [star_star,F.traceFacts.cyclic]

theorem n2_mul (x y : M) : F.n2 (x*y) ≤ ‖x‖ * F.n2 y := by
  letI : PartialOrder M := CStarAlgebra.spectralOrder M
  letI : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
  let d := (algebraMap ℝ M) (‖x‖ ^ 2) - star x*x
  have hd : 0 ≤ d := sub_nonneg.mpr CStarAlgebra.star_mul_le_algebraMap_norm_sq
  have h := F.positive (CFC.sqrt d*y)
  change 0 ≤ F.tr (star (CFC.sqrt d*y)*(CFC.sqrt d*y)) at h
  have hs : star (CFC.sqrt d) = CFC.sqrt d := IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg
  rw [star_mul,hs,mul_assoc,← mul_assoc (CFC.sqrt d),CFC.sqrt_mul_sqrt_self d hd] at h
  unfold d at h
  rw [Algebra.algebraMap_eq_smul_one,sub_mul,smul_mul_assoc,one_mul,
    mul_sub,mul_smul_comm,map_sub,map_smul,smul_eq_mul] at h
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (F.n2sq_nonneg _),Real.sq_sqrt (F.n2sq_nonneg _),II1.n2sq,II1.n2sq,star_mul,mul_assoc,← mul_assoc (star x)]
  exact sub_nonneg.mp h

theorem n2_mul' (x y : M) : F.n2 (x*y) ≤ ‖y‖ * F.n2 x := by
  simpa only [← star_mul,norm_star,n2_star] using n2_mul F (star y) (star x)

theorem n2_sub_zero (x : M) : F.n2 (x-x) = 0 := by
  simp [II1.n2,II1.n2sq]

variable {F} {A : StarSubalgebra ℂ M} {S T : Set M} {x y : M}

theorem mem_closure₂ (F : II1 M) (h : x ∈ S) : InL2Closure F S x :=
  fun _ he => ⟨x,h,(n2_sub_zero F x).trans_lt he⟩

theorem closure₂_mul_left (h : InL2Closure F S x)
    (hm : ∀ z ∈ S, InL2Closure F T (y*z)) : InL2Closure F T (y*x) := by
  refine closure_trans (T:=(y*·) '' S) ?_ ?_
  · intro ε he
    have hy : 0 < ‖y‖ + 1 := by positivity
    obtain ⟨a,ha,hε⟩ := h _ (div_pos he hy)
    refine ⟨_,⟨a,ha,rfl⟩,?_⟩
    rw [← mul_sub]
    exact (n2_mul F y _).trans_lt (by
      nlinarith [(lt_div_iff₀ hy).mp hε,show 0 ≤ F.n2 (x-a) from Real.sqrt_nonneg _])
  · rintro _ ⟨a,ha,rfl⟩; exact hm _ ha

theorem closure₂_mul_right (h : InL2Closure F S x)
    (hm : ∀ z ∈ S, InL2Closure F T (z*y)) : InL2Closure F T (x*y) := by
  refine closure_trans (T:=(·*y) '' S) ?_ ?_
  · intro ε he
    have hy : 0 < ‖y‖ + 1 := by positivity
    obtain ⟨a,ha,hε⟩ := h _ (div_pos he hy)
    refine ⟨_,⟨a,ha,rfl⟩,?_⟩
    rw [← sub_mul]
    exact (n2_mul' F _ y).trans_lt (by
      nlinarith [(lt_div_iff₀ hy).mp hε,show 0 ≤ F.n2 (x-a) from Real.sqrt_nonneg _])
  · rintro _ ⟨a,ha,rfl⟩; exact hm _ ha

def closureAlg (F : II1 M) (A : StarSubalgebra ℂ M) : StarSubalgebra ℂ M where
  carrier := {x | InL2Closure F A x}
  zero_mem' := mem_closure₂ F A.zero_mem
  one_mem' := mem_closure₂ F A.one_mem
  algebraMap_mem' := fun c => mem_closure₂ F (A.algebraMap_mem c)
  add_mem' := by
    intro x y hx hy ε hε
    obtain ⟨a,ha,he⟩ := hx _ (half_pos hε)
    obtain ⟨b,hb,hf⟩ := hy _ (half_pos hε)
    refine ⟨_,A.add_mem ha hb,?_⟩
    rw [show x+y-(a+b)=x-a+(y-b) by abel]
    exact (n2_add F _ _).trans_lt (by linarith)
  mul_mem' := by
    intro x y hx hy
    exact closure₂_mul_right hx (fun _ ha =>
      closure₂_mul_left hy (fun _ hb => mem_closure₂ F (A.mul_mem ha hb)))
  star_mem' := by
    intro x hx ε he
    obtain ⟨a,ha,hε⟩ := hx ε he
    exact ⟨_,A.star_mem' ha,by rw [← star_sub,n2_star]; exact hε⟩

theorem closureAlg_closed (F : II1 M) (A : StarSubalgebra ℂ M) : Closed₂ F (closureAlg F A) :=
  fun _ hx => closure_trans hx (fun _ hy => hy)

theorem Closed₂.ls (h : Closed₂ F A) (hx : x ∈ A) : F.ls x ∈ A := by
  rw [support_spectral]
  exact h.spectral (A.mul_mem hx (A.star_mem' hx)) (by simp) (measurable_cutSet _)

theorem Closed₂.pos_root (h : Closed₂ F A) (hx : Pos x) (hs : star x=x)
    (hh : x*x ∈ A) : x ∈ A := by
  let H := x*x
  have hH : star H=H := by rw [show H=x*x from rfl,star_mul,hs]
  let f := fun t : ℝ => Real.sqrt |t|
  have hf : Continuous f := by unfold f; fun_prop
  have hv := validContinuous H hf
  have hp := F.borel.pos hH hv (fun t _ => ⟨rfl,Real.sqrt_nonneg _⟩)
  have he : F.fc H (fun t => (f t:ℂ)) * F.fc H (fun t => (f t:ℂ)) = x*x := by
    have hz : Pos H := ⟨x,by rw [hs]⟩
    have ht := validContinuous H (show Continuous (fun t : ℝ => |t|) from continuous_abs)
    let a := F.fc H (fun t => ((|t|:ℝ):ℂ))
    have ha : Pos a := F.borel.pos hH ht (fun t _ => ⟨rfl,abs_nonneg t⟩)
    have hsq : a*a=H*H := by
      have hi : ValidBorel H (fun t => (t:ℂ)) := validContinuous H continuous_id
      unfold a II1.fc
      rw [← F.borel.prod hH ht ht]
      have h' : (fun t : ℝ => ((|t|:ℝ):ℂ)*((|t|:ℝ):ℂ)) = fun t : ℝ => (t:ℂ)*(t:ℂ) := by
        ext1 t; rw [← Complex.ofReal_mul,abs_mul_abs_self,Complex.ofReal_mul]
      rw [h',F.borel.prod hH hi hi,F.borel.coord hH]
    unfold II1.fc
    rw [← F.borel.prod hH hv hv]
    have he : (fun t : ℝ => (f t:ℂ)*(f t:ℂ)) = fun t => ((|t|:ℝ):ℂ) := by
      ext1 t
      rw [← Complex.ofReal_mul,← pow_two,show f t = Real.sqrt |t| from rfl,Real.sq_sqrt (abs_nonneg t)]
    rw [he]
    exact positive_root_eq ha hz hsq
  exact (positive_root_eq hp hx he) ▸ h (fc_continuous_mem F A hh hH hf)

theorem Closed₂.division (h : Closed₂ F A) {H u : M} (hs : star H = H) (hm : H ∈ A) (hx : u*H ∈ A) :
    u*F.spectral H {0}ᶜ ∈ A := by
  let g := fun n t => ((t*regInv n t:ℝ):ℂ)
  have hfc (n) : u*F.fc H (g n) ∈ A := by
    have hc := validContinuous H (regInv_cont n)
    have ht : ValidBorel H (fun t => (t:ℂ)) := validContinuous H (continuous_id : Continuous (fun t : ℝ => t))
    unfold g
    simp only [Complex.ofReal_mul]
    rw [II1.fc,F.borel.prod hs ht hc,F.borel.coord hs,← mul_assoc]
    exact (A).mul_mem hx (h
      (fc_continuous_mem F _ hm hs (regInv_cont n)))
  have hh : InL2Closure F (Set.range (fun n => F.fc H (g n))) (F.spectral H {0}ᶜ) := by
    have h := fc_limit F hs (validChi H (measurableSet_singleton (0:ℝ)).compl)
      (fun n => (unit_bounded (f:=fun t => t*regInv n t) (measurable_id.mul (regInv_cont n).measurable)
        (regInv_bound n)).valid H)
      (fun n t => by
        have he : ‖((t*regInv n t:ℝ):ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (regInv_bound n t).1]
          exact (regInv_bound n t).2
        exact (norm_sub_le _ _).trans (by linarith [valid_chi_bound {0}ᶜ t]))
      regInv_limit
    intro ε hε
    obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds hε)).exists
    exact ⟨_,⟨n,rfl⟩,hn⟩
  apply h
  refine closure₂_mul_left hh ?_
  rintro _ ⟨n,rfl⟩
  exact mem_closure₂ F (hfc n)

end Compression.LowerFive.Ch02_03_04
