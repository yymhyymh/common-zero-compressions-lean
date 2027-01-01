import LowerFive.S2_Factor

/-! Simultaneous bisection of the left and right spectral variables,
using only one-variable functional calculus. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} {A : StarSubalgebra ℂ M} {p q r s H K y : M}

def DiffuseOn (p H : M) :=
  ∀ (t : ℝ) (x : M), p*x=x → H*x=(t:ℂ) • x → x=0

omit [WStarAlgebra M] in
theorem DiffuseOn.sub (h : DiffuseOn p H) (hr : Piece r p) : DiffuseOn r H :=
  fun t x hx he => h t x (by rw [← hx,← mul_assoc,hr.left]) he

theorem diffuse_of_mass (F : II1 M) (hs : star H=H)
    (h : ∀ t : ℝ, comp p (F.spectral H {t})=0) : DiffuseOn p H :=
  fun t _ hx => no_eigen F hs t (h t) hx

theorem diffuse_cut (F : II1 M) (hp : Projection p) (hs : star H=H)
    (hc : p*H=H*p) (h : DiffuseOn p H) (t : ℝ) :
    comp p (F.spectral (p*H) {t}) = 0 := by
  have hs' : star (p*H)=p*H := by rw [star_mul,hp.sa,hs,hc]
  have hh : p*H*p=p*H := by rw [mul_assoc,← hc,← mul_assoc,hp.sq]
  have hx := corner_comp hp (F.spectral (p*H) {t})
  apply h t _ hx.1
  rw [comp,← mul_assoc H,← mul_assoc H,← hc,spectral_eigen F hs',smul_mul_assoc]
  have hm := F.fc_commute hs' (hh.trans (show p*(p*H)=p*H by rw [← mul_assoc,hp.sq]).symm)
    (validChi _ (measurableSet_singleton t))
  change F.spectral (p*H) {t}*p=p*F.spectral (p*H) {t} at hm
  rw [← hm,mul_assoc,hp.sq]

omit [WStarAlgebra M] in
theorem proj_product (hp : Projection p) (hq : Projection q) (hc : p*q=q*p) :
    Piece (p*q) p := by
  have he : p*(p*q) = p*q := by rw [← mul_assoc,hp.sq]
  exact piece_of_left ⟨by rw [mul_assoc,← mul_assoc q,← hc,mul_assoc p q,hq.sq,he],
    by rw [star_mul,hp.sa,hq.sa,hc]⟩ hp he

omit [WStarAlgebra M] in
theorem commute_diff (h : p*H=H*p) (h' : r*H=H*r) :
    (p-r)*H = H*(p-r) := by rw [sub_mul,mul_sub,h,h']

theorem bisect (hA : Closed₂ F A) (hp : Projection p) (hq : Projection q)
    (h₁ : p ∈ A) (h₂ : q ∈ A) (hs : star H=H) (ht : star K=K)
    (hm : H ∈ A) (hn : K ∈ A) (hc : p*H=H*p) (hd : q*K=K*q)
    (h : DiffuseOn p H) (hy : p*y=y) (hy' : y*q=y) (hI : H*y=y*K) :
    ∃ r s : M, Piece r p ∧ Piece s q ∧ r ∈ A ∧ s ∈ A ∧
      r*H=H*r ∧ s*K=K*s ∧ r*y=y*s ∧ F.tr r = F.tr p/2 := by
  have hs' : star (p*H)=p*H := by rw [star_mul,hp.sa,hs,hc]
  have hh : InCorner p (p*H) := ⟨by rw [← mul_assoc,hp.sq],
    by rw [mul_assoc,← hc,← mul_assoc,hp.sq]⟩
  have hv := F.traceFacts.nonneg hp
  obtain ⟨t,hp',he,_⟩ := exists_cut F hp hh hs' (diffuse_cut F hp hs hc h)
    (e:=F.tr p/2) (by linarith) (by linarith)
  let U := F.spectral K (cutSet t)
  have hu := validChi K (measurable_cutSet t)
  have hqU : q*U = U*q := (F.fc_commute ht hd.symm hu).symm
  have hUK : U*K=K*U := F.fc_commute ht rfl hu
  refine ⟨_,q*U,hp',proj_product hq (F.spectral_proj ht (measurable_cutSet _)) hqU,
    hA.spectral (A.mul_mem h₁ hm) hs' (measurable_cutSet _),
    A.mul_mem h₂ (hA.spectral hn ht (measurable_cutSet _)),?_,?_,?_,he⟩
  · exact F.fc_commute hs' (by rw [← mul_assoc H,← hc])
      (validChi _ (measurable_cutSet _))
  · rw [mul_assoc,hUK,← mul_assoc,hd,mul_assoc]
  · rw [← mul_assoc y,hy']
    exact F.borel.intertwine hs' ht (by rw [mul_assoc,hI,← mul_assoc,hy])
      (validChi _ (measurable_cutSet _)) hu

def cutMap (p q : M) : M →ₗ[ℂ] M where
  toFun x := p*x*q
  map_add' := by intro x y; rw [mul_add,add_mul]
  map_smul' := by intro c x; rw [mul_smul_comm,smul_mul_assoc];rfl

def Pinch (F : II1 M) (A : StarSubalgebra ℂ M) (p q y : M) (δ : ℝ) (T : M →ₗ[ℂ] M) :=
  (∀ x, p*T x=T x) ∧ (∀ x ∈ A, T x ∈ A) ∧ T y=y ∧
  (∀ x, F.n2 (T x)^2 ≤ F.n2 (x*q)^2) ∧
  (∀ x, Factors F A x → F.n2 (T x)^2 * F.n2 x^2 ≤ δ*‖x‖^2*F.n2 (x*q)^2)

theorem basic_pinch (F : II1 M) (hp : Projection p) (hq : Projection q)
    (ha : p ∈ A) (hb : q ∈ A) (hy : p*y=y) (hy' : y*q=y) :
    Pinch F A p q y (F.tr p) (cutMap p q) := by
  refine ⟨fun x => ?_,fun x hx => A.mul_mem (A.mul_mem ha hx) hb,?_,fun x => ?_,
    fun _ h => h.bound hp hq ha hb⟩
  · change p*(p*x*q)=p*x*q
    rw [← mul_assoc,← mul_assoc,hp.sq]
  · change p*y*q=y
    rw [hy,hy']
  · change F.n2 (p*x*q)^2 ≤ _
    rw [mul_assoc]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _)
      ((n2_mul F p _).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) (proj_norm hp))) _

theorem add_pinch (hp : Projection p) (hq : Projection q)
    (hr : Piece r p) (hs : Piece s q) (hy : p*y=y) (hI : r*y=y*s)
    {δ : ℝ} {T U : M →ₗ[ℂ] M}
    (hT : Pinch F A r s (r*y) δ T) (hU : Pinch F A (p-r) (q-s) ((p-r)*y) δ U) :
    Pinch F A p q y δ (T+U) := by
  obtain ⟨ht,hmt,het,h₁,h₂⟩ := hT
  obtain ⟨hu,hmu,heu,h₃,h₄⟩ := hU
  have hsum (x : M) : F.n2 ((T+U) x)^2 = F.n2 (T x)^2 + F.n2 (U x)^2 := by
    apply n2_orthogonal
    rw [← ht x,← hu x,star_mul,hr.proj.sa,mul_assoc,← mul_assoc r,mul_sub,hr.right,hr.proj.sq,
      sub_self,zero_mul,mul_zero]
  have hz (x : M) : F.n2 (T x) = 0 → T x=0 := F.n2_zero
  have hw : T ((p-r)*y) = 0 := by
    have h := h₁ ((p-r)*y)
    have he : (p-r)*y*s=0 := by
      rw [mul_assoc,← hI,← mul_assoc,sub_mul,hr.left,hr.proj.sq,sub_self,zero_mul]
    rw [he,show F.n2 0=0 by simp [II1.n2,II1.n2sq]] at h
    exact hz _ (by nlinarith)
  have hw' : U (r*y)=0 := by
    have h := h₃ (r*y)
    rw [hI,mul_assoc,mul_sub,hs.right,hs.proj.sq,sub_self,mul_zero,
      show F.n2 0=0 by simp [II1.n2,II1.n2sq]] at h
    rw [← hI] at h
    exact F.n2_zero (by nlinarith)
  refine ⟨fun x => ?_,fun x hx => A.add_mem (hmt x hx) (hmu x hx),?_,fun x => ?_,fun x h => ?_⟩
  · have he : p*T x=T x := by rw [← ht x,← mul_assoc,hr.left]
    have he' : p*U x=U x := by rw [← hu x,← mul_assoc,(hr.compl hp).left]
    rw [LinearMap.add_apply,mul_add,he,he']
  · have he : r*y+(p-r)*y=y := by rw [← add_mul,add_sub_cancel,hy]
    rw [← he,LinearMap.add_apply,map_add,map_add,het,heu,hw,hw',add_zero,zero_add]
  · rw [hsum,← n2_right_split F x hq hs]
    exact add_le_add (h₁ x) (h₃ x)
  · rw [hsum,← n2_right_split F x hq hs,add_mul,mul_add]
    exact add_le_add (h₂ x h) (h₄ x h)

theorem spectral_pinch (hA : Closed₂ F A) (hs : star H=H) (ht : star K=K)
    (hm : H ∈ A) (hn : K ∈ A) (n : ℕ)
    (hp : Projection p) (hq : Projection q) (h₁ : p ∈ A) (h₂ : q ∈ A)
    (hc : p*H=H*p) (hd : q*K=K*q) (h : DiffuseOn p H)
    (hy : p*y=y) (hy' : y*q=y) (hI : H*y=y*K) :
    ∃ T, Pinch F A p q y (F.tr p * (1/2)^n) T := by
  induction n generalizing p q y with
  | zero =>
    rw [pow_zero,mul_one]; exact ⟨_,basic_pinch F hp hq h₁ h₂ hy hy'⟩
  | succ n ih =>
    obtain ⟨r,s,hr,hs',hmr,hms,hc',hd',hrs,he⟩ :=
      bisect hA hp hq h₁ h₂ hs ht hm hn hc hd h hy hy' hI
    have subpiece {v d : M} (hv : Piece v p) (hdv : Piece d q)
        (hv' : v ∈ A) (hd' : d ∈ A) (h₃ : v*H=H*v) (h₄ : d*K=K*d)
        (h₅ : v*y=y*d) (h₆ : F.tr v=F.tr p/2) :
        ∃ T, Pinch F A v d (v*y) (F.tr p*(1/2)^(n+1)) T := by
      rw [show F.tr p*(1/2)^(n+1)=F.tr v*(1/2)^n by rw [h₆,pow_succ];ring]
      exact ih hv.proj hdv.proj hv' hd' h₃ h₄ (h.sub hv)
        (by rw [← mul_assoc,hv.proj.sq]) (by rw [h₅,mul_assoc,hdv.proj.sq])
        (by rw [← mul_assoc,← h₃,mul_assoc,hI,mul_assoc])
    obtain ⟨T,hT⟩ := subpiece hr hs' hmr hms hc' hd' hrs he
    obtain ⟨U,hU⟩ := subpiece (hr.compl hp) (hs'.compl hq) (A.sub_mem h₁ hmr) (A.sub_mem h₂ hms)
      (commute_diff hc hc') (commute_diff hd hd') (by rw [sub_mul,mul_sub,hy,hy',hrs])
      (by rw [map_sub,he];ring)
    exact ⟨_,add_pinch hp hq hr hs' hy hrs hT hU⟩

end Compression.LowerFive.Ch02_03_04
