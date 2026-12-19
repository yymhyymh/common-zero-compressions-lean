import Facts.Spectral

noncomputable section
namespace Compression.Library
open Compression.Book
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

/-- A flag in a diffuse abelian corner containing x. The parameter uses global
trace, not the normalized corner trace. Only [0,tr p] is constrained. -/
structure Scale (F : II1 M) (p x : M) where
  e : ℝ → M
  zero : e 0 = 0
  top : e (F.tr p) = p
  sub : ∀ t ∈ Set.Icc (0:ℝ) (F.tr p), Piece (e t) p
  mass : ∀ t ∈ Set.Icc (0:ℝ) (F.tr p), F.tr (e t) = t
  comm : ∀ t ∈ Set.Icc (0:ℝ) (F.tr p), e t*x=x*e t
  mono : ∀ s ∈ Set.Icc (0:ℝ) (F.tr p), ∀ t ∈ Set.Icc (0:ℝ) (F.tr p),
    s ≤ t → Piece (e s) (e t)

namespace II1
/-- S02. Atomless abelian splitting for a normal element. Only a single
continuous scale is requested, not a standard model for the full MASA. -/
axiom scaleExists (F : II1 M) {p x : M} (hp : Projection p)
    (hc : InCorner p x) (hn : NormalElt x) : Nonempty (Scale F p x)

variable (F : II1 M)
theorem cut_commuting {p x : M} (hp : Projection p) (hc : InCorner p x)
    (hn : NormalElt x) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ F.tr p) :
    ∃ a, Piece a p ∧ F.tr a = t ∧ a*x=x*a := by
  obtain ⟨z⟩ := F.scaleExists hp hc hn
  exact ⟨z.e t,z.sub t ⟨ht,hu⟩,z.mass t ⟨ht,hu⟩,z.comm t ⟨ht,hu⟩⟩

theorem trace_scale_cont {p x : M} (z : Scale F p x) (y : M) :
    ContinuousOn (fun t => F.tr (y*z.e t)) (Set.Icc 0 (F.tr p)) := by
  let I := Set.Icc 0 (F.tr p)
  let f := fun t => F.tr (y*z.e t)
  have aux (s : ℝ) (hs : s ∈ I) (t : ℝ) (ht : t ∈ I) (hst : s ≤ t) :
      dist (f t) (f s) ≤ ‖y‖ * dist t s := by
    have hd := ((z.mono s hs t ht hst).compl (z.sub t ht).proj).proj
    have hh := F.holder y (z.e t-z.e s)
    have hr := F.n1_bound (z.e t-z.e s)
    rw [F.rk_proj hd,n2,n2sq,hd.sa,hd.sq,Real.mul_self_sqrt (F.traceFacts.nonneg hd),
      map_sub,z.mass t ht,z.mass s hs] at hr
    dsimp only [f]
    rw [Real.dist_eq, Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hst),
      ← map_sub, ← mul_sub, tr_eq_re]
    exact (Complex.abs_re_le_norm _).trans (hh.trans (mul_le_mul_of_nonneg_left hr (norm_nonneg y)))
  refine (LipschitzOnWith.of_dist_le_mul (K := ⟨‖y‖,norm_nonneg _⟩) ?_).continuousOn
  intro s hs t ht
  rcases le_total s t with st|ts
  · rw [dist_comm,dist_comm s t]
    exact aux s hs t ht st
  · exact aux t ht s hs ts

/-- U43. Halve the mass and real first moment. With self-adjoint x the real
trace is the whole trace. Also handles the zero corner. -/
theorem halve {p x : M} (hp : Projection p) (hc : InCorner p x) (hsa : star x=x) :
    ∃ a, Piece a p ∧ F.tr a = F.tr p/2 ∧ a*x=x*a ∧ F.tr (x*a) = F.tr x/2 := by
  obtain ⟨z⟩ := F.scaleExists hp hc (show NormalElt x by rw [NormalElt,hsa])
  let h := F.tr p / 2
  have hh : 0 ≤ h := div_nonneg (F.traceFacts.nonneg hp) (by norm_num)
  have hs : h+h = F.tr p := add_halves _
  let f := fun t => F.tr (x*z.e t)
  let g := fun t => f (t+h) - f t
  have cf : ContinuousOn f (Set.Icc 0 (F.tr p)) := F.trace_scale_cont z x
  have first (t : ℝ) (ht : t ∈ Set.Icc 0 h) : t ∈ Set.Icc 0 (F.tr p) :=
    ⟨ht.1,by linarith [ht.2]⟩
  have second (t : ℝ) (ht : t ∈ Set.Icc 0 h) : t+h ∈ Set.Icc 0 (F.tr p) :=
    ⟨add_nonneg ht.1 hh,by linarith [ht.2]⟩
  have cg : ContinuousOn g (Set.Icc 0 h) := by
    have ca : ContinuousOn (fun t : ℝ => t+h) (Set.Icc 0 h) :=
      continuousOn_id.add continuousOn_const
    exact (cf.comp ca (fun t ht => second t ht)).sub (cf.mono (fun {t} ht => first t ht))
  have hsum : g 0 + g h = F.tr x := by
    dsimp only [g,f]
    rw [zero_add,z.zero,mul_zero,map_zero,hs,z.top,hc.2]
    linarith
  have hit : F.tr x/2 ∈ g '' Set.Icc 0 h := by
    have midpoint : ∀ a b t : ℝ, a+b = t →
        t/2 ∈ Set.Icc a b ∨ t/2 ∈ Set.Icc b a := by
      intro a b t hsum'
      rcases le_total a b with a1|a2
      · exact Or.inl ⟨by linarith only [hsum',a1], by linarith only [hsum',a1]⟩
      · exact Or.inr ⟨by linarith only [hsum',a2], by linarith only [hsum',a2]⟩
    rcases midpoint _ _ _ hsum with ht|ht
    · exact intermediate_value_Icc hh cg ht
    · exact intermediate_value_Icc' hh cg ht
  obtain ⟨t,ht,heq⟩ := hit
  have ta := first t ht
  have tb := second t ht
  have part := z.mono t ta (t+h) tb (le_add_of_nonneg_right hh)
  refine ⟨z.e (t+h)-z.e t, (part.compl (z.sub _ tb).proj).trans (z.sub _ tb),?_,?_,?_⟩
  · rw [map_sub,z.mass _ tb,z.mass _ ta]; dsimp [h]; linarith
  · rw [sub_mul,mul_sub,z.comm _ tb,z.comm _ ta]
  · rw [mul_sub,map_sub]; exact heq

theorem halve_zero {p x : M} (hp : Projection p) (hc : InCorner p x)
    (hsa : star x=x) (h0 : F.tr x=0) :
    ∃ a, Piece a p ∧ F.tr a = F.tr p/2 ∧ F.tr (p-a) = F.tr p/2 ∧
      a*x=x*a ∧ F.tr (comp a x)=0 ∧ F.tr (comp (p-a) x)=0 := by
  obtain ⟨a,ha,h1,h2,h3⟩ := F.halve hp hc hsa
  have k : F.tr (x*a)=0 := by rw [h3,h0,zero_div]
  have t : (p-a)*x=x*(p-a) := by rw [sub_mul,mul_sub,hc.1,hc.2,h2]
  refine ⟨a,ha,h1,?_,h2,?_,?_⟩
  · rw [map_sub,h1]; linarith
  · rw [comp,h2,mul_assoc,ha.proj.sq,k]
  · rw [comp,t,mul_assoc,(ha.compl hp).proj.sq,mul_sub,map_sub,hc.2,h0,k,sub_zero]
end II1
end Compression.Library
end
