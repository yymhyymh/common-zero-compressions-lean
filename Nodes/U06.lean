import Approved

open Compression Compression.Book Compression.Library
namespace Compression.Work.U06

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {p q h b x D : M} {l : ℕ}

include F in
theorem rectPolar : RectPolar M := F.rectPolar

theorem kernelSlice : KernelSlice F.tr := F.kernelSlice

theorem support_trace (x : M) : F.tr (F.ls x) = F.tr (F.rs x) := F.rk_right x

theorem rk_star (x : M) : F.rk (star x) = F.rk x := F.rk_star x

theorem rk_mul_le_min (x y : M) : F.rk (x*y) ≤ min (F.rk x) (F.rk y) :=
  le_min (F.rk_mul_left x y) (F.rk_mul_right x y)

theorem rk_add (x y : M) : F.rk (x+y) ≤ F.rk x + F.rk y := F.rk_add x y

theorem kernelIn (hD : Projection D) (x : M) :
    ∃ k, Piece k D ∧ x*k = 0 ∧ F.tr k = F.tr D - F.rk (x*D) ∧
      ∀ u, Piece u D → x*u = 0 → Piece u k := F.kernelIn hD x

omit [WStarAlgebra M] in
private theorem subOfFix (hp : Projection p) (hq : Projection q) (he : q*p = p) :
    Piece p q :=
  ⟨hp, by simpa only [star_mul,hp.sa,hq.sa] using congrArg star he, he⟩

omit [WStarAlgebra M] in
private theorem belowOne (hp : Projection p) : Piece p 1 := ⟨hp,mul_one _,one_mul _⟩

omit [WStarAlgebra M] in
private theorem oneProj : Projection (1 : M) := ⟨one_mul _,star_one _⟩

theorem meet_in (hh : Projection h) (hp : Piece p h) (hq : Piece q h) :
    ∃ m, Piece m p ∧ Piece m q ∧ (∀ u, Piece u p → Piece u q → Piece u m) ∧
      F.tr p - F.tr m = F.rk ((1-q)*p) ∧ F.tr p + F.tr q - F.tr h ≤ F.tr m := by
  obtain ⟨m,hm,hz,ht,largest⟩ := kernelIn F hp.proj (1-q)
  rw [sub_mul,one_mul] at hz
  have bound := F.rk_mul_left (h-q) p
  rw [F.rk_proj (hq.compl hh).proj,map_sub,sub_mul,hp.left] at bound
  refine ⟨m,hm,subOfFix hm.proj hq.proj (sub_eq_zero.mp hz).symm,?_,?_,?_⟩
  · exact fun u hu hv => largest u hu (by rw [sub_mul,one_mul,hv.left,sub_self])
  · rw [ht,sub_sub_cancel]
  · rw [ht,sub_mul,one_mul]
    linarith only [bound]

theorem meet (hp : Projection p) (hq : Projection q) :
    ∃ m, Piece m p ∧ Piece m q ∧ (∀ u, Piece u p → Piece u q → Piece u m) ∧
      F.tr p - F.tr m = F.rk ((1-q)*p) ∧ F.tr p + F.tr q - 1 ≤ F.tr m := by
  simpa only [F.traceFacts.one] using meet_in F oneProj (belowOne hp) (belowOne hq)

theorem join (hp : Projection p) (hq : Projection q) :
    ∃ j, ProjSup {p,q} j ∧ F.tr j = F.tr q + F.rk ((1-q)*p) ∧ F.tr j ≤ F.tr p + F.tr q := by
  let extra := F.ls ((1-q)*p)
  have spec : Left ((1-q)*p) extra := F.ls_spec _
  have hc := (belowOne hq).compl oneProj
  have he := spec.least _ hc.proj (by rw [← mul_assoc,hc.proj.sq])
  have hj := ((belowOne hq).grow he oneProj).proj
  have ep : extra*p = (1-q)*p := (he.cutleft p).symm.trans spec.fix
  have eq : extra*q = 0 := by
    have fix := he.right
    rw [mul_sub,mul_one] at fix
    exact sub_eq_self.mp fix
  refine ⟨q+extra,⟨hj,?_,?_⟩,map_add _ _ _,?_⟩
  · intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu
    · apply subOfFix hp hj
      rw [add_mul,ep,sub_mul,one_mul,add_sub_cancel]
    · obtain rfl := Set.mem_singleton_iff.mp hu
      apply subOfFix hq hj
      rw [add_mul,hq.sq,eq,add_zero]
  · intro upper hu hall
    have pu := hall p (by simp)
    have qu := hall q (by simp)
    have eu := spec.least upper hu (by rw [sub_mul,one_mul,mul_sub,pu.left,← mul_assoc,qu.left])
    exact subOfFix hj hu (by rw [mul_add,qu.left,eu.left])
  · have bound := F.rk_mul_right (1-q) p
    rw [F.rk_proj hp] at bound
    rw [map_add,add_comm (F.tr p)]
    exact add_le_add le_rfl bound

theorem avoid_operators (hD : Projection D) (X : Fin l → M) :
    ∃ D₀, Piece D₀ D ∧ (∀ j, X j * D₀ = 0) ∧ F.tr D - ∑ j, F.rk (X j * D) ≤ F.tr D₀ := by
  induction l with
  | zero => exact ⟨D,⟨hD,hD.sq,hD.sq⟩,fun j => Fin.elim0 j,by simp⟩
  | succ n ih =>
    obtain ⟨source,hs,hzero,budget⟩ := ih (fun j => X j.succ)
    obtain ⟨cut,hc,hfirst,ht,_⟩ := kernelIn F hs.proj (X 0)
    refine ⟨cut,hc.trans hs,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hfirst
      | succ i => rw [← hc.left,← mul_assoc,hzero i,zero_mul]
    · have bound := F.rk_mul_left (X 0 * D) source
      rw [mul_assoc,hs.left] at bound
      rw [Fin.sum_univ_succ,ht,add_comm,← sub_sub]
      exact sub_le_sub budget bound

theorem avoid_projections (hD : Projection D) (f : Fin l → M) (hf : ∀ j, Projection (f j)) :
    ∃ D₀, Piece D₀ D ∧ (∀ j, f j * D₀ = 0) ∧ (∀ j, D₀ * f j = 0) ∧
      F.tr D - ∑ j, F.tr (f j) ≤ F.tr D₀ := by
  obtain ⟨cut,hc,hzero,budget⟩ := avoid_operators F hD f
  refine ⟨cut,hc,hzero,?_,le_trans (sub_le_sub_left ?_ _) budget⟩
  · intro j
    simpa only [star_mul,hc.proj.sa,(hf j).sa,star_zero] using congrArg star (hzero j)
  · exact Finset.sum_le_sum fun j _ => (F.rk_mul_left (f j) D).trans_eq (F.rk_proj (hf j))

section Spectral

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

omit [WStarAlgebra M] in
private theorem positiveChi (x : M) : ValidBorel x (chi (Set.Ioi 0)) := by
  refine ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const,1,fun t _ => ?_⟩
  unfold chi
  split <;> simp

private theorem spectral_zero {y : M} (hz : x*y = 0) :
    F.spectral (star x*x) (Set.Ioi 0) * y = 0 := by
  have sa : star (star x*x) = star x*x := by rw [star_mul,star_star]
  have eq : star x*x*y = y*0 := by rw [mul_assoc,hz,mul_zero,mul_zero]
  have he := F.borel.intertwine sa (star_zero M) eq (positiveChi _) (positiveChi _)
  change F.spectral (star x*x) (Set.Ioi 0) * y = y * F.fc 0 (chi (Set.Ioi 0)) at he
  rw [he,F.fc_zero (positiveChi (0:M)).1]
  simp [chi]

theorem rs_spectral (x : M) : F.rs x = F.spectral (star x*x) (Set.Ioi 0) := by
  let square := star x*x
  let pos := chi (Set.Ioi 0)
  let proj := F.spectral square (Set.Ioi 0)
  have sa : star square = square := by simp [square]
  have hp : Projection proj := F.spectral_proj sa measurableSet_Ioi
  have coord : ValidBorel square (fun t => (t:ℂ)) :=
    ⟨Complex.measurable_ofReal,‖square‖,fun t ht => by simpa using ht⟩
  have neg : ValidBorel square (fun _ => (-1:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  have diff : ValidBorel square (fun t => pos t + -1) := by
    refine ⟨(positiveChi square).1.add measurable_const,1+‖(-1:ℂ)‖,fun t _ => ?_⟩
    apply (norm_add_le _ _).trans
    refine add_le_add ?_ le_rfl
    unfold pos chi
    split <;> simp
  have prod : ValidBorel square (fun t => (t:ℂ) * (pos t + -1)) := by
    obtain ⟨bound,hbound⟩ := diff.2
    refine ⟨coord.1.mul diff.1,‖square‖*bound,fun t ht => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (by simpa using ht) (hbound t ht) (norm_nonneg _) (norm_nonneg _)
  have nonneg := F.borel.pos sa prod (by
    intro t _
    by_cases ht : 0 < t
    · simp [pos,chi,ht]
    · simp [pos,chi,ht,le_of_not_gt ht])
  rw [F.borel.prod sa coord diff,F.borel.coord sa,F.borel.sum sa (positiveChi square) neg,
    F.borel.scalar sa,neg_one_smul,← sub_eq_add_neg] at nonneg
  have le : square ≤ square*proj := by
    apply sub_nonneg.mp
    change Pos (square*(proj-1)) at nonneg
    rw [mul_sub,mul_one] at nonneg
    obtain ⟨root,he⟩ := nonneg
    rw [he]
    exact star_mul_self_nonneg root
  have fix : x*proj = x := by
    have hz : x*(1-proj) = 0 := by
      apply (CStarRing.star_mul_self_eq_zero_iff _).mp
      apply le_antisymm _ (star_mul_self_nonneg _)
      rw [star_mul,mul_assoc,← mul_assoc (star x),← mul_assoc]
      apply (conjugate_le_conjugate le (1-proj)).trans
      rw [mul_assoc,mul_assoc, mul_sub proj,mul_one,hp.sq,sub_self,mul_zero,mul_zero]
    rw [mul_sub,mul_one] at hz
    exact (sub_eq_zero.mp hz).symm
  have sub := (F.rs_spec x).least proj hp fix
  have hz : proj * (1-F.rs x) = 0 := spectral_zero F (by
    rw [mul_sub,mul_one,(F.rs_spec x).fix,sub_self])
  rw [mul_sub,mul_one,sub_eq_zero] at hz
  exact sub.left.symm.trans hz.symm

theorem ls_spectral (x : M) : F.ls x = F.spectral (x*star x) (Set.Ioi 0) := by
  simpa only [← F.ls_star,star_star] using rs_spectral F (star x)

end Spectral

theorem rk_mul_left_of_rs (hr : F.rs (b*h) = h) (hx : h*x = x) : F.rk (b*x) = F.rk x := by
  have spec := F.rs_spec (b*x)
  have hz : b*h*(x*(1-F.rs (b*x))) = 0 := by
    rw [mul_assoc,← mul_assoc h,hx,← mul_assoc,mul_sub,mul_one,spec.fix,sub_self]
  have zero := spectral_zero F hz
  rw [← rs_spectral,hr,← mul_assoc,hx,mul_sub,mul_one,sub_eq_zero] at zero
  apply le_antisymm (F.rk_mul_right _ _)
  rw [F.rk_right x,F.rk_right (b*x)]
  exact F.piece_trace ((F.rs_spec x).least _ spec.proj zero.symm) spec.proj

theorem rk_mul_right_of_rs (hh : Projection h) (hb : InCorner h b)
    (hr : F.rs (b*h) = h) (hx : x*h = x) : F.rk (x*b) = F.rk x := by
  rw [hb.2] at hr
  have hl := (F.ls_spec b).least h hh hb.1
  have full := F.piece_eq hl hh ((support_trace F b).trans (congrArg F.tr hr))
  have hs : star b*h = star b := by simpa only [star_mul,hh.sa] using congrArg star hb.1
  have ht : F.rs (star b*h) = h := by rw [hs,← F.ls_star,star_star,full]
  rw [← F.rk_star (x*b),star_mul,← F.rk_star x]
  exact rk_mul_left_of_rs F ht (by simpa only [star_mul,hh.sa] using congrArg star hx)

theorem rs_eq_iff (hh : Projection h) (b : M) :
    F.rs (b*h) = h ↔ ∀ u, Piece u h → b*u = 0 → u = 0 := by
  obtain ⟨k,hk,hz,ht,largest⟩ := kernelIn F hh b
  rw [F.rk_right] at ht
  constructor
  · intro hr u hu bu
    have zero := F.proj_zero hk.proj (by rw [ht,hr,sub_self])
    simpa only [zero,mul_zero] using (largest u hu bu).right.symm
  · intro noKernel
    rw [noKernel k hk hz,map_zero] at ht
    have sub := (F.rs_spec (b*h)).least h hh (by rw [mul_assoc,hh.sq])
    exact F.piece_eq sub hh (sub_eq_zero.mp ht.symm).symm

def RankRules (σ : M →ₗ[ℝ] ℝ) (rank : M → ℝ) : Prop :=
  (∀ x, rank x = σ (F.ls x) ∧ rank x = σ (F.rs x)) ∧
  (∀ x, rank (star x) = rank x) ∧
  (∀ x y, rank (x*y) ≤ min (rank x) (rank y)) ∧
  (∀ x y, rank (x+y) ≤ rank x + rank y) ∧
  (∀ {D}, Projection D → ∀ x, ∃ k, Piece k D ∧ x*k = 0 ∧ σ k = σ D - rank (x*D) ∧
    ∀ u, Piece u D → x*u = 0 → Piece u k) ∧
  (∀ {h p q}, Projection h → Piece p h → Piece q h →
    ∃ m, Piece m p ∧ Piece m q ∧ (∀ u, Piece u p → Piece u q → Piece u m) ∧
      σ p - σ m = rank ((1-q)*p) ∧ σ p + σ q - σ h ≤ σ m) ∧
  (∀ {p q}, Projection p → Projection q → ∃ j, ProjSup {p,q} j ∧
    σ j = σ q + rank ((1-q)*p) ∧ σ j ≤ σ p + σ q) ∧
  (∀ {l : ℕ} {D}, Projection D → ∀ X : Fin l → M,
    ∃ D₀, Piece D₀ D ∧ (∀ j, X j * D₀ = 0) ∧ σ D - ∑ j, rank (X j * D) ≤ σ D₀) ∧
  (∀ {l : ℕ} {D}, Projection D → ∀ f : Fin l → M, (∀ j, Projection (f j)) →
    ∃ D₀, Piece D₀ D ∧ (∀ j, f j * D₀ = 0) ∧ (∀ j, D₀ * f j = 0) ∧
      σ D - ∑ j, σ (f j) ≤ σ D₀) ∧
  (∀ {h b x}, F.rs (b*h) = h → h*x = x → rank (b*x) = rank x) ∧
  (∀ {h b x}, Projection h → InCorner h b → F.rs (b*h) = h → x*h = x → rank (x*b) = rank x)

theorem rank_rules : RankRules F F.tr F.rk :=
  ⟨fun x => ⟨rfl,support_trace F x⟩,rk_star F,rk_mul_le_min F,rk_add F,
    fun hd => kernelIn F hd,fun hh hp hq => meet_in F hh hp hq,fun hp hq => join F hp hq,
    fun hd => avoid_operators F hd,fun hd => avoid_projections F hd,
    fun hr hx => rk_mul_left_of_rs F hr hx,fun hh hb hr hx => rk_mul_right_of_rs F hh hb hr hx⟩

theorem corner_rules (hh : Projection h) (hne : h ≠ 0) :
    F.cornerTr h h = 1 ∧ KernelSlice (F.cornerTr h) ∧
    RankRules F (F.cornerTr h) (fun x => F.cornerTr h (F.ls x)) := by
  have ht := F.proj_pos hh hne
  have scaled (x : M) : F.cornerTr h (F.ls x) = F.rk x / F.tr h := F.cornerTr_apply _ _
  have scale_le {a b : ℝ} (hab : a ≤ b) := div_le_div_of_nonneg_right hab ht.le
  dsimp only [RankRules]
  refine ⟨by rw [F.cornerTr_apply,div_self ht.ne'],?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro p q hp hq x t ht0 hu
    rw [F.cornerTr_apply,F.cornerTr_apply,← sub_div,le_div_iff₀ ht] at hu
    obtain ⟨u,hu',mass,hz⟩ := kernelSlice F hp hq x _ (mul_nonneg ht0 ht.le) hu
    exact ⟨u,hu',by rw [F.cornerTr_apply,mass,mul_div_cancel_right₀ _ ht.ne'],hz⟩
  · intro x
    exact ⟨rfl,by rw [scaled,F.rk_right,F.cornerTr_apply]⟩
  · intro x
    rw [scaled,scaled,rk_star]
  · intro x y
    rw [scaled,scaled,scaled,min_div_div_right ht.le]
    exact scale_le (rk_mul_le_min F x y)
  · intro x y
    rw [scaled,scaled,scaled,← add_div]
    exact scale_le (rk_add F x y)
  · intro D hd x
    obtain ⟨k,hk,hz,mass,largest⟩ := kernelIn F hd x
    exact ⟨k,hk,hz,by rw [scaled,F.cornerTr_apply,F.cornerTr_apply,mass,sub_div],largest⟩
  · intro unit p q hu hp hq
    obtain ⟨m,mp,mq,largest,mass,bound⟩ := meet_in F hu hp hq
    refine ⟨m,mp,mq,largest,?_,?_⟩
    · rw [scaled,F.cornerTr_apply,F.cornerTr_apply,← sub_div,mass]
    · simpa only [F.cornerTr_apply,sub_div,add_div] using scale_le bound
  · intro p q hp hq
    obtain ⟨j,hj,mass,bound⟩ := join F hp hq
    refine ⟨j,hj,?_,?_⟩
    · rw [scaled,F.cornerTr_apply,F.cornerTr_apply,mass,add_div]
    · simpa only [F.cornerTr_apply,add_div] using scale_le bound
  · intro l D hd X
    obtain ⟨cut,hc,hz,bound⟩ := avoid_operators F hd X
    refine ⟨cut,hc,hz,?_⟩
    simpa only [F.cornerTr_apply,II1.rk,sub_div,Finset.sum_div] using scale_le bound
  · intro l D hd f hf
    obtain ⟨cut,hc,hz,hz',bound⟩ := avoid_projections F hd f hf
    refine ⟨cut,hc,hz,hz',?_⟩
    simpa only [F.cornerTr_apply,sub_div,Finset.sum_div] using scale_le bound
  · intro unit b x hr hx
    rw [scaled,scaled,rk_mul_left_of_rs F hr hx]
  · intro unit b x hu hb hr hx
    rw [scaled,scaled,rk_mul_right_of_rs F hu hb hr hx]

theorem result : RectPolar M ∧ KernelSlice F.tr ∧
    (∀ x, F.ls x = F.spectral (x*star x) (Set.Ioi 0) ∧ F.rs x = F.ls (star x)) ∧
    RankRules F F.tr F.rk ∧
    (∀ {p q : M}, Projection p → Projection q →
      ∃ m, Piece m p ∧ Piece m q ∧ (∀ u, Piece u p → Piece u q → Piece u m) ∧
        F.tr p - F.tr m = F.rk ((1-q)*p) ∧ F.tr p + F.tr q - 1 ≤ F.tr m) ∧
    (∀ {h : M}, Projection h → ∀ b, F.rs (b*h) = h ↔ ∀ u, Piece u h → b*u = 0 → u = 0) ∧
    (∀ {h : M}, Projection h → h ≠ 0 → F.cornerTr h h = 1 ∧ KernelSlice (F.cornerTr h) ∧
      RankRules F (F.cornerTr h) (fun x => F.cornerTr h (F.ls x))) :=
  ⟨rectPolar F,kernelSlice F,fun x => ⟨ls_spectral F x,(F.ls_star x).symm⟩,
    rank_rules F,fun hp hq => meet F hp hq,fun hh => rs_eq_iff F hh,fun hh => corner_rules F hh⟩

end Compression.Work.U06
