import LowerFive.S2_Closure

/-! The off-diagonal polar isometry and the paired top spectral cut. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]

variable (F : II1 M) {b c E x y : M}

omit [WStarAlgebra M] in
theorem zero_star_mul (h : star x*x = 0) : x = 0 := by
  have e : ‖star x*x‖ = ‖x‖ * ‖x‖ := CStarRing.norm_star_mul_self
  rw [h,norm_zero] at e
  exact norm_eq_zero.mp (by nlinarith)

theorem zero_kernel (y : M) : F.spectral (y*star y) {0} * y = 0 := by
  have hs : star (y*star y) = y*star y := by simp
  let p := F.spectral (y*star y) {0}
  have hp : Projection p := F.spectral_proj hs (measurableSet_singleton _)
  have he : (y*star y)*p = 0 := by
    rw [show p = F.spectral (y*star y) {0} from rfl,spectral_eigen F hs,Complex.ofReal_zero,
      zero_smul]
  have hv : star y*p = 0 := by
    apply zero_star_mul
    rw [star_mul,hp.sa,star_star,mul_assoc,← mul_assoc y,he,mul_zero]
  simpa only [star_mul,hp.sa,star_star,star_zero] using congrArg star hv

theorem kill_ls (h : x*y = 0) : x * F.ls y = 0 := by
  have hs : star (y*star y) = y*star y := by simp
  let p := F.spectral (y*star y) {0}
  have hp : Projection p := F.spectral_proj hs (measurableSet_singleton _)
  have he : p * star x = star x := by
    apply spectral_fixes F hs 0
    rw [mul_assoc,← star_mul,h,star_zero,mul_zero,Complex.ofReal_zero,zero_smul]
  have hx : x*p = x := by simpa only [star_mul,hp.sa,star_star] using congrArg star he
  rw [← hx,mul_assoc,ls_annihilate F hp (zero_kernel F y),mul_zero]

theorem support_spectral (y : M) :
    F.ls y = F.spectral (y*star y) (cutSet (-‖y*star y‖-1)) := by
  let H := y*star y
  let s := -‖H‖-1
  have hs : star H = H := by simp [H]
  have ha := validChi H (measurable_cutSet s)
  have h0 := validChi H (measurableSet_singleton (0:ℝ))
  have hv : ValidBorel H (fun t => chi (cutSet s) t + chi {0} t) := by
    refine ⟨ha.1.add h0.1,1+1,fun t _ => ?_⟩
    exact (norm_add_le _ _).trans (add_le_add (valid_chi_bound _ _) (valid_chi_bound _ _))
  have he := F.borel.agree hs hv (g := fun _ => 1)
    ⟨measurable_const,_,fun _ _ => le_rfl⟩ (by
      intro t ht
      have hlt : s < t := by unfold s; linarith [(abs_le.mp ht).1]
      by_cases ht0 : t = 0 <;> simp [chi,cutSet,hlt,ht0])
  rw [F.borel.sum hs ha h0,F.borel.scalar hs,one_smul] at he
  change F.spectral H (cutSet s) + F.spectral H {0} = 1 at he
  have hk := (F.ls_spec y).proj
  have h1 : H*(1-F.ls y) = 0 := by
    have h2 : star y * F.ls y = star y := by simpa [hk.sa] using congrArg star (F.ls_spec y).fix
    rw [show H = y*star y from rfl,mul_assoc,mul_sub,mul_one,h2,sub_self,mul_zero]
  have ht : F.spectral H {0} * (1-F.ls y) = 1-F.ls y :=
    spectral_fixes F hs 0 (by simpa using h1)
  rw [mul_sub,mul_one,ls_annihilate F (F.spectral_proj hs (measurableSet_singleton _))
    (zero_kernel F y),sub_zero] at ht
  rw [ht] at he
  have hk' := eq_sub_of_add_eq he
  change F.ls y = F.spectral H (cutSet s)
  rw [hk',sub_sub_cancel]

def cross (b c : M) := (1-b)*c*b

omit [WStarAlgebra M] in
theorem cross_injective (hc : Projection c)
    (hp : DisjointRange b c) (hn : DisjointRange b (1-c))
    (u : M) (hu : b*u = u) (h : (1-b)*c*u = 0) : u = 0 := by
  rw [mul_assoc,sub_mul,one_mul,sub_eq_zero] at h
  have hc0 := hp (c*u) h.symm (by rw [← mul_assoc,hc.sq])
  exact hn u hu (by rw [sub_mul,one_mul,hc0,sub_zero])

theorem cross_rs (hc : Projection c)
    (hp : DisjointRange b c) (hn : DisjointRange b (1-c)) (hE : Piece E b) :
    F.rs ((1-b)*c*E) = E := by
  apply F.piece_eq ((F.rs_spec _).least _ hE.proj (by rw [mul_assoc,hE.proj.sq])) hE.proj
  rw [← F.rk_right]
  apply rank_of_injective F hE.proj
  intro u hu
  exact cross_injective hc hp hn u (by rw [← hu,← mul_assoc,hE.left])

theorem cross_spec (hb : Projection b) (hc : Projection c)
    (hp : DisjointRange b c) (hn : DisjointRange b (1-c)) (hE : Piece E b) :
    let y := (1-b)*c*E
    let f := F.ls y
    let V := (F.pol y).v
    Piece f (1-b) ∧ F.tr f = F.tr E ∧ EquivBy E f V := by
  have hr := cross_rs F hc hp hn hE
  have hm := ((piece_one hb).compl proj_one).proj
  let y := (1-b)*c*E
  have ht : F.tr (F.ls y) = F.tr E := (F.rk_right y).trans (congrArg F.tr hr)
  refine ⟨(F.ls_spec _).least _ hm ?_,ht,hr,rfl,?_,(F.pol y).unit⟩
  · rw [← mul_assoc,← mul_assoc,hm.sq]
  · change (F.pol y).v * E = (F.pol y).v
    rw [← show F.rs y = E from hr,II1.rs,← mul_assoc,(F.pol y).unit]

theorem paired_cut (hb : Projection b) (hc : Projection c)
    (hp : DisjointRange b c) (hn : DisjointRange b (1-c)) (hE : Piece E b)
    (hV : comp b c * E = E * comp b c) :
    let f := F.ls ((1-b)*c*E)
    let L := E+f
    Projection L ∧ Piece f (1-E) ∧ F.tr f = F.tr E ∧
    L*b = E ∧ b*L = E ∧ L*c = c*L := by
  let y := (1-b)*c*E
  let f := F.ls y
  let L := E+f
  obtain ⟨hf,ht,_⟩ := cross_spec F hb hc hp hn hE
  change Piece f (1-b) at hf
  have hbf : b*f = 0 := by
    have hh := hf.left
    rw [sub_mul,one_mul] at hh
    exact sub_eq_self.mp hh
  have hEf : E*f = 0 := by rw [← hE.right,mul_assoc,hbf,mul_zero]
  have hL : Projection L := merge_proj hE.proj hf.proj hEf
  have pE : Piece E L := piece_of_left hE.proj hL (by
    rw [show L = E+f from rfl,add_mul,hE.proj.sq,rev_prod hE.proj hf.proj hEf,add_zero])
  have pf : Piece f L := piece_of_left hf.proj hL
    (by rw [show L = E+f from rfl,add_mul,hEf,hf.proj.sq,zero_add])
  refine ⟨hL,piece_of_left hf.proj ((piece_one hE.proj).compl proj_one).proj
    (by rw [sub_mul,one_mul,hEf,sub_zero]),ht,?_,?_,?_⟩
  · change (E+f)*b = E
    rw [add_mul,hE.right,rev_prod hb hf.proj hbf,add_zero]
  · change b*(E+f) = E
    rw [mul_add,hE.left,hbf,add_zero]
  have hdiag : b*c*E = E*comp b c := by
    rw [← hV,comp,mul_assoc (b*c),hE.left]
  have heq : c*E = E*comp b c + y := by
    rw [← hdiag,show y = (1-b)*c*E from rfl,sub_mul,one_mul,sub_mul,add_sub_cancel]
  have hsum : L*y = y := by
    have hh : f*y=y := (F.ls_spec y).fix
    rw [← hh,← mul_assoc,pf.left]
  have hLC : L*(c*E) = c*E := by rw [heq,mul_add,← mul_assoc,pE.left,hsum]
  have hLf : L*c*f = c*f := by
    rw [← sub_eq_zero,← sub_mul]
    apply kill_ls F
    have hkill : (L*c-c)*E=0 := by rw [sub_mul,mul_assoc,hLC,sub_self]
    have hkill' : (L*c-c)*c=L*c-c := by rw [sub_mul,mul_assoc,hc.sq]
    change (L*c-c)*((1-b)*c*E) = 0
    rw [sub_mul (1:M) b c,one_mul,sub_mul c (b*c) E,hdiag,mul_sub,← mul_assoc,hkill',hkill,← mul_assoc,hkill,
      zero_mul,sub_zero]
  have hlc : L*c*L = c*L := by
    change L*c*(E+f) = c*(E+f)
    rw [mul_add,mul_add,hLf,mul_assoc,hLC]
  have hr : L*c*L = L*c := by
    simpa only [star_mul,hL.sa,hc.sa,← mul_assoc] using congrArg star hlc
  exact hr.symm.trans hlc

include F in
/-- Commuting with a positive square implies commuting with its root.
The cross commutator is skew-adjoint, and the two terms in the trace
of its anticommutator with the root are equal. -/
theorem commute_root {a v : M} (ha : Pos a) (sa : star a = a) (sv : star v = v)
    (h : a*a*v = v*(a*a)) : a*v = v*a := by
  let d := a*v-v*a
  have hsd : star d = -d := by rw [show d = a*v-v*a from rfl,star_sub,star_mul,star_mul,
    sa,sv,neg_sub]
  have he : a*d + d*a = 0 := by
    unfold d
    rw [mul_sub,sub_mul,← mul_assoc,h,mul_assoc v,mul_assoc a v]
    abel
  have ht : F.tr (star d*(a*d)) = 0 := by
    have he' := congrArg (fun z => F.tr (star d*z)) he
    dsimp only at he'
    rw [mul_add,map_add,mul_zero,map_zero,hsd,neg_mul,neg_mul,map_neg,map_neg,
      F.traceFacts.cyclic d (d*a),mul_assoc] at he'
    rw [hsd,neg_mul,map_neg]
    linarith
  obtain ⟨s,hs⟩ := ha
  have hz : s*d = 0 := by
    apply F.faithful
    rw [star_mul,mul_assoc,← mul_assoc (star s),← hs]
    exact ht
  have had : a*d = 0 := by rw [hs,mul_assoc,hz,mul_zero]
  have hda : d*a = 0 := by rwa [had,zero_add] at he
  have h0 : d = 0 := by
    apply F.faithful
    change F.tr (star d*d) = 0
    rw [hsd,neg_mul,map_neg,show d*d = d*(a*v-v*a) from rfl,mul_sub,← mul_assoc,hda,
      zero_mul,map_sub,map_zero,F.traceFacts.cyclic d (v*a),mul_assoc,had,mul_zero,map_zero]
    simp
  exact sub_eq_zero.mp h0

omit [WStarAlgebra M] in
theorem cross_square (hb : Projection b) (hc : Projection c) :
    star (cross b c)*cross b c = comp b c - (comp b c)*(comp b c) := by
  have hp := ((piece_one hb).compl proj_one).proj
  rw [cross,star_mul,star_mul,hp.sa,hb.sa,hc.sa,
    ← mul_assoc, ← mul_assoc, mul_assoc b _ (1-b),mul_assoc c (1-b),hp.sq,
    mul_sub c, mul_one,mul_sub,sub_mul,sub_mul, mul_assoc b c c, hc.sq,comp]
  simp only [mul_assoc]
  rw [← mul_assoc b b,hb.sq]

theorem polar_form (hb : Projection b) (hc : Projection c)
    (ht : F.tr b = 1/2)
    (hp : DisjointRange b c) (hn : DisjointRange b (1-c)) :
    let V := comp b c
    let a := F.modulus (cross b c)
    let u := (F.pol (cross b c)).v
    EquivBy b (1-b) u ∧ Pos a ∧ a*a = V-V*V ∧
      c = V + u*a + a*star u + u*(b-V)*star u := by
  let V := comp b c
  let a := F.modulus (cross b c)
  let u := (F.pol (cross b c)).v
  have hbb : Piece b b := ⟨hb,hb.sq,hb.sq⟩
  obtain ⟨hl,he,hev⟩ := cross_spec F hb hc hp hn hbb
  have hl' : F.ls (cross b c) = 1-b :=
    F.piece_eq hl ((piece_one hb).compl proj_one).proj (by rw [cross,he,map_sub,F.traceFacts.one,ht]; norm_num)
  have hu : EquivBy b (1-b) u := by
    change EquivBy b (F.ls (cross b c)) u at hev
    rwa [hl'] at hev
  have ha : a*a = V-V*V := (F.pol _).sq.trans (cross_square hb hc)
  have hsa : star a = a := (F.pol _).sa
  have hV := corner_comp hb c
  have hsv : star V = V := sa_comp hb hc.sa
  have hcomm : a*V = V*a := by
    apply commute_root F (a := a) (F.pol _).pos hsa hsv
    rw [ha,sub_mul,mul_sub,mul_assoc]
  have hab : b*a = a := by
    have ht := (F.pol (cross b c)).absSupport.fix
    change star u * u * a = a at ht
    rwa [hu.initial] at ht
  have heq : u*a = c*b - V := by
    change (F.pol (cross b c)).v * (F.pol (cross b c)).a = _
    rw [(F.pol _).fac,cross,sub_mul,one_mul,sub_mul]
    rfl
  have heq' : a*star u = b*c - V := by
    simpa only [star_mul,hsa,hc.sa,hb.sa,star_sub,hsv] using congrArg star heq
  have hdiag : (1-b)*c*u = u*(b-V) := by
    have hkill : ((1-b)*c*u-u*(b-V))*a = 0 := by
      have he : (1-b)*c*b=u*a := (F.pol (cross b c)).fac.symm
      have hv : (1-b)*c*V = u*a*V := by
        rw [← he, mul_assoc _ b V, show b*V = V from hV.1]
      rw [sub_mul,mul_assoc _ u a,heq,mul_sub,← mul_assoc,mul_assoc _ c c,hc.sq,
        he,hv,mul_assoc u (b-V) a,sub_mul,hab,← hcomm,mul_sub,← mul_assoc,sub_self]
    have hla : F.ls a = b := (left_unique (F.ls_spec _) (F.pol (cross b c)).absSupport).trans
      hu.initial
    have he := kill_ls F hkill
    rw [hla,sub_mul,mul_assoc _ u b,hu.onSrc,mul_assoc u (b-V) b,sub_mul b V b,hb.sq,show V*b=V from hV.2,
      sub_eq_zero] at he
    exact he
  refine ⟨hu,(F.pol _).pos,ha,?_⟩
  have hh : u*(b-V)*star u = (1-b)*c*(1-b) := by rw [← hdiag,mul_assoc,hu.final]
  rw [heq,heq',hh,sub_mul,one_mul,mul_sub,mul_one,sub_mul]
  change c = b*c*b + (c*b-b*c*b) + (b*c-b*c*b) + (c-b*c-(c*b-b*c*b))
  abel

end Compression.LowerFive.Ch02_03_04
