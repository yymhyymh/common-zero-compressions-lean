import Facts.Core

/-! Standard results for an arbitrary tracial diffuse factor. No fixed block
count or simultaneous compression statement occurs among these inputs. -/
noncomputable section
namespace Compression.Library
open Compression.Book
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

/-- The polar decomposition uses support projections, not closed range. -/
structure Polar (x : M) where
  v : M
  a : M
  pos : Pos a
  sa : star a = a
  sq : a*a = star x*x
  fac : v*a = x
  unit : v*star v*v = v
  left : Left x (v*star v)
  right : Right x (star v*v)
  absSupport : Left a (star v*v)
  norm_eq : ‖a‖ = ‖x‖

namespace II1

/-- P01. Continuous range of the trace of projections in a II₁ factor. -/
axiom dimensionRange (F : II1 M) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
  ∃ p : M, Projection p ∧ F.tr p = t

/-- P02. Comparison by the trace, including the actual partial isometry. -/
axiom compareProj (F : II1 M) {p q : M} (hp : Projection p) (hq : Projection q)
    (hle : F.tr p ≤ F.tr q) : ∃ r v : M, Piece r q ∧ EquivBy p r v

/-- P03. Polar decomposition in the given algebra. -/
axiom polarExists (F : II1 M) (x : M) : Nonempty (Polar x)

/-- P04. Completeness of the projection lattice, including the empty set. -/
axiom supExists (F : II1 M) (S : Set M) (h : ∀ x ∈ S, Projection x) :
    ∃ p : M, ProjSup S p

variable (F : II1 M)
theorem trace_le_one {p : M} (hp : Projection p) : F.tr p ≤ 1 := by
  have h1 : Projection (1:M) := ⟨one_mul _, star_one _⟩
  rw [← F.traceFacts.one]
  exact F.piece_trace ⟨hp, mul_one _, one_mul _⟩ h1

theorem cuts : TraceCuts F.tr := by
  intro p hp t ht hu
  obtain ⟨e,he,et⟩ := F.dimensionRange t ht (hu.trans (F.trace_le_one hp))
  obtain ⟨r,v,hr,hv⟩ := F.compareProj he hp (by rw [et]; exact hu)
  exact ⟨r, hr, (F.trace_equiv hv).symm.trans et⟩

theorem equivOfTrace {p q : M} (hp : Projection p) (hq : Projection q)
    (he : F.tr p = F.tr q) : ∃ v : M, EquivBy p q v := by
  obtain ⟨r,v,hr,hv⟩ := F.compareProj hp hq he.le
  have hrq := F.piece_eq hr hq ((F.trace_equiv hv).symm.trans he)
  exact ⟨v, hrq ▸ hv⟩

def pol (x : M) : Polar x := Classical.choice (F.polarExists x)
def modulus (x : M) : M := (F.pol x).a
def ls (x : M) : M := (F.pol x).v * star (F.pol x).v
def rs (x : M) : M := star (F.pol x).v * (F.pol x).v
def rk (x : M) : ℝ := F.tr (F.ls x)

theorem ls_spec (x : M) : Left x (F.ls x) := (F.pol x).left
theorem rs_spec (x : M) : Right x (F.rs x) := (F.pol x).right

theorem rk_right (x : M) : F.rk x = F.tr (F.rs x) :=
  F.traceFacts.cyclic (F.pol x).v (star (F.pol x).v)

include F in
theorem rectPolar : RectPolar M := by
  intro p q hp hq x
  let a := q*x*p
  have h1 : a*p=a := by dsimp [a]; rw [mul_assoc,hp.sq]
  have h2 : q*a=a := by dsimp [a]; rw [← mul_assoc,← mul_assoc,hq.sq]
  let v := (F.pol a).v
  exact ⟨v, (F.rs_spec a).least p hp h1, (F.ls_spec a).least q hq h2, (F.rs_spec a).fix⟩

theorem kernelSlice : KernelSlice F.tr :=
  kernelSlice_of_cut_polar F.traceFacts F.cuts F.rectPolar

theorem rk_nonneg (x : M) : 0 ≤ F.rk x := F.traceFacts.nonneg (F.ls_spec x).proj
theorem rk_le_one (x : M) : F.rk x ≤ 1 := F.trace_le_one (F.ls_spec x).proj

theorem rk_proj {p : M} (hp : Projection p) : F.rk p = F.tr p := by
  have hl : Left p p := by
    refine ⟨hp,hp.sq,?_⟩
    intro q hq he
    exact ⟨hp, by simpa only [star_mul,hp.sa,hq.sa] using congrArg star he,he⟩
  rw [rk, left_unique (F.ls_spec p) hl]

theorem ls_star (x : M) : F.ls (star x) = F.rs x := by
  have r := F.rs_spec x
  refine left_unique (F.ls_spec (star x)) ⟨r.proj,?_,?_⟩
  · simpa only [star_mul,r.proj.sa] using congrArg star r.fix
  · intro q hq h
    apply r.least q hq
    simpa only [star_mul,hq.sa,star_star] using congrArg star h

theorem rk_star (x : M) : F.rk (star x) = F.rk x := by
  rw [F.rk_right x, rk, F.ls_star]

theorem rk_mul_left (x y : M) : F.rk (x*y) ≤ F.rk x := by
  apply F.piece_trace _ (F.ls_spec x).proj
  apply (F.ls_spec (x*y)).least _ (F.ls_spec x).proj
  rw [← mul_assoc, (F.ls_spec x).fix]

theorem rk_mul_right (x y : M) : F.rk (x*y) ≤ F.rk y := by
  rw [← F.rk_star (x*y),star_mul,← F.rk_star y]
  exact F.rk_mul_left _ _

/-- The exact kernel cut inside a chosen source. -/
theorem kernelIn {p : M} (hp : Projection p) (x : M) :
    ∃ k, Piece k p ∧ x*k=0 ∧ F.tr k = F.tr p - F.rk (x*p) ∧
      ∀ u, Piece u p → x*u=0 → Piece u k := by
  let r := F.rs (x*p)
  have hr := F.rs_spec (x*p)
  have rp : Piece r p := hr.least p hp (by rw [mul_assoc,hp.sq])
  refine ⟨p-r, rp.compl hp, ?_, ?_, ?_⟩
  · have h : x*r=x*p := by
      calc
        x*r = x*(p*r) := by rw [rp.left]
        _ = x*p*r := (mul_assoc _ _ _).symm
        _ = x*p := hr.fix
    rw [mul_sub,h,sub_self]
  · rw [map_sub,F.rk_right]
  · intro u hu hz
    have ru : r*u=0 := by
      have e := hu.compl hp
      have hx : x*p*(p-u)=x*p := by
        rw [mul_assoc, mul_sub, hp.sq, hu.left, mul_sub, hz,sub_zero]
      have hl : r*(p-u)=r := (hr.least _ e.proj hx).right
      rw [mul_sub,rp.right] at hl
      exact sub_eq_self.mp hl
    have ur : u*r=0 := by
      simpa only [star_mul, hu.proj.sa, rp.proj.sa, star_zero] using congrArg star ru
    exact ⟨hu.proj, by rw [mul_sub,hu.right,ur,sub_zero],by rw [sub_mul,hu.left,ru,sub_zero]⟩

theorem rk_add (x y : M) : F.rk (x+y) ≤ F.rk x + F.rk y := by
  let p := 1 - F.ls x
  have oneP : Projection (1:M) := ⟨one_mul _, star_one _⟩
  have sub : Piece (F.ls x) 1 := ⟨(F.ls_spec x).proj, mul_one _, one_mul _⟩
  have hp : Projection p := (sub.compl oneP).proj
  let r := F.ls (p*y)
  have hr : Piece r p := (F.ls_spec (p*y)).least p hp (by rw [← mul_assoc,hp.sq])
  have h' := sub.grow hr oneP
  have eq : F.ls x * r = 0 := by
    have hx : F.ls x*p = 0 := by
      dsimp [p]
      rw [mul_sub,mul_one,(F.ls_spec x).proj.sq,sub_self]
    calc
      F.ls x*r = F.ls x*(p*r) := by rw [hr.left]
      _ = 0 := by rw [← mul_assoc,hx,zero_mul]
  have rx : r * F.ls x = 0 := by
    simpa only [star_mul,hr.proj.sa,sub.proj.sa,star_zero] using congrArg star eq
  have hy : r*y=p*y := by
    calc
      r*y = r*(p*y) := by rw [← mul_assoc,hr.right]
      _ = p*y := (F.ls_spec (p*y)).fix
  have hsum : (F.ls x+r)*(x+y)=x+y := by
    have z : r*x=0 := by
      calc
        r*x = r*(F.ls x*x) := by rw [(F.ls_spec x).fix]
        _ = 0 := by rw [← mul_assoc,rx,zero_mul]
    rw [mul_add,add_mul,add_mul,z,(F.ls_spec x).fix,hy]
    dsimp only [p]
    rw [sub_mul,one_mul,add_zero,add_sub_cancel]
  have hle := F.piece_trace ((F.ls_spec (x+y)).least _ h'.proj hsum) h'.proj
  rw [map_add] at hle
  exact hle.trans (add_le_add le_rfl (F.rk_mul_right p y))

end II1
end Compression.Library
end
