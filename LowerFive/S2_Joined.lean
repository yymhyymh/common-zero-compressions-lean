import LowerFive.S2_Rows

/-! Reduction of mixed moments to powers of a single compression.
All products below are evaluated in the ambient algebra. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


section
variable {w b c v a d x y : M}

def sand (b c : M) (n : ℕ) := (comp b c)^n*b

omit [WStarAlgebra M] in
theorem sand_corner (hb : Projection b) (c : M) (n : ℕ) : InCorner b (sand b c n) := by
  constructor
  · cases n with
    | zero => simp [sand,hb.sq]
    | succ n => rw [sand,pow_succ',← mul_assoc,← mul_assoc,(corner_comp hb _).1]
  · rw [sand,mul_assoc,hb.sq]

omit [WStarAlgebra M] in
theorem sand_pow (hb : Projection b) (c : M) (n : ℕ) :
    sand b c (n+1) = (comp b c)^(n+1) := by
  rw [sand,pow_succ,mul_assoc,(corner_comp hb c).2]

omit [WStarAlgebra M] in
theorem sand_next (hb : Projection b) (c : M) (n : ℕ) :
    b*(c*sand b c n) = sand b c (n+1) := by
  calc
    _ = (b*c*b)*sand b c n := by rw [mul_assoc (b*c), (sand_corner hb c n).1,mul_assoc]
    _ = _ := by rw [sand,sand,pow_succ',comp,mul_assoc (b*c*b)]

theorem sand_trace (F : II1 M) (hb : Projection b) (c : M) (n : ℕ) :
    F.tau (c*sand b c n) = F.tau (sand b c (n+1)) := by
  rw [← sand_next hb,F.cyclic b,mul_assoc,(sand_corner hb c n).2]

theorem sand_trace_both (F : II1 M) (hb : Projection b) (hc : Projection c) (n : ℕ) :
    F.tau (c*(sand b c n*c)) = F.tau (sand b c (n+1)) := by
  rw [← mul_assoc,F.cyclic _ c,← mul_assoc,hc.sq,sand_trace F hb]

inductive Joined (w b c v a d : M) : M → M → Prop where
  | unit : Joined w b c v a d w v
  | right : Joined w b c v a d c d
  | base (n : ℕ) : Joined w b c v a d (sand b c n) (sand a d n)
  | pre (n : ℕ) : Joined w b c v a d (c*sand b c n) (d*sand a d n)
  | post (n : ℕ) : Joined w b c v a d (sand b c n*c) (sand a d n*d)
  | both (n : ℕ) : Joined w b c v a d (c*(sand b c n*c)) (d*(sand a d n*d))
  | sub {x y z t} : Joined w b c v a d x y → Joined w b c v a d z t →
      Joined w b c v a d (x-z) (y-t)
  | smul (r : ℂ) {x y} : Joined w b c v a d x y → Joined w b c v a d (r • x) (r • y)

omit [WStarAlgebra M] in
theorem Joined.left : Joined w b c v a d b a := by
  simpa [sand] using (Joined.base (w:=w) (b:=b) (c:=c) (v:=v) (a:=a) (d:=d) 0)

omit [WStarAlgebra M] in
theorem Joined.mul_first (hb : Piece b w) (ha : Piece a v) (h : Joined w b c v a d x y) :
    Joined w b c v a d (b*x) (a*y) := by
  induction h with
  | unit => rw [hb.right,ha.right]; exact .left
  | right => simpa [sand] using (Joined.post (w:=w) (b:=b) (c:=c) (v:=v) (a:=a) (d:=d) 0)
  | base n => rw [(sand_corner hb.proj _ _).1,(sand_corner ha.proj _ _).1]; exact .base _
  | pre n => rw [sand_next hb.proj,sand_next ha.proj]; exact .base _
  | post n =>
    rw [← mul_assoc,← mul_assoc,(sand_corner hb.proj _ _).1,(sand_corner ha.proj _ _).1]
    exact .post _
  | both n =>
    rw [← mul_assoc c,← mul_assoc d,← mul_assoc b,← mul_assoc a,sand_next hb.proj,sand_next ha.proj]
    exact .post _
  | sub _ _ h k => rw [mul_sub,mul_sub]; exact .sub h k
  | smul r _ h => rw [mul_smul_comm,mul_smul_comm]; exact .smul r h

omit [WStarAlgebra M] in
theorem Joined.mul_second (hc : Piece c w) (hd : Piece d v) (h : Joined w b c v a d x y) :
    Joined w b c v a d (c*x) (d*y) := by
  induction h with
  | unit => rw [hc.right,hd.right]; exact .right
  | right => rw [hc.proj.sq,hd.proj.sq]; exact .right
  | base n => exact .pre _
  | pre n => rw [← mul_assoc,← mul_assoc,hc.proj.sq,hd.proj.sq]; exact .pre _
  | post n => exact .both _
  | both n => rw [← mul_assoc c c,← mul_assoc d d,hc.proj.sq,hd.proj.sq]; exact .both _
  | sub _ _ h k => rw [mul_sub,mul_sub]; exact .sub h k
  | smul r _ h => rw [mul_smul_comm,mul_smul_comm]; exact .smul r h

omit [WStarAlgebra M] in
theorem Joined.mul_unit (hw : Projection w) (hv : Projection v) (hb : Piece b w) (ha : Piece a v)
    (hc : Piece c w) (hd : Piece d v) (h : Joined w b c v a d x y) : w*x=x ∧ v*y=y := by
  have h₁ (n) : w*sand b c n=sand b c n := by
    rw [← (sand_corner hb.proj c n).1,← mul_assoc,hb.left]
  have h₂ (n) : v*sand a d n=sand a d n := by
    rw [← (sand_corner ha.proj d n).1,← mul_assoc,ha.left]
  induction h with
  | unit => exact ⟨hw.sq,hv.sq⟩
  | right => exact ⟨hc.left,hd.left⟩
  | base n => exact ⟨h₁ n,h₂ n⟩
  | pre n | both n => rw [← mul_assoc w,← mul_assoc v,hc.left,hd.left]; exact ⟨rfl,rfl⟩
  | post n => rw [← mul_assoc w,← mul_assoc v,h₁,h₂]; exact ⟨rfl,rfl⟩
  | sub _ _ h k => simp only [mul_sub,h.1,k.1,h.2,k.2,and_self]
  | smul r _ h => simp only [mul_smul_comm,h.1,h.2,and_self]

theorem Joined.trace (F : II1 M) (hb : Projection b) (ha : Projection a)
    (hc : Projection c) (hd : Projection d) {r : ℂ}
    (hw : F.tau w = r * F.tau v) (ht : F.tau c = r * F.tau d)
    (hp : ∀ n, F.tau (sand b c n) = r * F.tau (sand a d n))
    (h : Joined w b c v a d x y) : F.tau x = r * F.tau y := by
  induction h with
  | unit => exact hw
  | right => exact ht
  | base n => exact hp n
  | pre n => rw [sand_trace F hb,sand_trace F ha,hp]
  | post n => rw [F.cyclic _ c,F.cyclic _ d,sand_trace F hb,sand_trace F ha,hp]
  | both n => rw [sand_trace_both F hb hc,sand_trace_both F ha hd,hp]
  | sub _ _ h k => rw [map_sub,map_sub,h,k,mul_sub]
  | smul s _ h => rw [map_smul,map_smul,h,smul_eq_mul,smul_eq_mul,mul_left_comm]
end

variable {w b c a d : M}

omit [WStarAlgebra M] in
theorem joined_even (hw : Projection w) (hb : Piece b w) (hc : Piece c w)
    (ha : Projection a) (hd : Projection d) (p : ℂ) (n : ℕ) :
    Joined w b c 1 a d (((b-p • w)*(c-p • w))^(n+1))
      (((a-p • (1:M))*(d-p • (1:M)))^(n+1)) := by
  let X := (b-p • w)*(c-p • w)
  let Y := (a-p • (1:M))*(d-p • (1:M))
  have step {x y : M} (h : Joined w b c 1 a d x y) : Joined w b c 1 a d (X*x) (Y*y) := by
    have k := h.mul_second hc (piece_one hd)
    have k' := h.mul_unit hw proj_one hb (piece_one ha) hc (piece_one hd)
    have h' : Joined w b c 1 a d ((c-p • w)*x) ((d-p • (1:M))*y) := by
      rw [sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,k'.1,k'.2]
      exact k.sub (.smul p h)
    have k'' := h'.mul_unit hw proj_one hb (piece_one ha) hc (piece_one hd)
    unfold X Y
    rw [mul_assoc,mul_assoc (a-_),sub_mul (b:M),sub_mul (a:M),
      smul_mul_assoc,smul_mul_assoc,k''.1,k''.2]
    exact (h'.mul_first hb (piece_one ha)).sub (.smul p h')
  change Joined w b c 1 a d (X^(n+1)) (Y^(n+1))
  induction n with
  | zero =>
    have h := step (.unit)
    have hX : X*w = X := by
      unfold X
      rw [mul_assoc,sub_mul c,hc.right,smul_mul_assoc,hw.sq]
    rwa [hX,mul_one,← pow_one X,← pow_one Y] at h
  | succ n ih =>
    rw [pow_succ' X,pow_succ' Y]
    exact step ih

end Compression.LowerFive.Ch02_03_04
