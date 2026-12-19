import Balance

/- The reduction for FIVE starts before the two-rectangle argument.
   Here tr is always the global trace. The 0.45 in the book's side
   trace is 0.225 here. -/
namespace Compression.Book
noncomputable section
variable {M : Type*} [Ring M] [StarRing M] [Algebra ℝ M]
variable {tr : M →ₗ[ℝ] ℝ} {p q a b c w : M} {X : Fin 3 → M}

/-- Standard inputs for the actual finite von Neumann algebra. -/
def TraceCuts (tr : M →ₗ[ℝ] ℝ) : Prop :=
  ∀ {p : M}, Projection p → ∀ t : ℝ, 0 ≤ t → t ≤ tr p → ∃ u, Piece u p ∧ tr u=t

def RectPolar (M : Type*) [Ring M] [StarRing M] : Prop :=
  ∀ {p q : M}, Projection p → Projection q → ∀ x : M,
    ∃ v : M, Piece (star v*v) p ∧ Piece (v*star v) q ∧
      q*x*p*(star v*v)=q*x*p

theorem kernelSlice_of_cut_polar (T : TraceFacts tr) (cut : TraceCuts tr)
    (polar : RectPolar M) : KernelSlice tr := by
  intro p q hp hq x t ht hle
  obtain ⟨v,hr,hl,hx⟩ := polar hp hq x
  have tle := T.nonneg (hl.compl hq).proj
  rw [map_sub,T.cyclic v] at tle
  obtain ⟨u,hu,tu⟩ := cut (hr.compl hp).proj t ht (by rw [map_sub]; linarith)
  have nul : q*x*(p-star v*v) = 0 := by
    have k : q*x*(star v*v)=q*x*p := by
      rw [← hr.left,← mul_assoc,hx]
    rw [mul_sub,k,sub_self]
  exact ⟨u,hu.trans (hr.compl hp),tu,by rw [← hu.left,← mul_assoc,nul,zero_mul]⟩

omit [Algebra ℝ M] in
theorem Piece.restrict {x y : M} (h : Piece a b) (hz : x*y*b=0) : x*y*a=0 := by
  rw [← h.left,← mul_assoc,hz,zero_mul]

theorem avoid_four (K : KernelSlice tr) {u : M} (hu : Projection u)
    (big : (225:ℝ)/1000 < tr u) (ha : Projection a) (hb : Projection b)
    (ta : tr a < 1/2000) (tb : tr b < 1/2000) (y : M) (t : Fin 3 → M) :
    ∃ c, Piece c u ∧ tr c=22/100 ∧ a*y*c=0 ∧ ∀ i, b*t i*c=0 := by
  obtain ⟨u₁,h₁,t₁,k₁⟩ := K hu ha y (224/1000) (by norm_num) (by linarith)
  obtain ⟨u₂,h₂,t₂,k₂⟩ := K h₁.proj hb (t 0) (223/1000) (by norm_num) (by linarith)
  obtain ⟨u₃,h₃,t₃,k₃⟩ := K h₂.proj hb (t 1) (222/1000) (by norm_num) (by linarith)
  obtain ⟨d,h₄,t₄,k₄⟩ := K h₃.proj hb (t 2) (22/100) (by norm_num) (by linarith)
  have g := (h₄.trans h₃).trans h₂
  refine ⟨d,g.trans h₁,t₄,g.restrict k₁,?_⟩
  intro i
  fin_cases i
  · exact (h₄.trans h₃).restrict k₂
  · exact h₄.restrict k₃
  · exact k₄

/-- Input just after cutting the source by ker(VG), before the four other
    cuts. A and B are both lists in the SAME left corner pMp. -/
structure Thin (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) (p w : M)
    (A B : Fin 3 → M) (U V : M) : Prop where
  l : Side X p A
  r : Side X p B
  smallL : tr (A 2) < 1/2000
  smallR : tr (B 2) < 1/2000
  lr : ∀ i, B 2 * crossOp w p X i * A 2 = 0
  leL : Piece U (A 1)
  leR : Piece V (B 0)
  bigL : (225:ℝ)/1000 < tr U
  bigR : (225:ℝ)/1000 < tr V
  last : V * crossOp w p X 2 * U = 0

def RawFive (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) : Prop :=
  ∃ (p q w : M) (A B : Fin 3 → M) (U V : M),
    Chart X p q w ∧ Thin tr X p w A B U V

def RawSix (X : Fin 3 → M) : Prop :=
  ∃ (p q w : M) (A : Fin 3 → M), Chart X p q w ∧ Side X p A

theorem chartFive_of_thin (T : TraceFacts tr) (K : KernelSlice tr)
    (hX : SymInput tr X) (H : Chart X p q w)
    {A B : Fin 3 → M} {U V : M} (z : Thin tr X p w A B U V) :
    ChartFive tr X := by
  let t := crossOp w p X
  let Y := comp p (X 2)
  obtain ⟨c,hc,tc,oldL,cl⟩ := avoid_four K z.leL.proj z.bigL (z.l.proj 2)
    (z.r.proj 2) z.smallL z.smallR Y t
  obtain ⟨d,hd,td,oldR,dr⟩ := avoid_four K z.leR.proj z.bigR (z.r.proj 2)
    (z.l.proj 2) z.smallR z.smallL Y (fun i => star (t i))
  have x0 : 0 ≤ 1/10-tr (A 2) := by linarith [z.smallL]
  have y0 : 0 ≤ 1/10-tr (B 2) := by linarith [z.smallR]
  have room : (1/10-tr (A 2))+(1/10-tr (B 2)) < tr d := by
    linarith [T.nonneg (z.l.proj 2), T.nonneg (z.r.proj 2)]
  obtain ⟨u,v,hu,hv,tu,tv,k₀,k₁⟩ := two_maps K hc.proj hd.proj (tc.trans td.symm)
    (t 0) (t 1) x0 y0 room
  have hu' := hu.trans hc
  have hv' := hv.trans hd
  have all (i : Fin 3) : v*t i*u=0 := by
    fin_cases i
    · exact k₀
    · exact k₁
    · change v * t 2 * u = 0
      have aux : V*t 2*u=0 := hu'.restrict z.last
      simpa only [← mul_assoc,hv'.right,mul_zero] using congrArg (fun x => v*x) aux
  have cross (i : Fin 3) : (B 2 + v) * t i * (A 2 + u) = 0 := by
    have rev : v*t i*A 2=0 := by
      simpa only [star_mul,hv.proj.sa,(z.l.proj 2).sa,star_star,star_zero,mul_assoc]
        using congrArg star (hv.restrict (dr i))
    exact cross_four (z.lr i) (hu.restrict (cl i)) rev (all i)
  have a := z.l.shift_ok (show (1 : Fin 3) ≠ 2 by decide) (hu'.trans z.leL)
    (H.y_sa (hX 2).1) (hu.restrict oldL)
  have b := z.r.shift_ok (show (0 : Fin 3) ≠ 2 by decide) (hv'.trans z.leR)
    (H.y_sa (hX 2).1) (hv.restrict oldR)
  have tal : tr (shift A 1 2 u 2) = 1/10 := by
    change tr (A 2 + u)=_
    rw [map_add,tu]; abel
  have tbr : tr (shift B 0 2 v 2) = 1/10 := by
    change tr (B 2 + v)=_
    rw [map_add,tv]; abel
  obtain ⟨L,ll,tl,l₂⟩ := Side.keep_third T K hX H a tal
  obtain ⟨R,rr,tR,r₂⟩ := Side.keep_third T K hX H b tbr
  refine ⟨p,q,w,L,R,H,ll,rr,tl,tR,?_⟩
  intro i
  rw [l₂,r₂]
  exact cross i

/-- A small right support, not necessarily the least one. -/
def RankBelow (tr : M →ₗ[ℝ] ℝ) (x : M) (t : ℝ) : Prop :=
  ∃ r, Projection r ∧ x*r=x ∧ tr r<t

/-- Exactly the sufficient conditions on p.11 of the lower volume,
    expressed in global trace. The support witness suffices. -/
structure SmallPair (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) (p w : M)
    (A B : Fin 3 → M) (U V : M) : Prop where
  l : Side X p A
  r : Side X p B
  smallL : tr (A 2) < 1/2000
  smallR : tr (B 2) < 1/2000
  lr : ∀ i, B 2 * crossOp w p X i * A 2 = 0
  leL : Piece U (A 1)
  leR : Piece V (B 0)
  bigL : (23:ℝ)/100 < tr U
  bigR : (23:ℝ)/100 < tr V
  lowRank : RankBelow tr (V * crossOp w p X 2 * U) (1/200)

def Paired (tr : M →ₗ[ℝ] ℝ) (X : Fin 3 → M) : Prop :=
  ∃ (p q w : M) (A B : Fin 3 → M) (U V : M),
    Chart X p q w ∧ SmallPair tr X p w A B U V

theorem Paired.raw (K : KernelSlice tr) (h : Paired tr X) : RawFive tr X := by
  obtain ⟨p,q,w,A,B,U,V,H,z⟩ := h
  obtain ⟨r,hr,cover,t⟩ := z.lowRank
  obtain ⟨u,hu,tu,nu⟩ := K z.leL.proj hr 1 (tr U-tr r) (by linarith [z.bigL]) le_rfl
  rw [mul_one] at nu
  refine ⟨p,q,w,A,B,u,V,H,z.l,z.r,z.smallL,z.smallR,z.lr,hu.trans z.leL,z.leR,
    by linarith [z.bigL], by linarith [z.bigR],?_⟩
  calc
    _ = V * crossOp w p X 2 * U * u := by rw [mul_assoc _ U,hu.left]
    _ = 0 := by rw [← cover, mul_assoc _ r, nu, mul_zero]

variable [StarModule ℝ M]

theorem six_from_raw (T : TraceFacts tr) (cut : TraceCuts tr) (polar : RectPolar M)
    (build : ∀ X, SymInput tr X → RawSix X) : Target tr 6 := by
  apply target_six_of_chart T
  intro X hX
  obtain ⟨_,_,_,_,H,a⟩ := build X hX
  exact chartSix_of_unbalanced T (kernelSlice_of_cut_polar T cut polar) hX H a

theorem five_from_raw (T : TraceFacts tr) (cut : TraceCuts tr) (polar : RectPolar M)
    (build : ∀ X, SymInput tr X → RawFive tr X) : Target tr 5 := by
  apply target_five_of_chart T
  intro X hX
  obtain ⟨_,_,_,_,_,_,_,H,z⟩ := build X hX
  exact chartFive_of_thin T (kernelSlice_of_cut_polar T cut polar) hX H z

theorem five_from_paired (T : TraceFacts tr) (cut : TraceCuts tr) (polar : RectPolar M)
    (build : ∀ X, SymInput tr X → Paired tr X) : Target tr 5 :=
  five_from_raw T cut polar
    (fun X hX => Paired.raw (kernelSlice_of_cut_polar T cut polar) (build X hX))

#print axioms Paired.raw
#print axioms five_from_paired
#print axioms kernelSlice_of_cut_polar
#print axioms chartFive_of_thin
#print axioms six_from_raw
#print axioms five_from_raw
end
end Compression.Book
