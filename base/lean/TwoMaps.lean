import LocalAlgebra

/- Two rectangles, with one kernel-cut interface.
   No meet or join of projections occurs in the inductive proof.
   See U04, U06, L02 in the accompanying Markdown. -/
namespace Compression.Book
noncomputable section
variable {M : Type*} [Ring M] [StarRing M] [Algebra ℝ M]

/-- Both projection identities are recorded, to avoid choosing an order on M. -/
structure Piece (e p : M) : Prop where
  proj : Projection e
  right : e*p=e
  left : p*e=e

/-- Analytic input: inside a source p, cut a piece of requested trace in
    the kernel of q*x*p. Not asserted here for arbitrary tr or rings. -/
def KernelSlice (tr : M →ₗ[ℝ] ℝ) : Prop :=
  ∀ {p q : M}, Projection p → Projection q → ∀ (x : M) (t : ℝ),
    0 ≤ t → t ≤ tr p - tr q → ∃ u, Piece u p ∧ tr u=t ∧ q*x*u=0

variable {tr : M →ₗ[ℝ] ℝ} {c d p q a b : M}

omit [Algebra ℝ M] in
theorem Piece.trans (h : Piece a p) (k : Piece p q) : Piece a q := by
  refine ⟨h.proj, ?_, ?_⟩
  · calc
      _ = (a*p)*q := by rw [h.right]
      _ = a := by rw [mul_assoc, k.right, h.right]
  · calc
      _ = q*(p*a) := by rw [h.left]
      _ = a := by rw [← mul_assoc, k.left, h.left]

omit [Algebra ℝ M] in
theorem Piece.compl (h : Piece a p) (hp : Projection p) : Piece (p-a) p := by
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [sub_mul,mul_sub,mul_sub,hp.sq,h.left,h.right,h.proj.sq,sub_self,sub_zero]
  · rw [star_sub,hp.sa,h.proj.sa]
  · rw [sub_mul,hp.sq,h.right]
  · rw [mul_sub,hp.sq,h.left]

omit [Algebra ℝ M] in
theorem Piece.grow (h : Piece a p) (k : Piece b (p-a)) (hp : Projection p) :
    Piece (a+b) p := by
  have hb := k.trans (h.compl hp)
  have hab : a*b=0 := by
    have t : a*(p-a) = 0 := by rw [mul_sub,h.right,h.proj.sq,sub_self]
    rw [← k.left,← mul_assoc,t,zero_mul]
  exact ⟨merge_proj h.proj k.proj hab, by rw [add_mul,h.right,hb.right],
    by rw [mul_add,h.left,hb.left]⟩

omit [Algebra ℝ M] in
theorem Piece.cutleft (h : Piece a p) (x : M) : a*(p*x)=a*x := by
  rw [← mul_assoc,h.right]

theorem KernelSlice.dual (K : KernelSlice tr) (hp : Projection p) (hq : Projection q)
    (x : M) (t : ℝ) (ht : 0 ≤ t) (hle : t ≤ tr p - tr q) :
    ∃ u, Piece u p ∧ tr u=t ∧ u*x*q=0 := by
  obtain ⟨u,h,hu,hz⟩ := K hp hq (star x) t ht hle
  refine ⟨u,h,hu,?_⟩
  simpa only [star_mul,star_star,h.proj.sa,hq.sa,star_zero,mul_assoc] using congrArg star hz

/-- R is the still unused target. The only part of P seen through S₂
    is represented by a single increment u, of trace at most δ. -/
def TwoState (tr : M →ₗ[ℝ] ℝ) (c d S₁ S₂ : M) (δ : ℝ) (j : ℕ) : Prop :=
  ∃ P R u : M, Piece P c ∧ Piece R d ∧ Projection u ∧
    tr P = (j:ℝ)*δ ∧ tr R = tr d - (j:ℝ)*δ ∧ tr u ≤ δ ∧
    R*S₁*P=0 ∧ R*S₂*P=R*S₂*u

theorem two_state (K : KernelSlice tr) (hc : Projection c) (hd : Projection d)
    (heq : tr c=tr d) (S₁ S₂ : M) {δ : ℝ} (hδ : 0 ≤ δ)
    (j : ℕ) (hj : (j:ℝ)*δ ≤ tr d) : TwoState tr c d S₁ S₂ δ j := by
  induction j with
  | zero =>
    have zero : Projection (0 : M) := ⟨by simp,by simp⟩
    refine ⟨0,d,0,⟨zero,zero_mul _,mul_zero _⟩,⟨hd,hd.sq,hd.sq⟩,zero,
      by simp,by simp,by simpa,by simp,rfl⟩
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hj
    obtain ⟨P,R,u,hP,hR,hu,tP,tR,tu,h₁,h₂⟩ := ih (by linarith)
    obtain ⟨R',hR',tR',r⟩ := K.dual hR.proj hu S₂ (tr d - ((j:ℝ)*δ + δ))
      (by linarith) (by linarith)
    have r₁ : R'*S₁*P=0 := by
      simpa only [← mul_assoc,hR'.right,mul_zero] using congrArg (fun x => R'*x) h₁
    have r₂ : R'*S₂*P=0 := by
      have e : R'*S₂*P=R'*S₂*u := by
        simpa only [← mul_assoc,hR'.right] using congrArg (fun x => R'*x) h₂
      exact e.trans r
    obtain ⟨v,hv,tv,g⟩ := K (hP.compl hc).proj hR'.proj S₁ δ hδ
      (by rw [map_sub]; linarith)
    refine ⟨P+v,R',v,hP.grow hv hc,hR'.trans hR,hv.proj,?_,?_,
      le_of_eq tv,?_,?_⟩
    · rw [map_add,tP,tv,Nat.cast_succ,add_mul,one_mul]
    · rw [tR',Nat.cast_succ,add_mul,one_mul]
    · rw [mul_add,r₁,g,zero_add]
    · rw [mul_add,r₂,zero_add]

theorem two_maps (K : KernelSlice tr) (hc : Projection c) (hd : Projection d)
    (heq : tr c=tr d) (S₁ S₂ : M) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hlt : x+y < tr d) :
    ∃ P Q, Piece P c ∧ Piece Q d ∧ tr P=x ∧ tr Q=y ∧ Q*S₁*P=0 ∧ Q*S₂*P=0 := by
  have hgap : 0 < tr d - (x+y) := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt (x / (tr d - (x+y)))
  have pos : 0 < (N:ℝ) := lt_of_le_of_lt (div_nonneg hx (le_of_lt hgap)) hN
  let δ := x / (N:ℝ)
  have hδ : 0 ≤ δ := div_nonneg hx (le_of_lt pos)
  have hsmall : δ < tr d - (x+y) := by
    apply (div_lt_iff₀ pos).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hgap).mp hN
  have hmass : (N:ℝ)*δ=x := mul_div_cancel₀ _ pos.ne'
  obtain ⟨P,R,u,hP,hR,hu,tP,tR,tu,h₁,h₂⟩ :=
    two_state K hc hd heq S₁ S₂ hδ N (by linarith)
  obtain ⟨Q,hQ,tQ,r⟩ := K.dual hR.proj hu S₂ y hy (by linarith)
  refine ⟨P,Q,hP,hQ.trans hR,tP.trans hmass,tQ,?_,?_⟩
  · simpa only [← mul_assoc,hQ.right,mul_zero] using congrArg (fun z => Q*z) h₁
  · have e : Q*S₂*P=Q*S₂*u := by
      simpa only [← mul_assoc,hQ.right] using congrArg (fun z => Q*z) h₂
    exact e.trans r

#print axioms two_maps

end
end Compression.Book
