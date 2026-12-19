import TwoMaps

/- Move one slice. The supplying block always hits its target.
   The other block can overshoot; already correct blocks are never changed. -/
namespace Compression.Book
noncomputable section
open Finset

variable {M : Type*} [Ring M] [StarRing M]
variable {n : ℕ} {X : Fin 3 → M} {p q w u : M} {E : Fin n → M}

/-- Shift u from entry i to entry j. -/
def shift (E : Fin n → M) (i j : Fin n) (u : M) (k : Fin n) : M :=
  if k=i then E i-u else if k=j then E j+u else E k

omit [StarRing M] in
theorem shift_sum (E : Fin n → M) {i j : Fin n} (hne : i ≠ j) (u : M) :
    ∑ k, shift E i j u k = ∑ k, E k := by
  have eq (k : Fin n) :
      shift E i j u k = E k - (if k=i then u else 0) + (if k=j then u else 0) := by
    by_cases hi : k=i
    · subst k; simp [shift,hne]
    · by_cases hj : k=j
      · subst k; simp [shift,hi]
      · simp [shift,hi,hj]
  simp only [eq,sum_add_distrib,sum_sub_distrib]
  simp

theorem Partition.shift_ok (h : Partition p E) {i j : Fin n} (hne : i ≠ j)
    (hu : Piece u (E i)) : Partition p (shift E i j u) := by
  have left (k : Fin n) (hk : k ≠ i) : E k*u=0 := by
    rw [← hu.left, ← mul_assoc,h.sep _ _ hk,zero_mul]
  have right (k : Fin n) (hk : k ≠ i) : u*E k=0 :=
    rev_prod (h.proj k) hu.proj (left k hk)
  refine ⟨?_, ?_, (shift_sum _ hne _).trans h.tot⟩
  · intro k
    by_cases hi : k=i
    · subst k; simpa only [shift, if_true] using (hu.compl (h.proj i)).proj
    · by_cases hj : k=j
      · subst k
        simpa only [shift,if_neg hi,if_true] using merge_proj (h.proj j) hu.proj (left j hi)
      · simpa [shift,hi,hj] using h.proj k
  · intro a b hab
    by_cases ai : a=i
    · subst a
      by_cases bj : b=j
      · subst b
        simp only [shift,if_true,if_neg hne.symm,sub_mul,mul_add,h.sep i j hne,
          right j hne.symm,hu.left,hu.proj.sq,zero_add,sub_self]
      · have bi : b ≠ i := hab.symm
        simp only [shift,if_true,if_neg bi,if_neg bj,sub_mul,h.sep i b hab,right b bi,sub_self]
    · by_cases bi : b=i
      · subst b
        by_cases aj : a=j
        · subst a
          simp only [shift,if_true,if_neg ai,add_mul,mul_sub,h.sep j i ai,
            left j ai,hu.right,hu.proj.sq,sub_self,zero_add]
        · simp only [shift,if_neg ai,if_neg aj,if_true,mul_sub,h.sep a i ai,left a ai,sub_self]
      · by_cases aj : a=j
        · subst a
          have bj : b ≠ j := hab.symm
          simp only [shift,if_neg ai,if_neg bi,if_true,if_neg bj,add_mul,h.sep j b hab,
            right b bi,zero_add]
        · by_cases bj : b=j
          · subst b
            simp only [shift,if_neg ai,if_neg bi,if_true,if_neg aj,mul_add,h.sep a j aj,
              left a ai,zero_add]
          · simpa only [shift,if_neg ai,if_neg bi,if_neg aj,if_neg bj] using h.sep a b hab

theorem Side.shift_ok {A : Fin 3 → M} (a : Side X p A) {i j : Fin 3}
    (hne : i ≠ j) (hu : Piece u (A i)) (hy : star (comp p (X 2)) = comp p (X 2))
    (hz : A j * comp p (X 2) * u=0) :
    Side X p (shift A i j u) := by
  let Y := comp p (X 2)
  have hx : ∀ a : Fin 3, star ((fun _ : Fin 3 => Y) a) = Y := fun _ => hy
  have hold : ZeroOn (fun _ => Y) (A i) := fun _ => a.killY i
  have hji : A j*u=0 := by
    rw [← hu.left,← mul_assoc,a.sep _ _ hne.symm,zero_mul]
  have hnew : ZeroOn (fun _ => Y) (u + A j) :=
    (merge_iff hu.proj (a.proj j) (rev_prod (a.proj j) hu.proj hji) hx
      (zero_sub hold hu.right hu.left) (fun _ => a.killY j)).mpr (fun _ => hz)
  refine ⟨a.toPartition.shift_ok hne hu, ?_⟩
  intro k
  by_cases hi : k=i
  · subst k
    have hv := hu.compl (a.proj i)
    simpa only [shift,if_true] using (zero_sub hold hv.right hv.left 2)
  · by_cases hj : k=j
    · subst k; simpa only [shift,if_neg hi,if_true,add_comm u] using (hnew 2)
    · simpa [shift,hi,hj] using a.killY k

variable [Algebra ℝ M] {tr : M →ₗ[ℝ] ℝ}

private theorem high_low {f t : Fin 3 → ℝ}
    (eq : ∑ k, f k = ∑ k, t k) (ne : ¬ ∀ k, f k=t k) :
    (∃ i, t i < f i) ∧ (∃ j, f j < t j) := by
  obtain ⟨k,hk⟩ := not_forall.mp ne
  constructor
  · by_contra! h
    exact (ne_of_lt (sum_lt_sum (fun i _ => h i)
      ⟨k,mem_univ _,lt_of_le_of_ne (h k) hk⟩)) eq
  · by_contra! h
    exact (ne_of_lt (sum_lt_sum (fun i _ => h i)
      ⟨k,mem_univ _,lt_of_le_of_ne (h k) (Ne.symm hk)⟩)) eq.symm

def bad (tr : M →ₗ[ℝ] ℝ) (A : Fin 3 → M) (t : Fin 3 → ℝ) :=
  Finset.univ.filter (fun k => tr (A k) ≠ t k)

/-- The requested trace is constant on the initially incorrect entries.
    Entries already at the correct trace are kept as actual projections. -/
theorem Side.balance (K : KernelSlice tr)
    (hY : star (comp p (X 2)) = comp p (X 2))
    {t : Fin 3 → ℝ} (hsum : ∑ j, t j = tr p)
    {A : Fin 3 → M} (a : Side X p A)
    (compat : ∀ i j, tr (A i) ≠ t i → tr (A j) ≠ t j → t i = t j) :
    ∃ B, Side X p B ∧ (∀ j, tr (B j)=t j) ∧ (∀ j, tr (A j)=t j → B j=A j) := by
  suffices work : ∀ k : ℕ, ∀ D : Fin 3 → M, Side X p D →
      (∀ i j, tr (D i) ≠ t i → tr (D j) ≠ t j → t i = t j) →
      (bad tr D t).card ≤ k →
      ∃ B, Side X p B ∧ (∀ j, tr (B j)=t j) ∧ (∀ j, tr (D j)=t j → B j=D j) from
    work _ A a compat le_rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro D d hcmp hcard
    by_cases ok : ∀ j, tr (D j)=t j
    · exact ⟨D,d,ok,fun _ _ => rfl⟩
    have hh : ∑ j, tr (D j) = ∑ j, t j := by rw [← map_sum,d.tot,hsum]
    obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := high_low hh ok
    have neq : i ≠ j := fun e => by subst j; exact (not_lt_of_gt hi) hj
    have eqij := hcmp i j (ne_of_gt hi) (ne_of_lt hj)
    obtain ⟨v,hv,tv,hz⟩ := K (d.proj i) (d.proj j) (comp p (X 2)) (tr (D i)-t i)
      (by linarith) (by linarith)
    let F := shift D i j v
    have f : Side X p F := d.shift_ok neq hv hY hz
    have keep (l : Fin 3) (hl : tr (D l)=t l) : F l=D l := by
      have li : l ≠ i := fun e => by subst l; exact (ne_of_gt hi) hl
      have lj : l ≠ j := fun e => by subst l; exact (ne_of_lt hj) hl
      simp only [F,shift,if_neg li,if_neg lj]
    have goodi : tr (F i) = t i := by
      simp only [F,shift,if_true,map_sub,tv]
      abel
    have dec (l : Fin 3) (hl : tr (F l) ≠ t l) : tr (D l) ≠ t l :=
      fun e => hl (by rw [keep l e,e])
    have sub : bad tr F t ⊆ bad tr D t := fun l h =>
      mem_filter.mpr ⟨mem_univ _,dec l (mem_filter.mp h).2⟩
    have lt : (bad tr F t).card < k := by
      apply lt_of_lt_of_le _ hcard
      apply card_lt_card
      apply (ssubset_iff_of_subset sub).mpr
      exact ⟨i,mem_filter.mpr ⟨mem_univ _,ne_of_gt hi⟩,
        fun h => (mem_filter.mp h).2 goodi⟩
    obtain ⟨B,b,tB,kB⟩ := ih _ lt F f
      (fun l m hl hm => hcmp l m (dec l hl) (dec m hm)) le_rfl
    exact ⟨B,b,tB,fun l hl => (kB l (by rw [keep l hl,hl])).trans (keep l hl)⟩

theorem Chart.trace_half (H : Chart X p q w) (T : TraceFacts tr) :
    tr p = 1/2 := by
  have h1 := congrArg tr H.full
  rw [map_add,T.one] at h1
  have h2 := T.cyclic w (star w)
  rw [H.dst,H.src] at h2
  linarith

omit [Algebra ℝ M] in
theorem Chart.y_sa (h : Chart X p q w) (hx : star (X 2)=X 2) :
    star (comp p (X 2)) = comp p (X 2) := by
  simp only [comp,star_mul,h.lp.sa,hx,mul_assoc]

theorem chartSix_of_unbalanced (T : TraceFacts tr) (K : KernelSlice tr)
    (hX : SymInput tr X) (H : Chart X p q w) {A : Fin 3 → M}
    (a : Side X p A) : ChartSix tr X := by
  have hs : ∑ _ : Fin 3, (1:ℝ)/6 = tr p := by
    rw [Fin.sum_univ_three,H.trace_half T]
    norm_num
  obtain ⟨B,hB,tB,_⟩ := Side.balance K (H.y_sa (hX 2).1) hs a (fun _ _ _ _ => rfl)
  exact ⟨p,q,w,B,H,hB,fun j => by rw [tB j]; norm_num⟩

def massTarget : Fin 3 → ℝ := ![1/5, 1/5, 1/10]

theorem Side.keep_third (T : TraceFacts tr) (K : KernelSlice tr)
    (hX : SymInput tr X) (H : Chart X p q w) {A : Fin 3 → M}
    (a : Side X p A) (ta : tr (A 2)=1/10) :
    ∃ B, Side X p B ∧ SideMass5 tr B ∧ B 2=A 2 := by
  have hs : ∑ j, massTarget j = tr p := by
    rw [Fin.sum_univ_three,H.trace_half T]
    change (1:ℝ)/5+1/5+1/10=1/2
    norm_num
  have good (i : Fin 3) (h : tr (A i) ≠ massTarget i) : massTarget i=1/5 := by
    fin_cases i
    · rfl
    · rfl
    · exact False.elim (h ta)
  obtain ⟨B,hB,tB,fB⟩ := Side.balance K (H.y_sa (hX 2).1) hs a
    (fun i j hi hj => (good i hi).trans (good j hj).symm)
  refine ⟨B,hB,?_,fB 2 ta⟩
  unfold SideMass5
  rw [tB 0,tB 1,tB 2]
  change (2:ℝ)*(1/5)=2/5 ∧ (2:ℝ)*(1/5)=2/5 ∧ (2:ℝ)*(1/10)=1/5
  norm_num

#print axioms Side.balance
#print axioms chartSix_of_unbalanced
#print axioms Side.keep_third

end
end Compression.Book
