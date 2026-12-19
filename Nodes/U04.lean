import Approved

/-! U04. All masses are global. The parameter of the dyadic grid is normalized
to [0,1], including when the corner vanishes. -/
open Compression Compression.Book Compression.Library Filter Topology Finset
open scoped CStarAlgebra
namespace Compression.Work.U04
noncomputable section
set_option autoImplicit false
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) {p x : M}
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-- Arbitrary trace cuts in a prescribed projection. -/
theorem traceCuts : TraceCuts F.tr := F.cuts

omit [WStarAlgebra M] in
private theorem separate {a b c d : M} (ha : Piece a b) (hb : Piece b c)
    (hc : Piece c d) : (b-a)*(d-c) = 0 := by
  rw [sub_mul, mul_sub, mul_sub, (hb.trans hc).right, hb.right,
    (ha.trans (hb.trans hc)).right, (ha.trans hb).right, sub_self, sub_self, sub_zero]

/-- Cumulative masses along a linear order. Exhaustion is a strong sum,
also for a series with infinitely many nonzero terms. -/
private theorem splitOrdered {ι : Type*} [LinearOrder ι] (hp : Projection p)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) {m : ℝ} (hm : HasSum w m) (hle : m ≤ F.tr p) :
    ∃ (e : ι → M) (r : M), OrthogonalFamily e ∧ (∀ i, Piece (e i) p ∧ F.tr (e i) = w i) ∧
      Piece r p ∧ F.tr r = m ∧ ProjSup (Set.range e) r ∧
      F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, e i) r := by
  classical
  obtain ⟨z⟩ := F.scaleExists hp (x := 0) ⟨mul_zero _, zero_mul _⟩
    (by simp [NormalElt])
  let mass := fun S : Set ι => ∑' i, S.indicator w i
  have mono : Monotone mass := fun S T h =>
    (hm.summable.indicator S).tsum_le_tsum
      (Set.indicator_le_indicator_of_subset h hw) (hm.summable.indicator T)
  have mem (S : Set ι) : mass S ∈ Set.Icc 0 (F.tr p) := by
    refine ⟨tsum_nonneg (Set.indicator_nonneg fun i _ => hw i), (mono (Set.subset_univ S)).trans ?_⟩
    simpa [mass, hm.tsum_eq] using (show (∑' i, w i) ≤ F.tr p by rwa [hm.tsum_eq])
  let g := fun S : Set ι => z.e (mass S)
  have inc {S T : Set ι} (h : S ⊆ T) : Piece (g S) (g T) :=
    z.mono _ (mem S) _ (mem T) (mono h)
  let e := fun i => g (Set.Iic i) - g (Set.Iio i)
  have sub (i : ι) : Piece (e i) p :=
    ((inc Set.Iio_subset_Iic_self).compl (z.sub _ (mem (Set.Iic i))).proj).trans (z.sub _ (mem _))
  have tr (i : ι) : F.tr (e i) = w i := by
    have hd : Disjoint (Set.Iio i) {i} := by simp
    have single : ∑' j, ({i} : Set ι).indicator w j = w i := by
      rw [tsum_eq_single i (by intro j hj; simp [hj])]
      simp
    dsimp only [e,g]
    rw [map_sub,z.mass _ (mem _),z.mass _ (mem _)]
    unfold mass
    rw [← Set.Iio_union_right, Set.indicator_union_of_disjoint hd,
      (hm.summable.indicator _).tsum_add (hm.summable.indicator _), single, add_sub_cancel_left]
  have sep (i j : ι) (h : i < j) : e i * e j = 0 :=
    separate (inc Set.Iio_subset_Iic_self) (inc (Set.Iic_subset_Iio.mpr h))
      (inc Set.Iio_subset_Iic_self)
  have orth : OrthogonalFamily e := by
    refine ⟨fun i => (sub i).proj, ?_⟩
    intro i j hij
    rcases lt_or_gt_of_ne hij with h|h
    · exact sep i j h
    · simpa only [star_mul, (sub i).proj.sa, (sub j).proj.sa, star_zero] using
        congrArg star (sep j i h)
  obtain ⟨r,hr,hs,lim⟩ := F.orthogonalSum e orth
  simp only [tr] at hs
  refine ⟨e,r,orth,fun i => ⟨sub i,tr i⟩,hr.least p hp ?_,hs.unique hm,hr,lim⟩
  rintro _ ⟨i,rfl⟩
  exact sub i

/-- Finite list, in its given order. Full mass gives an exact partition. -/
theorem listCuts (hp : Projection p) (w : List ℝ) (hw : ∀ t ∈ w, 0 ≤ t)
    (hle : w.sum ≤ F.tr p) :
    ∃ e : Fin w.length → M, OrthogonalFamily e ∧
      (∀ i, Piece (e i) p ∧ F.tr (e i) = w.get i) ∧ Piece (∑ i, e i) p ∧
      (w.sum = F.tr p → ∑ i, e i = p) := by
  have hm : HasSum w.get w.sum := by
    have eq : ∑ i, w.get i = w.sum := by rw [← List.sum_ofFn, List.ofFn_get]
    exact eq ▸ hasSum_fintype w.get
  obtain ⟨e,r,he,hw',hr,ht,hs,_⟩ :=
    splitOrdered F hp w.get (fun i => hw _ (List.get_mem _ i)) hm hle
  have eq : ∑ i, e i = r := by
    have h : F.tr (∑ i, e i) = F.tr r := by
      rw [map_sum,ht]
      simp_rw [fun i => (hw' i).2]
      rw [← List.sum_ofFn,List.ofFn_get]
    have pr : Projection (∑ i, e i) := by
      constructor
      · rw [sum_mul]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, sum_eq_single i, (he.proj i).sq]
        · exact fun j _ hj => he.sep i j hj.symm
        · simp
      · simp only [star_sum, fun i => (he.proj i).sa]
    have top (i) := hs.upper (e i) (Set.mem_range_self i)
    exact F.piece_eq ⟨pr,by simp only [sum_mul, fun i => (top i).right],
      by simp only [mul_sum, fun i => (top i).left]⟩ hr.proj h
  exact ⟨e,he,hw',eq.symm ▸ hr,fun h => eq.trans (F.piece_eq hr hp (ht.trans h))⟩

/-- Countable cuts with their projection supremum and strong convergence. -/
theorem seriesCuts (hp : Projection p) (w : ℕ → ℝ) (hw : ∀ i, 0 ≤ w i)
    {m : ℝ} (hm : HasSum w m) (hle : m ≤ F.tr p) :
    ∃ (e : ℕ → M) (r : M), OrthogonalFamily e ∧ (∀ i, Piece (e i) p ∧ F.tr (e i) = w i) ∧
      Piece r p ∧ F.tr r = m ∧ (m = F.tr p → r = p) ∧ ProjSup (Set.range e) r ∧
      F.BoundedStrong atTop (fun s : Finset ℕ => ∑ i ∈ s, e i) r := by
  obtain ⟨e,r,he,h,hr,ht,hs,hl⟩ := splitOrdered F hp w hw hm hle
  exact ⟨e,r,he,h,hr,ht,fun h' => F.piece_eq hr hp (ht.trans h'),hs,hl⟩

omit [WStarAlgebra M] in
private theorem meet {a b : M} (ha : Projection a) (hb : Projection b)
    (h : a*b = b*a) : Piece (a*b) a ∧ Piece (a*b) b := by
  have l : a*(a*b) = a*b := by rw [← mul_assoc, ha.sq]
  have r : (a*b)*b = a*b := by rw [mul_assoc, hb.sq]
  have l' : b*(a*b) = a*b := by rw [← mul_assoc, ← h, r]
  have r' : (a*b)*a = a*b := by rw [mul_assoc, ← h, l]
  have pr : Projection (a*b) :=
    ⟨by rw [← mul_assoc, r', r], by rw [star_mul,ha.sa,hb.sa,h]⟩
  exact ⟨⟨pr,r',l⟩,⟨pr,r,l'⟩⟩

/-- The ambient type has unit 1. This subalgebra has its own unit p.
Diffuseness is given in the stronger form of exact internal trace cuts. -/
def Environment (z : Scale F p x) (A : NonUnitalStarSubalgebra ℂ M) : Prop :=
  IsClosed (A : Set M) ∧ x ∈ A ∧ p ∈ A ∧ (∀ a ∈ A, InCorner p a) ∧
  (∀ a ∈ A, ∀ b ∈ A, a*b = b*a) ∧
  (∀ t ∈ Set.Icc 0 (F.tr p), z.e t ∈ A) ∧
  (∀ y : M, ContinuousOn (fun t => F.tr (y*z.e t)) (Set.Icc 0 (F.tr p))) ∧
  (∀ q ∈ A, Projection q → ∀ t : ℝ, 0 ≤ t → t ≤ F.tr q →
    ∃ a ∈ A, Piece a q ∧ F.tr a = t ∧ a*x = x*a)

omit [WStarAlgebra M] in
private def cornerCentral (hp : Projection p) (B : NonUnitalStarSubalgebra ℂ M) :
    NonUnitalStarSubalgebra ℂ M where
  carrier := {a | InCorner p a ∧ ∀ b ∈ B, b*a = a*b}
  zero_mem' := by simp [InCorner]
  add_mem' := by
    rintro a b ⟨ha,ca⟩ ⟨hb,cb⟩
    exact ⟨⟨by rw [mul_add,ha.1,hb.1],by rw [add_mul,ha.2,hb.2]⟩,
      fun y hy => by rw [mul_add,add_mul,ca y hy,cb y hy]⟩
  mul_mem' := by
    rintro a b ⟨ha,ca⟩ ⟨hb,cb⟩
    exact ⟨⟨by rw [← mul_assoc,ha.1],by rw [mul_assoc,hb.2]⟩,
      fun y hy => by rw [← mul_assoc,ca y hy,mul_assoc,cb y hy,mul_assoc]⟩
  smul_mem' := by
    rintro c a ⟨ha,ca⟩
    exact ⟨⟨by rw [mul_smul_comm,ha.1],by rw [smul_mul_assoc,ha.2]⟩,
      fun y hy => by rw [mul_smul_comm,smul_mul_assoc,ca y hy]⟩
  star_mem' := by
    rintro a ⟨ha,ca⟩
    refine ⟨⟨?_,?_⟩,fun y hy => ?_⟩
    · simpa only [star_mul,hp.sa] using congrArg star ha.2
    · simpa only [star_mul,hp.sa] using congrArg star ha.1
    · simpa only [star_mul,star_star] using congrArg star (ca (star y) (star_mem hy)).symm

/-- The double commutant of the generators, restricted to the corner.
Intersecting the flag with q and using continuity cuts every q inside it. -/
theorem commutingScale (hp : Projection p) (hc : InCorner p x) (hn : NormalElt x) :
    ∃ (z : Scale F p x) (A : NonUnitalStarSubalgebra ℂ M), Environment F z A := by
  obtain ⟨z⟩ := F.scaleExists hp hc hn
  let I := Set.Icc 0 (F.tr p)
  let S := insert x (z.e '' I)
  let B := NonUnitalStarSubalgebra.centralizer ℂ S
  let A := cornerCentral hp B
  have gen (a : M) (ha : a ∈ S) : a ∈ B := by
    apply (NonUnitalStarSubalgebra.mem_centralizer_iff ℂ).mpr
    intro b hb
    rcases ha with rfl | ⟨s,hs,rfl⟩ <;> rcases hb with rfl | ⟨t,ht,rfl⟩
    · exact ⟨rfl,hn.symm⟩
    · exact ⟨z.comm _ ht,by rw [(z.sub _ ht).proj.sa,z.comm _ ht]⟩
    · exact ⟨(z.comm _ hs).symm,by
        simpa only [star_mul,(z.sub _ hs).proj.sa] using congrArg star (z.comm _ hs)⟩
    · have h : z.e t * z.e s = z.e s * z.e t := by
        rcases le_total s t with h|h
        · exact (z.mono _ hs _ ht h).left.trans (z.mono _ hs _ ht h).right.symm
        · exact (z.mono _ ht _ hs h).right.trans (z.mono _ ht _ hs h).left.symm
      exact ⟨h,by rw [(z.sub _ ht).proj.sa,h]⟩
  have inside (a : M) (ha : a ∈ S) (h : InCorner p a) : a ∈ A :=
    ⟨h,fun b hb => (((NonUnitalStarSubalgebra.mem_centralizer_iff ℂ).mp hb) a ha).1.symm⟩
  have xa := inside x (Set.mem_insert _ _) hc
  have ea (t : ℝ) (ht : t ∈ I) : z.e t ∈ A :=
    inside _ (Set.mem_insert_of_mem _ ⟨t,ht,rfl⟩) ⟨(z.sub _ ht).left,(z.sub _ ht).right⟩
  have ab (a : M) (ha : a ∈ A) : a ∈ B := by
    apply (NonUnitalStarSubalgebra.mem_centralizer_iff ℂ).mpr
    exact fun g hg => ⟨ha.2 g (gen g hg), ha.2 _ (star_mem (gen g hg))⟩
  have comm (a : M) (ha : a ∈ A) (b : M) (hb : b ∈ A) : a*b = b*a := hb.2 a (ab a ha)
  have h0 := F.traceFacts.nonneg hp
  refine ⟨z,A,?_,xa,z.top ▸ ea _ ⟨h0,le_rfl⟩,fun a ha => ha.1,comm,ea,F.trace_scale_cont z,?_⟩
  · change IsClosed {a | (p*a = a ∧ a*p = a) ∧ ∀ b ∈ B, b*a = a*b}
    simp only [Set.setOf_and, Set.setOf_forall]
    exact ((isClosed_eq (continuous_const.mul continuous_id) continuous_id).inter
      (isClosed_eq (continuous_id.mul continuous_const) continuous_id)).inter
      (isClosed_iInter fun b => isClosed_iInter fun _ =>
        isClosed_eq (continuous_const.mul continuous_id) (continuous_id.mul continuous_const))
  · intro q hq pr t ht hu
    have mid : t ∈ Set.Icc (F.tr (q*z.e 0)) (F.tr (q*z.e (F.tr p))) := by
      rw [z.zero,mul_zero,map_zero,z.top,hq.1.2]
      exact ⟨ht,hu⟩
    obtain ⟨s,hs,eq⟩ := intermediate_value_Icc h0 (F.trace_scale_cont z q) mid
    have mem : q*z.e s ∈ A := mul_mem hq (ea s hs)
    exact ⟨_,mem,(meet pr (z.sub s hs).proj (comm q hq _ (ea s hs))).1,eq,comm _ mem x xa⟩

variable {F : II1 M} (z : Scale F p x)

/-- The j-th difference of a grid of size n, with j starting at zero. -/
def cell (n j : ℕ) : M :=
  z.e (((j : ℝ)+1)/n * F.tr p) - z.e ((j : ℝ)/n * F.tr p)

/-- Left endpoint sum. The dyadic sequence uses n = 2^k. -/
def step (n : ℕ) : M := ∑ j ∈ range n, ((j : ℝ)/n) • cell z n j

private theorem inMass (hp : Projection p) {s : ℝ} (hs : s ∈ Set.Icc (0:ℝ) 1) :
    s * F.tr p ∈ Set.Icc 0 (F.tr p) :=
  ⟨mul_nonneg hs.1 (F.traceFacts.nonneg hp),mul_le_of_le_one_left (F.traceFacts.nonneg hp) hs.2⟩

private theorem endpoints {n j : ℕ} (hj : j < n) :
    (j : ℝ)/n ∈ Set.Icc (0:ℝ) 1 ∧ ((j : ℝ)+1)/n ∈ Set.Icc (0:ℝ) 1 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt hj
  exact ⟨⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast hj.le)⟩,
    ⟨by positivity,(div_le_one hn).mpr (by exact_mod_cast hj)⟩⟩

private theorem nested (hp : Projection p) {n j : ℕ} (hj : j < n) :
    Piece (z.e ((j : ℝ)/n * F.tr p)) (z.e (((j : ℝ)+1)/n * F.tr p)) :=
  z.mono _ (inMass hp (endpoints hj).1) _ (inMass hp (endpoints hj).2)
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (F.traceFacts.nonneg hp))

/-- Equal masses and exact exhaustion, with no nonzero-corner assumption. -/
theorem grid (hp : Projection p) {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range n, cell z n j) = p ∧ ∀ j < n,
      Piece (cell z n j) p ∧ F.tr (cell z n j) = F.tr p / n := by
  constructor
  · have eq := sum_range_sub (fun i : ℕ => z.e ((i : ℝ)/n * F.tr p)) n
    simpa only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,zero_div,zero_mul,z.zero,
      div_self (Nat.cast_ne_zero.mpr hn.ne' : (n:ℝ) ≠ 0),one_mul,z.top,sub_zero,cell] using eq
  intro j hj
  have b := z.sub _ (inMass hp (endpoints hj).2)
  refine ⟨((nested z hp hj).compl b.proj).trans b,?_⟩
  rw [cell,map_sub,z.mass _ (inMass hp (endpoints hj).2),z.mass _ (inMass hp (endpoints hj).1)]
  ring

omit [WStarAlgebra M] in
private theorem projNN {a : M} (h : Projection a) : 0 ≤ a := by
  simpa only [h.sa,h.sq] using star_mul_self_nonneg a

omit [WStarAlgebra M] in
private theorem projOne (hp : Projection p) : p ≤ 1 :=
  sub_nonneg.mp (projNN ((show Piece p 1 from ⟨hp,mul_one _,one_mul _⟩).compl
    ⟨one_mul _,star_one _⟩).proj)

private theorem stepBounds (hp : Projection p) {n : ℕ} (hn : 0 < n) :
    0 ≤ step z n ∧ step z n ≤ p := by
  obtain ⟨total,each⟩ := grid z hp hn
  refine ⟨sum_nonneg fun j hj => smul_nonneg (endpoints (mem_range.mp hj)).1.1
    (projNN (each j (mem_range.mp hj)).1.proj),?_⟩
  refine le_trans (b := ∑ j ∈ range n, cell z n j) (sum_le_sum ?_) total.le
  intro j hj
  have h := mem_range.mp hj
  simpa only [one_smul] using smul_le_smul_of_nonneg_right (endpoints h).1.2
    (projNN (each j h).1.proj)

/-- Each parent is exactly the sum of its two children. -/
theorem refineCell (n j : ℕ) : cell z (n*2) (2*j) + cell z (n*2) (2*j+1) = cell z n j := by
  simp only [cell,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  rw [show (2*(j:ℝ)+1+1)/(n*2) = (j+1:ℝ)/n by ring,
    show (2*(j:ℝ))/(n*2) = (j:ℝ)/n by ring]
  abel

private theorem pairs {G : Type*} [AddCommMonoid G] (f : ℕ → G) (n : ℕ) :
    ∑ i ∈ range (n*2), f i = ∑ j ∈ range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul,sum_range_succ,sum_range_succ,sum_range_succ,ih,Nat.mul_comm 2 n,add_assoc]

private theorem delta (hp : Projection p) {n : ℕ} (hn : 0 < n) :
    ‖step z (n*2) - step z n‖ ≤ 1/2/(n:ℝ) := by
  let v := ∑ j ∈ range n, cell z (n*2) (2*j+1)
  have each := (grid z hp (show 0 < n*2 by omega)).2
  have pos : 0 ≤ v := sum_nonneg fun j hj =>
    projNN (each (2*j+1) (by have := mem_range.mp hj; omega)).1.proj
  have hv : v ≤ p := by
    refine le_trans (b := ∑ j ∈ range n, cell z n j) (sum_le_sum ?_) (grid z hp hn).1.le
    intro j hj
    rw [← refineCell z n j]
    exact le_add_of_nonneg_left (projNN (each (2*j) (by have := mem_range.mp hj; omega)).1.proj)
  have eq : step z (n*2) - step z n = (1/2/(n:ℝ)) • v := by
    unfold step v
    rw [pairs,← sum_sub_distrib,smul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← refineCell z n j,smul_add]
    simp only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_one]
    rw [show (2*(j:ℝ))/(n*2) = (j:ℝ)/n by ring,
      show (2*(j:ℝ)+1)/(n*2) = (j:ℝ)/n + 1/2/n by ring,add_smul]
    abel
  rw [eq,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    ((CStarAlgebra.norm_le_one_iff_of_nonneg v pos).mpr (hv.trans (projOne hp)))

private theorem stepLimit (hp : Projection p) :
    ∃ u : M, Tendsto (fun k : ℕ => step z (2^k)) atTop (𝓝 u) ∧ 0 ≤ u ∧ u ≤ 1 := by
  have h : CauchySeq (fun k : ℕ => step z (2^k)) := by
    apply cauchySeq_of_le_geometric_two (C := 1)
    intro k
    rw [dist_comm,dist_eq_norm,pow_succ]
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using delta z hp (show 0 < 2^k by positivity)
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨u,hu,ge_of_tendsto hu (Eventually.of_forall fun k =>
    (stepBounds z hp (show 0 < 2^k by positivity)).1),
    le_of_tendsto hu (Eventually.of_forall fun k =>
    (stepBounds z hp (show 0 < 2^k by positivity)).2.trans (projOne hp))⟩

variable {u q : M} {s : ℝ}

private theorem sandwich (hp : Projection p) (hq : Piece q p) {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ range n, q * cell z n j * q) = q ∧
    (∀ j < n, 0 ≤ q * cell z n j * q) ∧
    q * step z n * q = ∑ j ∈ range n, ((j:ℝ)/n) • (q * cell z n j * q) := by
  refine ⟨?_,?_,?_⟩
  · rw [← sum_mul,← mul_sum,(grid z hp hn).1,hq.right,hq.proj.sq]
  · intro j hj
    simpa only [hq.proj.sa,mul_zero,zero_mul] using
      conjugate_le_conjugate (projNN ((grid z hp hn).2 j hj).1.proj) q
  · simp only [step,mul_sum,sum_mul,mul_smul_comm,smul_mul_assoc]

/-- To the left of s the left endpoints never exceed s on an active cell. -/
private theorem below (hp : Projection p)
    (hu : Tendsto (fun k : ℕ => step z (2^k)) atTop (𝓝 u))
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hq : Piece q (z.e (s * F.tr p))) :
    q*u*q ≤ s • q := by
  apply le_of_tendsto ((hu.const_mul q).mul_const q)
  refine Eventually.of_forall fun k => ?_
  let n := 2^k
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨tot,pos,eq⟩ := sandwich z hp (hq.trans (z.sub _ (inMass hp hs))) hn
  change q * step z n * q ≤ _
  rw [eq,← congrArg (fun y : M => s • y) tot,smul_sum]
  refine sum_le_sum fun j hj => ?_
  have h := mem_range.mp hj
  rcases le_total ((j:ℝ)/n) s with l|l
  · exact smul_le_smul_of_nonneg_right l (pos j h)
  · have a := hq.trans (z.mono _ (inMass hp hs) _ (inMass hp (endpoints h).1)
      (mul_le_mul_of_nonneg_right l (F.traceFacts.nonneg hp)))
    rw [cell,mul_sub,(a.trans (nested z hp h)).right,a.right,sub_self,zero_mul,smul_zero,smul_zero]

/-- On the complementary part the left endpoint can miss s by at most one mesh. -/
private theorem above (hp : Projection p)
    (hu : Tendsto (fun k : ℕ => step z (2^k)) atTop (𝓝 u))
    (hs : s ∈ Set.Icc (0:ℝ) 1) (hq : Piece q (p - z.e (s * F.tr p))) :
    s • q ≤ q*u*q := by
  have hlim : Tendsto (fun k : ℕ => s - 1/((2^k:ℕ):ℝ)) atTop (𝓝 s) := by
    simpa only [one_div,inv_pow,sub_zero,Nat.cast_pow,Nat.cast_ofNat] using
      (tendsto_const_nhds (x := s)).sub
        (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹) (by norm_num) (by norm_num))
  refine le_of_tendsto_of_tendsto' (hlim.smul_const q) ((hu.const_mul q).mul_const q) fun k => ?_
  let n := 2^k
  have hn : 0 < n := by unfold n; positivity
  have a := z.sub _ (inMass hp hs)
  obtain ⟨tot,pos,eq⟩ := sandwich z hp (hq.trans (a.compl hp)) hn
  change (s - 1/(n:ℝ)) • q ≤ q * step z n * q
  rw [eq,← congrArg (fun y : M => (s - 1/(n:ℝ)) • y) tot,smul_sum]
  refine sum_le_sum fun j hj => ?_
  have h := mem_range.mp hj
  rcases le_total s (((j:ℝ)+1)/n) with l|l
  · rw [add_div] at l
    exact smul_le_smul_of_nonneg_right (by linarith) (pos j h)
  · have b := z.mono _ (inMass hp (endpoints h).2) _ (inMass hp hs)
      (mul_le_mul_of_nonneg_right l (F.traceFacts.nonneg hp))
    have d := separate (nested z hp h) b a
    have e : cell z n j * q = 0 := by rw [← hq.left,← mul_assoc,cell,d,zero_mul]
    rw [mul_assoc,e,mul_zero,smul_zero,smul_zero]

omit [WStarAlgebra M] in
private theorem validChi (u : M) {S : Set ℝ} (h : MeasurableSet S) :
    ValidBorel u (chi S) := by
  classical
  refine ⟨Measurable.ite h measurable_const measurable_const, 1, fun t _ => ?_⟩
  simp only [chi]
  split <;> simp

omit [WStarAlgebra M] in
private theorem validProd {f g : ℝ → ℂ} (hf : ValidBorel u f) (hg : ValidBorel u g) :
    ValidBorel u (fun t => f t * g t) := by
  obtain ⟨mf,a,ha⟩ := hf
  obtain ⟨mg,b,hb⟩ := hg
  refine ⟨mf.mul mg,a*b, fun t ht => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha t ht) (hb t ht) (norm_nonneg _) ((norm_nonneg _).trans (ha t ht))

private theorem fcLe (F : II1 M) (hu : star u = u) {f g : ℝ → ℂ}
    (hf : ValidBorel u f) (hg : ValidBorel u g)
    (h : ∀ t, (f t).im = (g t).im ∧ (f t).re ≤ (g t).re) :
    F.borel.val u f ≤ F.borel.val u g := by
  have hm : ValidBorel u (fun _ => (-1:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  have hn := validProd hm hf
  have hd : ValidBorel u (fun t => g t + -1 * f t) := by
    obtain ⟨a,ha⟩ := hn.2
    obtain ⟨b,hb⟩ := hg.2
    exact ⟨hg.1.add hn.1,b+a,fun t ht => (norm_add_le _ _).trans (add_le_add (hb t ht) (ha t ht))⟩
  have pos := F.borel.pos hu hd (by
    intro t _
    simp only [neg_one_mul,← sub_eq_add_neg,Complex.sub_im,Complex.sub_re]
    exact ⟨sub_eq_zero.mpr (h t).1.symm,sub_nonneg.mpr (h t).2⟩)
  rw [F.borel.sum hu hg hn,F.borel.prod hu hm hf,F.borel.scalar hu] at pos
  obtain ⟨b,hb⟩ := pos
  apply sub_nonneg.mp
  simpa only [neg_one_smul,neg_mul,one_mul,← sub_eq_add_neg] using
    (show 0 ≤ F.borel.val u g + (-1:ℂ) • (1:M) * F.borel.val u f by
      rw [hb]; exact star_mul_self_nonneg _)

/-- Spectral half-lines give opposite bounds after compression. -/
private theorem halfLines (F : II1 M) (hu : star u = u) (t : ℝ) :
    let r := F.spectral u (Set.Ioi t)
    let l := F.spectral u (Set.Iic t)
    r + l = 1 ∧ (∀ q, Piece q r → t • q ≤ q*u*q) ∧ (∀ q, Piece q l → q*u*q ≤ t • q) := by
  have hi := validChi u (show MeasurableSet (Set.Ioi t) from measurableSet_Ioi)
  have hj := validChi u (show MeasurableSet (Set.Iic t) from measurableSet_Iic)
  have hc : ValidBorel u (fun _ => (t:ℂ)) := ⟨measurable_const,_,fun _ _ => le_rfl⟩
  have hx : ValidBorel u (fun y => (y:ℂ)) :=
    ⟨Complex.measurable_ofReal,‖u‖,fun y hy => by simpa using hy⟩
  refine ⟨?_,?_,?_⟩
  · have eq : (fun y => chi (Set.Ioi t) y + chi (Set.Iic t) y) = fun _ => (1:ℂ) := by
      ext1 y
      by_cases h : t < y
      · simp [chi,h,not_le.mpr h]
      · simp [chi,h,le_of_not_gt h]
    rw [II1.spectral,II1.spectral,II1.fc,II1.fc,← F.borel.sum hu hi hj,eq,F.borel.scalar hu,one_smul]
  · intro q hq
    have h := fcLe F hu (validProd hc hi) (validProd hx hi) (by
      intro y
      by_cases h : t < y
      · simp [chi,h,h.le]
      · simp [chi,h])
    rw [F.borel.prod hu hc hi,F.borel.prod hu hx hi,F.borel.scalar hu,F.borel.coord hu,
      Complex.coe_smul,smul_mul_assoc,one_mul] at h
    have he : F.borel.val u (chi (Set.Ioi t)) * q = q := hq.left
    simpa only [hq.proj.sa,mul_smul_comm,smul_mul_assoc,mul_assoc,he,hq.proj.sq] using
      conjugate_le_conjugate h q
  · intro q hq
    have h := fcLe F hu (validProd hx hj) (validProd hc hj) (by
      intro y
      by_cases h : y ≤ t <;> simp [chi,h])
    rw [F.borel.prod hu hx hj,F.borel.prod hu hc hj,F.borel.scalar hu,F.borel.coord hu,
      Complex.coe_smul,smul_mul_assoc,one_mul] at h
    have he : F.borel.val u (chi (Set.Iic t)) * q = q := hq.left
    simpa only [hq.proj.sa,mul_smul_comm,smul_mul_assoc,mul_assoc,he,hq.proj.sq] using
      conjugate_le_conjugate h q

omit [WStarAlgebra M] in
private theorem gap {t : ℝ} (h : s < t) (hq : Projection q)
    (ha : t • q ≤ q*u*q) (hb : q*u*q ≤ s • q) : q = 0 := by
  have he := le_antisymm (ha.trans hb) (smul_le_smul_of_nonneg_right h.le (projNN hq))
  exact (smul_eq_zero.mp (show (t-s) • q = 0 by rw [sub_smul,he,sub_self])).resolve_left
    (sub_ne_zero.mpr h.ne')

private theorem leftClosed {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hz : f 0 = 0)
    (h : ∀ s ∈ Set.Ico 0 t, f s = 0) : f t = 0 := by
  rcases ht.1.eq_or_lt with he|he
  · exact he ▸ hz
  have cl := isClosed_Icc.isClosed_eq hf (continuousOn_const (c := (0:ℝ)))
  have incl : Set.Ico 0 t ⊆ {s | s ∈ Set.Icc 0 1 ∧ f s = 0} :=
    fun s hs => ⟨⟨hs.1,hs.2.le.trans ht.2⟩,h s hs⟩
  have hc := closure_minimal incl cl
  rw [closure_Ico he.ne] at hc
  exact (hc (Set.right_mem_Icc.mpr ht.1)).2

private theorem rightClosed {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) (hz : f 1 = 0)
    (h : ∀ s ∈ Set.Ioc t 1, f s = 0) : f t = 0 := by
  rcases ht.2.eq_or_lt with he|he
  · exact he.symm ▸ hz
  have cl := isClosed_Icc.isClosed_eq hf (continuousOn_const (c := (0:ℝ)))
  have incl : Set.Ioc t 1 ⊆ {s | s ∈ Set.Icc 0 1 ∧ f s = 0} :=
    fun s hs => ⟨⟨ht.1.trans hs.1.le,hs.2⟩,h s hs⟩
  have hc := closure_minimal incl cl
  rw [closure_Ioc he.ne] at hc
  exact (hc (Set.left_mem_Icc.mpr ht.2)).2

/-- Identify the projections themselves. Continuity of mixed traces and
faithfulness handle equality at the boundary, including t = 0 and t = 1. -/
private theorem spectralFlag (hp : Projection p) (hu : star u = u)
    (lim : Tendsto (fun k : ℕ => step z (2^k)) atTop (𝓝 u))
    (comm : ∀ s ∈ Set.Icc (0:ℝ) 1, u*z.e (s * F.tr p) = z.e (s * F.tr p)*u)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    F.fcCorner p u (chi (Set.Iic t)) = z.e (t * F.tr p) := by
  let E := fun s => z.e (s * F.tr p)
  let r := F.spectral u (Set.Ioi t)
  let l := F.spectral u (Set.Iic t)
  have re := F.spectral_proj hu (show MeasurableSet (Set.Ioi t) from measurableSet_Ioi)
  have le := F.spectral_proj hu (show MeasurableSet (Set.Iic t) from measurableSet_Iic)
  obtain ⟨total,high,low⟩ := halfLines F hu t
  have e (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : Piece (E s) p :=
    z.sub _ (inMass hp hs)
  have cr (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : r*E s = E s*r :=
    F.fc_commute hu (comm s hs) (validChi u measurableSet_Ioi)
  have cl (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : l*E s = E s*l :=
    F.fc_commute hu (comm s hs) (validChi u measurableSet_Iic)
  have top : E 1 = p := by rw [show E 1 = z.e (1 * F.tr p) from rfl,one_mul,z.top]
  have lp : l*p = p*l := by simpa only [top] using cl 1 ⟨zero_le_one,le_rfl⟩
  have both (s : ℝ) (hs : s ∈ Set.Icc (0:ℝ) 1) : l*(p-E s) = (p-E s)*l := by
    rw [mul_sub,sub_mul,lp,cl _ hs]
  have cont (a : M) : ContinuousOn (fun s => F.tr (a * E s)) (Set.Icc (0:ℝ) 1) :=
    (F.trace_scale_cont z a).comp (continuousOn_id.mul continuousOn_const)
      (fun _ hs => inMass hp hs)
  have h₁ : r*E t = 0 := by
    apply F.proj_zero (meet re (e t ht).proj (cr t ht)).1.proj
    refine leftClosed ht (cont r) (by simp [E,z.zero]) ?_
    intro s hs
    have h : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1,hs.2.le.trans ht.2⟩
    have m := meet re (e s h).proj (cr s h)
    have he : r*E s = 0 := gap hs.2 m.1.proj (high _ m.1) (below z hp lim h m.2)
    rw [he,map_zero]
  have h₂ : l*(p-E t) = 0 := by
    apply F.proj_zero (meet le ((e t ht).compl hp).proj (both t ht)).1.proj
    have cd : ContinuousOn (fun s => F.tr (l*(p-E s))) (Set.Icc (0:ℝ) 1) := by
      simp only [mul_sub,map_sub]
      exact continuousOn_const.sub (cont l)
    refine rightClosed ht cd (by rw [top,sub_self,mul_zero,map_zero]) ?_
    intro s hs
    have h : s ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.trans hs.1.le,hs.2⟩
    have m := meet le ((e s h).compl hp).proj (both s h)
    have he : l*(p-E s) = 0 := gap hs.1 m.1.proj (above z hp lim h m.2) (low _ m.1)
    rw [he,map_zero]
  have h₃ : l*E t = E t := by
    have a : (r+l)*E t = E t := by rw [show r+l=1 from total,one_mul]
    rwa [add_mul,h₁,zero_add] at a
  rw [mul_sub,h₃] at h₂
  change p*l*p = E t
  rw [mul_assoc,sub_eq_zero.mp h₂,(e t ht).left]

/-- A uniform coordinate tied to the very same flag and algebra.
The ambient calculus contributes a complementary zero atom. -/
def Coordinate (z : Scale F p x) (A : NonUnitalStarSubalgebra ℂ M) (u : M) : Prop :=
  u ∈ A ∧ InCorner p u ∧ star u = u ∧ u*x = x*u ∧
  Tendsto (fun k : ℕ => step z (2^k)) atTop (𝓝 u) ∧
  spectrum ℝ u ⊆ Set.Icc 0 1 ∧ spectrum ℂ u ⊆ Complex.ofReal '' Set.Icc 0 1 ∧
  ∀ t ∈ Set.Icc (0:ℝ) 1,
    F.fcCorner p u (chi (Set.Iic t)) = z.e (t * F.tr p) ∧
    F.tr (F.fcCorner p u (chi (Set.Iic t))) = t * F.tr p

/-- Build the uniform coordinate from any of the environments above. -/
theorem coordinateOfScale (hp : Projection p) {A : NonUnitalStarSubalgebra ℂ M}
    (h : Environment F z A) : ∃ u : M, Coordinate z A u := by
  obtain ⟨closed,hx,_,corner,comm,flag,_,_⟩ := h
  obtain ⟨u,lim,nn,bd⟩ := stepLimit z hp
  have ua : u ∈ A := by
    apply closed.mem_of_tendsto lim
    refine Eventually.of_forall fun k => sum_mem fun j hj => ?_
    have he := endpoints (mem_range.mp hj)
    rw [← Complex.coe_smul]
    exact SMulMemClass.smul_mem _ (sub_mem (flag _ (inMass hp he.2)) (flag _ (inMass hp he.1)))
  have sa := IsSelfAdjoint.of_nonneg nn
  have spec : spectrum ℝ u ⊆ Set.Icc 0 1 := by
    intro t ht
    exact ⟨spectrum_nonneg_of_nonneg nn ht,
      (le_algebraMap_iff_spectrum_le (R := ℝ) sa).mp (by simpa using bd) t ht⟩
  refine ⟨u,ua,corner _ ua,sa.star_eq,comm _ ua _ hx,lim,spec,?_,?_⟩
  · rw [← sa.spectrumRestricts.algebraMap_image]
    exact Set.image_mono spec
  · intro t ht
    have eq := spectralFlag z hp sa.star_eq lim
      (fun s hs => comm _ ua _ (flag _ (inMass hp hs))) ht
    exact ⟨eq,by rw [eq,z.mass _ (inMass hp ht)]⟩

/-- Away from the complementary atom, even the ambient spectral projection
is the difference of two points on the flag. -/
theorem interval (hp : Projection p) {A : NonUnitalStarSubalgebra ℂ M}
    (h : Coordinate z A u) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    F.spectral u (Set.Ioc a b) = z.e (b * F.tr p) - z.e (a * F.tr p) ∧
    F.tr (F.spectral u (Set.Ioc a b)) = (b-a) * F.tr p := by
  obtain ⟨_,hc,hu,_,_,_,_,cdf⟩ := h
  have va := validChi u (show MeasurableSet (Set.Iic a) from measurableSet_Iic)
  have vi := validChi u (show MeasurableSet (Set.Ioc a b) from measurableSet_Ioc)
  have part : (fun y => chi (Set.Ioc a b) y + chi (Set.Iic a) y) = chi (Set.Iic b) := by
    ext1 y
    by_cases hy : y ≤ a
    · simp [chi,hy,hy.trans hab,not_lt.mpr hy]
    · simp [chi,hy,lt_of_not_ge hy]
  have eq : F.fcCorner p u (chi (Set.Ioc a b)) + F.fcCorner p u (chi (Set.Iic a)) =
      F.fcCorner p u (chi (Set.Iic b)) := by
    unfold II1.fcCorner comp II1.fc
    rw [← add_mul,← mul_add,← F.borel.sum hu vi va,part]
  have a' : a ∈ Set.Icc (0:ℝ) 1 := ⟨ha,hab.trans hb⟩
  have b' : b ∈ Set.Icc (0:ℝ) 1 := ⟨ha.trans hab,hb⟩
  rw [(cdf a a').1,(cdf b b').1] at eq
  have ev : F.spectral u (Set.Ioc a b) = z.e (b * F.tr p) - z.e (a * F.tr p) :=
    (F.fc_corner_zero hp hc hu vi (by simp [chi,not_lt.mpr ha])).trans (eq_sub_of_add_eq eq)
  exact ⟨ev,by rw [ev,map_sub,z.mass _ (inMass hp b'),z.mass _ (inMass hp a'),sub_mul]⟩

variable (F : II1 M)

/-- A normal element and a uniform self-adjoint coordinate in one diffuse
commutative corner algebra. No flag or cutting hypothesis is required. -/
theorem uniformCoordinate (hp : Projection p) (hc : InCorner p x) (hn : NormalElt x) :
    ∃ (z : Scale F p x) (A : NonUnitalStarSubalgebra ℂ M) (u : M),
      Environment F z A ∧ Coordinate z A u := by
  obtain ⟨w,A,h⟩ := commutingScale F hp hc hn
  obtain ⟨v,hv⟩ := coordinateOfScale w hp h
  exact ⟨w,A,v,h,hv⟩

/-- U04. The scale, diffuse algebra and coordinate share a single witness. -/
theorem result : TraceCuts F.tr ∧
    ∀ {p x : M}, Projection p → InCorner p x → NormalElt x →
      ∃ (z : Scale F p x) (A : NonUnitalStarSubalgebra ℂ M) (u : M),
        Environment F z A ∧ Coordinate z A u :=
  ⟨traceCuts F, fun hp hc hn => uniformCoordinate F hp hc hn⟩

end
end Compression.Work.U04
