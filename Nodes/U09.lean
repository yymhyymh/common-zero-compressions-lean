import Approved

/-! U09　正交和、强乘法与零压缩（上册第 19 页）。
所有无限和均用有限子集网。伴随极限用有限迹的二范数估计单独证明。 -/
open Compression Compression.Book Compression.Library Filter Topology
namespace Compression.Work.U09

set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)
variable {α ι : Type*} {l : Filter α} {a b : α → M} {x y p q : M}

section Estimates

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

private theorem tr_mono (h : x ≤ y) : F.tr x ≤ F.tr y := by
  have ht := F.n2sq_nonneg (CFC.sqrt (y - x))
  rw [II1.n2sq, (IsSelfAdjoint.of_nonneg CFC.sqrt_nonneg).star_eq,
    CFC.sqrt_mul_sqrt_self _ (sub_nonneg.mpr h), map_sub] at ht
  exact sub_nonneg.mp ht

/-- 迹循环把右乘的估计化为正元的共轭估计。 -/
theorem n2sq_mul_le (x z : M) : F.n2sq (x * z) ≤ ‖z‖ ^ 2 * F.n2sq x := by
  have h := tr_mono F (CStarAlgebra.conjugate_le_norm_smul' (a := x)
    (b := z * star z) (by rw [IsSelfAdjoint, star_mul, star_star]))
  rw [map_smul, smul_eq_mul, CStarRing.norm_self_mul_star, ← sq,
    ← F.traceFacts.cyclic (star x) x] at h
  rw [II1.n2sq, F.traceFacts.cyclic, star_mul, ← mul_assoc, mul_assoc x z]
  exact h

end Estimates

private theorem n2_lim {f : α → M} {g : α → ℝ} (hg : Tendsto g l (𝓝 0))
    (h : ∀ i, F.n2sq (f i) ≤ g i) : Tendsto (fun i => F.n2 (f i)) l (𝓝 0) := by
  have ht : Tendsto (fun i => F.n2sq (f i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
      (fun _ => F.n2sq_nonneg _) h
  simpa only [Real.sqrt_zero, II1.n2] using ht.sqrt

private theorem sq_lim (ha : F.BoundedStrong l a x) (z : M) :
    Tendsto (fun i => F.n2sq ((a i - x) * z)) l (𝓝 0) := by
  simpa only [F.n2_sq, zero_pow (by decide : (2 : ℕ) ≠ 0)] using (ha.2 z).pow 2

theorem boundedStrong_const (l : Filter α) (x : M) :
    F.BoundedStrong l (fun _ => x) x := by
  refine ⟨⟨‖x‖, fun _ => le_rfl⟩, fun z => ?_⟩
  simp [II1.n2, II1.n2sq, tendsto_const_nhds]

theorem boundedStrong_add (ha : F.BoundedStrong l a x) (hb : F.BoundedStrong l b y) :
    F.BoundedStrong l (fun i => a i + b i) (x + y) := by
  obtain ⟨A, hA⟩ := ha.1
  obtain ⟨B, hB⟩ := hb.1
  refine ⟨⟨A+B, fun i => (norm_add_le _ _).trans (add_le_add (hA i) (hB i))⟩, fun z => ?_⟩
  have lim := ((sq_lim F ha z).add (sq_lim F hb z)).const_mul 2
  rw [add_zero, mul_zero] at lim
  apply n2_lim F lim
  intro i
  rw [add_sub_add_comm, add_mul]
  generalize (a i - x) * z = u
  generalize (b i - y) * z = v
  have h := F.n2sq_nonneg (u - v)
  simp only [II1.n2sq, star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub,
    map_add, map_sub] at h ⊢
  linarith only [h]

theorem boundedStrong_mul (ha : F.BoundedStrong l a x) (hb : F.BoundedStrong l b y) :
    F.BoundedStrong l (fun i => a i * b i) (x * y) := F.strongMul ha hb

theorem boundedStrong_smul {R : Type*} [SMul R M] [IsScalarTower R M M]
    (c : R) (ha : F.BoundedStrong l a x) :
    F.BoundedStrong l (fun i => c • a i) (c • x) := by
  simpa only [smul_mul_assoc, one_mul] using
    F.strongMul (boundedStrong_const F l (c • (1 : M))) ha

theorem boundedStrong_sub (ha : F.BoundedStrong l a x) (hb : F.BoundedStrong l b y) :
    F.BoundedStrong l (fun i => a i - b i) (x - y) := by
  simpa only [neg_one_smul, sub_eq_add_neg] using
    boundedStrong_add F ha (boundedStrong_smul F (-1 : ℂ) hb)

theorem boundedStrong_unique [l.NeBot] (hx : F.BoundedStrong l a x)
    (hy : F.BoundedStrong l a y) : x = y := by
  have h := (boundedStrong_sub F hy hx).2 1
  simp only [sub_self, _root_.zero_sub, neg_sub, mul_one] at h
  exact sub_eq_zero.mp (F.n2_zero (tendsto_nhds_unique tendsto_const_nhds h))

theorem boundedStrong_tau (ha : F.BoundedStrong l a x) :
    Tendsto (fun i => F.tau (a i)) l (𝓝 (F.tau x)) := F.strongTrace ha

theorem boundedStrong_tr (ha : F.BoundedStrong l a x) :
    Tendsto (fun i => F.tr (a i)) l (𝓝 (F.tr x)) :=
  (Complex.continuous_re.tendsto _).comp (boundedStrong_tau F ha)

/-- 有限迹下先在 1 上取二范数极限，再估计任意测试向量。 -/
theorem boundedStrong_star (ha : F.BoundedStrong l a x) :
    F.BoundedStrong l (fun i => star (a i)) (star x) := by
  obtain ⟨C, hC⟩ := ha.1
  refine ⟨⟨C, fun i => by rw [norm_star]; exact hC i⟩, fun z => ?_⟩
  have ht := (sq_lim F ha 1).const_mul (‖z‖ ^ 2)
  simp only [mul_zero, mul_one] at ht
  apply n2_lim F ht
  intro i
  rw [← star_sub]
  apply (n2sq_mul_le F _ _).trans_eq
  rw [II1.n2sq, star_star, F.traceFacts.cyclic, II1.n2sq]

theorem boundedStrong_comp (ha : F.BoundedStrong l a p) (hb : F.BoundedStrong l b q) (x : M) :
    F.BoundedStrong l (fun i => a i * x * b i) (p * x * q) :=
  F.strongMul (F.strongMul ha (boundedStrong_const F l x)) hb

private theorem of_eventually_const [l.NeBot] (ha : F.BoundedStrong l a x)
    (h : ∀ᶠ i in l, a i = y) : x = y := by
  refine boundedStrong_unique F ha ⟨ha.1, fun z => ?_⟩
  exact ((boundedStrong_const F l y).2 z).congr' (h.mono fun i hi => by simp only [hi])

theorem boundedStrong_comp_zero [l.NeBot] (ha : F.BoundedStrong l a p)
    (hb : F.BoundedStrong l b q) (h : ∀ᶠ i in l, a i * x * b i = 0) : p * x * q = 0 :=
  of_eventually_const F (boundedStrong_comp F ha hb x) h


variable {e f v : ι → M}

omit [WStarAlgebra M] in
theorem finite_orthogonal_sum (he : OrthogonalFamily e) (s : Finset ι) :
    Projection (∑ i ∈ s, e i) ∧ ∀ i ∈ s, Piece (e i) (∑ j ∈ s, e j) := by
  have right (i) (hi : i ∈ s) : e i * (∑ j ∈ s, e j) = e i := by
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, (he.proj i).sq]
    exact fun j _ hji => he.sep i j hji.symm
  refine ⟨⟨?_, ?_⟩, fun i hi => ⟨he.proj i, right i hi, ?_⟩⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl right
  · rw [star_sum]
    exact Finset.sum_congr rfl (fun i _ => (he.proj i).sa)
  · rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi, (he.proj i).sq]
    exact fun j _ hji => he.sep j i hji

theorem orthogonal_sum (e : ι → M) (he : OrthogonalFamily e) :
    ∃ p, ProjSup (Set.range e) p ∧ HasSum (fun i => F.tr (e i)) (F.tr p) ∧
      F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, e i) p ∧
      Tendsto (fun s : Finset ι => F.tau (∑ i ∈ s, e i)) atTop (𝓝 (F.tau p)) := by
  obtain ⟨p, hp, ht, hs⟩ := F.orthogonalSum e he
  exact ⟨p, hp, ht, hs, boundedStrong_tau F hs⟩

omit [WStarAlgebra M] in
private theorem sup_unique {S : Set M} (hp : ProjSup S p) (hq : ProjSup S q) : p = q :=
  (hp.least q hq.proj hq.upper).right.symm.trans (hq.least p hp.proj hp.upper).left

theorem orthogonal_sum_of_sup (he : OrthogonalFamily e) (hp : ProjSup (Set.range e) p) :
    (∀ i, e i * p = e i ∧ p * e i = e i) ∧
    (∀ s : Finset ι, Piece (∑ i ∈ s, e i) p) ∧
    HasSum (fun i => F.tr (e i)) (F.tr p) ∧
    F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, e i) p := by
  obtain ⟨q, hq, ht, hs⟩ := F.orthogonalSum e he
  obtain rfl := sup_unique hp hq
  have sub (i) := hp.upper _ (Set.mem_range_self i)
  refine ⟨fun i => ⟨(sub i).right, (sub i).left⟩,
    fun s => ⟨(finite_orthogonal_sum he s).1, ?_, ?_⟩, ht, hs⟩
  · rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => (sub i).right
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (sub i).left

private theorem corner_limit {h : M} (hs : F.BoundedStrong l a x) [l.NeBot]
    (ha : ∀ i, InCorner h (a i)) : InCorner h x := by
  have left := F.strongMul (boundedStrong_const F l h) hs
  have right := F.strongMul hs (boundedStrong_const F l h)
  rw [show (fun i => h * a i) = a from funext fun i => (ha i).1] at left
  rw [show (fun i => a i * h) = a from funext fun i => (ha i).2] at right
  exact ⟨boundedStrong_unique F left hs, boundedStrong_unique F right hs⟩

omit [WStarAlgebra M] in
private theorem corner_sum {h : M} (ha : ∀ i, InCorner h (e i)) (s : Finset ι) :
    InCorner h (∑ i ∈ s, e i) := by
  unfold InCorner
  rw [Finset.mul_sum, Finset.sum_mul]
  exact ⟨Finset.sum_congr rfl fun i _ => (ha i).1, Finset.sum_congr rfl fun i _ => (ha i).2⟩

include F in
theorem orthogonal_sum_piece {h : M} (he : OrthogonalFamily e)
    (hp : ProjSup (Set.range e) p) (hh : ∀ i, Piece (e i) h) : Piece p h := by
  have hc := corner_limit F (h := h) (orthogonal_sum_of_sup F he hp).2.2.2
    (corner_sum fun i => ⟨(hh i).left, (hh i).right⟩)
  exact ⟨hp.proj, hc.2, hc.1⟩

theorem orthogonal_sum_corner {h : M} (he : OrthogonalFamily e)
    (hp : ProjSup (Set.range e) p) (hh : Projection h) (hne : h ≠ 0)
    (sub : ∀ i, Piece (e i) h) :
    Piece p h ∧ F.cornerTr h h = 1 ∧ HasSum (fun i => F.cornerTr h (e i)) (F.cornerTr h p) := by
  refine ⟨orthogonal_sum_piece F he hp sub, ?_, ?_⟩
  · rw [F.cornerTr_apply, div_self (F.proj_pos hh hne).ne']
  · simpa only [F.cornerTr_apply] using (orthogonal_sum_of_sup F he hp).2.2.1.div_const (F.tr h)

theorem diagonal_sum (e a : ι → M) (he : OrthogonalFamily e)
    (ha : ∀ i, InCorner (e i) (a i)) (C : ℝ) (hc : 0 ≤ C) (hb : ∀ i, ‖a i‖ ≤ C) :
    ∃ b, ‖b‖ ≤ C ∧ (∀ i, e i * b = a i ∧ b * e i = a i) ∧
      F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, a i) b ∧
      (∀ d, F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, a i) d → d = b) ∧
      ((∀ i, star (a i) = a i) → star b = b) ∧
      (∀ h, (∀ i, InCorner h (e i)) → InCorner h b) := by
  obtain ⟨b, bound, act, hs⟩ := F.diagonalSum e a he ha C hc hb
  refine ⟨b, bound, act, hs, fun _ hd => boundedStrong_unique F hd hs, ?_, ?_⟩
  · intro sa
    have ht := boundedStrong_star F hs
    simp only [star_sum, sa] at ht
    exact boundedStrong_unique F ht hs
  · intro h hh
    apply corner_limit F hs
    apply corner_sum
    intro i
    constructor
    · rw [← (ha i).1, ← mul_assoc, (hh i).1]
    · rw [← (ha i).2, mul_assoc, (hh i).2]

include F in
theorem sup_cross {S T : Set M} (hp : ProjSup S p) (hq : ProjSup T q)
    (h : ∀ a ∈ S, ∀ b ∈ T, a * x * b = 0) : p * x * q = 0 :=
  F.sup_cross hp hq h

include F in
theorem sup_zero (hp : ProjSup (Set.range e) p)
    (h : ∀ i j, e i * x * e j = 0) : comp p x = 0 :=
  F.sup_zero hp h

include F in
/-- 有限部分和上先消去全部交叉项，再由双侧压缩极限得到共同零块。 -/
theorem zeroOn_of_orthogonal {X : Fin 3 → M} (he : OrthogonalFamily e)
    (hp : ProjSup (Set.range e) p) (h : ∀ c i j, e i * X c * e j = 0) : ZeroOn X p := by
  have hs := (orthogonal_sum_of_sup F he hp).2.2.2
  intro c
  apply boundedStrong_comp_zero F hs hs
  apply Eventually.of_forall
  intro s
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_eq_zero fun i _ => h c i j

include F in
theorem zeroOn_of_orthogonal_symm {X : Fin 3 → M} (he : OrthogonalFamily e)
    (hp : ProjSup (Set.range e) p) (sa : ∀ c, star (X c) = X c)
    (hz : ∀ i, ZeroOn X (e i)) (h : ∀ c i j, i ≠ j → e i * X c * e j = 0) :
    ZeroOn X p := by
  apply zeroOn_of_orthogonal F he hp
  intro c i j
  by_cases hij : i = j
  · subst j
    exact hz i c
  · simpa only [star_mul, star_zero, (he.proj i).sa, (he.proj j).sa, sa, mul_assoc]
      using congrArg star (h c j i (Ne.symm hij))


section Algebra

omit [WStarAlgebra M]

private theorem norm_proj (hp : Projection p) : ‖p‖ ≤ 1 := by
  have h : ‖p‖ * ‖p‖ = ‖p‖ := by rw [← CStarRing.norm_star_mul_self, hp.sa, hp.sq]
  nlinarith

private theorem norm_partial (hp : Projection p) (hx : star x * x = p) : ‖x‖ ≤ 1 := by
  rw [← sq_le_one_iff₀ (norm_nonneg x), sq, ← CStarRing.norm_star_mul_self, hx]
  exact norm_proj hp

private theorem partial_source (hp : Projection p) (hx : star x * x = p) : x * p = x := by
  apply sub_eq_zero.mp
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  rw [star_sub, star_mul, hp.sa, sub_mul, mul_assoc p, mul_sub (star x),
    ← mul_assoc (star x), hx, hp.sq, sub_self, mul_zero, sub_self]

private theorem partial_spec (hp : Projection p) (hx : star x * x = p) :
    Projection (x * star x) ∧ EquivBy p (x * star x) x := by
  have hs := partial_source hp hx
  have ht : x * star x * x = x := by rw [mul_assoc, hx, hs]
  exact ⟨⟨by rw [← mul_assoc, ht], by rw [star_mul, star_star]⟩, hx, rfl, hs, ht⟩

private theorem vanish {u w : M} (hu : u * p = u) (hw : q * w = w) (hz : p * q = 0) :
    u * w = 0 := by
  calc
    _ = (u * p) * (q * w) := by rw [hu, hw]
    _ = 0 := by rw [mul_assoc, ← mul_assoc p, hz, zero_mul, mul_zero]

private theorem ortho_sub {d : ι → M} (he : OrthogonalFamily e) (hd : ∀ i, Piece (d i) (e i)) :
    OrthogonalFamily d :=
  ⟨fun i => (hd i).proj, fun i j hij => vanish (hd i).right (hd j).left (he.sep i j hij)⟩

/-- 把同一部分等距限制到一族两两正交的子投影。 -/
private theorem transport {s : M} (he : OrthogonalFamily e) (sub : ∀ i, Piece (e i) p)
    (hs : EquivBy p q s) :
    OrthogonalFamily (fun i => s * e i * star s) ∧
    ∀ i, Piece (s * e i * star s) q := by
  have prod (i j : ι) : s * e i * star s * (s * e j * star s) = s * (e i * e j) * star s := by
    rw [← mul_assoc, ← mul_assoc _ s, mul_assoc _ (star s) s, hs.initial,
      mul_assoc s (e i) p, (sub i).right, mul_assoc s (e i)]
  have proj (i) : Projection (s * e i * star s) :=
    ⟨by rw [prod, (he.proj i).sq], by rw [star_mul, star_mul, star_star, (he.proj i).sa, mul_assoc]⟩
  have fix : star s * q = star s := by
    have sa : star q = q := by rw [← hs.final, star_mul, star_star]
    simpa only [star_mul, sa] using congrArg star hs.onDst
  refine ⟨⟨proj, fun i j hij => ?_⟩, fun i => ⟨proj i, ?_, ?_⟩⟩
  · rw [prod, he.sep i j hij, mul_zero, zero_mul]
  · rw [mul_assoc, fix]
  · rw [← mul_assoc, ← mul_assoc, hs.onDst]

private theorem ortho_pair (he : OrthogonalFamily e) (hf : OrthogonalFamily f)
    (ho : ∀ i j, e i * f j = 0) : OrthogonalFamily (fun i => e i + f i) := by
  refine ⟨fun i => merge_proj (he.proj i) (hf.proj i) (ho i i), fun i j hij => ?_⟩
  rw [add_mul, mul_add, mul_add, he.sep i j hij, hf.sep i j hij, ho i j,
    rev_prod (he.proj j) (hf.proj i) (ho j i), add_zero, add_zero]

private theorem partial_finite (hf : OrthogonalFamily f)
    (hv : ∀ i, EquivBy (e i) (f i) (v i)) (s : Finset ι) :
    (∑ i ∈ s, star (v i)) * (∑ i ∈ s, v i) = ∑ i ∈ s, e i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, (hv i).initial]
  intro j _ hji
  have fix : star (v i) * f i = star (v i) := by
    simpa only [star_mul, (hf.proj i).sa] using congrArg star (hv i).onDst
  exact vanish fix (hv j).onDst (hf.sep i j hji.symm)

private theorem partial_action (he : OrthogonalFamily e) (hf : OrthogonalFamily f)
    (hv : ∀ i, EquivBy (e i) (f i) (v i)) (i : ι) (s : Finset ι) (hi : i ∈ s) :
    (∑ j ∈ s, v j) * e i = v i ∧ f i * (∑ j ∈ s, v j) = v i := by
  constructor
  · rw [Finset.sum_mul, Finset.sum_eq_single_of_mem i hi, (hv i).onSrc]
    intro j _ hji
    rw [← (hv j).onSrc, mul_assoc, he.sep j i hji, mul_zero]
  · rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, (hv i).onDst]
    intro j _ hji
    rw [← (hv j).onDst, ← mul_assoc, hf.sep i j hji.symm, zero_mul]

end Algebra


/-- 初支撑总迹至多一半时，只须把它移到终支撑的正交补中。
    移动后的初支撑与原终支撑逐项相加，成为 T04 所需的正交角。 -/
private theorem small_sum (he : OrthogonalFamily e) (hf : OrthogonalFamily f)
    (hv : ∀ i, EquivBy (e i) (f i) (v i)) {t : ℝ}
    (mass : HasSum (fun i => F.tr (e i)) t) (bound : t ≤ 1 / 2) :
    ∃ w, F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, v i) w := by
  obtain ⟨E, hE, te, _⟩ := F.orthogonalSum e he
  obtain ⟨D, hD, td, _⟩ := F.orthogonalSum f hf
  have eq : F.tr E = F.tr D := by
    apply HasSum.unique _ td
    simpa only [fun i => F.trace_equiv (hv i)] using te
  have one : Projection (1 : M) := ⟨one_mul _, star_one _⟩
  have below : Piece D 1 := ⟨hD.proj, mul_one _, one_mul _⟩
  obtain ⟨H, s, hH, hs⟩ := F.compareProj hE.proj (below.compl one).proj (by
    rw [map_sub, F.traceFacts.one, ← eq, te.unique mass]
    linarith)
  let d (i : ι) := s * e i * star s
  have sub (i) := hE.upper _ (Set.mem_range_self i)
  obtain ⟨hd, hsub⟩ := transport he sub hs
  have ho (i j) : d i * f j = 0 := by
    have h := ((hsub i).trans hH).right
    have k := (hD.upper _ (Set.mem_range_self j)).left
    exact vanish h k (by rw [sub_mul, one_mul, hD.proj.sq, sub_self])
  let a (i : ι) := v i * star s
  have recov (i) : a i * s = v i := by
    have fix : v i * E = v i := by rw [← (hv i).onSrc, mul_assoc, (sub i).right]
    rw [show a i = v i * star s from rfl, mul_assoc, hs.initial, fix]
  have ha (i) : InCorner (d i + f i) (a i) := by
    have left : f i * a i = a i := by dsimp [a]; rw [← mul_assoc, (hv i).onDst]
    have right : a i * d i = a i := by
      unfold d
      rw [← mul_assoc, ← mul_assoc, recov, (hv i).onSrc]
    constructor
    · rw [add_mul, left, ← left, ← mul_assoc, ho, zero_mul, zero_add]
    · rw [mul_add, right, ← right, mul_assoc (a i) (d i) (f i), ho, mul_zero, add_zero]
  have norm (i) : ‖a i‖ ≤ 1 := by
    apply (norm_mul_le (v i) (star s)).trans
    rw [norm_star]
    exact mul_le_one₀ (norm_partial (he.proj i) (hv i).initial) (norm_nonneg _)
      (norm_partial hE.proj hs.initial)
  obtain ⟨b, _, _, hb⟩ := F.diagonalSum (fun i => d i + f i) a (ortho_pair hd hf ho)
    ha 1 zero_le_one norm
  refine ⟨b * s, ?_⟩
  simpa only [Finset.sum_mul, recov] using F.strongMul hb (boundedStrong_const F atTop s)

/-- 只切初支撑，终支撑由给定部分等距搬运得到。 -/
private theorem slice_sum (he : OrthogonalFamily e) (hf : OrthogonalFamily f)
    (hv : ∀ i, EquivBy (e i) (f i) (v i)) {d : ι → M}
    (sub : ∀ i, Piece (d i) (e i)) (half : ∀ i, F.tr (d i) = F.tr (e i) / 2) :
    ∃ w, F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, v i * d i) w := by
  let u (i) := v i * d i
  let g (i) := u i * star (u i)
  have spec (i) : Projection (g i) ∧ EquivBy (d i) (g i) (u i) := by
    apply partial_spec (sub i).proj
    unfold u
    rw [star_mul, (sub i).proj.sa, mul_assoc, ← mul_assoc (star (v i)),
      (hv i).initial, (sub i).left, (sub i).proj.sq]
  have subg (i) : Piece (g i) (f i) := by
    have fix : f i * g i = g i := by
      unfold g u
      rw [← mul_assoc, ← mul_assoc, (hv i).onDst]
    exact ⟨(spec i).1, by
      simpa only [star_mul, (hf.proj i).sa, (spec i).1.sa] using congrArg star fix, fix⟩
  obtain ⟨E, hE, ht, _⟩ := F.orthogonalSum e he
  apply small_sum F (ortho_sub he sub) (ortho_sub hf subg) (fun i => (spec i).2)
    (t := F.tr E / 2)
  · simpa only [half] using ht.div_const 2
  · exact div_le_div_of_nonneg_right (F.trace_le_one hE.proj) (by norm_num)

private theorem partial_limit (he : OrthogonalFamily e) (hf : OrthogonalFamily f)
    (hv : ∀ i, EquivBy (e i) (f i) (v i)) :
    ∃ w, F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, v i) w := by
  have cut (i) : ∃ d, Piece d (e i) ∧ F.tr d = F.tr (e i) / 2 :=
    F.cuts (he.proj i) _ (div_nonneg (F.traceFacts.nonneg (he.proj i)) (by norm_num))
      (half_le_self (F.traceFacts.nonneg (he.proj i)))
  choose d sub ht using cut
  obtain ⟨w, hw⟩ := slice_sum F he hf hv sub ht
  obtain ⟨w', hw'⟩ := slice_sum F he hf hv (d := fun i => e i - d i)
    (fun i => (sub i).compl (he.proj i)) (fun i => by rw [map_sub, ht]; ring)
  have h (i) : v i * d i + v i * (e i - d i) = v i := by rw [← mul_add, add_sub_cancel, (hv i).onSrc]
  exact ⟨w + w', by simpa only [← Finset.sum_add_distrib, h] using boundedStrong_add F hw hw'⟩


omit [WStarAlgebra M] in
private theorem as_equiv (he : OrthogonalFamily e)
    (hv : ∀ i, star (v i) * v i = e i ∧ v i * star (v i) = f i) :
    ∀ i, EquivBy (e i) (f i) (v i) := by
  intro i
  rw [← (hv i).2]
  exact (partial_spec (he.proj i) (hv i).1).2

omit [WStarAlgebra M] in
theorem partial_isometry_finite (he : OrthogonalFamily e) (hf : OrthogonalFamily f)
    (hv : ∀ i, star (v i) * v i = e i ∧ v i * star (v i) = f i) (s : Finset ι) :
    ‖∑ i ∈ s, v i‖ ≤ 1 ∧ ‖∑ i ∈ s, star (v i)‖ ≤ 1 := by
  have h : ‖∑ i ∈ s, v i‖ ≤ 1 :=
    norm_partial (finite_orthogonal_sum he s).1 (by
      rw [star_sum, partial_finite hf (as_equiv he hv)])
  exact ⟨h, by rw [← star_sum, norm_star]; exact h⟩

/-- 对原族和伴随族分别传递强极限，有限和的两个支撑乘积分别给出两个上确界。 -/
theorem partial_isometry_sum (he : OrthogonalFamily e) (hf : OrthogonalFamily f)
    (hv : ∀ i, star (v i) * v i = e i ∧ v i * star (v i) = f i)
    (hp : ProjSup (Set.range e) p) (hq : ProjSup (Set.range f) q) :
    ∃ w, star w * w = p ∧ w * star w = q ∧ ‖w‖ ≤ 1 ∧
      (∀ i, w * e i = v i ∧ f i * w = v i) ∧
      F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, v i) w ∧
      F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, star (v i)) (star w) := by
  have spec := as_equiv he hv
  obtain ⟨w, hw⟩ := partial_limit F he hf spec
  have hw' := boundedStrong_star F hw
  simp only [star_sum] at hw'
  have initial : star w * w = p := by
    have ht := F.strongMul hw' hw
    simp only [partial_finite hf spec] at ht
    exact boundedStrong_unique F ht (orthogonal_sum_of_sup F he hp).2.2.2
  have final : w * star w = q := by
    have adj := as_equiv hf (v := fun i => star (v i)) (f := e)
      (fun i => by rw [star_star]; exact (hv i).symm)
    have prod (s : Finset ι) :
        (∑ i ∈ s, v i) * (∑ i ∈ s, star (v i)) = ∑ i ∈ s, f i := by
      simpa only [star_star] using partial_finite he adj s
    have ht := F.strongMul hw hw'
    simp only [prod] at ht
    exact boundedStrong_unique F ht (orthogonal_sum_of_sup F hf hq).2.2.2
  refine ⟨w, initial, final, norm_partial hp.proj initial, ?_, hw, hw'⟩
  intro i
  have act := (eventually_ge_atTop ({i} : Finset ι)).mono fun s hs =>
    partial_action he hf spec i s (hs (Finset.mem_singleton_self i))
  exact ⟨of_eventually_const F (F.strongMul hw (boundedStrong_const F atTop (e i)))
      (act.mono fun _ h => h.1),
    of_eventually_const F (F.strongMul (boundedStrong_const F atTop (f i)) hw)
      (act.mono fun _ h => h.2)⟩

/-- 趋零估计本身适用于任意投影网。 -/
theorem proj_tendsto_zero (hf : ∀ i, Projection (a i))
    (ht : Tendsto (fun i => F.tr (a i)) l (𝓝 0)) : F.BoundedStrong l a 0 := by
  refine ⟨⟨1, fun i => norm_proj (hf i)⟩, fun z => ?_⟩
  have h := ht.const_mul (‖z‖ ^ 2)
  rw [mul_zero] at h
  apply n2_lim F h
  intro i
  rw [sub_zero]
  apply (n2sq_mul_le F _ _).trans_eq
  rw [II1.n2sq, (hf i).sa, (hf i).sq]

theorem decreasing_proj_tendsto_zero (f : ℕ → M) (hf : ∀ n, Projection (f n))
    (_step : ∀ n, Piece (f (n + 1)) (f n))
    (ht : Tendsto (fun n => F.tr (f n)) atTop (𝓝 0)) :
    F.BoundedStrong atTop f 0 ∧ (∀ u, (∀ n, Piece u (f n)) → u = 0) := by
  refine ⟨proj_tendsto_zero F hf ht, fun u hu => F.proj_zero (hu 0).proj ?_⟩
  exact le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht
    (Eventually.of_forall fun n => F.piece_trace (hu n) (hf n))) (F.traceFacts.nonneg (hu 0).proj)


/-- U09 汇总。网、指标族和标量的类型分别全称量化。
    各分项亦可直接通过上方的同名独立定理调用。 -/
theorem result :
    (∀ x z : M, F.n2sq (x * z) ≤ ‖z‖ ^ 2 * F.n2sq x) ∧
    (∀ {α : Type*} (l : Filter α),
      (∀ x : M, F.BoundedStrong l (fun _ => x) x) ∧
      (∀ {a : α → M} {x}, F.BoundedStrong l a x →
        (∀ {R : Type*} [SMul R M] [IsScalarTower R M M] (c : R),
          F.BoundedStrong l (fun i => c • a i) (c • x)) ∧
        F.BoundedStrong l (fun i => star (a i)) (star x) ∧
        Tendsto (fun i => F.tau (a i)) l (𝓝 (F.tau x)) ∧
        Tendsto (fun i => F.tr (a i)) l (𝓝 (F.tr x)) ∧
        (∀ [l.NeBot] {y}, F.BoundedStrong l a y → x = y) ∧
        (∀ {b : α → M} {y}, F.BoundedStrong l b y →
          F.BoundedStrong l (fun i => a i + b i) (x + y) ∧
          F.BoundedStrong l (fun i => a i - b i) (x - y) ∧
          F.BoundedStrong l (fun i => a i * b i) (x * y) ∧
          ∀ z, F.BoundedStrong l (fun i => a i * z * b i) (x * z * y) ∧
            (∀ [l.NeBot], (∀ᶠ i in l, a i * z * b i = 0) → x * z * y = 0))) ∧
      (∀ {a : α → M}, (∀ i, Projection (a i)) →
        Tendsto (fun i => F.tr (a i)) l (𝓝 0) → F.BoundedStrong l a 0)) ∧
    (∀ {S T : Set M} {p q x : M}, ProjSup S p → ProjSup T q →
      (∀ a ∈ S, ∀ b ∈ T, a * x * b = 0) → p * x * q = 0) ∧
    (∀ {ι : Type*} (e : ι → M),
      (∀ {p x}, ProjSup (Set.range e) p → (∀ i j, e i * x * e j = 0) → comp p x = 0) ∧
      (OrthogonalFamily e →
        (∀ s : Finset ι, Projection (∑ i ∈ s, e i) ∧ ∀ i ∈ s, Piece (e i) (∑ j ∈ s, e j)) ∧
        (∃ p, ProjSup (Set.range e) p ∧ HasSum (fun i => F.tr (e i)) (F.tr p) ∧
          F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, e i) p ∧
          Tendsto (fun s : Finset ι => F.tau (∑ i ∈ s, e i)) atTop (𝓝 (F.tau p))) ∧
        (∀ {p}, ProjSup (Set.range e) p →
          (∀ i, e i * p = e i ∧ p * e i = e i) ∧
          (∀ s : Finset ι, Piece (∑ i ∈ s, e i) p) ∧
          HasSum (fun i => F.tr (e i)) (F.tr p) ∧
          F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, e i) p ∧
          (∀ h, (∀ i, Piece (e i) h) → Piece p h ∧ (Projection h → h ≠ 0 →
            F.cornerTr h h = 1 ∧ HasSum (fun i => F.cornerTr h (e i)) (F.cornerTr h p))) ∧
          (∀ X : Fin 3 → M, ((∀ c i j, e i * X c * e j = 0) → ZeroOn X p) ∧
            ((∀ c, star (X c) = X c) → (∀ i, ZeroOn X (e i)) →
              (∀ c i j, i ≠ j → e i * X c * e j = 0) → ZeroOn X p))) ∧
        (∀ a : ι → M, (∀ i, InCorner (e i) (a i)) → ∀ C : ℝ, 0 ≤ C → (∀ i, ‖a i‖ ≤ C) →
          ∃ b, ‖b‖ ≤ C ∧ (∀ i, e i * b = a i ∧ b * e i = a i) ∧
            F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, a i) b ∧
            (∀ d, F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, a i) d → d = b) ∧
            ((∀ i, star (a i) = a i) → star b = b) ∧
            (∀ h, (∀ i, InCorner h (e i)) → InCorner h b)) ∧
        (∀ {f v : ι → M}, OrthogonalFamily f →
          (∀ i, star (v i) * v i = e i ∧ v i * star (v i) = f i) →
          (∀ s : Finset ι, ‖∑ i ∈ s, v i‖ ≤ 1 ∧ ‖∑ i ∈ s, star (v i)‖ ≤ 1) ∧
          ∀ {p q}, ProjSup (Set.range e) p → ProjSup (Set.range f) q →
            ∃ w, star w * w = p ∧ w * star w = q ∧ ‖w‖ ≤ 1 ∧
              (∀ i, w * e i = v i ∧ f i * w = v i) ∧
              F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, v i) w ∧
              F.BoundedStrong atTop (fun s : Finset ι => ∑ i ∈ s, star (v i)) (star w)))) ∧
    (∀ f : ℕ → M, (∀ n, Projection (f n)) → (∀ n, Piece (f (n + 1)) (f n)) →
      Tendsto (fun n => F.tr (f n)) atTop (𝓝 0) →
      F.BoundedStrong atTop f 0 ∧ (∀ u, (∀ n, Piece u (f n)) → u = 0)) := by
  refine ⟨n2sq_mul_le F, ?_, fun hp hq => sup_cross F hp hq, ?_, decreasing_proj_tendsto_zero F⟩
  · intro α l
    refine ⟨boundedStrong_const F l, ?_, fun hf => proj_tendsto_zero F hf⟩
    intro a x ha
    refine ⟨fun c => boundedStrong_smul F c ha, boundedStrong_star F ha, boundedStrong_tau F ha,
      boundedStrong_tr F ha, fun hy => boundedStrong_unique F ha hy, ?_⟩
    intro b y hb
    exact ⟨boundedStrong_add F ha hb, boundedStrong_sub F ha hb, boundedStrong_mul F ha hb,
      fun z => ⟨boundedStrong_comp F ha hb z, fun hz => boundedStrong_comp_zero F ha hb hz⟩⟩
  · intro ι e
    refine ⟨fun hp => sup_zero F hp, fun he => ⟨finite_orthogonal_sum he, orthogonal_sum F e he,
      ?_, fun a => diagonal_sum F e a he, ?_⟩⟩
    · intro p hp
      obtain ⟨act, sub, ht, hs⟩ := orthogonal_sum_of_sup F he hp
      exact ⟨act, sub, ht, hs, fun _ hh => ⟨orthogonal_sum_piece F he hp hh,
        fun ph nh => (orthogonal_sum_corner F he hp ph nh hh).2⟩,
        fun _ => ⟨zeroOn_of_orthogonal F he hp, zeroOn_of_orthogonal_symm F he hp⟩⟩
    · intro f v hf hv
      exact ⟨partial_isometry_finite he hf hv, fun hp hq => partial_isometry_sum F he hf hv hp hq⟩

end Compression.Work.U09
