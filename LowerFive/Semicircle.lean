import LowerFive.GNS

/-! The semicircle sign by iteration of odd polynomials and bounded convergence. -/
noncomputable section
namespace Compression.LowerFive.Semicircle
open Library Diagonal Filter Topology MeasureTheory
open scoped InnerProductSpace
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M)

def iter : ℕ → ℝ → ℝ
  | 0, x => x
  | n+1, x => iter n x + (1/2) * iter n x * (1 + (-1) * (iter n x * iter n x))

theorem step_up {x : ℝ} (h : 0 ≤ x) (k : x ≤ 1) (n : ℕ) :
    x ≤ iter n x ∧ iter n x ≤ 1 ∧ iter n x ≤ iter (n+1) x := by
  have h0 (y : ℝ) (hy : 0 ≤ y) (hy' : y ≤ 1) :
      y ≤ y + 1/2*y*(1+ -1*(y*y)) ∧ y + 1/2*y*(1+ -1*(y*y)) ≤ 1 := by
    constructor
    · nlinarith [mul_nonneg hy (sub_nonneg.mpr (mul_le_one₀ hy' hy hy'))]
    · nlinarith [mul_nonneg (sq_nonneg (1-y)) (show 0 ≤ 2 + y by linarith)]
  induction n with
  | zero => exact ⟨le_rfl,k,(h0 x h k).1⟩
  | succ n ih =>
    have ha := ih.1.trans ih.2.2
    have hb : iter (n+1) x ≤ 1 := (h0 _ (h.trans ih.1) ih.2.1).2
    exact ⟨ha,hb,(h0 _ (h.trans ha) hb).1⟩

theorem iter_neg (x : ℝ) (n : ℕ) : iter n (-x) = -iter n x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter,ih,iter]; ring

theorem iter_bound {x : ℝ} (h : |x| ≤ 1) (n : ℕ) : |iter n x| ≤ 1 := by
  have hp := step_up (abs_nonneg _) h n
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx] at hp
    exact (abs_of_nonneg (hx.trans hp.1)).le.trans hp.2.1
  · rw [abs_of_nonpos hx,iter_neg] at hp
    exact abs_le.mpr ⟨by linarith [hp.2.1], by linarith [hp.1]⟩

theorem iter_limit {x : ℝ} (h : 0 < x) (k : x ≤ 1) :
    Tendsto (fun n => iter n x) atTop (𝓝 1) := by
  let L := ⨆ n, iter n x
  have ht : Tendsto (fun n => iter n x) atTop (𝓝 L) :=
    tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => (step_up h.le k n).2.2)
      ⟨1,by rintro _ ⟨n,rfl⟩; exact (step_up h.le k n).2.1⟩
  have hl : 0 < L := h.trans_le (ge_of_tendsto' ht fun n => (step_up h.le k n).1)
  have he : Tendsto (fun n => iter (n+1) x) atTop
      (𝓝 (L + 1/2*L*(1+ -1*(L*L)))) :=
    ht.add ((ht.const_mul _).mul ((ht.mul ht).const_mul _ |>.const_add _))
  have hh := tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).mpr ht) he
  have hz : 1/2*L*(1+ -1*(L*L)) = 0 := by linarith
  have hh' := (mul_eq_zero.mp hz).resolve_left (by positivity)
  have h1 : L = 1 := by nlinarith
  rwa [← h1]

def sign (t : ℝ) : ℂ := if 0 < t then 1 else -1

omit [WStarAlgebra M] in
theorem valid_sign (a : M) : ValidBorel a sign :=
  ⟨Measurable.ite measurableSet_Ioi measurable_const measurable_const,1,
    by intro s _; unfold sign; split <;> simp⟩

def phase (a : M) := F.fc a sign

theorem phase_sa {a : M} (ha : star a = a) : star (phase F a) = phase F a := by
  unfold phase II1.fc
  rw [← F.borel.adj ha (valid_sign a)]
  congr 1
  funext t
  unfold sign
  split <;> simp

theorem phase_sq {a : M} (ha : star a = a) : phase F a * phase F a = 1 := by
  have e : (fun t => sign t * sign t) = fun _ => (1:ℂ) := by
    funext t; unfold sign; split <;> simp
  unfold phase II1.fc
  rw [← F.borel.prod ha (valid_sign a) (valid_sign a),e,F.borel.scalar ha,one_smul]

def approxFn (a : M) (n : ℕ) (s : ℝ) : ℂ := iter n ((‖a‖+1)⁻¹ * s)
def opIter (a : M) : ℕ → M
  | 0 => (((‖a‖+1)⁻¹:ℝ):ℂ) • a
  | n+1 => opIter a n + ((1/2:ℂ) • opIter a n) *
      (1 + (-1:ℂ) • (opIter a n * opIter a n))

theorem approx_fc {a : M} (ha : star a = a) (n : ℕ) :
    ValidBorel a (approxFn a n) ∧ F.borel.val a (approxFn a n) = opIter a n := by
  induction n with
  | zero =>
    rw [show approxFn a 0 = fun t : ℝ => (((‖a‖+1)⁻¹:ℝ):ℂ) * (t:ℂ) by
      funext t; simp only [approxFn,iter,Complex.ofReal_mul]]
    refine ⟨vm (vc a _) (vx a), ?_⟩
    rw [F.borel.prod ha (vc a _) (vx a),F.borel.scalar ha, F.borel.coord ha,
      smul_mul_assoc,one_mul,opIter]
  | succ n ih =>
    let q := approxFn a n
    have he : approxFn a (n+1) = fun t => q t + (1/2:ℂ)*q t*(1 + -1*(q t*q t)) := by
      funext t
      simp only [q,approxFn,iter,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_neg,
        Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    have h := ih.1
    have hl := vm (vc a (1/2)) h
    have hr := va (vc a 1) (vm (vc a (-1)) (vm h h))
    rw [he]
    refine ⟨va h (vm hl hr), ?_⟩
    change F.borel.val a (fun t => approxFn a n t + (1/2:ℂ)*approxFn a n t*
      (1 + -1*(approxFn a n t*approxFn a n t))) = _
    rw [F.borel.sum ha h (vm hl hr),F.borel.prod ha hl hr,F.borel.prod ha (vc a (1/2)) h,
      F.borel.sum ha (vc a 1) (vm (vc a (-1)) (vm h h)),
      F.borel.prod ha (vc a (-1)) (vm h h),F.borel.prod ha h h,ih.2]
    simp only [F.borel.scalar ha,smul_mul_assoc,one_mul,one_smul,opIter]

theorem phase_limit {a : M} (ha : star a = a) (hz : F.spectral a {0} = 0) :
    Tendsto (fun n => ι F (opIter a n)) atTop (𝓝 (ι F (phase F a))) := by
  letI := F.borel.prob ha
  let d := fun n s => approxFn a n s + -1 * sign s
  let k := fun n s => star (d n s) * d n s
  have e (n : ℕ) : Integrable (k n) (F.borel.μ a) ∧
      F.tau (star (opIter a n - phase F a) * (opIter a n - phase F a)) =
        ∫ s, k n s ∂(F.borel.μ a) := by
    obtain ⟨h,h'⟩ := approx_fc F ha n
    have hd : ValidBorel a (d n) := va h (vm (vc a (-1)) (valid_sign a))
    have hed : F.borel.val a (d n) = opIter a n - phase F a := by
      unfold d
      rw [F.borel.sum ha h (vm (vc a (-1)) (valid_sign a)),h',
        F.borel.prod ha (vc a (-1)) (valid_sign a),F.borel.scalar ha,smul_mul_assoc,
        one_mul,neg_one_smul,sub_eq_add_neg]
      rfl
    have hh := F.borel.trace ha (vm (vs hd) hd)
    rw [F.borel.prod ha (vs hd) hd,F.borel.adj ha hd,hed] at hh
    exact hh
  have hs {s : ℝ} (h : |s| ≤ ‖a‖) : |(‖a‖+1)⁻¹*s| ≤ 1 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < (‖a‖+1)⁻¹),inv_mul_le_iff₀ (by positivity)]
    linarith
  have hb (n : ℕ) : ∀ᵐ s ∂(F.borel.μ a), ‖k n s‖ ≤ 4 := by
    filter_upwards [supported (F := F) ha] with s h
    have h' : ‖d n s‖ ≤ 2 := by
      refine (norm_add_le _ _).trans ?_
      rw [approxFn,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_neg,norm_one,one_mul]
      have ht : ‖sign s‖ = 1 := by unfold sign; split <;> simp
      linarith [iter_bound (hs h) n]
    rw [show k n s = star (d n s) * d n s from rfl,norm_mul,norm_star]
    nlinarith [norm_nonneg (d n s)]
  have hn : ∀ᵐ s ∂(F.borel.μ a), s ≠ 0 := by
    have he := F.spectral_mass ha (measurableSet_singleton 0)
    rw [hz,map_zero] at he
    have hh := (measureReal_eq_zero_iff (μ := F.borel.μ a) (s := {0})).mp he.symm
    simpa [ae_iff] using hh
  have ht : ∀ᵐ s ∂(F.borel.μ a), Tendsto (fun n => k n s) atTop (𝓝 (0:ℂ)) := by
    filter_upwards [supported (F := F) ha,hn] with s h h0
    have hl : Tendsto (fun n => approxFn a n s) atTop (𝓝 (sign s)) := by
      rcases lt_or_gt_of_ne h0 with h'|h'
      · have hp : 0 < -((‖a‖+1)⁻¹*s) := neg_pos.mpr (mul_neg_of_pos_of_neg (by positivity) h')
        have hh := (iter_limit hp (by linarith [(abs_le.mp (hs h)).1])).neg
        simpa [approxFn,sign,not_lt.mpr h'.le,iter_neg,Function.comp_def] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hh
      · have hh := iter_limit (mul_pos (by positivity : 0 < (‖a‖+1)⁻¹) h') (le_trans
          (le_abs_self _) (hs h))
        simpa [approxFn, sign,h',Function.comp_def] using
          Complex.continuous_ofReal.continuousAt.tendsto.comp hh
    have hd : Tendsto (fun n => d n s) atTop (𝓝 0) := by
      simpa [d] using hl.add_const (-1 * sign s)
    simpa only [star_zero,zero_mul] using hd.star.mul hd
  have hu := tendsto_integral_of_dominated_convergence (μ := F.borel.μ a)
    (F := k) (f := fun _ => 0) (fun _ => 4)
    (fun n => (e n).1.aestronglyMeasurable) (integrable_const _) hb ht
  rw [integral_zero] at hu
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [← map_sub,norm_ι,II1.n2,II1.n2sq,II1.tr_eq_re,(e _).2]
  simpa only [Function.comp_def,Complex.zero_re,Real.sqrt_zero] using
    (Real.continuous_sqrt.comp Complex.continuous_re).continuousAt.tendsto.comp hu

def closedSpan (S : Set M) := (Submodule.span ℂ (ι F '' S)).topologicalClosure
def Cl (S : Set M) (x : M) := ι F x ∈ closedSpan F S
variable {F} {S D P : Set M} {x y : M}

theorem member (h : x ∈ S) : Cl F S x :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_,h,rfl⟩)

theorem Cl.smul (hx : Cl F S x) (c : ℂ) : Cl F S (c • x) := by
  rw [Cl,map_smul]
  exact (closedSpan F S).smul_mem c hx

theorem Cl.add (hx : Cl F S x) (hy : Cl F S y) : Cl F S (x+y) := by
  rw [Cl,map_add]
  exact (closedSpan F S).add_mem hx hy

theorem Cl.neg (hx : Cl F S x) : Cl F S (-x) := by
  rw [Cl,map_neg]
  exact (closedSpan F S).neg_mem hx

theorem Cl.test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (hx : Cl F S x) (L : L2 F →L[ℂ] E) (K : Submodule ℂ E)
    (hk : IsClosed (K : Set E)) (h : ∀ s ∈ S, L (ι F s) ∈ K) : L (ι F x) ∈ K := by
  have he : Submodule.span ℂ (ι F '' S) ≤ K.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s,hs,rfl⟩
    exact h s hs
  exact (Submodule.span ℂ (ι F '' S)).topologicalClosure_minimal he
    (hk.preimage L.continuous) hx

theorem Cl.bind (hx : Cl F S x) (h : ∀ s ∈ S, Cl F D s) : Cl F D x :=
  hx.test (ContinuousLinearMap.id ℂ (L2 F)) (closedSpan F D)
    (Submodule.isClosed_topologicalClosure _) h

theorem Cl.mul (hx : Cl F S x) (hy : Cl F D y)
    (h : ∀ s ∈ S, ∀ t ∈ D, Cl F P (s*t)) : Cl F P (x*y) := by
  rw [Cl,← R_op_ι]
  apply hx.test _ _ (Submodule.isClosed_topologicalClosure _)
  intro s hs
  rw [R_op_ι,← L_op_ι]
  apply hy.test _ _ (Submodule.isClosed_topologicalClosure _)
  intro t ht
  rw [L_op_ι]
  exact h s hs t ht

theorem Cl.trace_zero (hx : Cl F S x) (h : ∀ s ∈ S, F.tau s = 0) : F.tau x = 0 := by
  have he : ⟪ι F 1,ι F x⟫_ℂ = 0 := by
    apply hx.test (innerSL ℂ (ι F 1)) ⊥ isClosed_singleton
    intro s hs
    change ⟪ι F 1,ι F s⟫_ℂ = 0
    rw [inner_ι,star_one,one_mul,h s hs]
  rwa [inner_ι,star_one,one_mul] at he

theorem phase_cl {a : M} (ha : star a = a) (hz : F.spectral a {0} = 0)
    (hs : Cl F S a)
    (h : ∀ x y z, Cl F S x → Cl F S y → Cl F S z → Cl F S (x*(y*z))) :
    Cl F S (phase F a) := by
  have hmem (n : ℕ) : Cl F S (opIter a n) := by
    induction n with
    | zero => exact hs.smul _
    | succ n ih =>
      rw [opIter, add_comm (1:M), mul_add,mul_one,mul_smul_comm,smul_mul_assoc]
      exact ih.add (((h _ _ _ ih ih ih).smul _).smul _ |>.add (ih.smul _))
  exact (Submodule.isClosed_topologicalClosure _).mem_of_tendsto
    (phase_limit F ha hz) (Eventually.of_forall hmem)

variable (u : unitary M)
def power (k : ℤ) : M := ↑(u^k)
def oddPowers := Set.range (fun n : ℤ => power u (2*n+1))
def evenPowers := Set.range (fun n : ℤ => power u (2*n))

omit [WStarAlgebra M] in
theorem power_mul (n m : ℤ) : power u n * power u m = power u (n+m) :=
  congrArg Subtype.val (zpow_add u n m).symm

omit [WStarAlgebra M] in
theorem power_star (n : ℤ) : star (power u n) = power u (-n) :=
  congrArg Subtype.val (zpow_neg u n).symm

theorem odd_odd (hx : Cl F (oddPowers u) x) (hy : Cl F (oddPowers u) y) :
    Cl F (evenPowers u) (x*y) := by
  apply hx.mul hy
  rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
  apply member
  exact ⟨n+m+1,by dsimp only; rw [power_mul]; ring_nf⟩

def imag : M := (-Complex.I) • (power u 1 - power u (-1))

omit [WStarAlgebra M] in
theorem imag_sa : star (imag u) = imag u := by
  rw [imag,star_smul,star_sub,power_star,power_star,neg_neg,star_neg,Complex.star_def,
    Complex.conj_I,neg_neg,← neg_sub,smul_neg,neg_smul]

theorem sign_odd (hz : F.spectral (imag u) {0} = 0) :
    Cl F (oddPowers u) (phase F (imag u)) := by
  apply phase_cl (imag_sa u) hz
  · rw [imag,sub_eq_add_neg]
    have h1 : Cl F (oddPowers u) (power u 1) := member ⟨0,rfl⟩
    have h2 : Cl F (oddPowers u) (power u (-1)) := member ⟨-1,rfl⟩
    exact (h1.add h2.neg).smul _
  · intro x y z hx hy hz'
    apply hx.mul (odd_odd u hy hz')
    rintro _ ⟨n,rfl⟩ _ ⟨m,rfl⟩
    apply member
    exact ⟨n+m,by dsimp only; rw [power_mul]; ring_nf⟩

def Haar (F : II1 M) (u : unitary M) : Prop := ∀ k : ℤ, k ≠ 0 → F.tau (power u k) = 0

theorem haar_orthonormal (h : Haar F u) :
    Orthonormal ℂ (fun n : ℕ => ι F (power u (-(2*n)))) := by
  apply orthonormal_iff_ite.mpr
  intro i j
  rw [inner_ι,power_star,power_mul]
  split
  · subst j; simp [power,F.one]
  · exact h _ (by omega)

theorem imag_no_atom (h : Haar F u) : F.spectral (imag u) {0} = 0 := by
  let p := F.spectral (imag u) {0}
  have hp : Projection p := F.spectral_proj (imag_sa u) (measurableSet_singleton 0)
  have hv := vi (imag u) (measurableSet_singleton 0)
  have hz : imag u * p = 0 := by
    have e := F.borel.prod (imag_sa u) (vx (imag u)) hv
    rw [F.borel.coord (imag_sa u)] at e
    have he : (fun t : ℝ => (t:ℂ)*chi {0} t) = fun _ => 0 := by
      funext t; by_cases ht : t = 0 <;> simp [chi,ht]
    rw [he,F.borel.scalar (imag_sa u),zero_smul] at e
    exact e.symm
  rw [imag,smul_mul_assoc,smul_eq_zero] at hz
  have he := hz.resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  have hf := congrArg (power u 1 * ·) he
  simp only [← mul_assoc,mul_sub,power_mul,mul_zero] at hf
  have he' : power u 2 * p = p := by
    have ho : power u 0 = 1 := by simp [power]
    norm_num [ho,sub_mul] at hf
    exact sub_eq_zero.mp hf
  have hfix (i : ℕ) : power u (2*i) * p = p := by
    induction i with
    | zero => simp [power]
    | succ i ih =>
      rw [show (2:ℤ) * (i+1:ℕ) = 2 + 2*i by omega, ← power_mul, mul_assoc, ih, he']
  have heq (i : ℕ) : ⟪ι F (power u (-(2*i))), ι F p⟫_ℂ = F.tau p := by
    rw [inner_ι,power_star,neg_neg,hfix]
  apply F.proj_zero hp
  by_contra hn
  have hn' : F.tau p ≠ 0 := fun h => hn (congrArg Complex.re h)
  have ht : 0 < ‖F.tau p‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hn')
  obtain ⟨n,hn⟩ := exists_nat_gt (‖ι F p‖^2 / ‖F.tau p‖^2)
  have hb := (haar_orthonormal u h).sum_inner_products_le (s := Finset.range n) (ι F p)
  simp only [heq,Finset.sum_const, Finset.card_range,nsmul_eq_mul] at hb
  exact (not_le_of_gt ((div_lt_iff₀ ht).mp hn)) hb

def A (F : II1 M) (u : unitary M) : unitary M :=
  ⟨phase F (imag u),by
    constructor <;> rw [phase_sa F (imag_sa u),phase_sq F (imag_sa u)]⟩

theorem A_mul (F : II1 M) : A F u * A F u = 1 :=
  Subtype.ext (phase_sq F (imag_sa u))

theorem A_comm (F : II1 M) : Commute (A F u) u := by
  apply Subtype.ext
  apply F.fc_commute (imag_sa u) _ (valid_sign (imag u))
  rw [← show power u 1 = (u : M) from by simp [power]]
  rw [imag, smul_mul_assoc, mul_smul_comm,sub_mul,mul_sub,power_mul,power_mul,power_mul,
    add_comm (-1:ℤ)]

def involution (F : II1 M) (u : unitary M) : Two →* unitary M where
  toFun b := if b = 1 then 1 else A F u
  map_one' := if_pos rfl
  map_mul' b c := by
    by_cases hb : b = 1
    · simp [hb]
    by_cases hc : c = 1
    · simp [hc]
    rw [eq_flip2 b hb, eq_flip2 c hc,flip2_sq,if_pos rfl,if_neg flip2_ne,A_mul]

def circle (F : II1 M) (u : unitary M) : Two × Multiplicative ℤ →* unitary M where
  toFun p := involution F u p.1 * u ^ ((2:ℤ)*p.2.toAdd)
  map_one' := by simp
  map_mul' := by
    rintro ⟨b,m⟩ ⟨c,n⟩
    simp only [Prod.fst_mul,Prod.snd_mul,map_mul,show (m*n).toAdd = m.toAdd + n.toAdd from rfl,mul_add,zpow_add]
    have hc : Commute (involution F u c) u := by
      change Commute (if c = 1 then 1 else A F u) u
      split
      · exact Commute.one_left _
      · exact A_comm u F
    rw [mul_assoc,mul_assoc,← mul_assoc (involution F u c),(hc.zpow_right _).eq,
      mul_assoc]

theorem circle_fst (F : II1 M) (n : ℤ) :
    (circle F u (1,Multiplicative.ofAdd n) : M) = power u (2*n) := by
  change ((involution F u 1 * u ^ ((2:ℤ)*n) : unitary M) : M) = _
  rw [map_one,one_mul]; rfl

theorem circle_flip (F : II1 M) (n : ℤ) :
    (circle F u (flip2,Multiplicative.ofAdd n) : M) =
      phase F (imag u) * power u (2*n) := by
  change ((involution F u flip2 * u ^ ((2:ℤ)*n) : unitary M) : M) = _
  rw [show involution F u flip2 = A F u from by simp [involution,flip2_ne]]
  rfl

theorem circle_span (h : Haar F u) {p : Two × Multiplicative ℤ} (hp : p ≠ 1) :
    Cl F {a | ∃ n : ℤ, n ≠ 0 ∧ power u n = a} (circle F u p : M) := by
  rcases p with ⟨b,n⟩
  by_cases hb : b = 1
  · subst b
    have hn : n.toAdd ≠ 0 := fun e => hp (Prod.ext rfl (Multiplicative.toAdd.injective e))
    rw [show n = Multiplicative.ofAdd n.toAdd from rfl, circle_fst]
    exact member ⟨_,mul_ne_zero (by decide) hn,rfl⟩
  rw [eq_flip2 b hb,show n = Multiplicative.ofAdd n.toAdd from rfl,circle_flip]
  have hs : Cl F (evenPowers u) (power u (2*n.toAdd)) := member ⟨_,rfl⟩
  apply (sign_odd u (imag_no_atom u h)).mul hs
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  rw [power_mul]
  exact member ⟨_,by omega,rfl⟩

theorem circle_generates (h : Haar F u) (m : ℤ) :
    Cl F (Set.range fun p => (circle F u p : M)) (power u m) := by
  by_cases hm : ∃ i, m = 2*i
  · obtain ⟨i,rfl⟩ := hm
    exact member ⟨_,circle_fst u F i⟩
  have hodd : 2 * (m/2) + 1 = m := by by_contra hn; exact hm ⟨m/2,by omega⟩
  have hp : Cl F (oddPowers u) (power u m) := member ⟨m/2,congrArg (power u) hodd⟩
  have ha := sign_odd u (imag_no_atom u h)
  have he := odd_odd u ha hp
  have h1 : Cl F (Set.range fun p => (circle F u p : M)) (phase F (imag u)) := by
    apply member
    exact ⟨(flip2, Multiplicative.ofAdd 0),by dsimp only; rw [circle_flip]; simp [power]⟩
  have h2 : Cl F (Set.range fun p => (circle F u p : M)) (phase F (imag u) * power u m) := by
    apply he.bind
    rintro _ ⟨i,rfl⟩
    exact member ⟨_,circle_fst u F i⟩
  rw [← one_mul (power u m),← phase_sq F (imag_sa u),mul_assoc]
  apply h1.mul h2
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩
  exact member ⟨p*q,congrArg Subtype.val (map_mul (circle F u) p q)⟩

end Compression.LowerFive.Semicircle
