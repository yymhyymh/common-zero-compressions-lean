import LowerFive.S4_Uniform

/-! Exact support in the word lengths and a recurrence on the overlap. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work
open scoped ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} {T : Pullback W}
variable {ι : Type} {a b x : ι → M} {m n j k : ℕ} {d f : M}

/-- Decompose a word keeping its degree in the third color.
Removing either end letter strictly lowers the degree. -/
theorem Raw.ends (hx : T.Raw n x) (P : (ι → M) → Prop)
    (add : ∀ {a b}, P a → P b → P (a+b))
    (scale : ∀ {r : ι → ℂ} {a}, Bd r → P a → P (r • a))
    (unit : P (fixed W.w))
    (sep : ∀ {m a}, T.Raw m a → m ≤ n → T.Sep a → P a)
    (short : ∀ {m a}, T.Raw m a → m < n → P a)
    (left : ∀ {m a}, T.Raw m a → m < n → P (fixed T.X₀*a))
    (right : ∀ {m a}, T.Raw m a → m < n → P (a*fixed T.X₀)) : P x := by
  have aux {m k : ℕ} {a y : ι → M} (ha : T.Raw m a) (hs : T.Sep a)
      (hy : T.Raw k y) (hle : m+k+1 ≤ n) : P (a*fixed T.X₀*y) := by
    induction hy generalizing a m with
    | base hd =>
      have u := sep (ha.Xpost.post hd.ctr.toCol) (by omega) (hs.snoc hd.ctr)
      have v := right ha (by omega)
      rw [mul_sub,mul_smul_comm,mul_assoc a _ (fixed W.w),X_right] at u
      simpa only [sub_add_cancel] using add u (scale (hd.bd.av_bd W) v)
    | @cons d y k hd hy step =>
      have next := step (ha.Xpost.post hd.ctr.toCol) (hs.snoc hd.ctr) (by omega)
      have low := add (scale (Bd.const ((variance W):ℂ)) (short (ha.mul hy) (by omega)))
        (scale (Bd.const ((2*s W:ℝ):ℂ)) (short (ha.Xpost.mul hy) (by omega)))
      have val : P (a*fixed T.X₀*fixed T.X₀*y) := by
        rw [mul_assoc a,X_square,mul_add,mul_smul_comm,mul_smul_comm,
          add_mul,smul_mul_assoc,smul_mul_assoc,hs.right]
        exact low
      rw [mul_sub,mul_smul_comm,mul_assoc a _ (fixed W.w),X_right,
        sub_mul,smul_mul_assoc,sub_mul,smul_mul_assoc] at next
      rw [← mul_assoc,← mul_assoc]
      simpa only [sub_add_cancel] using add next (scale (hd.bd.av_bd W) val)
  cases hx with
  | base h =>
    simpa only [sub_add_cancel] using add (sep (.base h.ctr.toCol) le_rfl (.first h.ctr))
      (scale (h.bd.av_bd W) unit)
  | cons hd hy =>
    have u := aux (.base hd.ctr.toCol) (.first hd.ctr) hy (by omega)
    have v := left hy (by omega)
    rw [sub_mul,smul_mul_assoc,X_left,sub_mul,smul_mul_assoc] at u
    simpa only [sub_add_cancel] using add u (scale (hd.bd.av_bd W) v)

theorem term_end (T : Pullback W) (d : M) (j : ℕ) :
    T.term d (j+1) = T.term d j*d*T.X₀ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    calc
      _ = T.X₀*d*(T.term d j*d*T.X₀) := by rw [← ih,term]
      _ = _ := by rw [term]; simp only [mul_assoc]

theorem term_adjoint (T : Pullback W) (d : M) (j : ℕ) :
    star (T.term d j) = T.term (star d) j := by
  have h : star T.X₀ = T.X₀ := X_star W _
  induction j with
  | zero => exact h
  | succ j ih => rw [term,star_mul,star_mul,h,ih,← mul_assoc,term_end]

theorem Centered.peelR (h : T.Centered d) (j : ℕ) :
    T.term d (j+1)*T.X₀ =
      (variance W : ℂ) • (T.term d j*d) + ((2*s W : ℝ):ℂ) • T.term d (j+1) := by
  rw [term_end,mul_assoc _ T.X₀,T.X_sq',mul_add,mul_smul_comm,mul_smul_comm,
    mul_assoc _ d W.w,h.col.right]

theorem Centered.peelL (h : T.Centered d) (j : ℕ) :
    T.X₀*T.term d (j+1) =
      (variance W : ℂ) • (d*T.term d j) + ((2*s W : ℝ):ℂ) • T.term d (j+1) := by
  rw [term,← mul_assoc,← mul_assoc,T.X_sq',add_mul,smul_mul_assoc,
    smul_mul_assoc,h.col.left,add_mul,smul_mul_assoc,smul_mul_assoc]

theorem Centered.rawTerm (h : T.Centered d) (j : ℕ) :
    T.Raw (j+1) (fixed (ι:=ι) (T.term d j)) := by
  induction j with
  | zero =>
    have a := (Raw.base (T.unit_col (ι:=ι))).Xpre
    rw [X_right] at a
    exact a
  | succ j ih =>
    rw [term,mul_assoc]
    exact (ih.pre h.col.const).Xpre

/-- A test of smaller degree has zero trace against an alternating term. -/
theorem Raw.vanish (ha : T.Raw n a) (hd : T.Centered d) (i : ι) (hle : n ≤ j) :
    ν W (T.term d j*a i) = 0 := by
  induction n using Nat.strong_induction_on generalizing a j with
  | h n ih =>
    refine ha.ends (fun x => ν W (T.term d j*x i) = 0) ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x y hx hy
      simp only [Pi.add_apply,mul_add,map_add,hx,hy,add_zero]
    · intro r x _ hx
      simp only [Pi.smul_apply',mul_smul_comm,map_smul,hx,smul_zero]
    · change ν W (T.term d j*W.w) = 0
      rw [(hd.run j).corner.2,(hd.run j).zero]
    · exact fun _ _ h => h.kill i (hd.run j)
    · exact fun h l => ih _ l h (by omega)
    · intro m x hx l
      obtain _|j := j
      · omega
      have u := ih _ l (hx.pre hd.col.const) (j:=j) (by omega)
      have v := ih _ l hx (j:=j+1) (by omega)
      simp only [Pi.mul_apply,fixed,← mul_assoc] at u ⊢
      rw [hd.peelR,add_mul,smul_mul_assoc,smul_mul_assoc,map_add,map_smul,map_smul,
        u,v,smul_zero,smul_zero,zero_add]
    · intro m x hx l
      obtain _|j := j
      · omega
      have u := ih _ l (hx.post hd.col.const) (j:=j) (by omega)
      have v := ih _ l hx (j:=j+1) (by omega)
      simp only [Pi.mul_apply,fixed] at u ⊢
      rw [← mul_assoc,ν_cyc,← mul_assoc,hd.peelL,add_mul,smul_mul_assoc,
        smul_mul_assoc,map_add,map_smul,map_smul,mul_assoc d,ν_cyc W d,
        mul_assoc _ _ d,u,v,smul_zero,smul_zero,zero_add]

def overlap (T : Pullback W) (d f a b : M) (j k : ℕ) :=
  ν W (T.term d j * a * T.term f k * b)

theorem flip_overlap (T : Pullback W) (d f a b : M) (j k : ℕ) :
    T.overlap d f a b j k = T.overlap f d b a k j := by
  rw [overlap,overlap,mul_assoc _ (T.term f k),ν_cyc,← mul_assoc]

theorem Raw.band (ha : T.Raw m a) (hb : T.Raw n b) (hd : T.Centered d) (hf : T.Centered f)
    (i : ι) (h : j+m+n < k ∨ k+m+n < j) : T.overlap d f (a i) (b i) j k = 0 := by
  rcases h with h|h
  · rw [flip_overlap,overlap]
    have l := ((hb.mul (hd.rawTerm j)).mul ha).vanish hf i (j:=k) (by omega)
    simpa only [Pi.mul_apply,fixed,mul_assoc] using l
  · rw [overlap]
    have l := ((ha.mul (hf.rawTerm k)).mul hb).vanish hd i (j:=j) (by omega)
    simpa only [Pi.mul_apply,fixed,mul_assoc] using l

def rate (W : CommonPieceWitness F e) (d f : M) := (variance W:ℂ)*ν W (d*f)
def Stable (T : Pullback W) (d f a b : M) (j k : ℕ) :=
  T.overlap d f a b (j+1) (k+1) = rate W d f * T.overlap d f a b j k

variable {u v z : M}

theorem Stable.flip (h : T.Stable d f u v j k) : T.Stable f d v u k j := by
  rw [Stable,flip_overlap,flip_overlap T f d,rate,ν_cyc W f]
  exact h

theorem Stable.add (h : T.Stable d f u v j k) (g : T.Stable d f z v j k) :
    T.Stable d f (u+z) v j k := by
  simp only [Stable,overlap,mul_add,add_mul,map_add] at *
  rw [h,g]

theorem Stable.smul (h : T.Stable d f u v j k) (c : ℂ) :
    T.Stable d f (c • u) v j k := by
  unfold Stable overlap at *
  rw [mul_smul_comm,smul_mul_assoc,smul_mul_assoc,map_smul,h,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,map_smul,mul_smul_comm]

theorem Centered.overlapL (hd : T.Centered d) (f u v : M) (j k : ℕ) :
    T.overlap d f (T.X₀*u) v (j+1) k =
      (variance W:ℂ)*T.overlap d f (d*u) v j k +
      ((2*s W:ℝ):ℂ)*T.overlap d f u v (j+1) k := by
  simp only [overlap,← mul_assoc,hd.peelR,add_mul,smul_mul_assoc,map_add,map_smul,smul_eq_mul]

theorem Centered.overlapR (hf : T.Centered f) (d u v : M) (j k : ℕ) :
    T.overlap d f (u*T.X₀) v j (k+1) =
      (variance W:ℂ)*T.overlap d f (u*f) v j k +
      ((2*s W:ℝ):ℂ)*T.overlap d f u v j (k+1) := by
  unfold overlap
  rw [mul_assoc (T.term d j) _ (T.term f _),mul_assoc u,hf.peelL]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,map_add,map_smul,smul_eq_mul,mul_assoc]

theorem Stable.left (hd : T.Centered d) (h : T.Stable d f u v (j+1) k)
    (g : T.Stable d f (d*u) v j k) : T.Stable d f (T.X₀*u) v (j+1) k := by
  unfold Stable at *
  rw [hd.overlapL,hd.overlapL _ _ _ j,g,h]
  ring

theorem Stable.right (hf : T.Centered f) (h : T.Stable d f u v j (k+1))
    (g : T.Stable d f (u*f) v j k) : T.Stable d f (u*T.X₀) v j (k+1) := by
  unfold Stable at *
  rw [hf.overlapR,hf.overlapR _ _ _ _ k,g,h]
  ring

/-- With a scalar junction, all centered terms disappear, leaving exactly
one copy of the covariance factor. -/
theorem stable_unit (hd : T.Centered d) (hf : T.Centered f)
    (h : ∀ x, T.Run x → ν W (x*v) = 0) (j k : ℕ) : T.Stable d f W.w v j k := by
  have h₁ := h _ ((((hd.run j).join hd .single)).join hf (hf.run k))
  have h₂ := h _ ((hd.run j).join (hd.col.mul hf.col).ctr (hf.run k))
  rw [ctr,mul_sub,mul_smul_comm,(hd.run j).corner.2,sub_mul,smul_mul_assoc,sub_mul,
    smul_mul_assoc,map_sub,map_smul,smul_eq_mul,sub_eq_zero] at h₂
  rw [Stable,overlap,overlap,(hd.run (j+1)).corner.2,(hd.run j).corner.2,term_end T d,term,
    mul_assoc (T.term d j*d),← mul_assoc T.X₀,← mul_assoc T.X₀,T.X_sq',add_mul,add_mul,
    smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,hf.col.left,mul_add,
    mul_smul_comm,mul_smul_comm,add_mul,smul_mul_assoc,smul_mul_assoc,map_add,map_smul,
    map_smul,smul_eq_mul,smul_eq_mul,rate]
  simp only [mul_assoc] at h₁ h₂ ⊢
  rw [h₁,mul_zero,add_zero,h₂]

theorem stable_sep (hd : T.Centered d) (hf : T.Centered f)
    (ha : T.Sep a) (i : ι) (h : ∀ x, T.Run x → ν W (x*v) = 0) (j k : ℕ) :
    T.Stable d f (a i) v j k := by
  have kill (l r : ℕ) := h _ (ha.join i (hd.run l) (hf.run r))
  rw [Stable,overlap,overlap,kill,kill,mul_zero]

theorem Raw.stable_reduce (ha : T.Raw m a) (hd : T.Centered d) (hf : T.Centered f)
    (i : ι) (hj : m ≤ j) (hk : m ≤ k)
    (unit : T.Stable d f W.w v j k)
    (sep : ∀ {l x}, T.Raw l x → l ≤ m → T.Sep x → T.Stable d f (x i) v j k)
    (low : ∀ {l x j' k'}, T.Raw l x → l < m → j ≤ j'+1 → k ≤ k'+1 →
      T.Stable d f (x i) v j' k') :
    T.Stable d f (a i) v j k := by
  refine ha.ends (fun x => T.Stable d f (x i) v j k) ?_ ?_ unit sep ?_ ?_ ?_
  · exact fun h g => h.add g
  · exact fun _ h => h.smul _
  · exact fun h l => low h l (by omega) (by omega)
  · intro n x h l
    obtain _|j := j
    · omega
    exact Stable.left hd (low h l (by omega) (by omega))
      (low (h.pre hd.col.const) l (by omega) (by omega))
  · intro n x h l
    obtain _|k := k
    · omega
    exact Stable.right hf (low h l (by omega) (by omega))
      (low (h.post hf.col.const) l (by omega) (by omega))

theorem Raw.stable (ha : T.Raw m a) (hb : T.Raw n b)
    (hd : T.Centered d) (hf : T.Centered f) (i : ι) (hj : m+n ≤ j) (hk : m+n ≤ k) :
    T.Stable d f (a i) (b i) j k := by
  suffices key : ∀ N : ℕ, m+n ≤ N → T.Stable d f (a i) (b i) j k from key _ le_rfl
  intro N
  induction N using Nat.strong_induction_on generalizing m n a b j k with
  | h N ih =>
    intro hN
    have ww (x : M) (hx : T.Run x) : ν W (x*W.w) = 0 := by rw [hx.corner.2,hx.zero]
    have aux {l : ℕ} {x : ι → M} (hx : T.Raw l x) (hl : l ≤ m)
        (kill : ∀ u, T.Run u → ν W (u*x i) = 0) : T.Stable d f (x i) (b i) j k := by
      apply Stable.flip
      refine hb.stable_reduce hf hd i (by omega) (by omega) (stable_unit hf hd kill _ _) ?_ ?_
      · exact fun _ _ h => stable_sep hf hd h i kill _ _
      · intro r y l' r' hy hr hj' hk'
        apply Stable.flip
        exact ih (l+r) (by omega) hx hy (by omega) (by omega) le_rfl
    refine ha.stable_reduce hd hf i (by omega) (by omega)
      (aux (.base T.unit_col) (Nat.zero_le _) ww) ?_ ?_
    · exact fun hx hl hs => aux hx hl (fun _ h => hs.kill i h)
    · intro r y l' r' hy hr hj' hk'
      exact ih (r+n) (by omega) hy hb (by omega) (by omega) le_rfl

/-- Each cancellable pair of layers contributes the very same scalar. -/
theorem Raw.factor_layers (ha : T.Raw m a) (hb : T.Raw n b)
    (hd : T.Centered d) (hf : T.Centered f) (i : ι) (r : ℕ)
    (h : r ≤ min j k - (m+n)) :
    T.overlap d f (a i) (b i) j k =
      rate W d f ^ r * T.overlap d f (a i) (b i) (j-r) (k-r) := by
  induction r generalizing j k with
  | zero => rw [pow_zero,one_mul,Nat.sub_zero,Nat.sub_zero]
  | succ r ih =>
    obtain _|j := j
    · omega
    obtain _|k := k
    · omega
    have u := ha.stable hb hd hf i (j:=j) (k:=k) (by omega) (by omega)
    rw [Stable] at u
    rw [u,ih (j:=j) (k:=k) (by omega),pow_succ',mul_assoc,Nat.succ_sub_succ,Nat.succ_sub_succ]

variable (T) in
theorem term_norm {t : ℝ} (U : Point (s W) t) (hz : U.z.im ≠ 0) (j : ℕ) :
    F.n2 (T.term (T.d U) j) ≤ Real.sqrt (F.tr W.w) := by
  have eq : F.n2sq (T.term (T.d U) j) = F.tr W.w * ((U.d2*U.v2)^j * variance W) := by
    have h := (T.d_zero U).moment j
    rw [T.d_moment U,ν,U08.cornerTau_apply,(U08.tau_moments F _).2,inv_mul_eq_iff_eq_mul₀
      (Complex.ofReal_ne_zero.mpr (tw_pos W).ne')] at h
    exact_mod_cast h
  apply Real.sqrt_le_sqrt
  rw [eq]
  have h := pow_le_one₀ (mul_nonneg U.d_nonneg (by linarith [U.V_lower])) (U.strict hz).le (n:=j)
  apply mul_le_of_le_one_right (tw_pos W).le
  exact (mul_le_of_le_one_right (pow_nonneg (mul_nonneg U.d_nonneg (by linarith [U.V_lower])) _)
    (sub_le_self _ (sq_nonneg _))).trans h

variable (T) in
theorem overlap_norm (U : Point (s W) (1/2)) (Z : Point (s W) (-1/2))
    (hu : U.z.im ≠ 0) (hz : Z.z.im ≠ 0) (x y : M) (j k : ℕ) :
    ‖T.overlap (star (T.d U)) (T.d Z) x y j k‖ ≤ ‖x‖*‖y‖ := by
  rw [overlap,← term_adjoint,ν,U08.norm_cornerTau F (w_proj W) (w_ne W),
    div_le_iff₀ (tw_pos W),mul_assoc,mul_assoc,← mul_assoc x]
  apply (trace_cs F _ _).trans
  have h := (U08.n2_mul_two_sided F x (T.term (T.d Z) k) y).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (T.term_norm Z hz k)
      (norm_nonneg _)) (norm_nonneg _))
  apply (mul_le_mul (T.term_norm U hu j) h (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans
  rw [show Real.sqrt (F.tr W.w) * (‖x‖*Real.sqrt (F.tr W.w)*‖y‖) =
    ‖x‖ * ‖y‖ * (Real.sqrt (F.tr W.w))^2 by ring,Real.sq_sqrt (tw_pos W).le]

/-- The overlap bound for the two signs at either window. One can take
`L = 2*m₀+10` when both words have degree bounded by `m₀`. -/
theorem Raw.geometric_band (ha : T.Raw m a) (hb : T.Raw n b)
    (U : Point (s W) (1/2)) (Z : Point (s W) (-1/2)) (hu : U.z.im ≠ 0) (hz : Z.z.im ≠ 0)
    (i : ι) (j k L : ℕ) (hL : m+n ≤ L) :
    let q := ν W (star (T.term (T.d U) j) * a i * T.term (T.d Z) k * b i)
    (j+L < k ∨ k+L < j → q = 0) ∧
    ‖q‖ ≤ (1-Point.delta (s W))^(min j k - L) * (‖a i‖ * ‖b i‖) := by
  dsimp only
  rw [term_adjoint]
  have hd := (T.d_zero U).adj
  have hf := T.d_zero Z
  change (_ → T.overlap _ _ _ _ j k = 0) ∧ ‖T.overlap _ _ _ _ j k‖ ≤ _
  refine ⟨fun h => ha.band hb hd hf i (by omega),?_⟩
  rw [ha.factor_layers hb hd hf i (min j k - L) (by omega),norm_mul,norm_pow,rate,T.d_inner]
  have h := U.strict_angle Z hu hz
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) h _) (T.overlap_norm U Z hu hz _ _ _ _)
    (norm_nonneg _) (pow_nonneg ((norm_nonneg _).trans h) _)

/-- The j-th nonconstant summand of the actual resolvent. -/
def GTerm (T : Pullback W) {t : ℝ} (U : Point (s W) t) (j : ℕ) :=
  (U.v • T.C U)*T.term (T.d U) j*T.C U

/-- (14.1) at the level of individual summands including all four endpoint factors.
The same constant works simultaneously for every sample and pair of indices. -/
theorem Raw.resolvent_band (ha : T.Raw m a) (hb : T.Raw n b)
    (U : ι → Point (s W) (1/2)) (Z : ι → Point (s W) (-1/2))
    (hu : ∀ i, (U i).z.im ≠ 0) (hz : ∀ i, (Z i).z.im ≠ 0) :
    ∃ C > (0:ℝ), ∀ (i : ι) (j k L : ℕ), m+n ≤ L →
      let q := ν W (star (T.GTerm (U i) j*a i) * (b i*T.GTerm (Z i) k))
      (j+L < k ∨ k+L < j → q = 0) ∧
      ‖q‖ ≤ (1-Point.delta (s W))^(min j k - L) * C := by
  have l := T.C_family U
  have r := T.C_family Z
  have x := (hb.pre (l.smul (v_family U)).adj).post (r.smul (v_family Z))
  have y := (ha.adj.pre r).post l.adj
  obtain ⟨A,hA,a'⟩ := x.bd
  obtain ⟨B,hB,b'⟩ := y.bd
  refine ⟨A*B+1,by positivity,?_⟩
  intro i j k L hL
  have v := x.geometric_band y (U i) (Z i) (hu i) (hz i) i j k L (by omega)
  have e : ν W (star (T.GTerm (U i) j*a i) * (b i*T.GTerm (Z i) k)) =
      ν W (star (T.term (T.d (U i)) j) *
        (star ((U i).v • T.C (U i))*b i*((Z i).v • T.C (Z i))) *
        T.term (T.d (Z i)) k * (T.C (Z i)*star (a i)*star (T.C (U i)))) := by
    unfold GTerm
    rw [star_mul,star_mul,star_mul,← mul_assoc (star (a i)),mul_assoc (star (a i)*_),
      ν_cyc W (star (a i)*_)]
    simp only [mul_assoc]
  dsimp only
  rw [e]
  refine ⟨v.1,v.2.trans (mul_le_mul_of_nonneg_left ?_ ?_)⟩
  · exact (mul_le_mul (a' i) (b' i) (norm_nonneg _) hA).trans (by linarith)
  · exact pow_nonneg ((norm_nonneg _).trans
      ((U i).strict_angle (Z i) (hu i) (hz i))) _

open Filter
open scoped Topology

theorem GTerm_expansion (T : Pullback W) {t : ℝ} (U : Point (s W) t) (hu : U.z.im ≠ 0) :
    Tendsto (fun n => F.n2 (T.G U.z - (T.R U +
      ∑ j ∈ Finset.range (n+1), T.GTerm U j))) atTop (𝓝 0) := by
  let c := U.v • T.C U
  have rem (n : ℕ) : T.G U.z - (T.R U + ∑ j ∈ Finset.range (n+1), T.GTerm U j) =
      c*(T.Y U - ∑ j ∈ Finset.range (n+1), T.term (T.d U) j)*T.C U := by
    rw [T.G_split U hu,add_sub_add_left_eq_sub,mul_sub,sub_mul,Finset.mul_sum,Finset.sum_mul]
    simp only [c,GTerm,mul_smul_comm,smul_mul_assoc]
  simp only [rem]
  apply squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun n => U08.n2_mul_two_sided F c _ (T.C U))
  simpa using (((T.series U hu).converges.const_mul ‖c‖).mul_const ‖T.C U‖)

end Pullback
end Compression.LowerFive.Ch12_14
