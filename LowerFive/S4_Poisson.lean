import LowerFive.S4_Mass

/-! One-dimensional Poisson Cauchy–Schwarz. We use left and right resolvents
as square roots up to the phase. Localizing on each interval before applying
Cauchy–Schwarz gives a dyadic version with no joint spectral measure. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work Filter
open scoped ComplexConjugate Topology
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} {T : Pullback W} {b : M}

def Opposite (T : Pullback W) (b : M) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ z w : ℂ, ‖z-((1/2:ℝ):ℂ)‖ ≤ 1/1024 →
    ‖w-((-1/2:ℝ):ℂ)‖ ≤ 1/1024 → z.im ≠ 0 → w.im ≠ 0 →
    ‖F.tau (T.G z*b*T.G w*star b)‖ ≤ C

theorem mass_product (F : II1 M) (A b B : M) :
    F.tau (star A*A*b*(B*star B)*star b) = (F.n2sq (A*b*B):ℂ) := by
  rw [← (U08.tau_moments F _).2,star_mul,star_mul]
  calc
    _ = F.tau ((star A*A*b*B)*(star B*star b)) := by simp only [mul_assoc]
    _ = _ := by rw [F.cyclic]; simp only [mul_assoc]

theorem Opposite.square (h : T.Opposite b) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, ‖z-((1/2:ℝ):ℂ)‖ ≤ 1/1024 → 0 < z.im →
    z.im^2 * F.n2sq (T.G z*b*T.G (-z)) ≤ C := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro z hz hp
  have hc : ‖conj z-((1/2:ℝ):ℂ)‖ ≤ 1/1024 := by simpa only [map_sub,Complex.conj_ofReal] using
    (show ‖conj (z-((1/2:ℝ):ℂ))‖ ≤ 1/1024 by rwa [Complex.norm_conj])
  have hn (v : ℂ) (hv : ‖v-((1/2:ℝ):ℂ)‖ ≤ 1/1024) :
      ‖-v-((-1/2:ℝ):ℂ)‖ ≤ 1/1024 := by
    rw [neg_div,Complex.ofReal_neg, show -v- -((1/2:ℝ):ℂ) = -(v-((1/2:ℝ):ℂ)) by abel,norm_neg]
    exact hv
  have a := hp.ne'
  have k : (conj z).im ≠ 0 := by simpa using a
  have u : (-z).im ≠ 0 := by simpa using a
  have v : (-conj z).im ≠ 0 := by simpa using a
  let d := z-conj z
  have e : T.G (conj z)-T.G z = d • (star (T.G z)*T.G z) := by
    rw [T.G_star a]; exact T.G_diff a k
  have f : T.G (-z)-T.G (-conj z) = d • (T.G (-z)*star (T.G (-z))) := by
    rw [T.G_star u,map_neg,show d = -conj z- -z by unfold d; abel]
    exact T.G_diff v u
  have bound : ‖F.tau ((T.G (conj z)-T.G z)*b*(T.G (-z)-T.G (-conj z))*star b)‖ ≤ 4*C := by
    simp only [sub_mul,mul_sub,map_sub]
    apply (norm_sub_le _ _).trans
    apply (add_le_add (norm_sub_le _ _) (norm_sub_le _ _)).trans
    linarith only [h _ _ hc (hn _ hz) k u, h _ _ hz (hn _ hz) a u,
      h _ _ hc (hn _ hc) k v,h _ _ hz (hn _ hc) a v]
  have nd : ‖d‖ = 2*z.im := by
    rw [show d = ((2*z.im:ℝ):ℂ)*Complex.I by
      unfold d; apply Complex.ext <;> simp; ring,norm_mul,Complex.norm_I,mul_one,
      Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  rw [e,f,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    map_smul,map_smul,mass_product,norm_smul,norm_smul,nd,Complex.norm_real,
    Real.norm_of_nonneg (F.n2sq_nonneg _)] at bound
  linarith only [bound]

variable (T) in
theorem anti_pencil (z : ℂ) : T.J*T.pencil (-z) = -(T.pencil z*T.J) := by
  have h : T.J*T.H = -T.H*T.J := T.anti
  have k : InCorner T.g T.J := T.inJ
  rw [pencil,pencil,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,k.1,k.2,h,neg_smul,neg_mul]
  abel

theorem local_test {I : Set ℝ} (hI : MeasurableSet I) (h0 : 0 ∉ I)
    {z : ℂ} (hz : z.im ≠ 0) (b : M) :
    let E := F.spectral T.H I
    let P := T.pencil (conj z)*E
    F.tau (star b * (E*T.J)) = F.tau (star (T.G z*b*T.G (-z)) * (-(P*P*T.J))) := by
  let E := F.spectral T.H I
  let P := T.pencil (conj z)
  have hs := T.spectral_piece hI h0
  have hE : T.H*E = E*T.H := (F.fc_commute T.selfadj rfl (valid_chi _ hI)).symm
  have pe : P*E = E*P := by
    unfold P pencil E
    rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hs.left,hs.right]
    rw [show T.H * F.spectral T.H I = _ from hE]
  have he : E*E = E := hs.proj.sq
  have val : -(P*E*(P*E)*T.J) = P*(E*T.J)*T.pencil (-conj z) := by
    rw [mul_assoc P E,← mul_assoc E,← pe,mul_assoc P E,he]
    rw [mul_assoc P (E*T.J),mul_assoc E, T.anti_pencil]
    change -(P * (P * E) * T.J) = P * (E * -(P * T.J))
    rw [pe,mul_neg,mul_neg,mul_assoc P (E*P),mul_assoc E]
  have h₁ : (conj z).im ≠ 0 := by simpa using hz
  have h₂ : (-conj z).im ≠ 0 := by simpa using hz
  have j : T.J*T.g = T.J := T.inJ.2
  change F.tau (star b * (E*T.J)) =
    F.tau (star (T.G z*b*T.G (-z)) * (-(P*E*(P*E)*T.J)))
  rw [val,star_mul,star_mul,T.G_star hz,T.G_star (by simpa using hz : (-z).im ≠ 0),
    map_neg,mul_assoc (T.G (-conj z)),F.cyclic (T.G (-conj z)),mul_assoc (star b*T.G _),
    mul_assoc (P * _) (T.pencil _) _,(T.G_inv h₂).1,mul_assoc P,mul_assoc E,j]
  unfold P
  rw [mul_assoc (star b),← mul_assoc (T.G _),(T.G_inv h₁).2,← mul_assoc T.g,
    show T.g*E = E from hs.left]

theorem Opposite.local_bound (h : T.Opposite b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t y : ℝ), 0 < y → |t-1/2|+y ≤ 1/2048 →
    ∀ I : Set ℝ, MeasurableSet I → (∀ u ∈ I, |u-t| ≤ y) →
      ‖F.tau (star b * (F.spectral T.H I*T.J))‖^2 ≤ K*y^3 := by
  obtain ⟨C,hc,hq⟩ := h.square
  refine ⟨384*C*‖T.J‖^2,by positivity,?_⟩
  intro t y hy hu I hi hin
  let z := atHeight t y
  let E := F.spectral T.H I
  let P := T.pencil (conj z)*E
  have ht : |t-1/2| ≤ 1/2048 := by linarith
  have hy' : y ≤ 1/2048 := by linarith [abs_nonneg (t-1/2)]
  have h0 : 0 ∉ I := fun e => by linarith [abs_le.mp (hin _ e),abs_le.mp ht]
  have e2 : E*E = E := (F.spectral_proj T.selfadj hi).sq
  have zpos : 0 < z.im := by rwa [show z.im = y from height_im _ _]
  have q := hq z (in_disk ht (by rw [abs_of_pos hy]; exact hy')) zpos
  rw [show z.im = y from height_im _ _] at q
  have hp : ‖P‖ ≤ 2*y := by
    apply T.pencil_bound hi h0 (by positivity)
    intro u h
    rw [← Complex.conj_ofReal u,← map_sub,Complex.norm_conj]
    unfold z atHeight
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hy.le]
    linarith [hin u h]
  have pe : P*E = P := by unfold P; rw [mul_assoc,e2]
  have hn : F.n2 (P*P*T.J) ≤ (2*y)*(2*y)*F.n2 E*‖T.J‖ := by
    have k := U08.n2_mul_two_sided F (P*P) E T.J
    rw [mul_assoc P P E,pe] at k
    exact k.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((norm_mul_le _ _).trans (mul_le_mul hp hp (norm_nonneg _) (by positivity)))
      (Real.sqrt_nonneg _)) (norm_nonneg _))
  have hs := pow_le_pow_left₀ (show 0 ≤ F.n2 (P*P*T.J) from Real.sqrt_nonneg _) hn 2
  have sq : F.n2 E ^ 2 ≤ 24*y := by
    rw [F.n2_sq,II1.n2sq,show star E = E from (F.spectral_proj T.selfadj hi).sa,e2]
    exact T.local_ball ht hy hy' hi hin
  rw [local_test hi h0 zpos.ne' b]
  apply (F.traceCS _ _).trans
  change F.n2sq _ * F.n2sq (-(P*P*T.J)) ≤ _
  have neg (x : M) : F.n2sq (-x) = F.n2sq x := by simp only [II1.n2sq,star_neg,neg_mul_neg]
  rw [neg,← F.n2_sq (P*P*T.J)]
  apply (mul_le_mul_of_nonneg_left hs (F.n2sq_nonneg _)).trans
  calc
    _ = (y^2 * F.n2sq (T.G z*b*T.G (-z))) * (F.n2 E ^ 2) * (16*y^2*‖T.J‖^2) := by ring
    _ ≤ C*(24*y)*(16*y^2*‖T.J‖^2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul q sq (sq_nonneg _) hc.le) (by positivity)
    _ = _ := by ring

theorem Opposite.orth (h : T.Opposite b) : F.tau (star b*T.v) = 0 := by
  obtain ⟨K,hK,bound⟩ := h.local_bound
  let f (I : Set ℝ) := F.tau (star b * (F.spectral T.H I*T.J))
  have refine_bound (n : ℕ) (t y : ℝ) (hy : 0 < y) (ht : |t-1/2|+y ≤ 1/2048)
      (I : Set ℝ) (hI : MeasurableSet I) (hin : ∀ x ∈ I, |x-t| ≤ y) :
      ‖f I‖^2 ≤ (1/2:ℝ)^n * (K*y^3) := by
    induction n generalizing t y I with
    | zero => rw [pow_zero,one_mul]; exact bound t y hy ht I hI hin
    | succ n ih =>
      let L := I ∩ Set.Iio t
      let R := I ∩ Set.Ici t
      have hl : MeasurableSet L := hI.inter measurableSet_Iio
      have hr : MeasurableSet R := hI.inter measurableSet_Ici
      have e : (fun x => chi L x + chi R x) = chi I := by
        funext x
        rcases lt_or_ge x t with k|k
        · by_cases hx : x ∈ I <;> simp [chi,L,R,k,hx,not_le.mpr k]
        · by_cases hx : x ∈ I <;> simp [chi,L,R,k,hx,not_lt.mpr k]
      have he : f I = f L + f R := by
        have a := F.borel.sum T.selfadj (valid_chi T.H hl) (valid_chi T.H hr)
        rw [e] at a
        unfold f II1.spectral II1.fc
        rw [a,add_mul,mul_add,map_add]
      have tt := abs_le.mp (show |t-1/2| ≤ 1/2048-y by linarith)
      have l := ih (t-y/2) (y/2) (half_pos hy)
        (by rw [← le_sub_iff_add_le,abs_le]; constructor <;> linarith)
        L hl (by
          rintro x ⟨hx,k⟩
          change x < t at k
          rw [abs_le]; constructor <;> linarith [abs_le.mp (hin x hx)])
      have r := ih (t+y/2) (y/2) (half_pos hy)
        (by rw [← le_sub_iff_add_le,abs_le]; constructor <;> linarith)
        R hr (by
          rintro x ⟨hx,k⟩
          change t ≤ x at k
          rw [abs_le]; constructor <;> linarith [abs_le.mp (hin x hx)])
      rw [he,pow_succ]
      apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
      calc
        _ ≤ 4*((1/2:ℝ)^n * (K*(y/2)^3)) := by nlinarith only [l,r,sq_nonneg (‖f L‖-‖f R‖)]
        _ = _ := by ring
  have lim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const (K*(1/2048)^3)
  rw [zero_mul] at lim
  have hz : ‖f window‖^2 ≤ 0 := ge_of_tendsto lim (Eventually.of_forall fun n =>
    refine_bound n (1/2) _ (by norm_num) (by norm_num) _ window_open.measurableSet
      (by rintro x ⟨h1,h2⟩; rw [abs_le]; constructor <;> linarith))
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (f window)] : ‖f window‖ = 0)
end Pullback
end Compression.LowerFive.Ch12_14
