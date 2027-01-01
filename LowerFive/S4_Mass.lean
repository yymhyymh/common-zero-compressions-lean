import LowerFive.S4_Resolvent

/-! Poisson estimates on subintervals. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work
open scoped ComplexConjugate

theorem valid_mul {x : M} {f g : ℝ → ℂ} (hf : ValidBorel x f) (hg : ValidBorel x g) :
    ValidBorel x (fun t => f t * g t) := by
  obtain ⟨a,c,h⟩ := hf
  obtain ⟨b,d,k⟩ := hg
  exact ⟨a.mul b,c*d,fun t ht => Newton.times (h t ht) (k t ht)⟩

def atHeight (t y : ℝ) : ℂ := t + (y:ℂ)*Complex.I
@[simp] theorem height_re (t y : ℝ) : (atHeight t y).re = t := by simp [atHeight]
@[simp] theorem height_im (t y : ℝ) : (atHeight t y).im = y := by simp [atHeight]

theorem in_disk {t y : ℝ} (ht : |t-1/2| ≤ 1/2048) (hy : |y| ≤ 1/2048) :
    ‖atHeight t y - ((1/2:ℝ):ℂ)‖ ≤ 1/1024 := by
  rw [atHeight,add_sub_right_comm]
  apply (norm_add_le _ _).trans
  rw [← Complex.ofReal_sub,Complex.norm_real,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith

theorem chi_bound (F : II1 M) {x : M} (hx : star x = x) {I : Set ℝ} (hI : MeasurableSet I)
    {f : ℝ → ℂ} (hf : ValidBorel x f) {C : ℝ} (hc : 0 ≤ C) (h : ∀ t ∈ I, ‖f t‖ ≤ C) :
    ‖F.fc x f * F.spectral x I‖ ≤ C := by
  rw [II1.spectral,II1.fc,II1.fc,← F.borel.prod hx hf (valid_chi _ hI)]
  apply F.borel.bound hx (valid_mul hf (valid_chi _ hI))
  intro t _
  by_cases ht : t ∈ I
  · simpa only [chi,if_pos ht,mul_one] using h t ht
  · simpa only [chi,if_neg ht,mul_zero,norm_zero] using hc

theorem proj_bound {p : M} (hp : Projection p) : ‖p‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := p)
  rw [hp.sa,hp.sq] at h
  nlinarith

namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)

theorem spectral_piece {I : Set ℝ} (hI : MeasurableSet I) (h0 : 0 ∉ I) :
    Piece (F.spectral T.H I) T.g := by
  let E := F.spectral T.H I
  have h : E = T.g * E * T.g :=
    F.fc_corner_zero T.piece.proj T.inc T.selfadj (valid_chi _ hI) (by simp [chi,h0])
  refine ⟨F.spectral_proj T.selfadj hI,?_,?_⟩
  · exact (congrArg (· * T.g) h).trans (by rw [mul_assoc _ T.g T.g,T.piece.proj.sq,← h])
  · exact (congrArg (T.g * ·) h).trans (by rw [← mul_assoc,← mul_assoc,T.piece.proj.sq,← h])

theorem pencil_bound {I : Set ℝ} (hI : MeasurableSet I) (h0 : 0 ∉ I)
    {z : ℂ} {C : ℝ} (hc : 0 ≤ C) (h : ∀ u ∈ I, ‖z-u‖ ≤ C) :
    ‖T.pencil z * F.spectral T.H I‖ ≤ C := by
  have hs := T.spectral_piece hI h0
  have v : F.fc T.H (fun u => z-(u:ℂ)) = z • (1:M) - T.H := by
    have hm : F.borel.val T.H (fun t => (-(1:ℂ))*t) = -T.H := by
      rw [F.borel.prod T.selfadj (valid_cont _ continuous_const)
        (valid_cont _ Complex.continuous_ofReal),F.borel.scalar T.selfadj,F.borel.coord T.selfadj]
      simp
    simp only [II1.fc,sub_eq_add_neg]
    simp only [neg_mul,one_mul] at hm
    rw [F.borel.sum T.selfadj (valid_cont _ continuous_const)
      (valid_cont _ Complex.continuous_ofReal.neg),F.borel.scalar T.selfadj,hm]
  have hh := chi_bound F T.selfadj hI
    (valid_cont _ ((continuous_const (y := z)).sub Complex.continuous_ofReal)) hc h
  rw [v,sub_mul,smul_mul_assoc,one_mul] at hh
  rwa [pencil,sub_mul,smul_mul_assoc,hs.left]

theorem poisson {z : ℂ} (hz : z.im ≠ 0) :
    z.im * F.n2sq (T.G z) = -(F.tau (T.G z)).im := by
  have h := T.G_diff hz (show (conj z).im ≠ 0 by simpa using hz)
  rw [← T.G_star hz] at h
  have q := congrArg (fun x => (F.tau x).im) h
  simp only [map_sub,F.star_eq,map_smul,smul_eq_mul,(U08.tau_moments F _).2,
    Complex.sub_im, Complex.star_def,Complex.conj_im,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add] at q
  linarith

theorem density_bounds {z : ℂ} (hz : ‖z-((1/2:ℝ):ℂ)‖ ≤ 1/1024) (hy : 0 < z.im) :
    F.tr W.w / 20 ≤ z.im * F.n2sq (T.G z) ∧
    z.im * F.n2sq (T.G z) ≤ F.tr W.w * 6 := by
  obtain ⟨U,rfl⟩ := Point.exists_at (Or.inl rfl) (small_s W).1 (small_s W).2 hz
  have ht := T.G_trace U hy.ne'
  rw [ν,U08.cornerTau_apply,inv_mul_eq_iff_eq_mul₀
    (Complex.ofReal_ne_zero.mpr (tw_pos W).ne')] at ht
  have hb : U.b.im < -7/10 := by
    rcases lt_abs.mp U.lo with a|a
    · nlinarith [U.sign]
    · linarith
  have hs : s W < 1/100 := by have h := U.hu; norm_num at h; unfold s; linarith
  have hp : 49/100 < p (s W) := by unfold p; linarith
  have ha : U.A.im = 2*U.z.im-U.b.im := by simp [Point.A,two_mul]
  have hk : U.K.im = U.z.im-U.b.im := rfl
  have apos : U.Bf.im ≤ 0 := by
    rw [Point.Bf,Complex.inv_im]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (Complex.normSq_nonneg _)
  have kpos : U.Br.im ≤ -7/40 := by
    rw [Point.Br,Complex.inv_im,div_le_iff₀ (Complex.normSq_pos.mpr U.K_ne),
      Complex.normSq_eq_norm_sq]
    nlinarith [U.K_norm.2,norm_nonneg U.K]
  have low {v : ℂ} (h : 7/10 < ‖v‖) : -2 ≤ v⁻¹.im := by
    have k := Complex.abs_im_le_norm v⁻¹
    rw [norm_inv,← one_div ‖v‖] at k
    have u : 1/‖v‖ ≤ 2 := (div_le_iff₀ (by linarith : 0 < ‖v‖)).mpr (by linarith)
    exact (abs_le.mp (k.trans u)).1
  have a : -2 ≤ U.Bf.im := low U.A_norm.1
  have b : -2 ≤ U.Br.im := low U.K_norm.1
  have ps : 0 < s W := U.hs
  rw [T.poisson hy.ne',ht]
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.add_im,
    show (2:ℂ).re = 2 by norm_num,show (2:ℂ).im = 0 by norm_num,mul_zero,zero_mul,zero_add,add_zero,Complex.mul_re,sub_zero]
  rw [← mul_neg]
  constructor
  · rw [div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ (tw_pos W).le
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos ps.le apos,
      mul_le_mul_of_nonneg_left kpos (by linarith : 0 ≤ p (s W)),hp]
  · apply mul_le_mul_of_nonneg_left _ (tw_pos W).le
    have hpp : p (s W) ≤ 1 := by unfold p; linarith
    nlinarith only [mul_le_mul_of_nonneg_left a ps.le,
      mul_le_mul_of_nonneg_left b (by linarith : 0 ≤ p (s W)),hs,hpp]

theorem local_ball {t y : ℝ} (ht : |t-1/2| ≤ 1/2048) (hy : 0 < y) (hu : y ≤ 1/2048)
    {I : Set ℝ} (hI : MeasurableSet I) (hin : ∀ u ∈ I, |u-t| ≤ y) :
    F.tr (F.spectral T.H I) ≤ 24*y := by
  let z := atHeight t y
  have hz : z.im = y := height_im _ _
  have h0 : 0 ∉ I := by
    intro h
    linarith [abs_le.mp (hin _ h),abs_le.mp ht]
  have hs := T.spectral_piece hI h0
  have hb : ‖T.pencil z * F.spectral T.H I‖ ≤ 2*y := by
    apply T.pencil_bound hI h0 (by positivity)
    intro u h
    unfold z atHeight
    rw [add_sub_right_comm]
    apply (norm_add_le _ _).trans
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
      norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_of_nonneg hy.le]
    linarith [hin u h]
  have hn : F.n2 (F.spectral T.H I) ≤ F.n2 (T.G z) * (2*y) := by
    have h := U08.n2_mul_right F (T.G z) (T.pencil z * F.spectral T.H I)
    rw [← mul_assoc,(T.G_inv (by rw [hz]; exact hy.ne' : z.im ≠ 0)).2,hs.left] at h
    exact h.trans (mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _))
  have sq := pow_le_pow_left₀ (show 0 ≤ F.n2 (F.spectral T.H I) from Real.sqrt_nonneg _) hn 2
  rw [F.n2_sq,mul_pow,F.n2_sq,II1.n2sq,hs.proj.sa,hs.proj.sq] at sq
  have hh := (T.density_bounds (in_disk (y:=y) ht (by rwa [abs_of_pos hy])) (by rwa [height_im])).2
  rw [height_im] at hh
  have h : y * F.n2sq (T.G z) ≤ 6 := by
    change y * F.n2sq (T.G z) ≤ _ at hh
    linarith [F.trace_le_one (w_proj W)]
  nlinarith only [sq,mul_le_mul_of_nonneg_right h hy.le]

theorem no_atoms : ∀ t ∈ window, F.tr (F.spectral T.H {t}) = 0 := by
  intro t ht
  have h : |t-1/2| ≤ 1/2048 := by
    obtain ⟨l,r⟩ := ht
    rw [abs_le]
    constructor <;> linarith
  have p := F.traceFacts.nonneg (F.spectral_proj T.selfadj (measurableSet_singleton t))
  by_contra hn
  have l := lt_of_le_of_ne p (Ne.symm hn)
  let y := min (1/2048) (F.tr (F.spectral T.H {t}) / 48)
  have hy : 0 < y := by unfold y; positivity
  have b := T.local_ball h hy (min_le_left _ _) (measurableSet_singleton t)
    (by intro u hu; rw [Set.mem_singleton_iff.mp hu,sub_self,abs_zero]; exact hy.le)
  have : y ≤ F.tr (F.spectral T.H {t}) / 48 := min_le_right _ _
  linarith

theorem cut_positive : 0 < F.tr T.cut := by
  by_contra! h
  have e0 := F.proj_zero T.cut_proj (le_antisymm h (F.traceFacts.nonneg T.cut_proj))
  let z := atHeight (1/2) (1/10^12)
  have hz : z.im = 1/10^12 := height_im _ _
  have hpos : 0 < z.im := by rw [hz]; norm_num
  have hi := window_open.measurableSet
  have hout : F.spectral T.H windowᶜ = 1 := by
    have g : (fun u => chi window u + chi windowᶜ u) = fun _ => (1:ℂ) := by
      funext u
      by_cases hu : u ∈ window <;> simp [chi,hu]
    have k := F.borel.sum T.selfadj (valid_chi T.H hi) (valid_chi T.H hi.compl)
    rw [g,F.borel.scalar T.selfadj,one_smul] at k
    change (1:M) = T.cut + F.spectral T.H windowᶜ at k
    rwa [e0,zero_add,eq_comm] at k
  have hfc : ‖F.fc T.H (kern z)‖ ≤ 2048 := by
    have k := chi_bound F T.selfadj hi.compl (valid_cont T.H (kern_cont hpos.ne'))
      (by norm_num : (0:ℝ) ≤ 2048) (by
        intro t ht
        have hl : 1/2048 ≤ ‖z-(t:ℂ)‖ := by
          apply le_trans _ (Complex.abs_re_le_norm _)
          rw [Complex.sub_re,Complex.ofReal_re,show z.re = 1/2 from height_re _ _]
          by_contra! hf
          exact ht (show t ∈ window from ⟨by linarith [abs_lt.mp hf],by linarith [abs_lt.mp hf]⟩)
        rw [kern,norm_inv,← one_div, div_le_iff₀ (norm_pos_iff.mpr (zsub_ne hpos.ne' t))]
        linarith)
    rwa [hout,mul_one] at k
  have b : ‖T.G z‖ ≤ 2048 := by
    have t := proj_bound T.piece.proj
    unfold G II1.fcCorner comp
    exact (norm_mul_le _ _).trans ((mul_le_mul
      ((norm_mul_le _ _).trans (mul_le_mul t hfc (norm_nonneg _) zero_le_one)) t
      (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hh := (T.density_bounds (in_disk (by norm_num : |(1:ℝ)/2-1/2| ≤ 1/2048)
    (by rw [abs_of_pos (by positivity)]; norm_num : |(1:ℝ)/10^12| ≤ 1/2048)) hpos).1
  have hsq : F.n2sq (T.G z) ≤ 2048^2 := by
    apply (U08.n2sq_le_rk_mul_norm_sq F _).trans
    apply (mul_le_of_le_one_left (sq_nonneg _) (F.rk_le_one _)).trans
    exact pow_le_pow_left₀ (norm_nonneg _) b _
  change F.tr W.w / 20 ≤ z.im * F.n2sq (T.G z) at hh
  rw [hz,tw] at hh
  have he := W.he_le
  norm_num at he
  linarith

end Pullback
end Compression.LowerFive.Ch12_14
