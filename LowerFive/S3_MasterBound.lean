import LowerFive.S3_Endpoints
import LowerFive.S3_Ch49
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

def H (W : CommonPieceWitness F e) (P : Fin 4 → M) (l : Fin 4) :=
  W.E - F.rs (P l * W.E)
def z (W : CommonPieceWitness F e) (P : Fin 4 → M) (l : Fin 4) := F.tr (H W P l)
def Z (W : CommonPieceWitness F e) (P : Fin 4 → M) := ∑ l, z W P l
def J (W : CommonPieceWitness F e) (P : Fin 4 → M) :=
  ∑ l, (4*(F.tr (P l)-e)*z W P l + 2*(z W P l)^2)

theorem H_spec (W : CommonPieceWitness F e) (P : Fin 4 → M) (l : Fin 4) :
    Piece (H W P l) W.E ∧ P l * H W P l = 0 ∧ z W P l = e - F.rk (P l * W.E) := by
  have h := F.rs_spec (P l*W.E)
  have hr := h.least W.E W.projE (by rw [mul_assoc,W.projE.sq])
  refine ⟨hr.compl W.projE,?_,?_⟩
  · rw [H,mul_sub]
    exact sub_eq_zero.mpr (by
      calc
        P l*W.E = P l*W.E*F.rs (P l*W.E) := h.fix.symm
        _ = _ := by rw [mul_assoc,hr.left])
  · rw [z,H,map_sub,W.trE,F.rk_right]

theorem z_bounds (W : CommonPieceWitness F e) (P : Fin 4 → M) (l : Fin 4) :
    0 ≤ z W P l ∧ z W P l ≤ e :=
  ⟨F.traceFacts.nonneg (H_spec W P l).1.proj,
    (F.piece_trace (H_spec W P l).1 W.projE).trans_eq W.trE⟩

theorem Z_nonneg (W : CommonPieceWitness F e) (P : Fin 4 → M) : 0 ≤ Z W P :=
  Finset.sum_nonneg fun i _ => (z_bounds W P i).1

theorem J_le (W : CommonPieceWitness F e) (P : Fin 4 → M) :
    J W P ≤ 4 * ∑ l, F.tr (P l) * z W P l := by
  rw [J,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro l _
  obtain ⟨lo,hi⟩ := z_bounds W P l
  nlinarith [mul_le_mul_of_nonneg_right hi lo,mul_nonneg W.he_pos.le lo]

theorem H_triple (hP : Row W.X 1 P) (i j k : Fin 4) (ij : i ≠ j) (ik : i ≠ k)
    (jk : j ≠ k) : NoTriple (H W P i) (H W P j) (H W P k) := by
  intro u hi hj hk
  have kill (a) (h : Piece u (H W P a)) : P a * u=0 := by
    rw [← h.left,← mul_assoc,(H_spec W P a).2.1,zero_mul]
  obtain ⟨l,hl⟩ := (show ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
    ∃ l, ∀ a : Fin 4, a ≠ l → a = i ∨ a = j ∨ a = k by decide) i j k ij ik jk
  have pl : P l * u=u := by
    have t := congrArg (· * u) hP.tot
    dsimp only at t
    rw [one_mul,Finset.sum_mul,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)] at t
    · exact t
    · intro a _ ha
      rcases hl a ha with rfl|rfl|rfl <;> exact kill _ (by assumption)
  have qu := ((hi.trans (H_spec W P i).1).trans (qPiece W 0)).left
  have t := congrArg (· * u) (half hP 0 l)
  simp only [comp,mul_assoc,pl,qu,smul_mul_assoc] at t
  calc
    u = (2:ℝ) • u - u := by module
    _ = 0 := by
      conv_lhs => lhs; rhs; rw [t]
      norm_num [smul_smul]

theorem marker_union (T : TensorOpData F) (hP : Row W.X 1 P) (a : Fin 3) :
    ∃ p, ProjSup (Set.range fun l => rect T (G W P a * R W P a l) (H W P l)) p ∧
      (3 * (1/2 - m W P a) / 8) * Z W P ≤ T.FA.tr p := by
  rw [← G_trace hP a]
  exact four_rectangle_union T (fun l => (GR_piece hP a l).1.proj)
    (fun l => (H_spec W P l).1.proj) (GR_disjoint hP a) (H_triple hP)
    (fun l => (GR_piece hP a l).1) (fun l => (GR_piece hP a l).2.2)

theorem t_sq (F : II1 M) (h : Partition 1 P) :
    ∑ l, F.tr (P l)^2 = 1/4 + v F P := by
  have he (t : ℝ) : (t-1/4)^2 = t^2 - (1/2)*t + 1/16 := by ring
  simp only [v,he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    trace_sum F h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

/-- The first line of §8.2, expanded exactly, before relaxing the losses. -/
def ceilingDim (W : CommonPieceWitness F e) (P : Fin 4 → M) (loss : ℝ) :=
  1 - (∑ l, F.tr (P l)^2) + 3*e - loss +
    (∑ l, (F.tr (P l)^2 + 2*(F.tr (P l) - (e-z W P l))^2)) -
    (∑ a, c W P a) - e^2

theorem ceiling_expand (hP : Row W.X 1 P) (loss : ℝ) :
    ceilingDim W P loss = 3/2 - e + 7*e^2 + 2*v F P - (∑ a, c W P a) + J W P - loss := by
  have he (t z : ℝ) : t^2 + 2*(t-(e-z))^2 =
      3*t^2 - 4*e*t + 2*e^2 + (4*(t-e)*z+2*z^2) := by ring
  unfold ceilingDim J
  simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    trace_sum F hP.toPartition,t_sq F hP.toPartition,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  push_cast
  ring

theorem master_of_ceiling (hP : Row W.X 1 P) {loss : ℝ}
    (h : ∀ δ : ℝ, 0 < δ → 3/2-e-e^2 ≤ ceilingDim W P loss + δ) :
    loss + (∑ a, c W P a) - 2 * v F P ≤ 8*e^2 + J W P := by
  have hc := le_of_forall_pos_le_add h
  rw [ceiling_expand hP] at hc
  linarith


theorem v_nonneg (F : II1 M) (P : Fin 4 → M) : 0 ≤ v F P :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem c_sum (hP : Row W.X 1 P) :
    3 * v F P ≤ ∑ a, c W P a := by
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun a _ => v_le_c hP a)

theorem c_gap (hP : Row W.X 1 P) (a : Fin 3) :
    c W P a + 2*v F P ≤ ∑ b, c W P b := by
  have h : ∀ i, 0 ≤ c W P i - v F P := fun i => sub_nonneg.mpr (v_le_c hP i)
  have t := Finset.single_le_sum (f := fun i => c W P i - v F P)
    (s := Finset.univ) (fun i _ => h i) (Finset.mem_univ a)
  simp only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul] at t
  push_cast at t
  linarith

theorem e_range (W : CommonPieceWitness F e) : e ≤ 0.000000000001 ∧ e^2 ≤ 0.000000000001^2 := by
  have he : e ≤ 0.000000000001 := by
    have hh := W.he_le
    norm_num at hh ⊢
    exact hh
  exact ⟨he,pow_le_pow_left₀ W.he_pos.le he _⟩

structure Coarse (W : CommonPieceWitness F e) (P : Fin 4 → M) : Prop where
  variance : v F P ≤ 8*e^2+4*e
  scalar : ∀ a, c W P a ≤ 8*e^2+4*e
  width : ∀ l, |F.tr (P l) - 1/4| < 0.000003
  mass : ∀ a, m W P a < 0.000005
  error : J W P ≤ 1.000012 * Z W P
  interior : ∀ l, 0 < F.tr (P l) ∧ F.tr (P l) < 1/2 ∧ P l ≠ 0

theorem coarse_bounds (hP : Row W.X 1 P) {loss : ℝ} (hd : 0 ≤ loss)
    (hm : loss + (∑ a, c W P a) - 2*v F P ≤ 8*e^2+J W P) : Coarse W P := by
  have hj : J W P ≤ 4*e := by
    apply (J_le W P).trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc
      _ ≤ ∑ l, F.tr (P l)*e := Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (z_bounds W P l).2 (t_bounds hP l).1
      _ = _ := by rw [← Finset.sum_mul,trace_sum F hP.toPartition,one_mul]
  have hv : v F P ≤ 8*e^2+4*e := by linarith [c_sum hP]
  have hc (a) : c W P a ≤ 8*e^2+4*e := by linarith [c_gap hP a]
  obtain ⟨he,he'⟩ := e_range W
  have hw (l) : |F.tr (P l) - 1/4| < 0.000003 := by
    have hp : (F.tr (P l) - 1/4)^2 ≤ v F P :=
      Finset.single_le_sum (f := fun i => (F.tr (P i) - 1/4)^2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ l)
    rw [abs_lt]
    constructor <;> nlinarith
  refine ⟨hv,hc,hw,?_,?_,?_⟩
  · intro a
    nlinarith only [m_sq W P a,hc a,he,he']
  · apply (J_le W P).trans
    rw [Z,Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_lt.mp (hw l)).2]) (z_bounds W P l).1
  · intro l
    obtain ⟨ha,hb⟩ := abs_lt.mp (hw l)
    refine ⟨by linarith,by linarith,fun h => ?_⟩
    rw [h,map_zero] at ha
    norm_num at ha

def theta : ℝ := 0.0001
def small (W : CommonPieceWitness F e) (P : Fin 4 → M) (a j : Fin 3) :=
  F.rk (G W P a * Tj W P a j) < theta

theorem rank_total (hP : Row W.X 1 P) (a j : Fin 3) :
    F.rk (Tj W P a j) ≤ F.rk (G W P a * Tj W P a j) + m W P a := by
  let p := ∑ i, atom W P a i
  have ht : F.rk p = m W P a := by
    rw [F.rk_proj (sum_atom_piece hP a).proj]
    exact map_sum _ _ _
  have he : G W P a * Tj W P a j + p * Tj W P a j = Tj W P a j := by
    rw [← add_mul,G,show (∑ i, atom W P a i)=p from rfl,sub_add_cancel,(Tj_corner W P a j).1]
  have h := F.rk_add (G W P a * Tj W P a j) (p*Tj W P a j)
  rw [he] at h
  exact h.trans (add_le_add le_rfl ((F.rk_mul_left _ _).trans_eq ht))

theorem small_rank (hP : Row W.X 1 P) (hc : Coarse W P) {a j : Fin 3} (h : small W P a j) :
    F.rk (Tj W P a j) < 0.000105 := by
  unfold small theta at h
  linarith [rank_total hP a j,hc.mass a]


theorem two_live (hP : Row W.X 1 P) (a j k : Fin 3) (hne : j ≠ k) :
    F.tr (G W P a) ≤ F.rk (G W P a * Tj W P a j) + F.rk (G W P a * Tj W P a k) := by
  obtain ⟨u,hu,hz,ht⟩ := U06.avoid_operators F (G_piece hP a).proj
    ![Tj W P a j,Tj W P a k]
  have hj : Tj W P a j * u=0 := hz 0
  have hk : Tj W P a k * u=0 := hz 1
  have qu := (hu.trans (G_piece hP a)).left
  obtain ⟨l,hl⟩ := (show ∀ j k : Fin 3, j ≠ k → ∃ l, ∀ i : Fin 3, i ≠ l → i=j ∨ i=k
    by decide) j k hne
  have sq : Tj W P a l * (Tj W P a l * u) = u := by
    have e := congrArg (· * u) (clifford hP a).1
    dsimp only at e
    rw [Finset.sum_mul,qu,Finset.sum_eq_single_of_mem l (Finset.mem_univ _)] at e
    · rwa [pow_two,mul_assoc] at e
    · intro i _ hi
      rw [pow_two,mul_assoc]
      rcases hl i hi with rfl|rfl
      · rw [hj,mul_zero]
      · rw [hk,mul_zero]
  have gp : G W P a * (Tj W P a l * u)=Tj W P a l*u := by
    rw [← mul_assoc,G_comm_T hP,mul_assoc,hu.left]
  have aux (b : Bool) (x : M) (gx : G W P a*x=x) (ex : Tj W P a l*x = point b • x) :
      x = 0 := by
    have f : atom W P a (l,b)*x=x := spectral_fix F (Tj_sa hP _ _) ex
    calc
      x = G W P a * (atom W P a (l,b) * x) := by rw [f,gx]
      _ = _ := by rw [← mul_assoc,G_kill hP,zero_mul]
  have p := aux true (u+Tj W P a l*u) (by rw [mul_add,gp,hu.left])
    (by simp only [point,ite_true,one_smul,mul_add,sq,add_comm])
  have n := aux false (u-Tj W P a l*u) (by rw [mul_sub,gp,hu.left])
    (by simp only [point,Bool.false_eq_true,ite_false,neg_one_smul,mul_sub,sq,neg_sub])
  have zu : u=0 := by
    rw [← sub_eq_zero.mp n] at p
    exact (smul_eq_zero.mp (show (2:ℝ) • u=0 by rw [two_smul,p])).resolve_left (by norm_num)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,zu,map_zero,
    ← G_comm_T hP] at ht
  exact sub_nonpos.mp ht

theorem unique_small (hP : Row W.X 1 P) (hc : Coarse W P) {a j k : Fin 3}
    (hj : small W P a j) (hk : small W P a k) : j=k := by
  by_contra h
  have hl := two_live hP a j k h
  rw [G_trace hP] at hl
  unfold small theta at hj hk
  linarith [hc.mass a]

theorem no_tier7 (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hNoFlag : NoFlagDerivLowerBound F T e W) (hc : Coarse W P) (j : Fin 3) :
    ¬∀ a, small W P a j := by
  intro h
  apply not_all_small F T hMF e W hNoFlag (pairProj hP.toPartition j)
  intro a
  exact (small_rank hP hc (h a)).trans (by norm_num)

