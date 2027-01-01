import LowerFive.S3_Markers
import LowerFive.S3_TiersAndCh49
import Nodes.U03
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical

theorem joint_zero (hP : Row W.X 1 P) (a j k : Fin 3) (hne : j ≠ k)
    {u : M} (hu : Piece u (G W P a)) (hj : Tj W P a j * u=0) (hk : Tj W P a k * u=0) :
    u=0 := by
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
  rw [← sub_eq_zero.mp n] at p
  exact (smul_eq_zero.mp (show (2:ℝ) • u=0 by rw [two_smul,p])).resolve_left (by norm_num)

theorem commute_square {x y : M} (h : x*y+y*x=0) : x*x*y=y*(x*x) := by
  have e := eq_neg_of_add_eq_zero_left h
  rw [mul_assoc,e,mul_neg,← mul_assoc,e,neg_mul,neg_neg,mul_assoc]

def col (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) : Fin 4 → M :=
  Fin.cons (W.Q a) (Tj W P a)
def active (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) : Fin 4 → Prop :=
  Fin.cons True (fun j => ¬small W P a j)

structure ActiveOn (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (U : M) : Prop where
  cut : CentralCut W P a U
  large : 1/2-m W P a-theta ≤ F.tr U
  live : ∀ j, active W P a j → theta ≤ F.rk (U*col W P a j)
  off : ∀ j, ¬active W P a j → U*col W P a j=0

theorem active_cut (hP : Row W.X 1 P) (hc : Coarse W P) (a : Fin 3) :
    ∃ U : M, ActiveOn W P a U := by
  have big := G_trace hP a
  have mass := hc.mass a
  have hp := G_piece hP a
  by_cases h : ∃ j, small W P a j
  · obtain ⟨j,hj⟩ := h
    let x := G W P a * Tj W P a j
    let r := F.rs x
    have xr : Piece r (G W P a) := (F.rs_spec x).least _ hp.proj
      (by unfold x; rw [mul_assoc,← G_comm_T hP,← mul_assoc,hp.proj.sq])
    have c (k) : r*Tj W P a k=Tj W P a k*r := by
      have sx : star x=x := by unfold x; rw [star_mul,Tj_sa hP,hp.proj.sa,← G_comm_T hP]
      have comm : star x*x*Tj W P a k=Tj W P a k*(star x*x) := by
        have xx : x*x=G W P a*(Tj W P a j*Tj W P a j) := by
          unfold x
          rw [← mul_assoc,mul_assoc (G W P a) (Tj W P a j),← G_comm_T hP,
            ← mul_assoc,hp.proj.sq,mul_assoc]
        rw [sx,xx,mul_assoc (G W P a),← mul_assoc (Tj W P a k) (G W P a),
          ← G_comm_T hP,mul_assoc (G W P a) (Tj W P a k)]
        by_cases he : j=k
        · subst k; rw [mul_assoc (Tj W P a j)]
        · rw [commute_square ((clifford hP a).2 j k he)]
      rw [show r=F.spectral (star x*x) (Set.Ioi 0) from U06.rs_spectral F x]
      exact F.fc_commute (by simp) comm (chi_ok _ measurableSet_Ioi)
    let U := G W P a-r
    have hu : CentralCut W P a U := ⟨xr.compl hp.proj,fun k => by
      unfold U; rw [sub_mul,mul_sub,G_comm_T hP,c]⟩
    have tr : F.tr U=1/2-m W P a-F.rk x := by
      unfold U r; rw [map_sub,big,F.rk_right x]
    have sj : F.rk x<theta := hj
    have kill : U*Tj W P a j=0 := by
      rw [hu.2,show U=G W P a-r from rfl,mul_sub,← G_comm_T hP]
      have hr : Tj W P a j*r=x := by
        calc
          _ = Tj W P a j*(G W P a*r) := by rw [xr.left]
          _ = _ := by rw [← mul_assoc,← G_comm_T hP]; exact (F.rs_spec x).fix
      rw [hr]; exact sub_self _
    refine ⟨U,hu,by linarith,?_,?_⟩
    · intro i hi
      cases i using Fin.cases with
      | zero =>
        change theta ≤ F.rk (U*W.Q a)
        rw [(hu.1.trans hp).right,F.rk_proj hu.1.proj]
        unfold theta at *; linarith
      | succ k =>
        have ne : j ≠ k := fun h => (show ¬small W P a k from by simpa [active] using hi) (h ▸ hj)
        have hfull : F.rs (Tj W P a k*U)=U := by
          apply (U06.rs_eq_iff F hu.1.proj _).mpr
          intro b hb hk
          exact joint_zero hP a j k ne (hb.trans hu.1)
            (by rw [← hb.left,← mul_assoc,← hu.2,kill,zero_mul]) hk
        simp only [col,Fin.cons_succ]
        rw [hu.2,F.rk_right,hfull]
        unfold theta at *; linarith
    · intro i hi
      cases i using Fin.cases with
      | zero => exact (hi (by simp [active])).elim
      | succ k =>
        have he := unique_small hP hc hj (show small W P a k by simpa [active] using hi)
        subst k
        simpa [col] using kill
  · refine ⟨G W P a,central_G hP a,by unfold theta; linarith,?_,?_⟩
    · intro i hi
      cases i using Fin.cases with
      | zero =>
        change theta ≤ F.rk (G W P a*W.Q a)
        rw [hp.right,F.rk_proj hp.proj]
        unfold theta; linarith
      | succ k => simpa [col] using (le_of_not_gt (not_exists.mp h k) :
          theta ≤ F.rk (G W P a*Tj W P a k))
    · intro i hi
      cases i using Fin.cases with
      | zero => exact (hi (by simp [active])).elim
      | succ k => exact (hi (by simpa [active] using not_exists.mp h k)).elim
