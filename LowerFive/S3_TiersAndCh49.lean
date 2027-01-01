import LowerFive.S3_MasterBound
import Nodes.U08
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical

def twin (W : CommonPieceWitness F e) (P : Fin 4 → M) (j : Fin 3) :=
  ∃ a b, a ≠ b ∧ small W P a j ∧ small W P b j

def nActive (W : CommonPieceWitness F e) (P : Fin 4 → M) (j : Fin 3) :=
  (Finset.univ.filter (fun a => ¬ small W P a j)).card

def tier (W : CommonPieceWitness F e) (P : Fin 4 → M) : ℕ :=
  3 + ∑ j, min 2 (nActive W P j)

def budget (W : CommonPieceWitness F e) (P : Fin 4 → M) := (tier W P : ℝ)*e^2

def bonus (W : CommonPieceWitness F e) (P : Fin 4 → M) (a b j : Fin 3) :=
  if a ≠ b ∧ small W P a j ∧ small W P b j then
    e * (if Tj W P a j * W.E = 0 then F.rk (Tj W P a j) else F.rk (Tj W P a j * W.E))
  else 0

theorem bonus_nn (W : CommonPieceWitness F e) (P : Fin 4 → M) (a b j : Fin 3) :
    0 ≤ bonus W P a b j := by
  unfold bonus
  split_ifs <;> first | exact le_rfl | exact mul_nonneg W.he_pos.le (F.rk_nonneg _)

theorem bonus_zero {a b j : Fin 3} (h : a ≠ b) (ha : small W P a j) (hb : small W P b j)
    (hz : bonus W P a b j = 0) : Tj W P a j=0 := by
  rw [bonus,if_pos ⟨h,ha,hb⟩] at hz
  have h0 := (mul_eq_zero.mp hz).resolve_left W.he_pos.ne'
  split_ifs at h0 with he
  · exact (U08.rk_eq_zero_iff F _).mp h0
  · exact (he ((U08.rk_eq_zero_iff F _).mp h0)).elim

theorem twin_unique (hP : Row W.X 1 P) (hc : Coarse W P) {i j : Fin 3}
    (hi : twin W P i) (hj : twin W P j) : i=j := by
  obtain ⟨a,b,ab,ha,hb⟩ := hi
  obtain ⟨c,d,cd,hc',hd⟩ := hj
  have hp : a=c ∨ a=d ∨ b=c ∨ b=d := by omega
  rcases hp with rfl|rfl|rfl|rfl
  · exact unique_small hP hc ha hc'
  · exact unique_small hP hc ha hd
  · exact unique_small hP hc hb hc'
  · exact unique_small hP hc hb hd

theorem active_weight {j : Fin 3} (h7 : ¬∀ a, small W P a j) :
    min 2 (nActive W P j) = if twin W P j then 1 else 2 := by
  let s := Finset.univ.filter (fun a => small W P a j)
  have h : s.card + nActive W P j = 3 := by
    simpa [s,nActive] using Finset.filter_card_add_filter_neg_card_eq_card
      (s := (Finset.univ : Finset (Fin 3))) (fun a => small W P a j)
  have hpos : 0 < nActive W P j := by
    obtain ⟨a,ha⟩ := not_forall.mp h7
    exact Finset.card_pos.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
  have ht : twin W P j ↔ 1 < s.card := by
    rw [Finset.one_lt_card]
    simp only [twin,s,Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨a,b,h,ha,hb⟩; exact ⟨a,ha,b,hb,h⟩
    · rintro ⟨a,ha,b,hb,h⟩; exact ⟨a,b,h,ha,hb⟩
  rw [ht]
  split <;> omega

theorem tiers (hP : Row W.X 1 P) (hc : Coarse W P) (h7 : ∀ j, ¬∀ a, small W P a j) :
    (tier W P = 9 ∧ ∀ j, ¬twin W P j) ∨ (tier W P = 8 ∧ ∃! j, twin W P j) := by
  by_cases h : ∃ j, twin W P j
  · obtain ⟨j,hj⟩ := h
    right
    refine ⟨?_,⟨j,hj,fun _ hk => twin_unique hP hc hk hj⟩⟩
    have iff (i) : twin W P i ↔ i = j :=
      ⟨fun hi => twin_unique hP hc hi hj,by rintro rfl; exact hj⟩
    simp only [tier,fun i => active_weight (h7 i),iff,Fin.sum_univ_three]
    fin_cases j <;> decide
  · have hn := not_exists.mp h
    exact .inl ⟨by simp [tier,fun i => active_weight (h7 i),hn],hn⟩

theorem z_cost (W : CommonPieceWitness F e) (P : Fin 4 → M) (hc : Coarse W P) :
    1.12 * Z W P ≤ ∑ a : Fin 3,
      (3/4*(1/2-m W P a) - 2*(4*e+theta+m W P a) - 2*e)*Z W P := by
  rw [← Finset.sum_mul]
  apply mul_le_mul_of_nonneg_right _ (Z_nonneg W P)
  rw [Fin.sum_univ_three,theta]
  linarith [(e_range W).1,hc.mass 0,hc.mass 1,hc.mass 2]

theorem convex_cost (W : CommonPieceWitness F e) (P : Fin 4 → M)
    {loss B ξ lam : ℝ} (hl : 0 ≤ lam)
    (hk : B-e*lam+ξ+(theta/16-20*e)*lam ≤ loss)
    (hz : B-e*lam+ξ+1.12*Z W P ≤ loss) :
    B+ξ+0.00000006*lam+1.10*Z W P ≤ loss := by
  have he := mul_le_mul_of_nonneg_right (e_range W).1 hl
  unfold theta at hk
  linarith only [he,hl,Z_nonneg W P,hk,hz]

theorem master_103 (hP : Row W.X 1 P) (hc : Coarse W P) {loss B ξ lam : ℝ}
    (hm : loss + (∑ a, c W P a) - 2*v F P ≤ 8*e^2 + J W P)
    (hl : B+ξ+0.00000006*lam+1.10*Z W P ≤ loss) :
    B+ξ+0.00000006*lam+0.09*Z W P+v F P ≤ 8*e^2 := by
  linarith [c_sum hP,hc.error,Z_nonneg W P]


theorem tier8_equalities (hP : Row W.X 1 P) (hc : Coarse W P) {loss ξ lam : ℝ}
    (hm : loss + (∑ a, c W P a) - 2*v F P ≤ 8*e^2 + J W P)
    (hl : budget W P+ξ+0.00000006*lam+1.10*Z W P ≤ loss)
    (hx : 0 ≤ ξ) (hlam : 0 ≤ lam) (ht : 8 ≤ tier W P) :
    tier W P = 8 ∧ v F P=0 ∧ Z W P=0 ∧ lam=0 ∧ ξ=0 ∧ (∀ a, c W P a=0) ∧
    (∀ l, F.tr (P l) = 1/4) := by
  have h := master_103 hP hc hm hl
  have ht' : (8:ℝ) ≤ (tier W P:ℝ) := by exact_mod_cast ht
  have he := sq_pos_of_pos W.he_pos
  have hb : 8*e^2 ≤ budget W P := mul_le_mul_of_nonneg_right ht' he.le
  have h1 := v_nonneg F P
  have h2 := Z_nonneg W P
  have hv : v F P=0 := by linarith
  have hz : Z W P=0 := by linarith
  refine ⟨?_,hv,hz,by linarith,by linarith,?_,?_⟩
  · have hb' : budget W P = 8*e^2 := by linarith
    exact_mod_cast (mul_right_cancel₀ he.ne' hb' : (tier W P:ℝ)=8)
  · intro a
    linarith [c_gap hP a,v_le_c hP a,hc.error]
  · intro l
    have hu : (F.tr (P l)-1/4)^2 ≤ v F P :=
      Finset.single_le_sum (f := fun i => (F.tr (P i)-1/4)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ l)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (hu.trans_eq hv) (sq_nonneg _)))

theorem paired_of_marker_bounds
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e)
    (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hNoFlag : NoFlagDerivLowerBound F T e W)
    (hm : ∀ δ : ℝ, 0 < δ → 3/2-e-e^2 ≤ ceilingDim W P 0 + δ)
    (hb : Coarse W P → ∀ a b j : Fin 3,
      ∃ loss lam : ℝ, 0 ≤ lam ∧
      (∀ δ : ℝ, 0 < δ → 3/2-e-e^2 ≤ ceilingDim W P loss + δ) ∧
      budget W P-e*lam+bonus W P a b j+(theta/16-20*e)*lam ≤ loss ∧
      budget W P-e*lam+bonus W P a b j+1.12*Z W P ≤ loss) :
    PairedFlag4 F W.X P := by
  have hc := coarse_bounds hP (le_refl 0) (master_of_ceiling hP hm)
  have htiers := tiers hP hc (no_tier7 F T hMF e W P hP hNoFlag hc)
  have ht : 8 ≤ tier W P := by rcases htiers with ⟨h,_⟩|⟨h,_⟩ <;> omega
  have h (a b j) : tier W P=8 ∧ bonus W P a b j=0 ∧ (∀ l, F.tr (P l)=1/4) := by
    obtain ⟨loss,lam,hl,hm',hk,hz⟩ := hb hc a b j
    obtain ⟨h8,_,_,_,h0,_,he⟩ := tier8_equalities hP hc (master_of_ceiling hP hm')
      (convex_cost W P hl hk hz) (bonus_nn W P a b j) hl ht
    exact ⟨h8,h0,he⟩
  obtain ⟨h8,_,he⟩ := h 0 0 0
  rcases htiers with ⟨h9,_⟩|⟨_,j,⟨a,b,hab,ha,hb'⟩,_⟩
  · omega
  refine ⟨hP,he,a,b,j,hab,?_⟩
  have hj := D_symm hP.toPartition j
  dsimp only
  rw [W.X_def,W.X_def]
  exact ⟨flip_full (qHalf W a).1 (qHalf W a).2 hj.1 hj.2
    (bonus_zero hab ha hb' (h a b j).2.1),flip_full (qHalf W b).1 (qHalf W b).2 hj.1 hj.2
      (bonus_zero hab.symm hb' ha (h b a j).2.1)⟩

