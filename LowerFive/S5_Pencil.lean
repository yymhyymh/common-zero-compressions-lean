import LowerFive.S5_MatrixRank
import LowerFive.S5_OrbitJump

/-! A rank perturbation argument for flags in larger ambient algebras.
The counted pair only needs to move projections against each other. -/
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5


theorem rank_along_line (F : II1 M) {x y : M} {b : ℝ}
    (h : ∀ t : ℝ, 0 < t → F.rk (x + t • y) ≤ b) :
    F.rk x ≤ b := by
  classical
  have he : F.rk (star x * x) = F.rk x := by
    exact U06.rk_mul_left_of_rs F
      (show F.rs (star x * F.ls x) = F.ls x by
        rw [show star x * F.ls x = star x by
              simpa only [star_mul,(F.ls_spec x).proj.sa] using congrArg star (F.ls_spec x).fix,
            ← F.ls_star,star_star]) (F.ls_spec x).fix
  rw [← he,F.rk_right]
  apply rank_cuts F (by simp)
  rintro p hp ⟨a,ha,_⟩
  let z := a * star x * y
  let t : ℝ := (‖z‖+1)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hnorm : ‖t • z‖ < 1 := by
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    exact (inv_mul_lt_iff₀ (by positivity : 0 < ‖z‖ + 1)).mpr (by linarith)
  have hi : F.rk ((x + t • y)*p) = F.tr p := by
    apply injective_rank F hp
    intro v hv hz
    have eq : v + t • z * v = 0 := by
      have eq := congrArg (fun w => a * star x * w) hz
      simp only [mul_zero,mul_add,← mul_assoc,mul_smul_comm] at eq
      rw [← mul_assoc] at ha
      rw [← ha,add_mul,hv] at eq
      exact eq
    by_contra hne
    have hh := (norm_mul_le (t • z) v).trans_lt
      (mul_lt_mul_of_pos_right hnorm (norm_pos_iff.mpr hne))
    rw [eq_neg_of_add_eq_zero_right eq,norm_neg,one_mul] at hh
    exact (lt_irrefl _ hh)
  rw [← hi]
  exact (F.rk_mul_left _ _).trans (h t ht)

/-- Scaling the missing rows and taking a limit detects the entire
lower-right block of a perturbation, even for nonclosed ranges. -/
theorem rank_pencil (F : II1 M) {x y p q : M} {b : ℝ}
    (hp : Projection p) (hx : p*x = 0) (hq : x*q = 0)
    (h : ∀ t : ℝ, 0 < t → F.rk (x + t • y) ≤ b) :
    F.rk x + F.rk (p*y*q) ≤ b := by
  let z := x + p*y
  have hz : F.rk z ≤ b := by
    apply rank_along_line (y := y) F
    intro t ht
    have he : (1 + t⁻¹ • p) * (x + t • y) = z + t • y := by
      rw [add_mul,one_mul,smul_mul_assoc,mul_add,hx,zero_add,mul_smul_comm,
        inv_smul_smul₀ ht.ne',add_right_comm]
    rw [← he]
    exact (F.rk_mul_right _ _).trans (h t ht)
  have hq' : z*q = p*y*q := by unfold z; rw [add_mul,hq,zero_add]
  have hl : (1-p)*z = x := by
    unfold z
    rw [sub_mul,one_mul,mul_add p,hx,zero_add,← mul_assoc,hp.sq,add_sub_cancel_right]
  have hs := rank_split F (a := z*q) (b := z) (y := 1-p) (F.ls_spec z).proj
    (by rw [← mul_assoc,(F.ls_spec z).fix]) (F.ls_spec z).fix (by rw [← mul_assoc,hl,hq])
  rw [hl,hq',add_comm] at hs
  exact hs.trans hz




/-- A weak conjugation mixing condition. It suffices to test two positive
elements at a time. The word chosen may depend on both tests. -/
def Moves (F : II1 M) (g : Fin m → M) : Prop :=
  ∀ a q : M, Projection q → 0 < F.n2sq a → 0 < F.tr q →
    ∃ w : StarPoly m, ‖eval g w‖ ≤ 1 ∧
      F.n2sq a * F.tr q / 2 ≤ F.n2sq (a * eval g w * q)

variable {g : Fin m → M} {W : CommonPieceWitness F e} {P : Fin 4 → M}

theorem flag_energy (h : Row W.X 1 P) {p : M} (hp : Piece p W.E) :
    ∃ l, F.tr p / 8 ≤ F.n2sq (p * P l * W.w) := by
  classical
  let a (l : Fin 4) := W.E * P l * W.w * P l * W.E
  have ht (l : Fin 4) : F.n2sq (p * P l * W.w) = F.tr (p * a l * p) := by
    unfold II1.n2sq a
    rw [F.traceFacts.cyclic,star_mul,star_mul,hp.proj.sa,(h.proj l).sa,(proj_w W).sa]
    simp only [← mul_assoc,hp.right,(proj_w W).sq]
    rw [mul_assoc (p * P l) W.w W.w,(proj_w W).sq,mul_assoc _ W.E p,hp.left]
  have sum : (1/2:ℝ) * F.tr p ≤ ∑ l, F.n2sq (p * P l * W.w) := by
    simp only [ht,← map_sum,← Finset.sum_mul,← Finset.mul_sum]
    letI : PartialOrder M := CStarAlgebra.spectralOrder M
    letI : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M
    have h₁ := trMono (F := F) (conjugate_le_conjugate (flag_gap W h) p)
    rw [hp.proj.sa,mul_smul_comm,smul_mul_assoc,hp.right,hp.proj.sq,map_smul,smul_eq_mul] at h₁
    exact h₁
  by_contra! hn
  have hh := Finset.sum_lt_sum_of_nonempty (Finset.univ_nonempty) (fun l _ => hn l)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  norm_num at hh
  linarith

theorem norm_prod {x y : M} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) : ‖x*y‖ ≤ 1 :=
  (norm_mul_le _ _).trans (mul_le_one₀ hx (norm_nonneg _) hy)

theorem move_rank (h : Row W.X 1 P) {p q : M} (hp : Piece p W.E) (hq : Piece q W.E)
    (hp' : 0 < F.tr p) (hq' : 0 < F.tr q) (hg : Moves F g) :
    ∃ (l : Fin 4) (w : StarPoly m),
      F.tr p * F.tr q / 16 ≤ F.rk (p * (W.E * P l * (1-W.E) * eval g w * W.E) * q) := by
  obtain ⟨l,hl⟩ := flag_energy h hp
  obtain ⟨w,hw,hd⟩ := hg (p*P l*W.w) q hq.proj ((by positivity : 0 < F.tr p/8).trans_le hl) hq'
  refine ⟨l,w,?_⟩
  rw [← W.w_def,← mul_assoc,← mul_assoc,← mul_assoc,← mul_assoc,hp.right,mul_assoc _ W.E q,hq.left]
  have hn := norm_prod (norm_prod (norm_prod (norm_prod (U35.proj_norm hp.proj)
    (U35.proj_norm (h.proj l))) (U35.proj_norm (proj_w W))) hw) (U35.proj_norm hq.proj)
  have hr := U08.n2sq_le_rk_mul_norm_sq F (p*P l*W.w*eval g w*q)
  have hh := hr.trans (mul_le_of_le_one_right (F.rk_nonneg _) (pow_le_one₀ (norm_nonneg _) hn))
  refine le_trans ?_ (hd.trans hh)
  linarith only [mul_le_mul_of_nonneg_right hl hq'.le]

def corr (W : CommonPieceWitness F e) (P : Fin 4 → M) (g : Fin m → M)
    (H : Fin 4 → StarPoly m) := cross W.E P (fun l => eval g (H l))

theorem corr_add (W : CommonPieceWitness F e) (P : Fin 4 → M) (g : Fin m → M)
    (H : Fin 4 → StarPoly m) (l : Fin 4) (w : StarPoly m) (t : ℝ) :
    ∃ H', corr W P g H' = corr W P g H + t • (W.E * P l * (1-W.E) * eval g w * W.E) := by
  refine ⟨fun i => .add (H i) (if i = l then .mul (.const t) w else .const 0),?_⟩
  simp only [corr,cross,eval,mul_add,add_mul,Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single l]
  · simp [eval,smul_mul_assoc,mul_smul_comm,Complex.coe_smul]
  · intro i _ hi
    simp [hi,eval]
  · simp




/-- If the counted algebra moves two supports against each other, the
supremal rank of the flag cross term is the full corner trace. -/
theorem move_sup (h : Row W.X 1 P) (hg : Moves F g) :
    IsLUB (Set.range fun H => F.rk (corr W P g H)) e := by
  have hu (H) : F.rk (corr W P g H) ≤ e := by
    have he : InCorner W.E (corr W P g H) := cross_corner W.projE _ _
    exact (F.piece_trace ((F.ls_spec _).least _ W.projE he.1) W.projE).trans_eq W.trE
  constructor
  · rintro _ ⟨H,rfl⟩
    exact hu H
  intro b hb
  by_contra! he
  let s := Set.range fun H => F.rk (corr W P g H)
  have hne : s.Nonempty := ⟨_,fun _ => .const 0,rfl⟩
  have hbd : BddAbove s := ⟨b,hb⟩
  have hlt : sSup s - (e-b)^2/16 < sSup s :=
    sub_lt_self _ (by have := sub_pos.mpr he; positivity)
  obtain ⟨_,⟨H,rfl⟩,hr⟩ := exists_lt_of_lt_csSup hne hlt
  let x := corr W P g H
  let p := W.E - F.ls x
  let q := W.E - F.rs x
  have hc : InCorner W.E x := cross_corner W.projE _ _
  have hp : Piece p W.E := ((F.ls_spec x).least _ W.projE hc.1).compl W.projE
  have hq : Piece q W.E := ((F.rs_spec x).least _ W.projE hc.2).compl W.projE
  have ep : F.tr p = e - F.rk x := by unfold p; rw [map_sub,W.trE]; rfl
  have eq : F.tr q = e - F.rk x := by unfold q; rw [map_sub,W.trE,F.rk_right]
  have hx : F.rk x ≤ b := hb ⟨H,rfl⟩
  have hpos := sub_pos.mpr (hx.trans_lt he)
  obtain ⟨l,w,hw⟩ := move_rank h hp hq (ep.symm ▸ hpos) (eq.symm ▸ hpos) hg
  have hl := rank_pencil F (x := x) (q := q) (y := W.E * P l * (1-W.E) * eval g w * W.E)
    (b := sSup s) hp.proj
    (by unfold p; rw [sub_mul,hc.1,(F.ls_spec x).fix,sub_self])
    (by unfold q; rw [mul_sub,hc.2,(F.rs_spec x).fix,sub_self])
    (fun t _ => by
      obtain ⟨H',hH⟩ := corr_add W P g H l w t
      exact le_csSup hbd ⟨H',congrArg F.rk hH⟩)
  rw [ep,eq,← sq] at hw
  have hh := pow_le_pow_left₀ (sub_pos.mpr he).le (sub_le_sub_left hx e) 2
  change sSup s - (e-b)^2/16 < F.rk x at hr
  linarith only [hw,hl,hh,hr]

theorem moved_kernel (h : Row W.X 1 P) (hg : Moves F g) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : Fin 4 → StarPoly m, let K := cross W.E P (fun l => eval g (H l))
      InCorner W.E K ∧ F.tr (W.E - F.rs K) ≤ 4 * ε ^ 2 := by
  obtain ⟨_,⟨H,rfl⟩,hr⟩ := (move_sup h hg).exists_between
    (show e - 4 * ε^2 < e from sub_lt_self _ (by positivity))
  refine ⟨H,cross_corner W.projE _ _,?_⟩
  rw [map_sub,W.trE,← F.rk_right]
  exact sub_le_comm.mp hr.1.le

end S5
end Compression.LowerFive

