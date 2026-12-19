import Approved
import Nodes.U06
import Nodes.U47

/-! 下册 §§10.5–10.6。L40 的实际层、L28 的主组数据及 L39 的三个
矩形是显式输入。两侧共用全迹参数 r，正文的行质量为 r_h = 2*r。
U47 新取的辅助源 e 具有全迹 3*r，与主组的一行不同。 -/
open Compression Compression.Book Compression.Library
namespace Compression.Work.L41
open U37

noncomputable section
set_option autoImplicit false
universe u

section Algebra
variable {M : Type u} [Ring M] [StarRing M] {Q P Y Z q b : M}

/-- L13 / U38 的边界公式只需在右边乘核行 Z。 -/
theorem exit_zero_of_boundary (hz : Piece Z P)
    (exit : (Q-P)*Y*P = (Q-P)*Y*(q*star q + b*star b))
    (hq : Z*q = 0) (hb : Z*b = 0) : (Q-P)*Y*Z = 0 := by
  have qz : star q * Z = 0 := by
    simpa only [star_mul, hz.proj.sa, star_zero] using congrArg star hq
  have bz : star b * Z = 0 := by
    simpa only [star_mul, hz.proj.sa, star_zero] using congrArg star hb
  rw [← hz.left, ← mul_assoc, exit, mul_assoc, add_mul, mul_assoc q, mul_assoc b,
    qz, bz, mul_zero, mul_zero, add_zero, mul_zero]

private theorem cut_left {p x y : M} (hp : Piece p P) (h : P*x*y = 0) : p*x*y = 0 := by
  rw [← hp.right, mul_assoc p, mul_assoc p, h, mul_zero]

private theorem adjoint_zero {p x : M} (hp : Projection p) (hP : Projection P)
    (h : p*x*P = 0) : P*star x*p = 0 := by
  simpa only [star_mul, hp.sa, hP.sa, star_zero, mul_assoc] using congrArg star h

private theorem sum_pieces {p : M} (hp : Projection p) (hP : Projection P)
    (h : p*P = 0) : Piece p (p+P) ∧ Piece P (p+P) := by
  have k := rev_prod hp hP h
  exact ⟨⟨hp, by rw [mul_add, hp.sq, h, add_zero], by rw [add_mul, hp.sq, k, add_zero]⟩,
    ⟨hP, by rw [mul_add, k, hP.sq, zero_add], by rw [add_mul, h, hP.sq, zero_add]⟩⟩

end Algebra

variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]

/-- 先合并前两项，再与第三项合并。保留最小性供禁区复用。 -/
theorem join_three_sup (F : II1 M) (A : Fin 3 → M) :
    ∃ P, ProjSup (Set.range fun i => F.ls (A i)) P ∧
      F.tr P ≤ ∑ i, F.rk (A i) := by
  have hp i := (F.ls_spec (A i)).proj
  obtain ⟨B, hB, _, tB⟩ := U06.join F (hp 0) (hp 1)
  obtain ⟨P, hP, _, tP⟩ := U06.join F hB.proj (hp 2)
  refine ⟨P, ⟨hP.proj, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    have bp := hP.upper B (by simp)
    fin_cases i
    · exact (hB.upper _ (Set.mem_insert _ _)).trans bp
    · exact (hB.upper _ (by simp)).trans bp
    · exact hP.upper _ (by simp)
  · intro Q hQ hu
    have part (i : Fin 3) := hu (F.ls (A i)) ⟨i, rfl⟩
    apply hP.least Q hQ
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · apply hB.least Q hQ
      intro y hy
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact part 0
      · exact part 1
    · exact part 2
  · rw [Fin.sum_univ_three]
    exact tP.trans (add_le_add tB le_rfl)

/-- 三个左支撑的有限并及其秩预算。 -/
theorem join_three_ls (F : II1 M) (A : Fin 3 → M) :
    ∃ P, Projection P ∧ (∀ i, Piece (F.ls (A i)) P) ∧
      F.tr P ≤ ∑ i, F.rk (A i) := by
  obtain ⟨P, h, t⟩ := join_three_sup F A
  exact ⟨P, h.proj, fun i => h.upper _ ⟨i, rfl⟩, t⟩

theorem kill_of_ls (F : II1 M) {x P E : M} (h : Piece (F.ls x) P)
    (he : E*P = 0) : E*x = 0 := by
  have fix : P*x = x := by
    rw [← (F.ls_spec x).fix, ← mul_assoc, h.left]
  rw [← fix, ← mul_assoc, he, zero_mul]

theorem kill_star_of_ls (F : II1 M) {x P E : M} (h : Piece (F.ls x) P)
    (he : P*E = 0) : star x*E = 0 := by
  have fix : star x * F.ls x = star x := by
    simpa only [star_mul, (F.ls_spec x).proj.sa] using congrArg star (F.ls_spec x).fix
  have k : F.ls x * E = 0 := by rw [← h.right, mul_assoc, he, mul_zero]
  rw [← fix, mul_assoc, k, mul_zero]

theorem join_three_mul (F : II1 M) (T : Fin 3 → M) {D : M} (hd : Projection D) :
    ∃ P, ProjSup (Set.range fun i => F.ls (T i * D)) P ∧ F.tr P ≤ 3 * F.tr D ∧
      ∀ E, Projection E → P*E = 0 → ∀ i, E*T i*D = 0 := by
  obtain ⟨P, h, t⟩ := join_three_sup F (fun i => T i * D)
  refine ⟨P, h, t.trans ?_, ?_⟩
  · calc
      _ ≤ ∑ _i : Fin 3, F.tr D := Finset.sum_le_sum fun i _ =>
        (F.rk_mul_right (T i) D).trans_eq (F.rk_proj hd)
      _ = _ := by simp
  · intro E he k i
    rw [mul_assoc]
    exact kill_of_ls F (h.upper _ ⟨i, rfl⟩) (rev_prod h.proj he k)

theorem join_three_adjoint (F : II1 M) (T : Fin 3 → M) {D : M} (hd : Projection D) :
    ∃ P, ProjSup (Set.range fun i => F.ls (star (T i) * D)) P ∧ F.tr P ≤ 3 * F.tr D ∧
      ∀ E, Projection E → P*E = 0 → ∀ i, D*T i*E = 0 := by
  obtain ⟨P, h, t, avoid⟩ := join_three_mul F (fun i => star (T i)) hd
  refine ⟨P, h, t, fun E he k i => ?_⟩
  simpa only [star_star] using adjoint_zero he hd (avoid E he k i)

/-- 式 (13.1) 的全迹版本，左侧只需 1917 行。 -/
theorem left_aux_budget {r old ext : ℝ} (hr : 0 < r) (ho : old = 152*r)
    (he : ext ≤ 15*r) :
    6*(2*old + ext) + 3*r ≤ 1917*r ∧ 1917*r ≤ 2241*r := by
  constructor <;> linarith only [hr, ho, he]

/-- 右侧在 ext = 69*r 时恰达到 2241 行。 -/
theorem right_aux_budget {r old ext : ℝ} (ho : old = 152*r) (he : ext ≤ 69*r) :
    6*(2*old + ext) + 3*r ≤ 2241*r ∧ 6*(2*(152*r) + 69*r) + 3*r = 2241*r := by
  exact ⟨by linarith only [ho, he], by ring⟩


/-- 冻结时不指定禁区。Q 只需约化 Y，正是 U46 所用的条件。
主组、第三色与核行由 L28、L39、L40 等前置构造提供。
r 为全迹，δ、ε 依次为核行范数门槛、谱窗宽度。 -/
structure FrozenMain (F : II1 M) (a : MomentData 3) (r δ ε : ℝ) where
  R : M
  L : M
  Y : M
  Q : M
  P_main : M
  d₀ : M
  Z : M
  W : Fin 6 → M
  split : Q = R + L
  right : Projection R
  left : Projection L
  sep : R*L = 0
  sa : star Y = Y
  red : Q*Y = Y*Q
  zeroL : comp L Y = 0
  contract : ‖U46.SOp R L Y‖ ≤ 1
  main : Piece P_main Q
  commute : P_main*R = R*P_main
  cover : Piece (F.ls (comp R Y)) P_main
  traceMain : F.tr P_main = 152*r
  third : Piece d₀ P_main
  traceThird : F.tr d₀ = 5*r
  zeroThird : comp d₀ Y = 0
  kernel : Piece Z P_main
  traceZ : F.tr Z = r
  centered : F.tr (comp Z Y) = 0
  exit : (Q-P_main)*Y*Z = 0
  small : ‖comp Z Y‖ < δ
  pos : 0 < r
  window : ∀ i, Piece (W i) R
  disjoint : Pairwise fun i j => W i * W j = 0
  reducing : ∀ i, U46.SOp R L Y * W i = W i * U46.SOp R L Y
  narrow : ∀ i, ‖(U46.SOp R L Y - a.d i ^ 2 • R) * W i‖ ≤ ε
  mass : ∀ i, 2241*r < F.tr (W i)

variable {F : II1 M} {a : MomentData 3} {r δ ε : ℝ}

/-- 等价的半角窗条件可直接接收 L40 的质量预算。 -/
theorem window_mass_iff {x r_h : ℝ} (h : r_h = 2*r) :
    2241*r < x ↔ 2241*r_h < 2*x := by
  rw [h]
  constructor <;> intro k <;> linarith only [k]

namespace FrozenMain
variable (m : FrozenMain F a r δ ε)

theorem half_mass {r_h : ℝ} (h : r_h = 2*r) :
    2*F.tr m.P_main = 152*r_h ∧ 2*F.tr m.d₀ = 5*r_h ∧
    2*F.tr m.Z = r_h ∧ ∀ i, 2241*r_h < 2*F.tr (m.W i) := by
  rw [m.traceMain, m.traceThird, m.traceZ, h]
  exact ⟨by ring, by ring, rfl, fun i => (window_mass_iff rfl).mp (m.mass i)⟩

theorem windows {ext : M} (he : Projection ext)
    (tol : U40.windowError 3 ε ≤ U40.tolEps a)
    (budget : 6*(2*F.tr m.P_main + F.tr ext) + 3*r ≤ 2241*r) :
    U46.Windows F a m.R m.L m.Y m.P_main ext r ε m.W :=
  ⟨m.right, m.left, m.sep, m.sa, by rw [← m.split, m.red], m.zeroL, m.contract,
    m.main.proj, m.cover, he, m.pos, m.window, m.disjoint, m.reducing, m.narrow, tol,
    fun i => budget.trans_lt (m.mass i)⟩

end FrozenMain

/-- 完整保留 U47 的相位见证、分解、迹、边界及外部矩形。 -/
structure AuxSide (s : ScalarModel a) (m : FrozenMain F a r δ ε) where
  ext : M
  e : M
  z : M
  w : M
  d_A : M
  U₁ : M
  U₂ : M
  aux : U47.AuxLemmaOut s F m.R m.L m.Y m.P_main ext m.Z r e z w d_A U₁ U₂

namespace AuxSide
variable {s : ScalarModel a} {m : FrozenMain F a r δ ε} (A : AuxSide s m)

abbrev P_A := U46.P_A s m.R (m.L*m.Y*m.R) A.z
abbrev N_A := U46.N_A s m.R (m.L*m.Y*m.R) A.z
abbrev S_A := U46.S_A s m.R (m.L*m.Y*m.R) A.z
abbrev B := m.P_main + A.P_A
abbrev d := m.d₀ + A.d_A

theorem pieceP : Piece A.P_A m.Q := by rw [m.split]; exact A.aux.rows.piece

theorem orthP : m.d₀*A.P_A = 0 := by
  rw [← m.third.right, mul_assoc, A.aux.oldP, mul_zero]

theorem orthD : m.d₀*A.d_A = 0 := by
  rw [← m.third.right, mul_assoc, A.aux.oldD, mul_zero]

theorem projUnion : Projection (m.d₀ + A.P_A) :=
  merge_proj m.third.proj A.pieceP.proj A.orthP

theorem traceUnion : F.tr (m.d₀ + A.P_A) = 23*r := by
  rw [map_add, m.traceThird, show F.tr A.P_A = 18*r from A.aux.traceP]
  ring

theorem projD : Projection A.d := merge_proj m.third.proj A.aux.projD A.orthD

theorem pieceB : Piece A.B m.Q :=
  ⟨merge_proj m.main.proj A.pieceP.proj A.aux.oldP,
    by rw [B, add_mul, m.main.right, A.pieceP.right],
    by rw [B, mul_add, m.main.left, A.pieceP.left]⟩

theorem pieceD : Piece A.d A.B := by
  obtain ⟨h, k⟩ := sum_pieces m.main.proj A.pieceP.proj A.aux.oldP
  have h₀ := m.third.trans h
  have hA := A.aux.pieceD.trans k
  exact ⟨A.projD, by rw [d, B, add_mul, h₀.right, hA.right],
    by rw [d, B, mul_add, h₀.left, hA.left]⟩

theorem thirdYaux : m.d₀*m.Y*A.d_A = 0 := cut_left m.third A.aux.oldYd
theorem auxYthird : A.d_A*m.Y*m.d₀ = 0 := m.third.restrict A.aux.dYold

theorem zeroD : comp A.d m.Y = 0 := by
  have h₀ := m.zeroThird
  have hA := A.aux.zeroD
  unfold comp at h₀ hA ⊢
  simp only [d, add_mul, mul_add, h₀, hA, A.thirdYaux, A.auxYthird, add_zero]

theorem traceD : F.tr A.d = 11*r := by
  rw [d, map_add, m.traceThird, A.aux.traceD]
  ring

theorem traceB : F.tr A.B = 170*r := by
  rw [B, map_add, m.traceMain, show F.tr A.P_A = 18*r from A.aux.traceP]
  ring

theorem half_mass {r_h : ℝ} (h : r_h = 2*r) :
    2*F.tr A.P_A = 18*r_h ∧ 2*F.tr A.d_A = 6*r_h ∧ 2*F.tr A.N_A = 3*r_h ∧
    2*F.tr A.U₁ = 5*r_h ∧ 2*F.tr A.U₂ = 5*r_h ∧
    2*F.tr A.d = 11*r_h ∧ 2*F.tr A.B = 170*r_h := by
  rw [A.traceD, A.traceB, P_A, N_A, A.aux.traceP, A.aux.traceD, A.aux.traceN,
    A.aux.trace₁, A.aux.trace₂, h]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- L42 的两排用量及 L43 需要的交换性。 -/
theorem row_split :
    m.R*A.P_A = s.R_z m.R (m.L*m.Y*m.R) A.z ∧
    m.L*A.P_A = s.L_z m.R (m.L*m.Y*m.R) A.z := by
  have hR := s.R_piece A.aux.rows.input
  have hL := s.L_piece A.aux.rows.input
  have rl : m.R * s.L_z m.R (m.L*m.Y*m.R) A.z = 0 := by
    rw [← hL.left, ← mul_assoc, m.sep, zero_mul]
  have lr : m.L * s.R_z m.R (m.L*m.Y*m.R) A.z = 0 := by
    rw [← hR.left, ← mul_assoc, rev_prod m.right m.left m.sep, zero_mul]
  unfold P_A U46.P_A U38.Pz
  rw [mul_add, mul_add, hR.left, hL.left, rl, lr, zero_add, add_zero]
  exact ⟨rfl, rfl⟩

theorem row_trace : F.tr (m.R*A.P_A) = 9*r ∧ F.tr (m.L*A.P_A) = 9*r := by
  rw [A.row_split.1, A.row_split.2, ScalarModel.R_z, ScalarModel.L_z,
    (s.upper_frame A.aux.rows.input).tr_frameProj F,
    (s.lower_frame A.aux.rows.input).tr_frameProj F, A.aux.rows.traceSource]
  norm_num
  ring

theorem commute : A.B*m.R = m.R*A.B := by
  have h := congrArg star A.row_split.1
  rw [star_mul, A.pieceP.proj.sa, m.right.sa, (s.R_piece A.aux.rows.input).proj.sa] at h
  rw [B, add_mul, mul_add, m.commute, h, A.row_split.1]

end AuxSide

variable {aₗ aᵣ : MomentData 3} {δₗ εₗ δᵣ εᵣ : ℝ}

/-- 左右同一因子、同一行迹。右禁区依赖实际的整个左辅助组。 -/
structure BothAuxOut (sₗ : ScalarModel aₗ) (sᵣ : ScalarModel aᵣ)
    (l : FrozenMain F aₗ r δₗ εₗ) (b : FrozenMain F aᵣ r δᵣ εᵣ)
    (T : Fin 3 → M) where
  left : AuxSide sₗ l
  right : AuxSide sᵣ b
  leftSup : ProjSup (Set.range fun i => F.ls (star (T i) * b.d₀)) left.ext
  leftBound : F.tr left.ext ≤ 15*r
  leftAvoid : ∀ i, b.d₀*T i*left.P_A = 0
  leftCross : ∀ i, b.d₀*T i*left.d_A = 0
  rightSup : ProjSup (Set.range fun i => F.ls (T i * (l.d₀ + left.P_A))) right.ext
  rightBound : F.tr right.ext ≤ 69*r
  rightAvoid : ∀ i, right.P_A*T i*(l.d₀ + left.P_A) = 0
  rightMain : ∀ i, right.d_A*T i*l.d₀ = 0
  rightAux : ∀ i, right.d_A*T i*left.d_A = 0
  cross : ∀ i, right.d*T i*left.d = 0
  adjoint : ∀ i, left.d*star (T i)*right.d = 0

namespace BothAuxOut
variable {sₗ : ScalarModel aₗ} {sᵣ : ScalarModel aᵣ}
  {l : FrozenMain F aₗ r δₗ εₗ} {b : FrozenMain F aᵣ r δᵣ εᵣ}
  {T : Fin 3 → M} (H : BothAuxOut sₗ sᵣ l b T)

abbrev d := H.left.d
abbrev d' := H.right.d

theorem third_colors :
    H.d = l.d₀ + H.left.d_A ∧ H.d' = b.d₀ + H.right.d_A ∧
    Piece H.d H.left.B ∧ Piece H.d' H.right.B ∧
    F.tr H.d = 11*r ∧ F.tr H.d' = 11*r ∧
    comp H.d l.Y = 0 ∧ comp H.d' b.Y = 0 :=
  ⟨rfl, rfl, H.left.pieceD, H.right.pieceD, H.left.traceD, H.right.traceD,
    H.left.zeroD, H.right.zeroD⟩

theorem half_mass {r_h : ℝ} (h : r_h = 2*r) :
    2*F.tr H.left.ext ≤ 15*r_h ∧ 2*F.tr (l.d₀ + H.left.P_A) = 23*r_h ∧
    2*F.tr H.right.ext ≤ 69*r_h ∧ 2*F.tr H.d = 11*r_h ∧ 2*F.tr H.d' = 11*r_h := by
  rw [h, d, d', H.left.traceUnion, H.left.traceD, H.right.traceD]
  exact ⟨by linarith only [H.leftBound], by ring, by linarith only [H.rightBound],
    by ring, by ring⟩

end BothAuxOut


/-- U47 在冻结数据上的特化。这里只转交 U47 的单侧窗口接口。 -/
private def RowsAt (s : ScalarModel a) (m : FrozenMain F a r δ ε) : Prop :=
  ∀ {ext : M}, U46.Windows F a m.R m.L m.Y m.P_main ext r ε m.W →
    ∃ e z w D U₁ U₂, U47.AuxLemmaOut s F m.R m.L m.Y m.P_main ext m.Z r e z w D U₁ U₂

private theorem land {sₗ : ScalarModel aₗ} {sᵣ : ScalarModel aᵣ}
    (l : FrozenMain F aₗ r δₗ εₗ) (b : FrozenMain F aᵣ r δᵣ εᵣ)
    (T : Fin 3 → M) (h₀ : ∀ i, b.d₀*T i*l.d₀ = 0)
    (tolₗ : U40.windowError 3 εₗ ≤ U40.tolEps aₗ)
    (tolᵣ : U40.windowError 3 εᵣ ≤ U40.tolEps aᵣ)
    (rowsₗ : RowsAt sₗ l) (rowsᵣ : RowsAt sᵣ b) :
    Nonempty (BothAuxOut sₗ sᵣ l b T) := by
  -- 第一次只用已经冻结的右主组第三色。
  obtain ⟨X, supX, tx, avoidX⟩ := join_three_adjoint F T b.third.proj
  have boundX : F.tr X ≤ 15*r := by linarith only [tx, b.traceThird]
  obtain ⟨cost, le⟩ := left_aux_budget l.pos l.traceMain boundX
  obtain ⟨eₗ, zₗ, wₗ, Dₗ, Uₗ, Vₗ, hₗ⟩ :=
    rowsₗ (l.windows supX.proj tolₗ (cost.trans le))
  let A : AuxSide sₗ l := ⟨X, eₗ, zₗ, wₗ, Dₗ, Uₗ, Vₗ, hₗ⟩
  have leftP : ∀ i, b.d₀*T i*A.P_A = 0 := avoidX _ A.pieceP.proj A.aux.extP
  have leftD (i) : b.d₀*T i*A.d_A = 0 := A.aux.pieceD.restrict (leftP i)

  -- 第二次的输入用整个 A.P_A，质量 5+18。选好之后才限制到 d_A。
  obtain ⟨X', supX', tx', avoidX'⟩ := join_three_mul F T A.projUnion
  have boundX' : F.tr X' ≤ 69*r := by linarith only [tx', A.traceUnion]
  have budget := (right_aux_budget b.traceMain boundX').1
  obtain ⟨eᵣ, zᵣ, wᵣ, Dᵣ, Uᵣ, Vᵣ, hᵣ⟩ := rowsᵣ (b.windows supX'.proj tolᵣ budget)
  let C : AuxSide sᵣ b := ⟨X', eᵣ, zᵣ, wᵣ, Dᵣ, Uᵣ, Vᵣ, hᵣ⟩
  have rightP : ∀ i, C.P_A*T i*(l.d₀ + A.P_A) = 0 := avoidX' _ C.pieceP.proj C.aux.extP
  have rightD (i) : C.d_A*T i*(l.d₀ + A.P_A) = 0 := cut_left C.aux.pieceD (rightP i)
  obtain ⟨hmain, haux⟩ := sum_pieces l.third.proj A.pieceP.proj A.orthP
  have rightMain (i) : C.d_A*T i*l.d₀ = 0 := hmain.restrict (rightD i)
  have rightAux (i) : C.d_A*T i*A.d_A = 0 :=
    (A.aux.pieceD.trans haux).restrict (rightD i)
  have cross (i) : C.d*T i*A.d = 0 := by
    simp only [AuxSide.d, add_mul, mul_add, h₀ i, leftD i, rightMain i, rightAux i, add_zero]
  exact ⟨⟨A, C, supX, boundX, leftP, leftD, supX', boundX', rightP, rightMain, rightAux,
    cross, fun i => adjoint_zero C.projD A.projD (cross i)⟩⟩

/-- 任意正权辅助模型。门槛在实际因子、层、行迹、主组和三方向之前确定。
最后一个前提可直接取 L39.ThreeDirections.physical。 -/
theorem result (aₗ aᵣ : MomentData 3) (hpₗ : IsAllPos aₗ.w) (hpᵣ : IsAllPos aᵣ.w)
    (sₗ : ScalarModel aₗ) (sᵣ : ScalarModel aᵣ) :
    ∃ δₗ εₗ δᵣ εᵣ : ℝ, 0 < δₗ ∧ 0 < εₗ ∧ 0 < δᵣ ∧ 0 < εᵣ ∧
      U40.windowError 3 εₗ ≤ U40.tolEps aₗ ∧ U40.windowError 3 εᵣ ≤ U40.tolEps aᵣ ∧
      ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) {r : ℝ}
        (l : FrozenMain F aₗ r δₗ εₗ) (b : FrozenMain F aᵣ r δᵣ εᵣ) (T : Fin 3 → M),
        (∀ i, b.d₀*T i*l.d₀ = 0) → Nonempty (BothAuxOut sₗ sᵣ l b T) := by
  obtain ⟨δₗ, εₗ, hdₗ, heₗ, tolₗ, pickₗ⟩ := U47.aux_row_lemma.{u} aₗ hpₗ sₗ
  obtain ⟨δᵣ, εᵣ, hdᵣ, heᵣ, tolᵣ, pickᵣ⟩ := U47.aux_row_lemma.{u} aᵣ hpᵣ sᵣ
  refine ⟨δₗ, εₗ, δᵣ, εᵣ, hdₗ, heₗ, hdᵣ, heᵣ, tolₗ, tolᵣ, ?_⟩
  intro M _ _ F r l b T h₀
  apply land l b T h₀ tolₗ tolᵣ
  · intro ext win
    exact pickₗ F win l.kernel l.traceZ l.centered (by rw [← l.split]; exact l.exit) l.small
  · intro ext win
    exact pickᵣ F win b.kernel b.traceZ b.centered (by rw [← b.split]; exact b.exit) b.small

/-- 下册 §10.2 的两套独立六节点等权模型。 -/
theorem thresholds_and_land (x y : Fin 6 → ℝ) (ix : Function.Injective x)
    (iy : Function.Injective y) (bx : ∀ i, 0 < x i ∧ x i < 1)
    (by' : ∀ i, 0 < y i ∧ y i < 1) :
    let aₗ := U46.equalMomentData x ix bx
    let aᵣ := U46.equalMomentData y iy by'
    ∃ δₗ εₗ δᵣ εᵣ : ℝ, 0 < δₗ ∧ 0 < εₗ ∧ 0 < δᵣ ∧ 0 < εᵣ ∧
      U40.windowError 3 εₗ ≤ U40.tolEps aₗ ∧ U40.windowError 3 εᵣ ≤ U40.tolEps aᵣ ∧
      ∀ {M : Type u} [CStarAlgebra M] [WStarAlgebra M] (F : II1 M) {r : ℝ}
        (l : FrozenMain F aₗ r δₗ εₗ) (b : FrozenMain F aᵣ r δᵣ εᵣ) (T : Fin 3 → M),
        (∀ i, b.d₀*T i*l.d₀ = 0) →
          Nonempty (BothAuxOut (model aₗ) (model aᵣ) l b T) := by
  obtain ⟨δₗ, εₗ, hdₗ, heₗ, tolₗ, pickₗ⟩ := U47.aux_row_lemma_equal.{u} x ix bx
  obtain ⟨δᵣ, εᵣ, hdᵣ, heᵣ, tolᵣ, pickᵣ⟩ := U47.aux_row_lemma_equal.{u} y iy by'
  refine ⟨δₗ, εₗ, δᵣ, εᵣ, hdₗ, heₗ, hdᵣ, heᵣ, tolₗ, tolᵣ, ?_⟩
  intro M _ _ F r l b T h₀
  apply land l b T h₀ tolₗ tolᵣ
  · intro ext win
    exact pickₗ F win l.kernel l.traceZ l.centered (by rw [← l.split]; exact l.exit) l.small
  · intro ext win
    exact pickᵣ F win b.kernel b.traceZ b.centered (by rw [← b.split]; exact b.exit) b.small

end
end Compression.Work.L41
