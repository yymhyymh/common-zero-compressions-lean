import LowerFive.S4_Free

/-! Orthogonality and the geometric series in the trace norm of degree two. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work Filter
open scoped Topology ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} {T : Pullback W}
variable {a b d x y z : M}

structure Centered (T : Pullback W) (d : M) : Prop where
  col : T.Color d
  zero : ν W d = 0

theorem Centered.adj (h : T.Centered d) : T.Centered (star d) := by
  refine ⟨h.col.adj,?_⟩
  rw [ν_zero,F.star_eq,(ν_zero W d).mp h.zero,star_zero]

theorem Color.ctr (h : T.Color d) : T.Centered (ctr W d) := by
  refine ⟨h.sub (T.color_w.smul _),?_⟩
  rw [Pullback.ctr,map_sub,map_smul,νw,smul_eq_mul,mul_one,sub_self]

inductive Run (T : Pullback W) : M → Prop where
  | single : T.Run T.X₀
  | step {d y} : T.Centered d → T.Run y → T.Run (T.X₀ * d * y)

theorem Run.good (hy : T.Run y) : T.Good y := by
  induction hy with
  | single => exact T.good_X
  | step hd _ ih => exact ih.step hd.col hd.zero

theorem Run.corner (hy : T.Run y) : InCorner W.w y := by
  induction hy with
  | single => exact X_corner W _
  | step hd _ ih =>
    refine ⟨?_,by rw [mul_assoc,ih.2]⟩
    rw [← mul_assoc,← mul_assoc,show W.w * T.X₀ = T.X₀ from (X_corner W _).1]

theorem Run.join (hx : T.Run x) (hd : T.Centered d) (hy : T.Run y) :
    T.Run (x*d*y) := by
  induction hx with
  | single => exact .step hd hy
  | step ha _ ih =>
    rw [mul_assoc _ _ d,mul_assoc]
    exact .step ha ih

theorem Run.adj (hy : T.Run y) : T.Run (star y) := by
  have h : star T.X₀ = T.X₀ := X_star W _
  induction hy with
  | single => rw [h]; exact .single
  | step hd _ ih =>
    rw [star_mul,star_mul,h,← mul_assoc]
    exact ih.join hd.adj .single

theorem Run.zero (hy : T.Run y) : ν W y = 0 := by
  simpa only [hy.corner.1] using hy.good.test T.color_w

theorem Run.factor (hx : T.Run x) (hd : T.Color d) (hy : T.Run y) :
    ν W (x*d*y) = ν W d * ν W (x*y) := by
  have h := (hx.join hd.ctr hy).zero
  rw [Pullback.ctr,mul_sub,mul_smul_comm,hx.corner.2,sub_mul,smul_mul_assoc,map_sub,
    map_smul,smul_eq_mul] at h
  exact sub_eq_zero.mp h

def variance (W : CommonPieceWitness F e) := 1 - s W ^ 2

variable (T) in
theorem X_sq' : T.X₀ * T.X₀ =
    (variance W : ℂ) • W.w + ((2*s W : ℝ) : ℂ) • T.X₀ := by
  rw [Complex.coe_smul,Complex.coe_smul]
  exact X_sq W T.l

theorem Run.norm_step (hy : T.Run y) (hd : T.Centered d) :
    ν W (star (T.X₀*d*y)*(T.X₀*d*y)) =
      (variance W : ℂ)*ν W (star d*d)*ν W (star y*y) := by
  have h : star T.X₀ = T.X₀ := X_star W _
  have hz := ((hy.adj.join hd.adj .single).join hd hy).zero
  have eq : star (T.X₀*d*y)*(T.X₀*d*y) =
      star y * (star d * (T.X₀*T.X₀) * d) * y := by
    simp only [star_mul,h,mul_assoc]
  rw [eq,X_sq',mul_add (star d),mul_smul_comm,mul_smul_comm,hd.col.adj.right,
    add_mul,smul_mul_assoc,smul_mul_assoc,mul_add,mul_smul_comm,mul_smul_comm,
    add_mul,smul_mul_assoc,smul_mul_assoc,map_add,map_smul,map_smul,
    hy.adj.factor (hd.col.adj.mul hd.col) hy]
  simp only [mul_assoc] at hz ⊢
  rw [hz,smul_zero,add_zero,smul_eq_mul]

def term (T : Pullback W) (d : M) : ℕ → M
  | 0 => T.X₀
  | n+1 => T.X₀*d*T.term d n

theorem Centered.run (hd : T.Centered d) (n : ℕ) : T.Run (T.term d n) := by
  induction n with
  | zero => exact .single
  | succ n h => exact .step hd h

theorem Centered.moment (hd : T.Centered d) (n : ℕ) :
    ν W (star (T.term d n)*T.term d n) =
    ((variance W:ℂ)*ν W (star d*d))^n * (variance W:ℂ) := by
  induction n with
  | zero =>
    rw [term,show star T.X₀ = T.X₀ from X_star W _,X_sq',map_add,map_smul,map_smul,
      νw,(show T.Run T.X₀ from .single).zero,smul_zero,add_zero,smul_eq_mul,mul_one,
      pow_zero,one_mul]
  | succ n ih =>
    rw [term,(hd.run n).norm_step hd,ih,pow_succ]
    ring

theorem Centered.decay (hd : T.Centered d) {q : ℝ} (hq : 0 ≤ q) (hu : q < 1)
    (eq : (variance W:ℂ)*ν W (star d*d) = q) :
    Tendsto (fun n => F.n2 (T.term d n)) atTop (𝓝 0) := by
  have en (n : ℕ) : F.n2sq (T.term d n) = F.tr W.w * (q^n * variance W) := by
    have h := hd.moment n
    rw [eq,ν,U08.cornerTau_apply,(U08.tau_moments F _).2,inv_mul_eq_iff_eq_mul₀
      (Complex.ofReal_ne_zero.mpr (tw_pos W).ne')] at h
    exact_mod_cast h
  simp only [II1.n2,en]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one hq hu).mul_const (variance W)
  simpa only [zero_mul,mul_zero,Real.sqrt_zero] using (h.const_mul (F.tr W.w)).sqrt

structure Series (T : Pullback W) (d y : M) : Prop where
  center : T.Centered d
  xleft : y = T.X₀ + T.X₀*d*y
  xright : y = T.X₀ + y*d*T.X₀
  limit : Tendsto (fun n => F.n2 (T.term d n)) atTop (𝓝 0)

theorem Series.remainder (hy : T.Series d y) (n : ℕ) :
    y - ∑ j ∈ Finset.range (n+1), T.term d j = T.term d n * d * y := by
  induction n with
  | zero =>
    rw [Finset.sum_range_one,term,sub_eq_iff_eq_add,add_comm]
    exact hy.xleft
  | succ n ih =>
    have shift (j : ℕ) : T.term d (j+1) = T.term d j * d * T.X₀ := by
      induction j with
      | zero => rfl
      | succ j hj =>
        calc
          _ = T.X₀*d*(T.term d j*d*T.X₀) := by rw [← hj,term]
          _ = _ := by rw [term]; simp only [mul_assoc]
    rw [Finset.sum_range_succ _ (n+1),← sub_sub,ih, shift n, sub_eq_iff_eq_add]
    calc
      _ = T.term d n * d * (T.X₀ + T.X₀*d*y) := by rw [← hy.xleft]
      _ = _ := by rw [mul_add]; simp only [mul_assoc,add_comm]

theorem Series.converges (hy : T.Series d y) :
    Tendsto (fun n => F.n2 (y - ∑ j ∈ Finset.range (n+1), T.term d j)) atTop (𝓝 0) := by
  simp only [hy.remainder]
  apply squeeze_zero (fun _ => Real.sqrt_nonneg _)
    (fun n => (U08.n2_mul_right F _ y).trans
      (mul_le_mul_of_nonneg_right (U08.n2_mul_right F _ d) (norm_nonneg _)))
  simpa only [zero_mul] using (hy.limit.mul_const ‖d‖).mul_const ‖y‖

theorem Series.test (hy : T.Series d y) (a : M) (h : ∀ u, T.Run u → ν W (a*u) = 0) :
    ν W (a*y) = 0 := by
  rw [ν_zero]
  have lim := hy.converges.const_mul (F.n2 a)
  rw [mul_zero] at lim
  have hn (n : ℕ) : ‖F.tau (a*y)‖ ≤
      F.n2 a * F.n2 (y - ∑ j ∈ Finset.range (n+1), T.term d j) := by
    have hh := trace_cont F a (y - ∑ j ∈ Finset.range (n+1), T.term d j)
    rw [mul_sub,Finset.mul_sum,map_sub,map_sum,Finset.sum_eq_zero
      (fun i _ => (ν_zero W _).mp (h _ (hy.center.run i))),sub_zero] at hh
    exact hh
  exact norm_le_zero_iff.mp (ge_of_tendsto lim (Eventually.of_forall hn))

theorem Series.first (hy : T.Series d y) (ha : T.Color a) : ν W (a*y) = 0 :=
  hy.test a fun _ h => h.good.test ha

end Pullback
end Compression.LowerFive.Ch12_14
