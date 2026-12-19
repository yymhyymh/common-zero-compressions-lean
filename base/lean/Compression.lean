import Mathlib.Data.Real.Star
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Connected.Clopen

/-! Algebraic core. `tr` is the real part of the normalized trace. -/
namespace Compression
open Finset Set
variable {M : Type*} [Ring M] [StarRing M] [Algebra ℝ M] [StarModule ℝ M]

structure Projection (e : M) : Prop where
  sq : e * e = e
  sa : star e = e

structure TraceFacts (tr : M →ₗ[ℝ] ℝ) : Prop where
  one : tr 1 = 1
  cyclic : ∀ a b, tr (a * b) = tr (b * a)
  nonneg : ∀ {e}, Projection e → 0 ≤ tr e

def comp (e x : M) := e * x * e

omit [Algebra ℝ M] [StarModule ℝ M] in
theorem comp_id {e : M} (he : Projection e) : comp e 1 = e := by
  simpa [comp] using he.sq

omit [StarRing M] [Algebra ℝ M] [StarModule ℝ M] in
theorem comp_add (e a b : M) : comp e (a+b) = comp e a + comp e b := by
  simp [comp, mul_add, add_mul]

omit [StarRing M] [Algebra ℝ M] [StarModule ℝ M] in
theorem comp_sub (e a b : M) : comp e (a-b) = comp e a - comp e b := by
  simp [comp, mul_sub, sub_mul]

omit [StarRing M] [StarModule ℝ M] in
theorem comp_smul (e x : M) (a : ℝ) : comp e (a • x) = a • comp e x := by
  simp [comp, mul_smul_comm, smul_mul_assoc]

/-- Support comparison, proved using only the trace and projection identities. -/
theorem compression_trace_le {tr : M →ₗ[ℝ] ℝ} (T : TraceFacts tr)
    {e q : M} (he : Projection e) (hq : Projection q) {t : ℝ} (ht : t ≠ 0)
    (h : comp e q = t • e) : tr e ≤ tr q := by
  change e*q*e = t • e at h
  let b := q*e*q
  have hb : b*b = t • b := by
    calc
      b*b = q*(e*(q*q)*e)*q := by simp only [b, mul_assoc]
      _ = t • b := by rw [hq.sq,h]; simp only [b,mul_smul_comm,smul_mul_assoc]
  have hq1 : q*b=b := by simp only [b, ← mul_assoc,hq.sq]
  have hq2 : b*q=b := by simp only [b,mul_assoc,hq.sq]
  have hbs : star b=b := by simp [b,star_mul,he.sa,hq.sa,mul_assoc]
  have htrace : tr b = t * tr e := by
    calc
      tr b = tr (q*(q*e)) := T.cyclic (q*e) q
      _ = tr (q*e) := by rw [← mul_assoc,hq.sq]
      _ = tr (q*(e*e)) := by rw [he.sq]
      _ = tr ((e*q)*e) := by rw [← mul_assoc, T.cyclic (q*e) e, mul_assoc]
      _ = t * tr e := by rw [h,map_smul]; rfl
  let p := t⁻¹ • b
  have hps : star p = p := by simp [p,star_smul,hbs]
  have hp : p*p=p := by
    simp only [p, smul_mul_assoc, mul_smul_comm, hb, smul_smul]
    rw [inv_mul_cancel₀ ht, mul_one]
  have hqp : q*p=p := by simp [p,mul_smul_comm,hq1]
  have hpq : p*q=p := by simp [p,smul_mul_assoc,hq2]
  have hd : Projection (q-p) := by
    constructor
    · rw [sub_mul,mul_sub,mul_sub,hq.sq,hqp,hpq,hp,sub_self,sub_zero]
    · simp [hq.sa,hps]
  have hnon := T.nonneg hd
  have htrp : tr p = tr e := by
    simp only [p,map_smul,smul_eq_mul,htrace,← mul_assoc,inv_mul_cancel₀ ht,one_mul]
  rw [map_sub,htrp] at hnon
  linarith

/-- Four equal orthogonal atoms give the three pair-sums. Their
sum is 1 + 2q. Only this last identity is needed for the upper bound. -/
theorem tetrahedron_bound {tr : M →ₗ[ℝ] ℝ} (T : TraceFacts tr) {e q p₁ p₂ p₃ : M}
    (he : Projection e) (hq : Projection q) (htrace : tr q = 1/4)
    (hs : p₁ + p₂ + p₃ = 1 + (2:ℝ) • q)
    (h₁ : comp e p₁ = (1/2:ℝ) • e) (h₂ : comp e p₂ = (1/2:ℝ) • e)
    (h₃ : comp e p₃ = (1/2:ℝ) • e) : tr e ≤ 1/4 := by
  have h := congrArg (comp e) hs
  simp only [comp_add,comp_id he,comp_smul,h₁,h₂,h₃] at h
  have hc : comp e q = (1/4:ℝ) • e := by
    calc
      comp e q = (1/2:ℝ) • ((2:ℝ) • comp e q) := by norm_num [smul_smul]
      _ = (1/4:ℝ) • e := by
        have hh : (2:ℝ) • comp e q = ((1/2:ℝ) • e + (1/2:ℝ) • e + (1/2:ℝ) • e) - e := by
          rw [h]; abel
        rw [hh]; module
  simpa [htrace] using compression_trace_le T he hq (by norm_num : (1/4:ℝ) ≠ 0) hc

theorem blocks_at_least_four {n : ℕ} (w : Fin n → ℝ) (hw : ∑ j, w j = 1)
    (hle : ∀ j, w j ≤ 1/4) : 4 ≤ n := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hle j)
  simp [hw] at h
  exact_mod_cast (by linarith : (4:ℝ) ≤ n)

/-- Connectedness step in the sharp lower bound. Work on the closed interval
itself (or any preconnected parameter space). Only openness at 1/4 is needed. -/
theorem balanced_point {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (a b : X → ℝ) (x y : X) (hxy : a x = b y) (hyx : b x = a y)
    (ha : IsOpen {z | 1/4 < a z}) (hb : IsOpen {z | 1/4 < b z})
    (hs : ∀ z, a z + b z ≤ 1/2) :
    ∃ z, a z ≤ 1/4 ∧ b z ≤ 1/4 := by
  classical
  by_contra! h
  have cov (z : X) : 1/4 < a z ∨ 1/4 < b z := by
    by_cases hz : 1/4 < a z
    · exact Or.inl hz
    · exact Or.inr (h z (le_of_not_gt hz))
  have ends : (∃ z, 1/4 < a z) ∧ ∃ z, 1/4 < b z := by
    rcases cov x with hx | hx
    · exact ⟨⟨x,hx⟩, ⟨y,hxy ▸ hx⟩⟩
    · exact ⟨⟨y,hyx ▸ hx⟩, ⟨x,hx⟩⟩
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := ends
  obtain ⟨z,_,hz,hz'⟩ := isPreconnected_univ _ _ ha hb
    (fun z _ => cov z) ⟨u,Set.mem_univ _,hu⟩ ⟨v,Set.mem_univ _,hv⟩
  change 1/4 < a z at hz
  change 1/4 < b z at hz'
  linarith [hs z]

theorem quarter_from_inertia {a b : ℝ} (ha : a ≤ 1/4) (hb : b ≤ 1/4) :
    1/4 ≤ 1/2 - max a b := by
  linarith [max_le ha hb]

/-- Local, fully explicit arithmetic in §11.5. This does not assert
existence of the analytic or operator-algebraic inputs. -/
theorem tail_slots {h r low : ℝ} (hr : 0 < r) (hm : 33*r/100 ≤ h)
    (ht : low+h ≤ r) : 15*(2*low) ≤ 61*h := by linarith

theorem final_counts : 7*6+7*7-2*15 = (61:ℕ) ∧
    2*(2*(6+7)) = (52:ℕ) := by decide

omit [StarRing M] [Algebra ℝ M] [StarModule ℝ M] in
theorem telescoping_anticommutators (c a b d : M) :
    c*(a*b*d)+(a*b*d)*c =
    (c*a+a*c)*b*d - a*(c*b+b*c)*d + a*b*(c*d+d*c) := by
  simp only [mul_add,add_mul,mul_assoc]; abel

/-- A difference of two half-compressed inputs vanishes on the block.
An encoding of a small projection by two such differences forces a trace bound. -/
theorem four_encoding_bound {tr : M →ₗ[ℝ] ℝ} (T : TraceFacts tr)
    {e q p₁ p₂ p₃ p₄ : M} (he : Projection e) (hq : Projection q)
    {a b t : ℝ} (ht : t ≠ 0)
    (enc : q - t • (1:M) = a • (p₁-p₂) + b • (p₃-p₄))
    (h₁ : comp e p₁ = comp e p₂) (h₂ : comp e p₃ = comp e p₄) :
    tr e ≤ tr q := by
  have h := congrArg (comp e) enc
  simp only [comp_sub, comp_smul, comp_id he, comp_add, h₁, h₂,
    sub_self, smul_zero, add_zero] at h
  exact compression_trace_le T he hq ht (sub_eq_zero.mp h)

#print axioms compression_trace_le
#print axioms four_encoding_bound
#print axioms tetrahedron_bound
#print axioms blocks_at_least_four
#print axioms balanced_point
#print axioms quarter_from_inertia
#print axioms tail_slots
#print axioms telescoping_anticommutators

end Compression
