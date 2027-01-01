import LowerFive.S2_Tails
import LowerFive.S2_CornerPair

/-! The exterior resolvent expansion in the notation of Chapter 3.
The radius estimate does not require a sign for the imaginary part of z. -/
noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable (F : II1 M) {b H x : M} {z r σ k : ℂ}

theorem exterior_corner (hb : Projection b) (hH : InCorner b H) (hs : star H = H)
    (hz : ‖H‖ < ‖z‖) :
    InCorner b (cornerR F b H z) ∧ cornerR F b H z * (z • b - H) = b ∧
      (z • b - H) * cornerR F b H z = b := by
  have hd (t : ℝ) (ht : |t| ≤ ‖H‖) : ‖z‖ - ‖H‖ ≤ ‖z - (t:ℂ)‖ := by
    apply le_trans _ (norm_sub_norm_le z (t:ℂ))
    exact sub_le_sub_left (by simpa using ht) _
  have v : ValidBorel H (fun t => (t : ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖H‖, fun t ht => by simpa using ht⟩
  have c : ValidBorel H (fun _ => z) := ⟨measurable_const, ‖z‖, fun _ _ => le_rfl⟩
  have vk : ValidBorel H (kernel z) := by
    refine ⟨(measurable_const.sub Complex.measurable_ofReal).inv, (‖z‖-‖H‖)⁻¹, fun t ht => ?_⟩
    rw [kernel,norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le (sub_pos.mpr hz) (hd t ht)
  have vs := validDiff H c v
  have vm : ValidBorel H (fun t => kernel z t * (z - t)) := by
    obtain ⟨K,hK⟩ := vk.2
    obtain ⟨R,hR⟩ := vs.2
    refine ⟨vk.1.mul vs.1,K * R,fun t ht => ?_⟩
    rw [norm_mul]
    exact mul_le_mul (hK t ht) (hR t ht) (norm_nonneg _) ((norm_nonneg _).trans (hK t ht))
  have he := F.borel.agree hs vm (g := fun _ => 1)
    ⟨measurable_const,_,fun _ _ => le_rfl⟩ (fun t ht =>
      inv_mul_cancel₀ (norm_pos_iff.mp ((sub_pos.mpr hz).trans_le (hd t ht))))
  have hsub := fc_sub F hs c v
  unfold II1.fc at hsub
  rw [F.borel.prod hs vk vs,hsub,F.borel.scalar hs,F.borel.coord hs,
    F.borel.scalar hs,one_smul] at he
  change F.fc H (kernel z) * (z • (1:M) - H) = 1 at he
  have ht : b * (z • b - H) = (z • (1:M) - H) * b := by
    rw [mul_sub, sub_mul, mul_smul_comm, hb.sq, hH.1, hH.2, smul_mul_assoc, one_mul]
  have hr := corner_comp hb (F.fc H (kernel z))
  have hl : cornerR F b H z * (z • b - H) = b := by
    rw [cornerR, II1.fcCorner, comp, mul_assoc, ht, ← mul_assoc, mul_assoc b, he, mul_one, hb.sq]
  refine ⟨hr,hl,?_⟩
  have hcomm : cornerR F b H z * H = H * cornerR F b H z := by
    rw [cornerR,II1.fcCorner,comp,mul_assoc,hH.1,← mul_assoc H,← mul_assoc H,hH.2,
      ← F.fc_commute hs (show H*H = H*H from rfl) vk,mul_assoc _ H,hH.2,mul_assoc b,
      F.fc_commute hs (show H*H = H*H from rfl) vk,← mul_assoc,hH.1]
  change InCorner b (cornerR F b H z) at hr
  rw [mul_sub,mul_smul_comm,hr.2,hcomm] at hl
  rw [sub_mul,smul_mul_assoc,hr.1,hl]

theorem exterior_sum (hb : Projection b) (hs : star x = x) (hx : x*x = 1)
    (hz : ‖comp b x‖ < ‖z‖) (hk : RootEq r σ z k) (hn : ‖ratio b x r σ k‖ < 1) :
    HasSum (fun n : ℕ => k • (b * (x + σ • (1:M))) * (ratio b x r σ k)^n * b)
      ((z - shift r σ k) • cornerR F b (comp b x) z - b) := by
  have hr := exterior_corner F hb (corner_comp hb x) (sa_comp hb hs) hz
  have h := congrArg (fun y => cornerR F b (comp b x) z * y) (geometric_inverse hb hx hk hn)
  dsimp only at h
  rw [← mul_assoc, hr.2.1, mul_smul_comm, hr.1.2, mul_add, hb.sq, ← mul_assoc, ← mul_assoc,
    mul_smul_comm, ← mul_assoc, hb.sq] at h
  rw [← h, add_sub_cancel_left]
  exact (((summable_geometric_of_norm_lt_one hn).hasSum.mul_left _).mul_right _)

omit [WStarAlgebra M] in
theorem exterior_factors (x : M) (hx : x*x=1) (hk : RootEq r σ z k)
    (hd : z - shift r σ k ≠ 0) :
    let δ := z - shift r σ k
    let ℓ := x - shift r σ k • (1:M)
    let m := δ⁻¹ * r
    let V := (δ*k) • (x + σ • (1:M))
    V * (1 - m • ℓ) = ℓ ∧ (1 - m • ℓ) * V = ℓ := by
  let δ := z - shift r σ k
  let β := shift r σ k
  let a := x + σ • (1:M)
  let ℓ := x - β • (1:M)
  let m := δ⁻¹ * r
  let V := (δ*k) • a
  have he : δ*k - k*r*(σ-β) = 1 := by
    unfold δ β shift
    unfold RootEq at hk
    linear_combination hk
  have hm : m*(δ*k) = k*r := by
    change δ ≠ 0 at hd
    unfold m
    field_simp
    ring
  have ha : a * ℓ = (σ-β) • a + (1-σ^2) • (1:M) := by
    have hℓ : ℓ = a - (σ+β) • (1:M) := by unfold ℓ a; module
    rw [hℓ,mul_sub,show a*a = _ from centered_square hx σ,mul_smul_comm,mul_one]
    module
  have hc : ℓ * a = a * ℓ := by
    unfold ℓ a
    rw [sub_mul,mul_add,smul_mul_assoc,one_mul,mul_smul_comm,mul_one,mul_sub,add_mul,
      smul_mul_assoc,one_mul,mul_smul_comm,mul_one]
  have hv : V * (1 - m • ℓ) = ℓ := by
    rw [mul_sub,mul_one,mul_smul_comm,show V = (δ*k) • a from rfl,
      smul_mul_assoc,smul_smul,hm,ha,smul_add (k*r),smul_smul (k*r) (σ-β),← sub_sub,← sub_smul,he,one_smul]
    unfold ℓ β shift a
    module
  refine ⟨hv,?_⟩
  change (1 - m • ℓ) * V = ℓ
  nth_rw 2 [← hv]
  rw [sub_mul,one_mul,mul_sub,mul_one,smul_mul_assoc,mul_smul_comm]
  unfold V
  rw [mul_smul_comm,smul_mul_assoc,hc]

/-- The two-point resolvent denominator is a unit, and both factors
of the centered ratio are centered individually. -/
theorem centered_factors (hb : F.tau b = r) (hx : x*x=1) (ht : F.tau x = -σ)
    (hk : RootEq r σ z k) (hd : z - shift r σ k ≠ 0) :
    let δ := z - shift r σ k
    let B := δ⁻¹ • b
    let ℓ := x - shift r σ k • (1:M)
    let m := F.tau B
    let D := B - m • (1:M)
    let V := (δ*k) • (x + σ • (1:M))
    IsUnit (1 - m • ℓ) ∧ V = ℓ * Ring.inverse (1 - m • ℓ) ∧
    F.tau D = 0 ∧ F.tau V = 0 ∧
    1 - B*ℓ = (1 - D*V)*(1 - m • ℓ) ∧ D*V = ratio b x r σ k := by
  let δ := z - shift r σ k
  let B := δ⁻¹ • b
  let ℓ := x - shift r σ k • (1:M)
  let m := F.tau B
  let D := B - m • (1:M)
  let V := (δ*k) • (x + σ • (1:M))
  have hm : m = δ⁻¹ * r := by simp [m,B,hb]
  have hv : V * (1 - m • ℓ) = ℓ ∧ (1 - m • ℓ) * V = ℓ := by
    rw [hm]
    exact exterior_factors x hx hk hd
  have hu : IsUnit (1 - m • ℓ) := by
    refine ⟨⟨_,1+m • V,?_,?_⟩,rfl⟩
    · change (1 - m • ℓ) * (1 + m • V) = 1
      rw [mul_add,mul_one,mul_smul_comm,hv.2,sub_add_cancel]
    · change (1 + m • V) * (1 - m • ℓ) = 1
      rw [add_mul,one_mul,smul_mul_assoc,hv.1,sub_add_cancel]
  refine ⟨hu,?_,?_,?_,factorization B ℓ V m hv.1,?_⟩
  · change V = ℓ * Ring.inverse (1 - m • ℓ)
    exact (show V * (1 - m • ℓ) * Ring.inverse (1 - m • ℓ) = V by
      rw [mul_assoc,Ring.mul_inverse_cancel _ hu,mul_one]).symm.trans
        (congrArg (· * Ring.inverse (1 - m • ℓ)) hv.1)
  · change F.tau D = 0
    simp [D,m,F.one]
  · change F.tau V = 0
    simp [V,ht,F.one]
  · have hh : D = δ⁻¹ • (b - r • (1:M)) := by
      rw [show D = B - m • (1:M) from rfl,hm,smul_sub,smul_smul]
    change D * V = _
    change δ ≠ 0 at hd
    unfold V
    rw [hh,smul_mul_assoc,mul_smul_comm,smul_smul,inv_mul_cancel_left₀ hd,ratio]

/-- The series converges in the ambient C*-norm, to the corner inverse
minus its first term. No restriction to a sector at infinity is needed. -/
theorem exterior_expansion (hb : Projection b) (hs : star x = x) (hx : x*x=1)
    (hr : F.tau b = r) (hr0 : r ≠ 0) (ht : F.tau x = -σ)
    (h : Alternating F b x r σ)
    (hz : max ‖comp b x‖ (radiusBound b x r σ) < ‖z‖) :
    let β := beta F b x z
    let B := (z-β)⁻¹ • b
    let ℓ := x - β • (1:M)
    let m := F.tau B
    let D := B - m • (1:M)
    let V := ℓ * Ring.inverse (1 - m • ℓ)
    let R := cornerR F b (comp b x) z
    z - β ≠ 0 ∧ IsUnit (1 - m • ℓ) ∧ F.tau D = 0 ∧ F.tau V = 0 ∧
    1 - B*ℓ = (1 - D*V)*(1 - m • ℓ) ∧ ‖D*V‖ < 1 ∧
    InCorner b R ∧ R * (z • b - comp b x) = b ∧ (z • b - comp b x) * R = b ∧
    HasSum (fun n : ℕ => B * V * (D * V)^n * B) (R-B) ∧
    ∀ n : ℕ, F.tau (B * V * (D * V)^n * B) = 0 := by
  obtain ⟨he,ha⟩ := max_lt_iff.mp hz
  obtain ⟨k,hk,hn,_⟩ := exists_ratio ha
  have hsum := exterior_sum F hb hs hx he hk hn
  have hzero := ((tauL F).hasSum hsum).unique
    (hasSum_zero (α := ℂ) (β := ℕ) |>.congr_fun (fun n => trace_alternating F hb h k n))
  change F.tau _ = 0 at hzero
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero,hr] at hzero
  have hd : z - shift r σ k ≠ 0 := left_ne_zero_of_mul (hzero.symm ▸ hr0)
  have hβ : beta F b x z = shift r σ k := by
    have hg : cornerG F b (comp b x) z = (z - shift r σ k)⁻¹ := by
      apply mul_left_cancel₀ hd
      rw [cornerG, hr, ← mul_assoc, mul_comm _ r⁻¹, mul_assoc,
        cornerC,hzero, inv_mul_cancel₀ hr0, mul_inv_cancel₀ hd]
    rw [beta,hg,inv_inv,sub_sub_cancel]
  obtain ⟨hu,hv,hD,hV,hf,heq⟩ := centered_factors F hr hx ht hk hd
  obtain ⟨hi,hl,hr'⟩ := exterior_corner F hb (corner_comp hb x) (sa_comp hb hs) he
  dsimp only
  rw [hβ,← hv,heq]
  rw [heq] at hf
  refine ⟨hd,hu,hD,hV,hf,hn,hi,hl,hr',?_,?_⟩
  · have hc := hsum.const_smul (z - shift r σ k)⁻¹
    rw [smul_sub,inv_smul_smul₀ hd] at hc
    apply hc.congr_fun
    intro n
    rw [smul_mul_assoc,mul_smul_comm ((z - shift r σ k)*k),smul_smul,
      inv_mul_cancel_left₀ hd,mul_smul_comm]
  · intro n
    rw [smul_mul_assoc,mul_smul_comm ((z - shift r σ k)*k),smul_smul,
      inv_mul_cancel_left₀ hd,mul_smul_comm,
      map_smul,trace_alternating F hb h k n,smul_zero]

/-- Freeness of the two scalar spans supplies all the words used by the
resolvent argument. The letters are the projection and the reflection. -/
theorem free_reflection_alternating (hb : Projection b) (hs : star x = x)
    {r σ : ℝ} (hr : F.tr b = r) (ht : F.tr x = -σ)
    (hf : FreeInCorner F 1 (projectionSpaces 1 (fun i : Bool => if i then x else b))) :
    Alternating F b x r σ := by
  let Y := fun i : Bool => if i then x + (σ:ℂ) • (1:M) else b - (r:ℂ) • (1:M)
  have hy (i : Bool) : Y i ∈ projectionSpaces 1 (fun i : Bool => if i then x else b) i ∧
      InCorner 1 (Y i) ∧ F.tau (Y i) = 0 := by
    refine ⟨?_,⟨one_mul _,mul_one _⟩,?_⟩
    · cases i
      · exact ⟨-(r:ℂ),1,by simp [Y,sub_eq_add_neg,add_comm]⟩
      · exact ⟨(σ:ℂ),1,by simp [Y,add_comm]⟩
    · cases i <;> simp [Y,F.one,tau_sa F hb.sa,tau_sa F hs,hr,ht]
  exact free_pair_moments F hf Y hy (show false ≠ true by decide)

/-- The density is for the unnormalized corner trace. In the full algebra
the zero spectral projection contains the complementary corner. -/
theorem equal_compression_law (hb : Projection b) (hs : star x = x) (hx : x*x=1)
    {σ : ℝ} (hr : F.tr b = (1-σ)/2) (ht : F.tr x = -σ) (hσ : 0 ≤ σ) (hu : σ < 1)
    (hf : FreeInCorner F 1 (projectionSpaces 1 (fun i : Bool => if i then x else b))) :
    let v := comp b (positiveHalf x)
    (∀ t : ℝ, comp b (F.spectral v {t}) = 0) ∧
    F.spectral v {0} = 1 - b ∧ F.tr (F.spectral v {0}) = 1 - F.tr b ∧
    tailV F v 0 = F.tr b ∧ tailV F v (1-σ^2) = 0 ∧
    ContinuousOn (density σ) (Ioo 0 (1-σ^2)) ∧
    (∀ t ∈ Ioo 0 (1-σ^2), 0 < density σ t) ∧
    ∀ l r : ℝ, 0 < l → l < r → r < 1-σ^2 →
      F.tr (comp b (F.spectral v (Ioc l r))) = ∫ t in Ioc l r, density σ t := by
  let c := positiveHalf x
  have hc := positiveHalf_proj hs hx
  have h := free_reflection_alternating F hb hs hr ht hf
  have he : Alternating F b ((2:ℝ) • c - 1) (↑((1-σ)/2):ℂ) σ := by
    rwa [show c = _ from rfl,positiveHalf_center]
  have ha := projection_compression_atomless F hb hc (by
    rw [positiveHalf_center]
    exact compression_atomless F hb hs hx hr hσ (by linarith) (by linarith) h)
  have h0 := spectral_zero_split F hb (corner_comp hb c) (sa_comp hb hc.sa)
  rw [ha 0,zero_add] at h0
  refine ⟨ha,h0,?_,tailV_zero F hb hc (ha 0),edge_zero F hb hc hr hσ hu he ha,
    density_continuous hσ,fun _ hy => density_positive hσ hu hy,fun _ _ hl hlr hu' =>
      projection_density F hb hc hr hσ hu he hl hlr hu'⟩
  rw [h0,map_sub,F.traceFacts.one]
end Compression.LowerFive.Ch02_03_04
