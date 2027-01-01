import LowerFive.S4_Poisson
import LowerFive.S4_Density

/-! Positive Poisson factors in the corner. -/
noncomputable section
namespace Compression.LowerFive.Ch12_14
open Compression Compression.Book Compression.Library
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {e : ℝ}

set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

open Compression.Work
theorem root_intertwine {A B v : M} (F : II1 M) (ha : Pos A) (hb : Pos B)
    (h : A*A*v = v*(B*B)) : A*v = v*B := by
  let d := A*v-v*B
  have rel : A*d = -(d*B) := by
    unfold d
    rw [mul_sub,sub_mul,← mul_assoc A A,h,mul_assoc v,mul_assoc A,neg_sub]
  obtain ⟨a,ea⟩ := ha
  obtain ⟨b,eb⟩ := hb
  have e₁ : star (a*d)*(a*d) = star d*(A*d) := by rw [ea,star_mul];simp only [mul_assoc]
  have e₂ : F.tr (star (d*star b)*(d*star b)) = F.tr (star d*(d*B)) := by
    rw [eb,star_mul,star_star,mul_assoc b,F.traceFacts.cyclic b]
    simp only [mul_assoc]
  have sum : F.n2sq (a*d) + F.n2sq (d*star b) = 0 := by
    rw [II1.n2sq,II1.n2sq,e₁,e₂,rel,mul_neg,map_neg,neg_add_cancel]
  have ad := (U08.n2sq_eq_zero_iff F _).mp
    (show F.n2sq (a*d) = 0 by linarith [F.n2sq_nonneg (a*d),F.n2sq_nonneg (d*star b)])
  have db := (U08.n2sq_eq_zero_iff F _).mp
    (show F.n2sq (d*star b) = 0 by linarith [F.n2sq_nonneg (a*d),F.n2sq_nonneg (d*star b)])
  suffices d = 0 from sub_eq_zero.mp this
  apply (U08.n2sq_eq_zero_iff F _).mp
  have da : star d*A = 0 := by
    rw [ea,← mul_assoc,← star_mul,ad,star_zero,zero_mul]
  have bd : B*star d = 0 := by
    rw [eb,mul_assoc,show b * star d = 0 by
      simpa only [star_mul,star_star,star_zero] using congrArg star db,mul_zero]
  change F.tr (star d*(A*v-v*B)) = 0
  rw [mul_sub,← mul_assoc,da,zero_mul,map_sub,map_zero,← mul_assoc,F.traceFacts.cyclic _ B,
    ← mul_assoc,bd,zero_mul,map_zero,sub_zero]

open Compression.Work Filter MeasureTheory
open scoped Topology ComplexConjugate
namespace Pullback
open Common
variable {W : CommonPieceWitness F e} (T : Pullback W)
variable {y t : ℝ}

def realFC (f : ℝ → ℝ) := F.fc T.H (fun u => (f u : ℂ))
def part (f : ℝ → ℝ) := T.g*T.realFC f
def Pk (y t : ℝ) := T.part (Poisson.kernel y t)
def rootK (y t : ℝ) := T.part fun u => Real.sqrt (Poisson.kernel y t u)
def K (y t : ℝ) (b : M) := T.rootK y t*b*T.rootK y (-t)

theorem part_mul {f k : ℝ → ℝ} (hf : Continuous f) (hk : Continuous k) :
    T.part f*T.part k = T.part (fun u => f u*k u) := by
  have cg : T.realFC f*T.g = T.g*T.realFC f :=
    F.fc_commute T.selfadj (T.inc.2.trans T.inc.1.symm) (valid_cont _ (Complex.continuous_ofReal.comp hf))
  rw [part,part,part,← mul_assoc, mul_assoc T.g _ T.g,cg,← mul_assoc,T.piece.proj.sq,
    mul_assoc]
  unfold realFC II1.fc
  rw [← F.borel.prod T.selfadj (valid_cont _ (f:=fun t => (f t:ℂ)) (Complex.continuous_ofReal.comp hf))
    (valid_cont _ (f:=fun t => (k t:ℂ)) (Complex.continuous_ofReal.comp hk))]
  simp only [Complex.ofReal_mul,Function.comp_apply]

theorem root_aux (hy : 0 < y) (t : ℝ) :
    Pos (T.rootK y t) ∧ star (T.rootK y t) = T.rootK y t ∧
    T.rootK y t*T.rootK y t = T.Pk y t := by
  let f := fun u => Real.sqrt (Poisson.kernel y t u)
  have hf : Continuous f := (show Continuous (Poisson.kernel y t) from
    continuous_const.div (by fun_prop) (fun _ => by positivity)).sqrt
  have hv := valid_cont T.H (Complex.continuous_ofReal.comp hf)
  have cg : T.realFC f*T.g = T.g*T.realFC f :=
    F.fc_commute T.selfadj (T.inc.2.trans T.inc.1.symm) hv
  have eq : T.rootK y t = T.g*T.realFC f*T.g := by
    rw [mul_assoc,cg,← mul_assoc,T.piece.proj.sq]; rfl
  obtain ⟨a,ha⟩ := F.borel.pos T.selfadj hv (fun u _ => ⟨rfl,Real.sqrt_nonneg _⟩)
  change T.realFC f = star a*a at ha
  have h : T.rootK y t = star (a*T.g)*(a*T.g) := by
    rw [eq,ha,star_mul,T.piece.proj.sa]; simp only [mul_assoc]
  refine ⟨⟨_,h⟩,by rw [h,star_mul,star_star],?_⟩
  change T.part f * T.part f = _
  rw [T.part_mul hf hf,show (fun u => f u*f u) = Poisson.kernel y t by
    funext u; exact Real.mul_self_sqrt (by unfold Poisson.kernel; positivity)]
  rfl

theorem kernel_to_G (hy : 0 < y) (t : ℝ) :
    let G := T.G (atHeight t y)
    T.Pk y t = (y:ℂ) • (star G*G) ∧ T.Pk y t = (y:ℂ) • (G*star G) := by
  let z := atHeight t y
  let f := kern z
  have hz : z.im ≠ 0 := by rw [show z.im = _ from height_im t y]; exact hy.ne'
  have hf := valid_cont T.H (kern_cont hz)
  have he : (fun u => (Poisson.kernel y t u : ℂ)) =
      fun u => (y:ℂ) * (star (f u)*f u) := by
    funext u
    rw [Complex.star_def,Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_mul]
    congr 1
    rw [Complex.sq_norm,show f u = (z-u)⁻¹ from rfl,Complex.normSq_inv,Complex.normSq_apply,
      Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,sub_zero]
    unfold z
    rw [height_im,height_re,Poisson.kernel,div_eq_mul_inv,sq,sq]
  have hsf := valid_cont T.H (kern_cont hz).star
  have kk : ValidBorel T.H (fun u => star (f u)*f u) := valid_mul hsf hf
  let A := F.fc T.H f
  have fc : T.realFC (Poisson.kernel y t) = (y:ℂ) • (star A*A) := by
    unfold realFC A II1.fc
    rw [he,F.borel.prod T.selfadj (valid_cont _ continuous_const) kk,F.borel.scalar T.selfadj,
      smul_mul_assoc,one_mul,F.borel.prod T.selfadj hsf hf,F.borel.adj T.selfadj hf]
  have comm : A*star A = star A*A := by
    unfold A II1.fc
    rw [← F.borel.adj T.selfadj hf,← F.borel.prod T.selfadj hf hsf,← F.borel.prod T.selfadj hsf hf]
    simp only [mul_comm]
  have ag : A*T.g = T.g*A := F.fc_commute T.selfadj (T.inc.2.trans T.inc.1.symm) hf
  have ga : star A*T.g = T.g*star A := by
    simpa only [star_mul,T.piece.proj.sa] using congrArg star ag.symm
  have e : T.G z = T.g*A := by
    change T.g*A*T.g = _
    rw [mul_assoc,ag,← mul_assoc,T.piece.proj.sq]
  change T.Pk y t = (y:ℂ) • (star (T.G z)*T.G z) ∧ T.Pk y t = (y:ℂ) • (T.G z*star (T.G z))
  rw [Pk,part,fc,mul_smul_comm,e,star_mul,T.piece.proj.sa,ga]
  constructor
  · rw [← mul_assoc (T.g*star A),mul_assoc T.g _ T.g,ga,← mul_assoc T.g T.g,T.piece.proj.sq,mul_assoc]
  · rw [← mul_assoc (T.g*A),mul_assoc T.g _ T.g,ag,← mul_assoc T.g T.g,T.piece.proj.sq,mul_assoc,comm]

theorem reflection (t y : ℝ) : atHeight (-t) y = conj (-atHeight t y) := by
  apply Complex.ext <;> simp

theorem Pk_neg (hy : 0 < y) (t : ℝ) :
    let B := T.G (-atHeight t y)
    T.Pk y (-t) = (y:ℂ) • (B*star B) := by
  have h := (T.kernel_to_G hy (-t)).1
  rw [reflection, ← T.G_star (by simp [hy.ne'] : (-atHeight t y).im ≠ 0),star_star] at h
  exact h

theorem Pk_difference (hy : 0 < y) (t : ℝ) :
    ((2:ℂ)*Complex.I) • T.Pk y t = T.G (atHeight t (-y)) - T.G (atHeight t y) := by
  let z := atHeight t y
  have h : z.im ≠ 0 := by rw [show z.im = y from height_im _ _];exact hy.ne'
  have e : atHeight t (-y) = conj z := by
    unfold z
    apply Complex.ext <;> simp
  have a : z-conj z = 2*Complex.I*y := by
    unfold z
    apply Complex.ext <;> simp; ring
  change _ = T.G (atHeight t (-y)) - T.G z
  rw [e,T.G_diff h (by simpa using h),a, mul_smul (2*Complex.I) (y:ℂ),← T.G_star h]
  exact congrArg ((2*Complex.I) • ·) (T.kernel_to_G hy t).1

theorem v_resolvent {z : ℂ} (hz : z.im ≠ 0) : T.v*T.G (-z) = -(T.G z*T.v) := by
  have e : T.pencil z*T.v = -(T.v*T.pencil (-z)) := by
    rw [pencil,pencil,sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,T.v_corner.1,T.v_corner.2,
      T.v_anti,neg_mul,neg_smul]
    abel
  have h := congrArg (fun x => T.G z*x*T.G (-z)) e
  dsimp only at h
  rwa [← mul_assoc,(T.G_inv hz).2,T.v_corner.1,mul_neg,neg_mul,mul_assoc (T.G z) _ (T.G _),
    mul_assoc T.v,(T.G_inv (by simpa using hz : (-z).im ≠ 0)).1,T.v_corner.2] at h

theorem v_kernel (hy : 0 < y) (t : ℝ) :
    T.Pk y t*T.v = T.v*T.Pk y (-t) := by
  let z := atHeight t y
  have h : z.im ≠ 0 := by rw [show z.im = y from height_im _ _];exact hy.ne'
  have eq : T.v*star (T.G (-z)) = -(star (T.G z)*T.v) := by
    rw [T.G_star h,T.G_star (by simpa using h : (-z).im ≠ 0),map_neg]
    exact T.v_resolvent (by simpa using h)
  have l : T.Pk y t = (y:ℂ) • (T.G z*star (T.G z)) := (T.kernel_to_G hy t).2
  have r : T.Pk y (-t) = (y:ℂ) • (T.G (-z)*star (T.G (-z))) := T.Pk_neg hy t
  rw [l,r,smul_mul_assoc,mul_smul_comm,← mul_assoc T.v,T.v_resolvent h,neg_mul,
    mul_assoc (T.G z) T.v,eq,mul_neg,neg_neg,mul_assoc]

theorem v_root (hy : 0 < y) (t : ℝ) :
    T.rootK y t*T.v = T.v*T.rootK y (-t) := by
  apply root_intertwine F (T.root_aux hy t).1 (T.root_aux hy (-t)).1
  rw [(T.root_aux hy t).2.2,(T.root_aux hy (-t)).2.2,T.v_kernel hy t]

theorem K_v (hy : 0 < y) (t : ℝ) : T.K y t T.v = T.Pk y t*T.v := by
  rw [K,mul_assoc,← T.v_root hy t,← mul_assoc,(T.root_aux hy t).2.2]

theorem K_inner (hy : 0 < y) (t : ℝ) (b u : M) :
    F.tau (star (T.K y t b)*T.K y t u) = F.tau (star b*(T.Pk y t*u*T.Pk y (-t))) := by
  have l := T.root_aux hy t
  have r := T.root_aux hy (-t)
  rw [K,K,star_mul,star_mul,l.2.1,r.2.1,mul_assoc (T.rootK y (-t)),F.cyclic (T.rootK y (-t)),
    ← l.2.2,← r.2.2]
  simp only [mul_assoc]

theorem K_norm (hy : 0 < y) (t : ℝ) (b : M) :
    F.n2sq (T.K y t b) = y^2 * F.n2sq (T.G (atHeight t y)*b*T.G (-atHeight t y)) := by
  apply Complex.ofReal_injective
  rw [← (U08.tau_moments F _).2,T.K_inner hy,F.cyclic,Complex.ofReal_mul,Complex.ofReal_pow,
    ← mass_product,(T.kernel_to_G hy t).1,T.Pk_neg hy t,smul_mul_assoc,smul_mul_assoc,
    mul_smul_comm,smul_mul_assoc,smul_mul_assoc,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    sq,mul_assoc (y:ℂ)]

theorem K_v_inner (hy : 0 < y) (t : ℝ) (b : M) :
    F.tau (star (T.K y t b)*T.K y t T.v) =
      F.tau (star b*(T.realFC (fun u => (Poisson.kernel y t u)^2)*T.v)) := by
  have c : Continuous (Poisson.kernel y t) :=
    continuous_const.div (by fun_prop) (fun _ => by positivity)
  let f := fun u => (Poisson.kernel y t u)^2
  have v : ValidBorel T.H (fun u => (f u:ℂ)) :=
    valid_cont _ (Complex.continuous_ofReal.comp (c.pow 2))
  have comm : T.realFC f*T.g = T.g*T.realFC f :=
    F.fc_commute T.selfadj (T.inc.2.trans T.inc.1.symm) v
  rw [T.K_inner hy,mul_assoc (T.Pk y t),← T.v_kernel hy t,← mul_assoc (T.Pk y t),Pk,
    T.part_mul c c, show (fun u => Poisson.kernel y t u * Poisson.kernel y t u) = f by
      funext u; exact (sq _).symm,part,← comm,mul_assoc (T.realFC f),T.v_corner.1]

end Pullback
end Compression.LowerFive.Ch12_14
