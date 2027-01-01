import LowerFive.S3_SignedAverage
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical Topology
open MeasureTheory Filter MulOpposite

/-- A bounded inverse on a positive spectral cut, missing less than η
of the positive support. The inverse commutes with every intertwiner. -/
theorem inverse_cut (F : II1 M) {z : M} (sz : star z=z) {η : ℝ} (hη : 0<η) :
    ∃ (ε : ℝ) (b : M), 0<ε ∧ b*z=F.spectral z (Set.Ici ε) ∧
      F.tr (F.spectral z (Set.Ioi 0)) - F.tr (F.spectral z (Set.Ici ε)) < η ∧
      ∀ y, z*y=y*z → b*y=y*b := by
  let C : ℕ → Set ℝ := fun n => Set.Ici (1 / ((n:ℝ)+1))
  have mono : Monotone C := by
    intro m n h
    exact Set.Ici_subset_Ici.mpr (one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right h 1))
  have total : (⋃ n, C n) = Set.Ioi 0 := by
    ext t
    rw [Set.mem_iUnion]
    constructor
    · rintro ⟨n,hn⟩
      exact lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)) hn
    · intro ht
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (Set.mem_Ioi.mp ht)
      exact ⟨n,hn.le⟩
  letI := F.borel.prob sz
  have lim : Tendsto (fun n => F.tr (F.spectral z (C n))) atTop
      (𝓝 (F.tr (F.spectral z (Set.Ioi 0)))) := by
    have ht := tendsto_measure_iUnion_atTop (μ := F.borel.μ z) mono
    rw [total] at ht
    simp only [C,F.spectral_mass sz measurableSet_Ici,F.spectral_mass sz measurableSet_Ioi]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht
  obtain ⟨n,hn⟩ := (lim.eventually (lt_mem_nhds (sub_lt_self _ hη))).exists
  let f : ℝ → ℂ := fun t => if t ∈ C n then (t:ℂ)⁻¹ else 0
  have hv : ValidBorel z f := by
    refine ⟨Measurable.ite measurableSet_Ici Complex.measurable_ofReal.inv measurable_const,
      (n:ℝ)+1, fun t _ => ?_⟩
    dsimp [f]
    split
    · rename_i ht
      have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)) ht
      rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      simpa only [one_div,inv_inv] using one_div_le_one_div_of_le
        (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)) (show 1 / ((n:ℝ)+1) ≤ t from ht)
    · rw [norm_zero]; positivity
  have hc : ValidBorel z (fun t => (t:ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖z‖, fun t ht => by simpa using ht⟩
  have eq : (fun t => f t * (t:ℂ)) = chi (C n) := by
    funext t
    by_cases h : t ∈ C n
    · have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < 1 / ((n:ℝ)+1)) h
      simp [f,chi,h,hp.ne']
    · simp [f,chi,h]
  have a := F.borel.prod sz hv hc
  rw [eq,F.borel.coord sz] at a
  exact ⟨1/((n:ℝ)+1),F.fc z f,by positivity,a.symm,sub_lt_comm.mp hn,fun y h => F.fc_commute sz h hv⟩

variable (T : TensorOpData F)
def gap (x : M) := T.R (op (x*x))-T.L (x*x)
def lap (S : Finset M) := ∑ x ∈ S,gap T x * gap T x

theorem lap_sa {S : Finset M} (sa : ∀ x ∈ S,star x=x) : star (lap T S)=lap T S := by
  rw [lap,star_sum]
  apply Finset.sum_congr rfl
  intro x hx
  have l : star (T.L (x*x))=T.L (x*x) := by rw [← map_star,star_mul,sa x hx]
  have r : star (T.R (op (x*x)))=T.R (op (x*x)) := by rw [← map_star,← op_star,star_mul,sa x hx]
  rw [star_mul,gap,star_sub,l,r]

theorem gap_comm {x y : M} (c : x*y=y*x ∨ x*y= -(y*x)) :
    gap T x*T.L y=T.L y*gap T x ∧ gap T x*T.R (op y)=T.R (op y)*gap T x := by
  have h := right_square c
  constructor
  · rw [gap,sub_mul,mul_sub,T.comm,← map_mul,← map_mul,h]
  · rw [gap,sub_mul,mul_sub,T.comm,← map_mul,← map_mul,← op_mul,← op_mul,h]

theorem lap_comm {S : Finset M} {a : T.A} (h : ∀ x ∈ S, gap T x*a=a*gap T x) :
    lap T S*a=a*lap T S := by
  rw [lap,Finset.sum_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun x hx => by rw [mul_assoc,h x hx,← mul_assoc,h x hx,mul_assoc]


variable {T}
variable {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)

theorem inner_comm {a : T.A} {x : M} (l : a*T.L x=T.L x*a)
    (r : a*T.R (op x)=T.R (op x)*a) (v : B.MN) :
    innerJet B (B.ι a*v) x = B.ι a * innerJet B v x := by
  rw [innerJet,innerJet,mul_sub,L,Rop,← mul_assoc,← mul_assoc (B.ι (T.L _)),← map_mul,← map_mul,
    ← l,← r,map_mul,map_mul,mul_assoc,mul_assoc]

def offRules (S : Finset M) := S.biUnion fun x => S.biUnion fun y =>
  ({Rule.product (x*x) y,Rule.product y (x*x)} : Finset (Rule M))

theorem gap_equation {d : M → B.MN} {S : Finset M}
    (rel : ∀ x ∈ S, ∀ y ∈ S,x*y=y*x ∨ x*y= -(y*x))
    (ck : Checks B d (offRules S)) {x y} (hx : x ∈ S) (hy : y ∈ S) :
    innerJet B (d (x*x)) y=B.ι (gap T x)*d y := by
  have h := ck (.product (x*x) y) (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr
    ⟨y,hy,by simp⟩⟩)
  have k := ck (.product y (x*x)) (Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_biUnion.mpr
    ⟨y,hy,by simp⟩⟩)
  rw [tests,right_square (rel x hx y hy),k] at h
  rw [innerJet,gap,map_sub,sub_mul]
  change _=Rop B (x*x)*d y-L B (x*x)*d y
  linear_combination (norm := abel) -h

def squarePotential (S : Finset M) (b : T.A) (d : M → B.MN) :=
  B.ι b * ∑ x ∈ S, B.ι (gap T x)*d (x*x)

/-- Exact elimination on the truncated spectral complement. -/
theorem off_inner {d : M → B.MN} {S : Finset M}
    (rel : ∀ x ∈ S, ∀ y ∈ S,x*y=y*x ∨ x*y= -(y*x))
    (ck : Checks B d (offRules S)) {b p : T.A} (hb : b*lap T S=p)
    (cb : ∀ a, lap T S*a=a*lap T S → b*a=a*b) {y} (hy : y ∈ S) :
    innerJet B (squarePotential B S b d) y=B.ι p*d y := by
  have g (x) (hx : x ∈ S) := gap_comm T (rel x hx y hy)
  have l := lap_comm T (fun x hx => (g x hx).1)
  have r := lap_comm T (fun x hx => (g x hx).2)
  rw [squarePotential,inner_comm B (cb _ l) (cb _ r),← hb,map_mul,mul_assoc]
  congr 1
  rw [innerJet,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib,lap,map_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x hx
  rw [← innerJet,inner_comm B (g x hx).1 (g x hx).2,gap_equation B rel ck hx hy,map_mul,mul_assoc]

/-- A finite table, chosen before the matrix amplification. Use the inverse
of the sum of square differences on the high spectrum. On the remaining
projection use the joint cells and the finite signed average. -/
theorem finite_inner (T : TensorOpData F) (S : Finset M)
    (sa : ∀ x ∈ S, star x=x)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : Finset (Rule M), ∀ {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)
      (d : M → B.MN), Pinned B d → Checks B d s →
      ∃ v, pin B*v=v ∧ Pay B δ (fun u => ∀ x ∈ S, adjust B d v x * u=0) := by
  obtain ⟨ε,b,_,hb,_,cb⟩ := inverse_cut T.FA (lap_sa T sa) hδ
  let p := T.FA.spectral (lap T S) (Set.Ici ε)
  obtain ⟨s,hs⟩ := joint_inner T S sa rel hδ
  refine ⟨s ∪ offRules S,fun {_ _} B d pd check => ?_⟩
  obtain ⟨v,pv,hv⟩ := hs B d pd (fun r hr => check r (Finset.mem_union_left _ hr))
  have ck : Checks B d (offRules S) := fun r hr => check r (Finset.mem_union_right _ hr)
  let w := squarePotential B S b d
  have comm (a) : pin B*B.ι a=B.ι a*pin B := B.comm_e _ _ _
  have pw : pin B*w=w := by
    unfold w squarePotential
    rw [← mul_assoc,comm,mul_assoc,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [← mul_assoc,comm,mul_assoc,pd]
  refine ⟨w+B.ι (1-p)*v,by rw [mul_add,pw,← mul_assoc,comm,mul_assoc,pv],?_⟩
  apply hv.mono le_rfl
  intro y hy x hx
  have g (z) (hz : z ∈ S) := gap_comm T (rel z hz x hx)
  have cp (a) (ha : lap T S*a=a*lap T S) : (1-p)*a=a*(1-p) := by
    have hp : p*a=a*p := T.FA.fc_commute (lap_sa T sa) ha (chi_ok _ measurableSet_Ici)
    rw [sub_mul,mul_sub,one_mul,mul_one,hp]
  have eq := inner_comm B (x:=x) (cp _ (lap_comm T fun z hz => (g z hz).1))
    (cp _ (lap_comm T fun z hz => (g z hz).2)) v
  have hw : innerJet B w x=B.ι p*d x := off_inner B rel ck hb cb hx
  have h : adjust B d (w+B.ι (1-p)*v) x=B.ι (1-p)*adjust B d v x := by
    rw [← adjust_add,adjust,adjust,hw,eq,adjust,mul_sub,map_sub,map_one,sub_mul,one_mul,sub_mul,one_mul]
  rw [h,mul_assoc,hy x hx,mul_zero]

