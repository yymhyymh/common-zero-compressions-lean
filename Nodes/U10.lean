import Approved
import Nodes.U07

/-! U10 前两个对称元的公共翻转（上册第 20、21 页）。
在原代数内取交换子的符号和核上的两对部分等距。所有迹均为全迹。
-/
open Compression Compression.Book Compression.Library
namespace Compression.Work.U10
noncomputable section
set_option autoImplicit false

variable {M : Type*} [CStarAlgebra M] {A B K J e h p q x y : M}

def K₀ (A B : M) := Complex.I • (A * B - B * A)

def sgn (t : ℝ) : ℂ := chi (Set.Ioi 0) t - chi (Set.Iio 0) t

private theorem validChi (x : M) {S : Set ℝ} (hs : MeasurableSet S) :
    ValidBorel x (chi S) := by
  classical
  refine ⟨Measurable.ite hs measurable_const measurable_const, 1, fun t _ => ?_⟩
  unfold chi
  split <;> simp

private theorem validSign (x : M) : ValidBorel x sgn := by
  refine ⟨(validChi x measurableSet_Ioi).1.sub (validChi x measurableSet_Iio).1,
    1, fun t _ => ?_⟩
  rcases lt_trichotomy t 0 with ht | ht | ht
  · simp [sgn, chi, ht, not_lt.mpr ht.le]
  · simp [sgn, chi, ht]
  · simp [sgn, chi, ht, not_lt.mpr ht.le]

private theorem conj_neg (hx : x*x = 1) (ha : J*x = -x*J) : x*J*x = -J := by
  rw [mul_assoc, ha, ← mul_assoc, mul_neg, hx, neg_mul, one_mul]

private theorem complement (hp : Projection p) : Projection (1-p) :=
  ((show Piece p 1 from ⟨hp,mul_one _,one_mul _⟩).compl ⟨one_mul _,star_one _⟩).proj

section Support
variable [WStarAlgebra M] (F : II1 M)

def supportProj (F : II1 M) (K : M) := F.spectral K {t | t ≠ 0}

private theorem sign_spec (hk : star K = K) :
    Projection (supportProj F K) ∧
    F.fc K sgn = F.spectral K (Set.Ioi 0) - F.spectral K (Set.Iio 0) ∧
    star (F.fc K sgn) = F.fc K sgn ∧ F.fc K sgn * F.fc K sgn = supportProj F K ∧
    F.fc K sgn * supportProj F K = F.fc K sgn ∧ K * supportProj F K = K := by
  have hs : MeasurableSet {t : ℝ | t ≠ 0} := (measurableSet_singleton (0:ℝ)).compl
  have hp : MeasurableSet (Set.Ioi (0:ℝ)) := measurableSet_Ioi
  have hm : MeasurableSet (Set.Iio (0:ℝ)) := measurableSet_Iio
  have hv := validSign K
  have he := validChi K hs
  have hc : ValidBorel K (fun t => (t:ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖K‖, fun t ht => by simpa using ht⟩
  have diff : F.fc K sgn = F.spectral K (Set.Ioi 0) - F.spectral K (Set.Iio 0) := by
    apply eq_sub_of_add_eq
    unfold II1.spectral II1.fc
    rw [← F.borel.sum hk hv (validChi K hm)]
    simp only [sgn, sub_add_cancel]
  refine ⟨F.spectral_proj hk hs, diff, ?_, ?_, ?_, ?_⟩
  · rw [diff, star_sub, (F.spectral_proj hk hp).sa, (F.spectral_proj hk hm).sa]
  · have eq : (fun t => sgn t * sgn t) = chi {t | t ≠ 0} := by
      funext t
      rcases lt_trichotomy t 0 with ht | ht | ht
      · simp [sgn, chi, ht, ht.ne, not_lt.mpr ht.le]
      · simp [sgn, chi, ht]
      · simp [sgn, chi, ht, ht.ne', not_lt.mpr ht.le]
    exact (F.borel.prod hk hv hv).symm.trans (congrArg (F.fc K) eq)
  · have eq : (fun t => sgn t * chi {t | t ≠ 0} t) = sgn := by
      funext t
      by_cases ht : t = 0 <;> simp [chi, sgn, ht]
    exact (F.borel.prod hk hv he).symm.trans (congrArg (F.fc K) eq)
  · have eq : (fun t : ℝ => (t:ℂ) * chi {t | t ≠ 0} t) = fun t : ℝ => (t:ℂ) := by
      funext t
      by_cases ht : t = 0 <;> simp [chi, ht]
    have a := F.borel.prod hk hc he
    rw [eq, F.borel.coord hk] at a
    exact a.symm

local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-- S01 只给出同一函数的交织律。先用正平方根唯一性识别 K sgn(K)。 -/
private theorem abs_sign (hk : star K = K) :
    CFC.sqrt (K*K) = K * F.fc K sgn := by
  have hc : ValidBorel K (fun t => (t:ℂ)) :=
    ⟨Complex.measurable_ofReal, ‖K‖, fun t ht => by simpa using ht⟩
  have hv : ValidBorel K (fun t => (t:ℂ) * sgn t) := by
    refine ⟨hc.1.mul (validSign K).1, ‖K‖, fun t ht => ?_⟩
    rcases lt_trichotomy t 0 with h | h | h
    · simpa [sgn, chi, h, not_lt.mpr h.le] using ht
    · simp [sgn, chi, h]
    · simpa [sgn, chi, h, not_lt.mpr h.le] using ht
  have pos := F.borel.pos hk hv (by
    intro t _
    rcases lt_trichotomy t 0 with h | h | h
    · simp [sgn, chi, h, not_lt.mpr h.le, h.le]
    · simp [sgn, chi, h]
    · simp [sgn, chi, h, not_lt.mpr h.le, h.le])
  rw [F.borel.prod hk hc (validSign K), F.borel.coord hk] at pos
  obtain ⟨_,_,_,hsq,_,hf⟩ := sign_spec F hk
  apply CFC.sqrt_unique
  · rw [mul_assoc, ← mul_assoc (F.fc K sgn), F.fc_commute hk rfl (validSign K),
      mul_assoc K (F.fc K sgn), hsq, hf]
  · obtain ⟨z,hz⟩ := pos
    unfold II1.fc
    rw [hz]
    exact star_mul_self_nonneg z

private theorem sign_kill (hk : star K = K) (hz : K*x = 0) : F.fc K sgn * x = 0 := by
  have hh : F.fc K sgn * x = x * F.fc 0 sgn :=
    F.borel.intertwine hk (star_zero M) (hz.trans (mul_zero _).symm) (validSign K) (validSign 0)
  rw [hh, F.fc_zero (validSign K).1]
  simp [sgn, chi]

/-- 在核上两个符号都为零，因此乘 K 后得到的等式可以提升到整个代数。 -/
theorem sign_neg (hk : star K = K) : F.fc (-K) sgn = -F.fc K sgn := by
  have hn : star (-K) = -K := by rw [star_neg,hk]
  have h1 := abs_sign F hn
  rw [neg_mul_neg, abs_sign F hk, neg_mul] at h1
  have hz : K * (F.fc (-K) sgn + F.fc K sgn) = 0 := by
    rw [mul_add, h1, add_neg_cancel]
  apply eq_neg_of_add_eq_zero_left
  apply (CStarRing.star_mul_self_eq_zero_iff _).mp
  rw [star_add, (sign_spec F hn).2.2.1, (sign_spec F hk).2.2.1, add_mul,
    sign_kill F hn (by rw [neg_mul, hz, neg_zero]), sign_kill F hk hz, add_zero]


/-- 一项对称元与符号、支撑和核的关系。 -/
structure Reduces (F : II1 M) (x K e J h : M) : Prop where
  conjK : x*K*x = -K
  anti : J*x = -x*J
  conjJ : x*J*x = -J
  comm : x*e = e*x
  trace : F.tr (x*e) = 0
  commKer : x*h = h*x
  traceKer : F.tr (x*h) = 0

private theorem reduces_of_anti (hk : star K = K) (hx : x*x = 1) (ht : F.tr x = 0)
    (ha : K*x = -x*K) :
    Reduces F x K (supportProj F K) (F.fc K sgn) (1-supportProj F K) := by
  have hn : star (-K) = -K := by rw [star_neg,hk]
  have anti : F.fc K sgn * x = -x * F.fc K sgn := by
    have hi : F.fc K sgn * x = x * F.fc (-K) sgn :=
      F.borel.intertwine hk hn (by rw [ha,neg_mul,mul_neg]) (validSign K) (validSign (-K))
    rw [hi,sign_neg F hk,mul_neg,neg_mul]
  have sq := (sign_spec F hk).2.2.2.1
  have comm : x*supportProj F K = supportProj F K*x := by
    rw [← sq, mul_assoc (F.fc K sgn), anti, neg_mul, mul_neg, ← mul_assoc (F.fc K sgn),
      anti, neg_mul, neg_mul, neg_neg, mul_assoc]
  have tr : F.tr (x*supportProj F K) = 0 := by
    have cy := F.traceFacts.cyclic (x*F.fc K sgn) (F.fc K sgn)
    rw [mul_assoc, sq, ← mul_assoc (F.fc K sgn), anti, neg_mul, neg_mul,
      mul_assoc, sq, map_neg] at cy
    linarith only [cy]
  exact ⟨conj_neg hx ha, anti, conj_neg hx anti, comm, tr,
    by rw [mul_sub, sub_mul, mul_one, one_mul, comm],
    by rw [mul_sub, mul_one, map_sub, ht, tr, sub_self]⟩

structure SymPair (F : II1 M) (A B : M) : Prop where
  saA : star A = A
  sqA : A*A = 1
  trA : F.tr A = 0
  saB : star B = B
  sqB : B*B = 1
  trB : F.tr B = 0

structure SupportFlip (F : II1 M) (A B K e J h : M) : Prop where
  saK : star K = K
  proj : Projection e
  diff : J = F.spectral K (Set.Ioi 0) - F.spectral K (Set.Iio 0)
  sa : star J = J
  sq : J*J = e
  corner : InCorner e J
  first : Reduces F A K e J h
  second : Reduces F B K e J h
  kerProj : Projection h
  kill : K*h = 0
  comm : A*B*h = B*A*h
  restricted : (A*h)*(B*h) = (B*h)*(A*h)

/-- 交换子在非零谱部分的符号翻转及其余下的交换核。 -/
theorem supportFlip (H : SymPair F A B) :
    let K := K₀ A B
    let e := supportProj F K
    SupportFlip F A B K e (F.fc K sgn) (1-e) := by
  let K := K₀ A B
  let e := supportProj F K
  have hk : star K = K := by
    unfold K K₀
    rw [star_smul, Complex.star_def, Complex.conj_I, star_sub, star_mul, star_mul,
      H.saA, H.saB, neg_smul, ← smul_neg, neg_sub]
  have ka : K*A = -A*K := by
    unfold K K₀
    rw [smul_mul_assoc, mul_smul_comm, neg_mul, sub_mul, mul_sub, mul_assoc B,
      ← mul_assoc A A, H.sqA, mul_one, one_mul, neg_sub, mul_assoc]
  have kb : K*B = -B*K := by
    unfold K K₀
    rw [smul_mul_assoc, mul_smul_comm, neg_mul, sub_mul, mul_sub, mul_assoc A,
      ← mul_assoc B B, H.sqB, mul_one, one_mul, neg_sub, mul_assoc]
  obtain ⟨he,hd,hs,hsq,hj,hke⟩ := sign_spec F hk
  have ra := reduces_of_anti F hk H.sqA H.trA ka
  have rb := reduces_of_anti F hk H.sqB H.trB kb
  have hh : Projection (1-e) := complement he
  have hz : K*(1-e) = 0 := by rw [mul_sub,mul_one,show K*e = K from hke,sub_self]
  have hc : A*B*(1-e) = B*A*(1-e) := by
    change (Complex.I • (A*B - B*A)) * (1-e) = 0 at hz
    rw [smul_mul_assoc, sub_mul] at hz
    exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left Complex.I_ne_zero)
  refine ⟨hk,he,hd,hs,hsq,⟨?_,hj⟩,ra,rb,hh,hz,hc,?_⟩
  · simpa only [star_mul, he.sa, hs] using congrArg star hj
  · change A*(1-e)*(B*(1-e)) = B*(1-e)*(A*(1-e))
    have ca : A*(1-e) = (1-e)*A := ra.commKer
    have cb : B*(1-e) = (1-e)*B := rb.commKer
    rw [← mul_assoc, mul_assoc A (1-e), ← cb, ← mul_assoc, mul_assoc _ (1-e),
      hh.sq, hc, ← mul_assoc (B*(1-e)), mul_assoc B (1-e), ← ca, ← mul_assoc,
      mul_assoc _ (1-e), hh.sq]
end Support


/-! ### 核上的四个联合符号投影 -/

def half (x : M) : M := (1/2 : ℝ) • (1+x)

private theorem halves (x : M) : half x + half (-x) = 1 := by
  rw [half, half, ← smul_add, show (1+x) + (1 + -x) = (1:M)+1 by abel,
    smul_add, ← add_smul, add_halves, one_smul]

private theorem half_fix (hx : x*x = 1) : x * half x = half x := by
  rw [half, mul_smul_comm, mul_add, mul_one, hx, add_comm]

private theorem half_proj (hs : star x = x) (hx : x*x = 1) : Projection (half x) := by
  constructor
  · conv_lhs => lhs; unfold half
    rw [smul_mul_assoc, add_mul, one_mul, half_fix hx, smul_add, ← add_smul,
      add_halves, one_smul]
  · rw [half, star_smul, star_trivial, star_add, star_one, hs]

private theorem cut (hh : Projection h) (hs : star x = x) (hx : x*x = 1)
    (hc : x*h = h*x) : Piece (h * half x) h ∧ x * (h * half x) = h * half x := by
  have hp := half_proj hs hx
  have c : half x * h = h * half x := by
    rw [half, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hc]
  have r : h * half x * h = h * half x := by rw [mul_assoc, c, ← mul_assoc, hh.sq]
  exact ⟨⟨⟨by rw [← mul_assoc, r, mul_assoc, hp.sq],
    by rw [star_mul, hp.sa, hh.sa, c]⟩, r, by rw [← mul_assoc, hh.sq]⟩,
    by rw [← mul_assoc, hc, mul_assoc, half_fix hx]⟩

private theorem joint (hh : Projection h) (sa : star A = A) (aa : A*A = 1)
    (sb : star B = B) (bb : B*B = 1) (ca : A*h = h*A) (cb : B*h = h*B)
    (ab : A*B*h = B*A*h) :
    Piece (h * half A * half B) h ∧ A*(h * half A * half B) = h * half A * half B ∧
      B*(h * half A * half B) = h * half A * half B := by
  obtain ⟨hp,ha⟩ := cut hh sa aa ca
  have mid : B*(h*A) = h*A*B := by
    rw [← ca, ← mul_assoc, ← ab, mul_assoc, cb, ← mul_assoc]
  have c : B*(h*half A) = h*half A*B := by
    rw [half, mul_smul_comm, mul_smul_comm, smul_mul_assoc, mul_add, mul_one,
      mul_add, add_mul, mid, cb]
  obtain ⟨hq,hb⟩ := cut hp.proj sb bb c
  exact ⟨hq.trans hp, by rw [← mul_assoc, ha], hb⟩

private theorem opposite (hs : star x = x) (hp : Projection p) (ha : x*p = p)
    (hb : x*q = -q) : p*q = 0 := by
  have a : p*x = p := by simpa only [star_mul, hp.sa, hs] using congrArg star ha
  have b : p * half x = p := by
    rw [half, mul_smul_comm, mul_add, mul_one, a, smul_add, ← add_smul, add_halves, one_smul]
  rw [← b, mul_assoc, half, smul_mul_assoc, add_mul, one_mul, hb, add_neg_cancel,
    smul_zero, mul_zero]

def h_pp (h A B : M) := h * half A * half B
def h_pm (h A B : M) := h * half A * ((1/2 : ℝ) • (1-B))
def h_mp (h A B : M) := h * ((1/2 : ℝ) • (1-A)) * half B
def h_mm (h A B : M) := h * ((1/2 : ℝ) • (1-A)) * ((1/2 : ℝ) • (1-B))

section Kernel
variable [WStarAlgebra M] (F : II1 M)

structure JointPieces (F : II1 M) (A B h a b c d : M) : Prop where
  pp : Piece a h
  pm : Piece b h
  mp : Piece c h
  mm : Piece d h
  total : a+b+c+d = h
  sep : a*b = 0 ∧ a*c = 0 ∧ a*d = 0 ∧ b*c = 0 ∧ b*d = 0 ∧ c*d = 0
  eigA : A*a = a ∧ A*b = b ∧ A*c = -c ∧ A*d = -d
  eigB : B*a = a ∧ B*b = -b ∧ B*c = c ∧ B*d = -d
  diag : F.tr a = F.tr d
  off : F.tr b = F.tr c

/-- 仅在 h 上使用交换性。两条迹等式同时给出两对相反符号的等迹。 -/
theorem jointPieces (H : SymPair F A B) (S : SupportFlip F A B K e J h) :
    JointPieces F A B h (h_pp h A B) (h_pm h A B) (h_mp h A B) (h_mm h A B) := by
  have ca := S.first.commKer
  have cb := S.second.commKer
  have na : star (-A) = -A := by rw [star_neg,H.saA]
  have nb : star (-B) = -B := by rw [star_neg,H.saB]
  have aa : (-A)*(-A) = 1 := by rw [neg_mul_neg,H.sqA]
  have bb : (-B)*(-B) = 1 := by rw [neg_mul_neg,H.sqB]
  have da : (-A)*h = h*(-A) := by rw [neg_mul,mul_neg,ca]
  have db : (-B)*h = h*(-B) := by rw [neg_mul,mul_neg,cb]
  obtain ⟨pa,a₁,a₂⟩ := joint S.kerProj H.saA H.sqA H.saB H.sqB ca cb S.comm
  obtain ⟨pb,b₁,b₂⟩ := joint S.kerProj H.saA H.sqA nb bb ca db
    (by rw [mul_neg, neg_mul, neg_mul, neg_mul, S.comm])
  obtain ⟨pc,c₁,c₂⟩ := joint S.kerProj na aa H.saB H.sqB da cb
    (by rw [neg_mul, mul_neg, neg_mul, neg_mul, S.comm])
  obtain ⟨pd,d₁,d₂⟩ := joint S.kerProj na aa nb bb da db
    (by rw [neg_mul_neg, neg_mul_neg, S.comm])
  simp only [neg_mul, neg_eq_iff_eq_neg] at b₂ c₁ d₁ d₂
  have total : h*half A*half B + h*half A*half (-B) +
      h*half (-A)*half B + h*half (-A)*half (-B) = h := by
    rw [add_assoc _ (h*half (-A)*half B), ← mul_add, ← mul_add, halves,
      mul_one, mul_one, ← mul_add, halves, mul_one]
  have ta := S.first.traceKer
  have tb := S.second.traceKer
  rw [← total] at ta tb
  simp only [mul_add, a₁,b₁,c₁,d₁,a₂,b₂,c₂,d₂,map_add,map_neg] at ta tb
  unfold h_pp h_pm h_mp h_mm
  simp only [sub_eq_add_neg]
  refine ⟨pa,pb,pc,pd,total,⟨opposite H.saB pa.proj a₂ b₂, opposite H.saA pa.proj a₁ c₁,
    opposite H.saA pa.proj a₁ d₁, opposite H.saA pb.proj b₁ c₁,
    opposite H.saA pb.proj b₁ d₁, opposite H.saB pc.proj c₂ d₂⟩,
    ⟨a₁,b₁,c₁,d₁⟩,⟨a₂,b₂,c₂,d₂⟩,?_,?_⟩ <;>
    unfold half at * <;> linarith only [ta,tb]
end Kernel


/-! ### 两对部分等距。以下乘法都使用明确的初、终投影。 -/

variable {a b c d u w : M}

private theorem adjEquiv (hp : Projection p) (hq : Projection q) (hu : EquivBy p q u) :
    EquivBy q p (star u) :=
  ⟨by rw [star_star, hu.final], by rw [star_star, hu.initial],
    by simpa only [star_mul,hq.sa] using congrArg star hu.onDst,
    by simpa only [star_mul,hp.sa] using congrArg star hu.onSrc⟩

private theorem cross (hu : EquivBy a b u) (hw : EquivBy c d w) (hz : a*d = 0) :
    u*w = 0 := by
  calc
    _ = u*a*(d*w) := by rw [hu.onSrc,hw.onDst]
    _ = 0 := by rw [mul_assoc, ← mul_assoc a, hz, zero_mul, mul_zero]

private theorem antiAdd (hy : y*x = -x*y) (hj : J*x = -x*J) :
    (y+J)*x = -x*(y+J) := by rw [add_mul,hy,hj,mul_add]

private theorem antiPair (hs : star x = x) (hp : Projection p)
    (hu : EquivBy p q u) (ha : x*p = p) (hb : x*q = -q) :
    (u + star u)*x = -x*(u + star u) := by
  have r : p*x = p := by simpa only [star_mul,hp.sa,hs] using congrArg star ha
  have ux : u*x = u := by calc
    _ = (u*p)*x := by rw [hu.onSrc]
    _ = u := by rw [mul_assoc,r,hu.onSrc]
  have xu : x*u = -u := by calc
    _ = x*(q*u) := by rw [hu.onDst]
    _ = -u := by rw [← mul_assoc,hb,neg_mul,hu.onDst]
  have ux' : x*star u = star u := by simpa only [star_mul,hs] using congrArg star ux
  have xu' : star u*x = -star u := by simpa only [star_mul,hs,star_neg] using congrArg star xu
  rw [add_mul, ux, xu', neg_mul, mul_add, xu, ux']
  abel

def J_h (u w : M) := u + star u + w + star w

structure KernelFlip (A B e h a b c d u w : M) : Prop where
  diag : EquivBy a d u
  off : EquivBy b c w
  nilU : u*u = 0
  nilW : w*w = 0
  crossZero : u*w = 0 ∧ u*star w = 0 ∧ star u*w = 0 ∧ star u*star w = 0
  sa : star (J_h u w) = J_h u w
  sq : J_h u w * J_h u w = h
  right : J_h u w * e = 0
  left : e * J_h u w = 0
  antiA : J_h u w * A = -A * J_h u w
  antiB : J_h u w * B = -B * J_h u w

section Pairing
variable [WStarAlgebra M] (F : II1 M)

/-- 配对允许零片。等迹比较给出两个实际见证，不要求核非零。 -/
theorem kernelFlip (H : SymPair F A B) (he : Projection e)
    (P : JointPieces F A B (1-e) a b c d) :
    ∃ u w, KernelFlip A B e (1-e) a b c d u w := by
  obtain ⟨u,hu⟩ := F.equivOfTrace P.pp.proj P.mm.proj P.diag
  obtain ⟨w,hw⟩ := F.equivOfTrace P.pm.proj P.mp.proj P.off
  have us := adjEquiv P.pp.proj P.mm.proj hu
  have ws := adjEquiv P.pm.proj P.mp.proj hw
  obtain ⟨ab,ac,ad,bc,bd,cd⟩ := P.sep
  have uu := cross hu hu ad
  have ww := cross hw hw bc
  have uw := cross hu hw ac
  have uw' := cross hu ws ab
  have u'w := cross us hw (rev_prod P.mp.proj P.mm.proj cd)
  have u'w' := cross us ws (rev_prod P.pm.proj P.mm.proj bd)
  have sa : star (J_h u w) = J_h u w := by
    simp only [J_h,star_add,star_star]
    abel
  have z : (u+star u)*(w+star w) = 0 := by
    simp only [add_mul,mul_add,uw,uw',u'w,u'w',add_zero]
  have z' : (w+star w)*(u+star u) = 0 := by
    simpa only [star_mul, star_add, star_star, star_zero, add_comm (star w) w,
      add_comm (star u) u] using congrArg star z
  have pairSq {r s v : M} (hv : EquivBy r s v) (hz : v*v = 0) :
      (v+star v)*(v+star v) = s+r := by
    have hz' : star v * star v = 0 := by simpa only [star_mul,star_zero] using congrArg star hz
    rw [add_mul, mul_add, mul_add, hz, hz', hv.initial, hv.final, zero_add, add_zero]
  have sum : J_h u w = (u+star u)+(w+star w) := add_assoc _ _ _
  have sq : J_h u w * J_h u w = 1-e := by
    rw [sum, add_mul, mul_add, mul_add (w+star w), z, z', pairSq hu uu, pairSq hw ww,
      add_zero, zero_add]
    exact (show d+a+(c+b) = a+b+c+d by abel).trans P.total
  have r : J_h u w * e = 0 := by
    apply (CStarRing.star_mul_self_eq_zero_iff _).mp
    rw [star_mul, sa, mul_assoc, ← mul_assoc (J_h u w), sq, sub_mul, one_mul,
      he.sq, sub_self, mul_zero]
  obtain ⟨a₁,b₁,c₁,d₁⟩ := P.eigA
  obtain ⟨a₂,b₂,c₂,d₂⟩ := P.eigB
  refine ⟨u,w,hu,hw,uu,ww,⟨uw,uw',u'w,u'w'⟩,sa,sq,r,?_,?_,?_⟩
  · simpa only [star_mul,sa,he.sa,star_zero] using congrArg star r
  · rw [sum]
    exact antiAdd (antiPair H.saA P.pp.proj hu a₁ d₁) (antiPair H.saA P.pm.proj hw b₁ c₁)
  · rw [sum]
    apply antiAdd (antiPair H.saB P.pp.proj hu a₂ d₂)
    simpa only [star_star, add_comm (star w) w] using antiPair H.saB P.mp.proj ws c₂ b₂

structure CommonFlip (A B J : M) : Prop where
  sa : star J = J
  sq : J*J = 1
  antiA : J*A = -A*J
  antiB : J*B = -B*J

/-- 保留整个分解的见证，以便下游读取核上的具体配对。 -/
def Construction (F : II1 M) (A B J : M) : Prop :=
  let K := K₀ A B
  let e := supportProj F K
  let h := 1-e
  let j := F.fc K sgn
  let a := h_pp h A B
  let b := h_pm h A B
  let c := h_mp h A B
  let d := h_mm h A B
  SupportFlip F A B K e j h ∧ JointPieces F A B h a b c d ∧
    ∃ u w, KernelFlip A B e h a b c d u w ∧ J = j + J_h u w

theorem commonFlip (H : SymPair F A B) : ∃ J, CommonFlip A B J ∧ Construction F A B J := by
  let j := F.fc (K₀ A B) sgn
  let e := supportProj F (K₀ A B)
  have S := supportFlip F H
  have P := jointPieces F H S
  obtain ⟨u,w,T⟩ := kernelFlip F H S.proj P
  have r : j * J_h u w = 0 := by
    calc
      _ = j*e*J_h u w := by rw [show j*e = j from S.corner.2]
      _ = 0 := by rw [mul_assoc, show e * J_h u w = 0 from T.left, mul_zero]
  have l : J_h u w * j = 0 := by
    simpa only [star_mul,T.sa,show star j = j from S.sa,star_zero] using congrArg star r
  refine ⟨j + J_h u w,⟨?_,?_,antiAdd S.first.anti T.antiA,antiAdd S.second.anti T.antiB⟩,
    S,P,u,w,T,rfl⟩
  · rw [star_add,show star j = j from S.sa,T.sa]
  · rw [add_mul,mul_add,mul_add,r,l,show j*j = e from S.sq,
      show J_h u w * J_h u w = 1-e from T.sq,add_zero,zero_add,add_sub_cancel]
end Pairing


/-! ### 两行互换，半迹与基准矩阵 -/

structure Swaps (x p q : M) : Prop where
  transport : x*p = q*x
  reverse : p*x = x*q
  conj : x*p*x = q
  left : comp p x = 0
  right : comp q x = 0
  equiv : EquivBy p q (x*p)
  restrict : q*x*p = x*p
  recover : x = p*x*q + q*x*p

private theorem swaps (hp : Projection p) (hs : star x = x) (hx : x*x = 1)
    (hc : x*p = (1-p)*x) : Swaps x p (1-p) := by
  have hq := complement hp
  have hc' : p*x = x*(1-p) := by
    simpa only [star_mul,hp.sa,hq.sa,hs] using congrArg star hc
  have he : x*p*x = 1-p := by rw [hc,mul_assoc,hx,mul_one]
  have hl : p*x*p = 0 := by rw [mul_assoc,hc,← mul_assoc,mul_sub,mul_one,hp.sq,sub_self,zero_mul]
  have hr : (1-p)*x*(1-p) = 0 := by
    rw [← hc,mul_assoc,mul_sub,mul_one,hp.sq,sub_self,mul_zero]
  have eq : EquivBy p (1-p) (x*p) := by
    refine ⟨?_,?_,by rw [mul_assoc,hp.sq],?_⟩
    · rw [star_mul,hp.sa,hs,← mul_assoc,mul_assoc p x,hx,mul_one,hp.sq]
    · rw [star_mul,hp.sa,hs,← mul_assoc,mul_assoc x p,hp.sq,he]
    · rw [← mul_assoc,← hc,mul_assoc,hp.sq]
  refine ⟨hc,hc',he,hl,hr,eq,(mul_assoc _ _ _).trans eq.onDst,?_⟩
  rw [hc',← hc,mul_assoc,hq.sq,mul_assoc,hp.sq,← mul_add,sub_add_cancel,mul_one]

private theorem half_transport (ha : J*x = -x*J) : x * half J = (1-half J)*x := by
  have hh : 1 - half J = half (-J) := sub_eq_of_eq_add' (halves J).symm
  rw [hh,half,half,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_one,one_mul,
    neg_mul,ha,neg_mul,neg_neg]

section Spectrum
variable [WStarAlgebra M] (F : II1 M)
local instance : PartialOrder M := CStarAlgebra.spectralOrder M
local instance : StarOrderedRing M := CStarAlgebra.spectralOrderedRing M

/-- 两个代数投影就是正、负半轴谱投影。 -/
theorem half_spectral (hs : star J = J) (hj : J*J = 1) :
    half J = F.spectral J (Set.Ioi 0) ∧ 1-half J = F.spectral J (Set.Iio 0) := by
  obtain ⟨_,hd,_,_,_,fix⟩ := sign_spec F hs
  have full : supportProj F J = 1 := by
    have a := congrArg (fun z => J*z) fix
    simpa only [← mul_assoc, hj, one_mul] using a
  have absJ := abs_sign F hs
  rw [hj, CFC.sqrt_unique (one_mul (1:M)) (show (0:M) ≤ 1 from zero_le_one)] at absJ
  have sj : J = F.fc J sgn := by
    simpa only [mul_one, ← mul_assoc, hj, one_mul] using congrArg (fun z => J*z) absJ
  have plus : F.spectral J (Set.Ioi 0) + F.spectral J (Set.Iio 0) = 1 := by
    have eq : (fun t => chi (Set.Ioi 0) t + chi (Set.Iio 0) t) = chi {t | t ≠ 0} := by
      funext t
      rcases lt_trichotomy t 0 with h | h | h
      · simp [chi, h, h.ne, not_lt.mpr h.le]
      · simp [chi, h]
      · simp [chi, h, h.ne', not_lt.mpr h.le]
    unfold II1.spectral II1.fc
    rw [← F.borel.sum hs (validChi J measurableSet_Ioi) (validChi J measurableSet_Iio), eq]
    exact full
  have first : half J = F.spectral J (Set.Ioi 0) := by
    have a : 1 + J = F.spectral J (Set.Ioi 0) + F.spectral J (Set.Ioi 0) := by
      calc
        _ = (F.spectral J (Set.Ioi 0) + F.spectral J (Set.Iio 0)) +
            (F.spectral J (Set.Ioi 0) - F.spectral J (Set.Iio 0)) :=
          congrArg₂ (· + ·) plus.symm (sj.trans hd)
        _ = _ := by abel
    rw [half,a,smul_add,← add_smul,add_halves,one_smul]
  exact ⟨first,by rw [first]; exact sub_eq_of_eq_add' plus.symm⟩
end Spectrum

private theorem frame (hp : Projection p) (ha : star A = A) (r : Swaps A p (1-p)) :
    U07.ColFrame p ![p,A*p] ∧ U07.frameProj ![p,A*p] = 1 := by
  have z : p*A*p = 0 := r.left
  constructor
  · apply U07.ColFrame.of_gram hp
    intro i j
    fin_cases i <;> fin_cases j
    · change star p * p = p
      rw [hp.sa,hp.sq]
    · change star p * (A*p) = 0
      rw [hp.sa,← mul_assoc,z]
    · change star (A*p) * p = 0
      rw [star_mul,hp.sa,ha,z]
    · exact r.equiv.initial
  · rw [U07.frameProj,Fin.sum_univ_two]
    change p * star p + A*p*star (A*p) = 1
    rw [hp.sa,hp.sq,r.equiv.final,add_sub_cancel]

private theorem coords (hp : Projection p) (hw : EquivBy p q w)
    (hs : star x = x) (r : Swaps x p q) :
    U07.coords ![p,w] ![p,w] x = ![![0, p*x*w], ![star (p*x*w), 0]] := by
  have l : star w * q = star w := by
    rw [← hw.final, ← mul_assoc, hw.initial]
    simpa only [star_mul,hp.sa] using congrArg star hw.onSrc
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j
  · change star p*x*p = 0
    rw [hp.sa]
    exact r.left
  · change star p*x*w = p*x*w
    rw [hp.sa]
  · change star w*x*p = star (p*x*w)
    rw [star_mul,star_mul,hp.sa,hs,mul_assoc]
  · change star w*x*w = 0
    have hz : q*x*q = 0 := r.right
    calc
      _ = star w * (q*x*q) * w := by rw [← mul_assoc,← mul_assoc,l,mul_assoc _ q,hw.onDst]
      _ = 0 := by rw [hz,mul_zero,zero_mul]

private theorem cornerUnitary (hp : Projection p) (hq : Projection q)
    (hu : EquivBy p q u) (hw : EquivBy p q w) :
    InCorner p (star u*w) ∧ (star u*w)*star (star u*w) = p ∧ star (star u*w)*(star u*w) = p := by
  have h := adjEquiv hp hq hu
  refine ⟨⟨by rw [← mul_assoc,h.onDst],by rw [mul_assoc,hw.onSrc]⟩,?_,?_⟩
  · rw [star_mul,star_star,← mul_assoc,mul_assoc (star u) w,hw.final,h.onSrc,hu.initial]
  · rw [star_mul,star_star,← mul_assoc,mul_assoc (star w) u,hu.final,mul_assoc,hw.onDst,hw.initial]


variable [WStarAlgebra M] (F : II1 M) {v : Fin 2 → M} {U : M}

/-- 基准坐标。p 为第一行，第二行 1-p。两条 Swaps 分别记录换行、
对角压零、部分等距和原代数内的还原公式。 -/
structure Baseline (F : II1 M) (A B J p : M) (v : Fin 2 → M) (U : M) : Prop
    extends CommonFlip A B J where
  plus : p = (1/2 : ℝ) • (1+J)
  minus : 1-p = (1/2 : ℝ) • (1-J)
  spectral : p = F.spectral J (Set.Ioi 0) ∧ 1-p = F.spectral J (Set.Iio 0)
  proj : Projection p
  compl : Projection (1-p)
  tr : F.tr p = 1/2
  trCompl : F.tr (1-p) = 1/2
  first : Swaps A p (1-p)
  second : Swaps B p (1-p)
  columns : v = ![p, A*p]
  frame : U07.ColFrame p v
  full : U07.frameProj v = 1
  upper : U = p*B*A*p
  corner : InCorner p U
  unitary : U * star U = p
  unitaryStar : star U * U = p
  normal : NormalElt U
  coordsA : U07.coords v v A = ![![0,p], ![p,0]]
  coordsB : U07.coords v v B = ![![0,U], ![star U,0]]
  recoverB : B = U*A + A*star U

/-- 任取公共翻转都给出同一形式的两行坐标。 -/
theorem baseline (H : SymPair F A B) (C : CommonFlip A B J) :
    let p := half J
    Baseline F A B J p ![p,A*p] (p*B*A*p) := by
  let p := half J
  have hp : Projection p := half_proj C.sa C.sq
  have hq := complement hp
  have ra : Swaps A p (1-p) := swaps hp H.saA H.sqA (half_transport C.antiA)
  have rb : Swaps B p (1-p) := swaps hp H.saB H.sqB (half_transport C.antiB)
  have ht := F.trace_equiv ra.equiv
  have ht' := ht
  rw [map_sub, F.traceFacts.one] at ht'
  have mass : F.tr p = 1/2 := by linarith only [ht']
  obtain ⟨hv,hf⟩ := frame hp H.saA ra
  have eq : star (B*p)*(A*p) = p*B*A*p := by rw [star_mul,hp.sa,H.saB,mul_assoc (p*B)]
  obtain ⟨hc,h1,h2⟩ := cornerUnitary hp hq rb.equiv ra.equiv
  rw [eq] at hc h1 h2
  refine ⟨C,rfl,?_,half_spectral F C.sa C.sq,hp,hq,mass,ht.symm.trans mass,ra,rb,
    rfl,hv,hf,rfl,hc,h1,h2,h1.trans h2.symm,?_,?_,?_⟩
  · change 1 - half J = _
    rw [sub_eq_of_eq_add' (halves J).symm, half, sub_eq_add_neg]
  · have ca := coords hp ra.equiv H.saA ra
    rw [← mul_assoc (p*A) A p, mul_assoc p A A, H.sqA, mul_one, hp.sq, hp.sa] at ca
    exact ca
  · have cb := coords hp ra.equiv H.saB rb
    rw [← mul_assoc (p*B) A p] at cb
    exact cb
  · have t : p*B*A*p*A = p*B*(1-p) := by
      rw [mul_assoc, mul_assoc (p*B), ← mul_assoc A p, ra.conj]
    have t' : A * star (p*B*A*p) = (1-p)*B*p := by
      simpa only [star_mul,H.saA,H.saB,hp.sa,hq.sa,mul_assoc] using congrArg star t
    change B = p*B*A*p*A + A * star (p*B*A*p)
    rw [t,t']
    exact rb.recover

/-- U10。包括交换核的配对见证，及 U11 所需的四项基准数据。 -/
theorem result (H : SymPair F A B) :
    ∃ (J p : M) (v : Fin 2 → M) (U : M),
      Baseline F A B J p v U ∧ Construction F A B J := by
  obtain ⟨J,C,D⟩ := commonFlip F H
  exact ⟨J,half J,![half J,A*half J],half J*B*A*half J,baseline F H C,D⟩

/-- Chart X p q w 的 w 以 q 为源、以 p 为终。此处也列出换向后的接口。
第三项的镜像等式是完整 Chart 还需要验证的条件。 -/
def ChartLink (X : Fin 3 → M) (p w : M) : Prop :=
  (1-p)*X 0*p = w ∧ EquivBy p (1-p) w ∧ EquivBy (1-p) p (star w) ∧
  (∀ i : Fin 3, i ≠ 2 → comp p (X i) = 0) ∧
  (∀ i : Fin 3, i ≠ 2 → comp (1-p) (X i) = 0) ∧
  (Chart X (1-p) p w ↔ w * X 2 * star w = -comp (1-p) (X 2)) ∧
  (Chart X p (1-p) (star w) ↔ star w * X 2 * w = -comp p (X 2))

/-- 直接以三元输入调用，不对第三项另加条件。 -/
theorem ofSymInput {X : Fin 3 → M} (H : SymInput F.tr X) :
    ∃ (J p : M) (v : Fin 2 → M) (U : M),
      Baseline F (X 0) (X 1) J p v U ∧ Construction F (X 0) (X 1) J ∧
      ChartLink X p (X 0*p) := by
  have pair : SymPair F (X 0) (X 1) :=
    ⟨(H 0).1,(H 0).2.1,(H 0).2.2,(H 1).1,(H 1).2.1,(H 1).2.2⟩
  obtain ⟨J,p,v,U,T,D⟩ := result F pair
  have l : ∀ i : Fin 3, i ≠ 2 → comp p (X i) = 0 := by
    intro i hi
    fin_cases i
    · exact T.first.left
    · exact T.second.left
    · exact (hi rfl).elim
  have r : ∀ i : Fin 3, i ≠ 2 → comp (1-p) (X i) = 0 := by
    intro i hi
    fin_cases i
    · exact T.first.right
    · exact T.second.right
    · exact (hi rfl).elim
  have E := T.first.equiv
  have R := adjEquiv T.proj T.compl E
  refine ⟨J,p,v,U,T,D,T.first.restrict,E,R,l,r,⟨fun h => h.mirror,fun m => ?_⟩,⟨?_,?_⟩⟩
  · exact ⟨T.compl,T.proj,sub_add_cancel _ _,E.final,E.initial,E.onDst,E.onSrc,r,l,m⟩
  · intro H'
    simpa only [star_star] using H'.mirror
  · intro m
    exact ⟨T.proj,T.compl,add_sub_cancel _ _,R.final,R.initial,R.onDst,R.onSrc,l,r,
      by rw [star_star]; exact m⟩

end
end Compression.Work.U10
