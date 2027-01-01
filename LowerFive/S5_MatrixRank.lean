import LowerFive.S5_TensorRank

/-! Sum-trace dimension of systems of right-linear equations.
A matrix is tested column by column in the supplied amplification. -/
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

variable {A : Type u} [CStarAlgebra A] [WStarAlgebra A]
  {G : II1 A} {N k l : ℕ} {hN : 0 < N}

def act (D : Fin m → Fin k → A) (v : Fin k → A) (i : Fin m) : A :=
  ∑ j, D i j * v j

namespace Amp
variable (B : MatrixFactorData G N hN)

def idx (hk : k ≤ N) (i : Fin k) : Fin N := ⟨i.val,lt_of_lt_of_le i.isLt hk⟩

@[simp] theorem idx_eq (hk : k ≤ N) (i j : Fin k) : idx hk i = idx hk j ↔ i = j :=
  ⟨fun h => Fin.ext (congrArg (fun x : Fin N => x.val) h), congrArg _⟩

def cell (i j : Fin N) (a : A) : B.MN := B.e i j * B.ι a

theorem cell_mul (i j l m : Fin N) (a b : A) :
    cell B i j a * cell B l m b = if j = l then cell B i m (a*b) else 0 := by
  rw [cell,cell,cell,mul_assoc,← mul_assoc (B.ι a),← B.comm_e,
    ← mul_assoc,← mul_assoc,B.mul_e,map_mul]
  split <;> simp only [mul_assoc,zero_mul]

theorem cell_inj (i j : Fin N) {x : A} (h : cell B i j x = 0) : x = 0 := by
  have hz := cell_mul B j i i j (star x) x
  rw [h,mul_zero,if_pos rfl] at hz
  have ht := B.tau_entry j j (star x*x)
  rw [if_pos rfl, ← show cell B j j (star x*x) = B.e j j * B.ι (star x*x) from rfl,
    ← hz,map_zero] at ht
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have he := (mul_eq_zero.mp ht.symm).resolve_left (inv_ne_zero hn)
  exact G.faithful x (by rw [he]; rfl)

def col (hk : k ≤ N) (v : Fin k → A) (j : Fin N) : B.MN :=
  ∑ i, cell B (idx hk i) j (v i)

theorem cell_col (hk : k ≤ N) (v : Fin k → A) (j b : Fin N) (i : Fin k) (x : A) :
    cell B b (idx hk i) x * col B hk v j = cell B b j (x * v i) := by
  simp only [col,Finset.mul_sum,cell_mul,idx_eq]
  simp

theorem col_zero (hk : k ≤ N) (j : Fin N) : col B hk 0 j = 0 := by
  simp [col,cell]

theorem col_eq_zero (hk : k ≤ N) (v : Fin k → A) (j : Fin N) :
    col B hk v j = 0 ↔ v = 0 := by
  constructor
  · intro h
    funext i
    have he := cell_col B hk v j j i 1
    rw [h,mul_zero,one_mul] at he
    exact cell_inj B j j he.symm
  · intro h
    rw [h,col_zero]

theorem mat_col (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (v : Fin k → A) (j : Fin N) :
    encodeMatrix B hm hk D * col B hk v j = col B hm (act D v) j := by
  change (∑ i : Fin m, ∑ b : Fin k, cell B (idx hm i) (idx hk b) (D i b)) * _ = _
  simp only [Finset.sum_mul,cell_col]
  simp only [col,act,cell,map_sum,Finset.mul_sum]

theorem dom_col (hk : k ≤ N) (v : Fin k → A) (j : Fin N) :
    domProj B hk * col B hk v j = col B hk v j := by
  have e (i : Fin k) : B.e (idx hk i) (idx hk i) = cell B (idx hk i) (idx hk i) 1 := by
    simp [cell]
  change (∑ i : Fin k, B.e (idx hk i) (idx hk i)) * _ = _
  simp only [Finset.sum_mul,e,cell_col,one_mul]
  rfl

theorem dom_trace (hk : k ≤ N) : (N : ℝ) * B.FN.tr (domProj B hk) = k := by
  have he (i : Fin N) : B.FN.tr (B.e i i) = (N:ℝ)⁻¹ := by
    have h := B.tau_entry i i 1
    rw [map_one,mul_one,if_pos rfl,G.one,mul_one,← Complex.ofReal_natCast,← Complex.ofReal_inv] at h
    rw [B.FN.tr_eq_re,h,Complex.ofReal_re]
  simp only [domProj,map_sum,he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  field_simp

theorem dom_e (hk : k ≤ N) (i : Fin k) (b : Fin N) :
    domProj B hk * B.e (idx hk i) b = B.e (idx hk i) b := by
  change (∑ j : Fin k, B.e (idx hk j) (idx hk j)) * _ = _
  simp [Finset.sum_mul,B.mul_e,idx_eq]

theorem dom_proj (hk : k ≤ N) : Projection (domProj B hk) := by
  constructor
  · change domProj B hk * (∑ i : Fin k, B.e (idx hk i) (idx hk i)) = _
    rw [Finset.mul_sum]
    simp only [dom_e]; rfl
  · simp only [domProj,star_sum,B.star_e]

theorem mat_dom (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) :
    encodeMatrix B hm hk D * domProj B hk = encodeMatrix B hm hk D := by
  have fix (i : Fin m) (j : Fin k) :
      cell B (idx hm i) (idx hk j) (D i j) * domProj B hk =
      cell B (idx hm i) (idx hk j) (D i j) := by
    change _ * (∑ a : Fin k, B.e (idx hk a) (idx hk a)) = _
    have he (i : Fin N) : B.e i i = cell B i i 1 := by simp [cell]
    simp only [Finset.mul_sum,he,cell_mul,idx_eq,mul_one]
    simp
  change (∑ i : Fin m, ∑ j : Fin k, cell B (idx hm i) (idx hk j) (D i j)) * _ = _
  simp only [Finset.sum_mul,fix]
  rfl

def ker (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) :=
  domProj B hk - B.FN.rs (encodeMatrix B hm hk D)

theorem ker_piece (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) :
    Piece (ker B hm hk D) (domProj B hk) :=
  ((B.FN.rs_spec _).least _ (dom_proj B hk) (mat_dom B hm hk D)).compl (dom_proj B hk)

theorem ker_fix (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) {X : B.MN} :
    ker B hm hk D * X = X ↔ domProj B hk * X = X ∧ encodeMatrix B hm hk D * X = 0 := by
  constructor
  · intro hx
    refine ⟨by rw [← hx,← mul_assoc,(ker_piece B hm hk D).left], ?_⟩
    rw [← hx,← mul_assoc,ker,mul_sub,mat_dom,(B.FN.rs_spec _).fix,sub_self,zero_mul]
  · rintro ⟨hp,hz⟩
    rw [ker,sub_mul,hp,rs_kill B.FN hz,sub_zero]

theorem ker_col (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A)
    (v : Fin k → A) (j : Fin N) :
    ker B hm hk D * col B hk v j = col B hk v j ↔ act D v = 0 := by
  rw [ker_fix,dom_col,mat_col,col_eq_zero,and_iff_right rfl]

theorem ker_trace (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) :
    (N:ℝ) * B.FN.tr (ker B hm hk D) = matrixKerDim B hm hk D := by
  rw [ker,map_sub,mul_sub,dom_trace,matrixKerDim,B.FN.rk_right]


theorem extract (X : B.MN) (i j : Fin N) :
    ∃ x, B.e i i * X * B.e j j = cell B i j x := by
  obtain ⟨a,ha⟩ := B.decomp X
  refine ⟨a i j, ?_⟩
  have hh (i j : Fin N) : B.e i j = cell B i j 1 := by simp [cell]
  rw [ha, hh i i,hh j j]
  change cell B i i 1 * (∑ i, ∑ j, cell B i j (a i j)) * _ = _
  simp only [Finset.mul_sum,Finset.sum_mul,cell_mul,ite_mul,zero_mul,
    one_mul,mul_one]
  simp

theorem select_col (hk : k ≤ N) {X : B.MN} (h : domProj B hk * X = X) (j : Fin N) :
    ∃ v, X * B.e j j = col B hk v j := by
  choose a ha using fun i => extract B X i j
  refine ⟨fun i => a (idx hk i), ?_⟩
  calc
    _ = domProj B hk * X * B.e j j := by rw [h]
    _ = _ := by
      change (∑ i : Fin k, B.e (idx hk i) (idx hk i)) * X * _ = _
      simp only [Finset.sum_mul,ha,col]

theorem test_cols {X : B.MN} (h : ∀ j, X * B.e j j = 0) : X = 0 := by
  calc
    X = X * (∑ j, B.e j j) := by rw [B.sum_e,mul_one]
    _ = 0 := by simp only [Finset.mul_sum,h,Finset.sum_const_zero]

theorem ker_test (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) {Y : B.MN}
    (h : ∀ v, act D v = 0 → ∀ j, Y * col B hk v j = 0) :
    Y * ker B hm hk D = 0 := by
  apply test_cols B
  intro j
  obtain ⟨v,hv⟩ := select_col B hk (ker_piece B hm hk D).left j
  rw [mul_assoc,hv]
  apply h
  exact (ker_col B hm hk D v j).mp (by
    rw [← hv,← mul_assoc,(ker_piece B hm hk D).proj.sq])

theorem ker_injective (hm : m ≤ N) (hk : k ≤ N) (D : Fin m → Fin k → A) (Y : B.MN)
    (h : ∀ v, act D v = 0 → ∀ j, Y * col B hk v j = 0 → v = 0) :
    B.FN.rk (Y * ker B hm hk D) = B.FN.tr (ker B hm hk D) := by
  apply injective_rank B.FN (ker_piece B hm hk D).proj
  intro X hx hz
  apply test_cols B
  intro j
  obtain ⟨hp,hd⟩ := (ker_fix B hm hk D).mp hx
  obtain ⟨v,hv⟩ := select_col B hk hp j
  rw [hv,col_eq_zero]
  refine h v ((col_eq_zero B hm _ j).mp ?_) j ?_
  · rw [← mat_col,← hv,← mul_assoc,hd,zero_mul]
  · rw [← hv,← mul_assoc,hz,zero_mul]

theorem cell_rank (x : A) (i : Fin N) :
    (N:ℝ) * B.FN.rk (cell B i i x) = G.rk x := by
  let p := G.rs x
  have hp : Projection p := (G.rs_spec x).proj
  have hproj : Projection (cell B i i p) := by
    refine ⟨by rw [cell_mul,if_pos rfl,hp.sq], ?_⟩
    rw [cell,star_mul, B.star_e,← map_star,hp.sa,B.comm_e]
  have hh : cell B i i x * cell B i i p = cell B i i x := by
    rw [cell_mul,if_pos rfl,(G.rs_spec x).fix]
  have hi : B.FN.rk (cell B i i x * cell B i i p) = B.FN.tr (cell B i i p) := by
    apply injective_rank B.FN hproj
    intro Y hy hz
    have hY : B.e i i * Y = Y := by rw [← hy, ← mul_assoc,cell,← mul_assoc,B.mul_e,if_pos rfl]
    apply test_cols B
    intro j
    obtain ⟨a,ha⟩ := extract B Y i j
    rw [hY] at ha
    have hza : x*a = 0 := by
      apply cell_inj B i j
      have he := cell_mul B i i i j x a
      rw [if_pos rfl,← ha,← mul_assoc,hz,zero_mul] at he
      exact he.symm
    rw [← hy,mul_assoc,ha,cell_mul,if_pos rfl,show p*a=0 from rs_kill G hza]
    simp [cell]
  rw [hh] at hi
  rw [hi,G.rk_right,B.FN.tr_eq_re,cell,B.tau_entry,if_pos rfl,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,Complex.re_ofReal_mul]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← mul_assoc,mul_inv_cancel₀ hn,one_mul]
  rfl

end Amp

theorem rank_split (G : II1 A) {p a b y : A} (hp : Projection p)
    (ha : p * a = a) (hb : p * b = b) (hy : y * a = 0) :
    G.rk a + G.rk (y * b) ≤ G.tr p := by
  have hs := (G.ls_spec a).least _ hp ha
  have he : y * ((p-G.ls a)*b) = y*b := by
    rw [← mul_assoc,mul_sub,left_fixed G hy,sub_zero,mul_assoc,hb]
  have hh := (G.rk_mul_right y ((p-G.ls a)*b)).trans (G.rk_mul_left _ _)
  rw [he,G.rk_proj (hs.compl hp).proj,map_sub] at hh
  exact add_le_of_le_sub_left hh


namespace Amp
variable (B : MatrixFactorData G N hN)

theorem compare_kernel (hm : m ≤ N) (hk : k ≤ N) (hn : n ≤ N) (hl : l ≤ N)
    (D : Fin m → Fin k → A) (C : Fin n → Fin l → A) (S : Fin l → Fin k → A)
    (hmap : ∀ v, act D v = 0 → act C (act S v) = 0)
    (hinj : ∀ v, act D v = 0 → act S v = 0 → v = 0) :
    matrixKerDim B hm hk D ≤ matrixKerDim B hn hl C := by
  let Y := encodeMatrix B hl hk S
  have hi := ker_injective B hm hk D Y (by
    intro v hv j hj
    rw [show Y = _ from (rfl : Y = encodeMatrix B hl hk S),mat_col,col_eq_zero] at hj
    exact hinj v hv hj)
  have hmap' : (ker B hn hl C * Y - Y) * ker B hm hk D = 0 := by
    apply ker_test B
    intro v hv j
    rw [sub_mul,mul_assoc,show Y = encodeMatrix B hl hk S from rfl,mat_col,
      (ker_col B hn hl C _ _).mpr (hmap v hv),sub_self]
  rw [sub_mul,mul_assoc,sub_eq_zero] at hmap'
  have hr := B.FN.rk_mul_left (ker B hn hl C) (Y * ker B hm hk D)
  rw [hmap',hi,B.FN.rk_proj (ker_piece B hn hl C).proj] at hr
  rw [← ker_trace,← ker_trace]
  exact mul_le_mul_of_nonneg_left hr (by positivity)

def dot (f v : Fin k → A) := ∑ i, f i * v i

theorem append_cost (hm : m ≤ N) (hk : k ≤ N) (hn : n ≤ N)
    (D : Fin m → Fin k → A) (C : Fin n → Fin k → A)
    (f z : Fin k → A)
    (hsub : ∀ v, act C v = 0 → act D v = 0)
    (hnew : ∀ v, act C v = 0 → dot f v = 0)
    (horbit : act D z = 0) :
    matrixKerDim B hn hk C + G.rk (dot f z) ≤ matrixKerDim B hm hk D := by
  let i : Fin N := ⟨0,hN⟩
  let Y := encodeMatrix B (show 1 ≤ N from hN) hk (fun _ => f)
  have hy (v : Fin k → A) (j : Fin N) : Y * col B hk v j = cell B i j (dot f v) := by
    unfold Y
    rw [mat_col,col,Fin.sum_univ_one]
    rfl
  have hb : ker B hm hk D * col B hk z i = col B hk z i := (ker_col B hm hk D z i).mpr horbit
  have ha : (ker B hm hk D - 1) * ker B hn hk C = 0 := by
    apply ker_test B
    intro v hv j
    rw [sub_mul,one_mul,(ker_col B hm hk D v j).mpr (hsub v hv),sub_self]
  rw [sub_mul,one_mul,sub_eq_zero] at ha
  have hz : Y * ker B hn hk C = 0 := by
    apply ker_test B
    intro v hv j
    rw [hy,hnew v hv]
    simp [cell]
  have h := rank_split B.FN (ker_piece B hm hk D).proj ha hb hz
  rw [hy,B.FN.rk_proj (ker_piece B hn hk C).proj] at h
  have ht := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) N)
  rwa [mul_add,ker_trace,cell_rank,ker_trace] at ht

end Amp

/-- A scalar expression in the input vector which is given by a row of coefficients. -/
def RowForm (f : (Fin k → A) → A) := ∃ a, ∀ v, Amp.dot a v = f v

theorem form_coord (i : Fin k) : RowForm (fun v : Fin k → A => v i) := by
  exact ⟨fun j => if i = j then 1 else 0, fun v => by simp [Amp.dot,ite_mul]⟩

theorem form_mul (x : A) {f : (Fin k → A) → A} (h : RowForm f) :
    RowForm (fun v => x * f v) := by
  obtain ⟨a,ha⟩ := h
  refine ⟨fun i => x * a i, fun v => ?_⟩
  dsimp only
  rw [← ha]
  simp only [Amp.dot,Finset.mul_sum,mul_assoc]

theorem form_add {f g : (Fin k → A) → A} (h : RowForm f) (h' : RowForm g) :
    RowForm (fun v => f v + g v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨fun i => a i + b i, fun v => ?_⟩
  dsimp only
  rw [← ha,← hb]
  simp only [Amp.dot,Finset.sum_add_distrib,add_mul]

theorem form_sub {f g : (Fin k → A) → A} (h : RowForm f) (h' : RowForm g) :
    RowForm (fun v => f v - g v) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  refine ⟨fun i => a i - b i, fun v => ?_⟩
  dsimp only
  rw [← ha,← hb]
  simp only [Amp.dot,Finset.sum_sub_distrib,sub_mul]

theorem forms_matrix {f : (Fin k → A) → Fin l → A}
    (h : ∀ i, RowForm (fun v => f v i)) :
    ∃ S : Fin l → Fin k → A, ∀ v, act S v = f v := by
  unfold RowForm at h
  choose S hS using h
  exact ⟨S,fun v => funext fun i => hS i v⟩

end S5
end Compression.LowerFive

