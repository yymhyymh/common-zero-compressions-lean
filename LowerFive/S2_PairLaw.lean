import LowerFive.S2_Alternation

noncomputable section
open Compression Compression.Book Compression.Library
open MeasureTheory Set Filter Topology
namespace Compression.LowerFive.Ch02_03_04
variable {M : Type*} [CStarAlgebra M] [WStarAlgebra M]


variable {F : II1 M} (FT : FreeTriple F)
variable (e : ℝ) (he : 0 < e) (hu : e ≤ (10 : ℝ)⁻¹ ^ 12)

def cornerW := 1-topE FT e he hu
def rows := tripleQ FT e he hu (rowB FT e he hu)
def inputs (i : Fin 3) := topE FT e he hu + rows FT e he hu i
def reflections (i : Fin 3) := (2:ℝ) • inputs FT e he hu i - 1

theorem cornerW_spec : Projection (cornerW FT e he hu) ∧ F.tr (cornerW FT e he hu) = 1-e := by
  obtain ⟨hE,ht,_⟩ := topE_spec FT e he hu
  exact ⟨((piece_one hE.proj).compl proj_one).proj,
    by rw [cornerW,map_sub,F.traceFacts.one,ht]⟩

theorem rows_spec (i : Fin 3) :
    Piece (rows FT e he hu i) (cornerW FT e he hu) ∧
    F.tr (rows FT e he hu i) = 1/2-e := by
  fin_cases i
  · exact ⟨(rowA_spec FT e he hu).1,(rowA_spec FT e he hu).2.1⟩
  · exact ⟨(rowB_spec FT e he hu).1,(rowB_spec FT e he hu).2.1⟩
  · have h := (rowC_spec FT e he hu).2.2.2
    exact ⟨h.1,h.2.2.2.1⟩

theorem rows_orth (i : Fin 3) : topE FT e he hu * rows FT e he hu i = 0 := by
  have h := (rows_spec FT e he hu i).1.left
  rw [cornerW,sub_mul,one_mul] at h
  exact sub_eq_self.mp h

theorem inputs_spec (i : Fin 3) :
    Projection (inputs FT e he hu i) ∧ F.tr (inputs FT e he hu i) = 1/2 := by
  obtain ⟨hE,ht,_⟩ := topE_spec FT e he hu
  obtain ⟨hq,hq'⟩ := rows_spec FT e he hu i
  exact ⟨merge_proj hE.proj hq.proj (rows_orth FT e he hu i),
    by rw [inputs,map_add,ht,hq'];ring⟩

theorem reflections_sym : SymInput F.tr (reflections FT e he hu) := by
  intro i
  obtain ⟨hp,ht⟩ := inputs_spec FT e he hu i
  unfold reflections
  refine ⟨by simp [hp.sa],?_,?_⟩
  · rw [sub_mul,mul_sub,smul_mul_assoc,mul_smul_comm,hp.sq,mul_one,one_mul]
    module
  · rw [map_sub,map_smul,F.traceFacts.one,ht,smul_eq_mul];norm_num

theorem ref_even (n : ℕ) :
    let a := refA FT e he hu
    let b := refB FT e he hu
    let p : ℂ := ↑((1-bias e)/2)
    F.tau (((a-p • 1)*(b-p • 1))^(n+1)) = 0 := by
  let b := refB FT e he hu
  let p : ℂ := ↑((1-bias e)/2)
  have h := ((ref_spec FT e he hu).2.2.2.2 n).1
  have h₀ : (2:ℝ) • b - 1 + (bias e:ℂ) • (1:M) = (2:ℂ) • (b-p • 1) := by
    unfold p
    rw [← Complex.coe_smul (2:ℝ)]
    push_cast
    module
  rw [h₀,mul_smul_comm,smul_pow,map_smul,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact pow_ne_zero _ (by norm_num))

theorem rows_even (n : ℕ) :
    let w := cornerW FT e he hu
    let q := rows FT e he hu
    let p : ℂ := ↑((1-bias e)/2)
    F.tau (((q 0-p • w)*(q 1-p • w))^(n+1)) = 0 := by
  let w := cornerW FT e he hu
  let p : ℂ := ↑((1-bias e)/2)
  let b := rowA FT e he hu
  let c := rowB FT e he hu
  let a := refA FT e he hu
  let d := refB FT e he hu
  let r : ℂ := ↑(1-e)
  obtain ⟨hw,htw⟩ := cornerW_spec FT e he hu
  obtain ⟨hb,hb',_⟩ := rowA_spec FT e he hu
  obtain ⟨hc,hc',_⟩ := rowB_spec FT e he hu
  obtain ⟨ha,hd,ha',hd',_⟩ := ref_spec FT e he hu
  have hw₀ : F.tau w = r * F.tau 1 := by
    rw [tau_sa F hw.sa,tau_sa F (star_one M),F.traceFacts.one,htw,Complex.ofReal_one,mul_one]
  have ht : F.tau c = r * F.tau d := by
    rw [tau_sa F hc.proj.sa,tau_sa F hd.sa,hc',hd']
    unfold r
    exact_mod_cast (mass_balance e hu).symm
  have hp (m : ℕ) : F.tau (sand b c m) = r * F.tau (sand a d m) := by
    cases m with
    | zero =>
      simp only [sand,pow_zero,one_mul]
      rw [tau_sa F hb.proj.sa,tau_sa F ha.sa,hb',ha']
      unfold r
      exact_mod_cast (mass_balance e hu).symm
    | succ m =>
      rw [sand_pow hb.proj,sand_pow ha]
      exact compression_moments FT e he hu m
  have h := Joined.trace F hb.proj ha hc.proj hd hw₀ ht hp
    (joined_even hw hb hc ha hd p n)
  exact h.trans (by rw [ref_even FT e he hu n,mul_zero])

theorem rows_pair_free :
    PairFree F (cornerW FT e he hu) (rows FT e he hu) := by
  obtain ⟨hw,htw⟩ := cornerW_spec FT e he hu
  apply pairfree_of_even hw (by linarith [small_e e hu])
    (fun i => (rows_spec FT e he hu i).1) _ (rows_even FT e he hu)
  intro i
  rw [(rows_spec FT e he hu i).2,htw,mul_comm]
  exact_mod_cast (mass_balance e hu).symm

end Compression.LowerFive.Ch02_03_04
