import LowerFive.Ch02_03_04_Witness
import LowerFive.Bridge345

/-!
# Sharp five-block bounds conditional only on the initial microstate inequalities

For the free product of three involutions use the generating version of Chapters 2–4.
For two free generators use the same construction in their reflection subalgebra
and transfer the two ambient fields across the coarse complement of Chapter 16.
Both cases then use Bridge345, including the upper bound from Nodes.L45.
-/

noncomputable section
open Compression Compression.Book Compression.Library
namespace Compression.LowerFive.PreMain
open Ch02_03_04
universe u
set_option autoImplicit false
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M}

/-! ## The two original projections for Chapter 5 -/

omit [WStarAlgebra M] in
theorem sym_positiveHalf (x : M) : S5.sym (positiveHalf x) = x := by
  rw [S5.sym, ← two_smul ℝ, positiveHalf_center]

/-- Both B and 1-B are injective on E. Inside L they have orthogonal ranges
of trace at least e each, and the trace of L is exactly 2e. -/
theorem trace_cut {A B E L : M} {e : ℝ}
    (hA : Projection A) (hB : Projection B) (hE : Piece E A)
    (hL : Projection L) (hle : L * A = E) (hc : L * B = B * L)
    (ht : F.tr E = e) (hl : F.tr L = 2*e)
    (ha : ∀ t : ℝ, comp A (F.spectral (comp A B) {t}) = 0) :
    F.tr (B * L) = e := by
  have hle' : L * E = E := by rw [← hle, ← mul_assoc, hL.sq]
  obtain ⟨h₁,h₂⟩ := compression_disjoint F hA hB ha
  have lower (p : M) (hp : Projection p) (h : L*p = p*L)
      (hr : F.rk (p*E) = F.tr E) : e ≤ F.tr (p*L) := by
    rw [← ht, ← hr, ← F.rk_proj (proj_product hp hL h.symm).proj]
    simpa only [mul_assoc,hle'] using F.rk_mul_left (p*L) E
  have hb := lower B hB hc (disjoint_rank F hE.proj (h₂.symm.mono hE).symm)
  have hn := lower (1-B) ((piece_one hB).compl proj_one).proj
    (by rw [mul_sub,sub_mul,mul_one,one_mul,hc])
    (disjoint_complement_rank F hE.proj (h₁.symm.mono hE).symm)
  rw [sub_mul,one_mul,map_sub,hl] at hn
  linarith

/-- All ten row conditions, with the observable in exactly S5's normalization. -/
theorem original_rows {e : ℝ} (W : CommonPieceWitness F e) (A B C : M)
    (hA : Projection A) (hB : Projection B) (hC : Projection C) (htC : F.tr C = 1/2)
    (hE : Piece W.E A) (hL : Projection (W.E+W.f)) (hle : (W.E+W.f)*A = W.E)
    (ha : ∀ t : ℝ, comp A (F.spectral (comp A B) {t}) = 0)
    (h₀ : W.q 0 * W.f = 0) (h₁ : W.q 1 * W.f = 0)
    (hcomm : (W.E+W.f)*B = B*(W.E+W.f)) (hx : B*S5.observable W = S5.observable W*B)
    (hd : ∀ t : ℝ, comp (1-(W.E+W.f)) (F.spectral (S5.observable W) {t}) = 0)
    (hp : Piece (W.q 2) C) : S5.Rows W B C where
  q₀f := h₀
  q₁f := h₁
  projB := hB
  commL := hcomm
  trBL := trace_cut hA hB hE hL hle hcomm W.trE (by rw [map_add,W.trE,W.trf,two_mul]) ha
  commX := hx.symm
  diffuse t := (congrArg F.tr (hd t)).trans (map_zero F.tr)
  projC := hC
  trC := htC
  piece := hp

section Generating
variable (F : II1 M) (FT : FreeTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10 : ℝ)⁻¹ ^ 12)

theorem witness_rows :
    let W := buildWitness F FT e he hu
    let B := originalQ FT 1
    let C := originalQ FT 2
    S5.Rows W B C ∧ S5.Linked FT W B C := by
  obtain ⟨_,_,_,_,hQ,hL,hx,hd,hp⟩ := witness_proximity F FT e he hu
  have hl := topL_spec FT e he hu
  refine ⟨original_rows _ (originalQ FT 0) _ _ (originalQ_proj FT 0) (originalQ_proj FT 1)
    (originalQ_proj FT 2) (originalQ_tr FT 2) (topE_spec FT e he hu).1 hl.1 hl.2.2.2.1
    (original_atomless FT 0 1 (by decide)) (rowA_kill FT e he hu)
    (rowB_spec FT e he hu).2.2.2.1 hL hx hd hp, ?_⟩
  exact ⟨(sym_positiveHalf _).symm.trans (congrArg S5.sym hQ.symm),
    (sym_positiveHalf _).symm, (sym_positiveHalf _).symm⟩

include he hu in
theorem freeTriple_exact_five_of_microstates
    (hMicro : MicrostatesKerLowerBound F (Classical.choice (FactsV2.tensorOpExists F))
      FT.X₀ (3 / 2)) :
    ∃ X_e : Fin 3 → M,
      SymInput F.tr X_e ∧
      X_e 0 = FT.X₀ 0 ∧
      ‖X_e 1 - FT.X₀ 1‖ < 4 * Real.pi * e ∧
      F.n2 (X_e 2 - FT.X₀ 2) = 2 * Real.sqrt e ∧
      F.rk (X_e 2 - FT.X₀ 2) = 2 * e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero F.tr X_e 5 ∧ Bridge345.ExactFiveFactor F := by
  let W := buildWitness F FT e he hu
  obtain ⟨o,h⟩ := witness_rows F FT e he hu
  obtain ⟨ha,hb,hc,hr,_⟩ := witness_proximity F FT e he hu
  exact ⟨W.X, W.hX, ha, hb, hc, hr, Bridge345.no_row_four_of_freeTriple_microstates F FT e W
    (originalQ FT 1) (originalQ FT 2) o h hMicro⟩

end Generating

/-- The group basis of the three-fold free product supplies S2's generating triple. -/
theorem freeZ2Triple_exact_five_of_microstates
    (D : GroupVNAData Z2TripleGroup)
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12)
    (hMicro : MicrostatesKerLowerBound D.F (Classical.choice (FactsV2.tensorOpExists D.F))
      D.triple.X₀ (3 / 2)) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧
      X_e 0 = D.triple.X₀ 0 ∧
      ‖X_e 1 - D.triple.X₀ 1‖ < 4 * Real.pi * e ∧
      D.F.n2 (X_e 2 - D.triple.X₀ 2) = 2 * Real.sqrt e ∧
      D.F.rk (X_e 2 - D.triple.X₀ 2) = 2 * e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F :=
  freeTriple_exact_five_of_microstates D.F D.triple e he_pos he_le hMicro

theorem freeZ2Triple_canonical_of_microstates (D : GroupVNAData Z2TripleGroup)
    (hMicro : MicrostatesKerLowerBound D.F (Classical.choice (FactsV2.tensorOpExists D.F))
      D.triple.X₀ (3 / 2)) :
    let e := (10 : ℝ)⁻¹ ^ 12
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧
      X_e 0 = D.triple.X₀ 0 ∧
      ‖X_e 1 - D.triple.X₀ 1‖ < 4 * Real.pi * e ∧
      D.F.n2 (X_e 2 - D.triple.X₀ 2) = 2 * Real.sqrt e ∧
      D.F.rk (X_e 2 - D.triple.X₀ 2) = 2 * e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F :=
  freeZ2Triple_exact_five_of_microstates D _ (by positivity) le_rfl hMicro

/-- D bundles P, F_P and the group realization. We only need the bound for
one realization, and that same D works for every admissible e. -/
theorem exists_freeZ2Triple_exact_five_of_microstates
    (hMicro : let D := Classical.choice (FactsV2.groupVNAExists z2TripleICC)
      MicrostatesKerLowerBound D.F (Classical.choice (FactsV2.tensorOpExists D.F))
        D.triple.X₀ (3 / 2)) :
    ∃ D : GroupVNAData Z2TripleGroup, ∀ e : ℝ, 0 < e → e ≤ (10 : ℝ)⁻¹ ^ 12 →
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧
      X_e 0 = D.triple.X₀ 0 ∧
      ‖X_e 1 - D.triple.X₀ 1‖ < 4 * Real.pi * e ∧
      D.F.n2 (X_e 2 - D.triple.X₀ 2) = 2 * Real.sqrt e ∧
      D.F.rk (X_e 2 - D.triple.X₀ 2) = 2 * e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F := by
  let D := Classical.choice (FactsV2.groupVNAExists z2TripleICC)
  exact ⟨D,fun e he hu => freeZ2Triple_exact_five_of_microstates D e he hu hMicro⟩

/-! ## The group basis and the two generator relations -/

section Basis
variable {ι : Type u}

theorem read_of (l : List (ι × Bool)) :
    S5.readWord FreeGroup.of l = FreeGroup.mk l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rw [S5.readWord,List.map_cons,List.prod_cons,← S5.readWord,ih]
    have hd : S5.letter FreeGroup.of p = FreeGroup.mk [p] := by
      rcases p with ⟨i,_|_⟩ <;> rfl
    rw [hd,FreeGroup.mul_mk]
    rfl

theorem reduce_follows [DecidableEq ι] {l : List (ι × Bool)} (h : l.Chain' S5.follows) :
    FreeGroup.reduce l = l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [FreeGroup.reduce.cons,ih h.tail]
    cases l with
    | nil => rfl
    | cons y l =>
      have hxy := (List.chain'_cons.mp h).1
      have hn : ¬ (x.1 = y.1 ∧ x.2 = !y.2) := by
        rintro ⟨h₁,h₂⟩
        rw [hxy h₁] at h₂
        cases h : y.2 <;> simp [h] at h₂
      exact if_neg hn

theorem freeBasis_of : S5.FreeBasis (FreeGroup.of : ι → FreeGroup ι) := by
  classical
  intro x
  refine ⟨x.toWord, ⟨?_,by rw [read_of,FreeGroup.mk_toWord]⟩, ?_⟩
  · apply List.chain'_iff_forall_rel_of_append_cons_cons.mpr
    rintro ⟨i,s⟩ ⟨j,t⟩ l r h (hij : i = j)
    subst j
    change s = t
    by_contra hn
    have ht : t = !s := by cases s <;> cases t <;> simp_all
    subst t
    exact FreeGroup.reduce.not ((FreeGroup.reduce_toWord x).trans h)
  · rintro l ⟨hl,rfl⟩
    rw [read_of,FreeGroup.toWord_mk,reduce_follows hl]

variable (D : GroupVNAData (FreeGroup ι))

theorem sign_comm (a : ι) :
    let P := positiveHalf (Semicircle.phase D.F (Semicircle.imag (D.U a)))
    P * S5.lam D (FreeGroup.of a) = S5.lam D (FreeGroup.of a) * P := by
  have hc : Semicircle.phase D.F (Semicircle.imag (D.U a)) * S5.lam D (FreeGroup.of a) =
      S5.lam D (FreeGroup.of a) * Semicircle.phase D.F (Semicircle.imag (D.U a)) := by
    exact congrArg Subtype.val (Semicircle.A_comm (D.U a) D.F).eq
  dsimp only [positiveHalf]
  rw [smul_mul_assoc,mul_smul_comm,add_mul,mul_add,one_mul,mul_one,hc]

theorem square_U (a : ι) :
    Ch16.U (Ch16.ambient D) a = S5.lam D (FreeGroup.of a)^2 := by
  rw [Ch16.ambient_U,Semicircle.power,show (2:ℤ) = ↑(2:ℕ) by rfl,zpow_natCast,sq,sq]
  rfl

theorem third_sign (a b : ι) :
    Ch16.triple D a b 2 = S5.lam D (FreeGroup.of a)^2 *
      (S5.lam D (FreeGroup.of b)^2 * Ch16.triple D a b 0 * star (S5.lam D (FreeGroup.of b)^2)) *
      star (S5.lam D (FreeGroup.of a)^2) := by
  unfold Ch16.triple
  rw [Ch16.X_C,Ch16.X_A,square_U,square_U]
  simp only [mul_assoc]

end Basis

omit [WStarAlgebra M] in
/-- The adjoint has the conjugate eigenvalue on the same vector. -/
theorem eigen_star {R w z : M} {lam : ℂ} (hR : star R * R = w) (hw : w*z = z)
    (he : R*z = lam • z) : star R*z = star lam • z := by
  by_cases hz : z = 0
  · simp [hz]
  have h : star R * (R*z) = z := by rw [← mul_assoc,hR,hw]
  have hnorm : star lam * lam = 1 := by
    apply smul_left_injective ℂ (show star z * z ≠ 0 from
      fun h0 => hz ((CStarRing.star_mul_self_eq_zero_iff _).mp h0))
    have eq : star (R*z)*(R*z) = star z*z := by rw [star_mul,mul_assoc,h]
    rw [he,star_smul,smul_mul_assoc,mul_smul_comm,smul_smul] at eq
    simpa only [one_smul] using eq
  rw [he,mul_smul_comm] at h
  calc
    _ = (star lam * lam) • (star R * z) := by rw [hnorm,one_smul]
    _ = _ := by rw [mul_smul,h]

/-- S2 controls every singleton of the real part in w-f. This supplies
the internal eigenvector test in the Chapter 16 transfer theorem. -/
theorem pair_eigen_zero {w f p q z : M} (hw : Projection w) (hp : Piece p w)
    (hq : Piece q w) (hf : Piece f w)
    (hd : ∀ t : ℝ, comp (w-f) (F.spectral (pairT w f p q) {t}) = 0)
    (lam : ℂ) (hz : (w-f)*z = z)
    (he : Ch16.reflectIn w p * Ch16.reflectIn w q * z = lam • z) : z = 0 := by
  let R := Ch16.reflectIn w p * Ch16.reflectIn w q
  have hR : star R * R = w := by
    obtain ⟨ha,sa,aa⟩ := Ch16.reflection_in_corner hw hp
    obtain ⟨hb,sb,bb⟩ := Ch16.reflection_in_corner hw hq
    unfold R
    rw [star_mul,sa,sb,mul_assoc,← mul_assoc (Ch16.reflectIn w p),aa,hb.1,bb]
  have hwz : w*z = z := by rw [← hz,← mul_assoc,(hf.compl hw).left]
  have hs := eigen_star hR hwz he
  have hl : lam + star lam = (lam.re : ℂ) + (lam.re : ℂ) := by
    apply Complex.ext <;> simp [Complex.star_def]
  have hr : pairReal w p q * z = (lam.re : ℂ) • z := by
    change (1/2:ℝ) • (R + star R) * z = _
    change R*z = lam • z at he
    rw [smul_mul_assoc,add_mul,he,hs,← add_smul,hl,add_smul,
      ← two_smul ℝ,smul_smul,one_div,inv_mul_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]
  apply no_eigen F (pairT_sa hw hf p q) lam.re (hd _) hz
  rw [pairT,comp,mul_assoc _ (w-f),hz,mul_assoc,hr,mul_smul_comm,hz]

/-! ## Chapters 2–4 inside the reflection algebra -/

/-- Free symmetries in a possibly larger algebra. There is no generation assumption. -/
structure LocalTriple (F : II1 M) where
  X₀ : Fin 3 → M
  hX₀ : SymInput F.tr X₀
  free_words : ∀ l : List (Fin 3), l ≠ [] → l.Chain' (· ≠ ·) →
    F.tau (l.map X₀).prod = 0

/- S2 takes a generating triple even in the lemmas before ambient_dense.
Recheck only the needed dependency tree with the three projections above.
The kernel checks both the new statements and the translated proof terms.
In particular there is no translation for FreeTriple.dense. -/
open Lean Elab Command in
set_option maxHeartbeats 8000000 in
set_option Elab.async false in
run_cmd
  let src := `Compression.LowerFive.Ch02_03_04
  let dst := `Compression.LowerFive.PreMain.Relative
  let env ← getEnv
  let mut names : NameMap Name := {}
  for (n,m) in [(``FreeTriple,``LocalTriple), (``FreeTriple.X₀,``LocalTriple.X₀),
      (``FreeTriple.hX₀,``LocalTriple.hX₀), (``FreeTriple.free_words,``LocalTriple.free_words)] do
    names := names.insert n m
  let rec visit (fuel : Nat) (n : Name) (ns : NameMap Name) : CommandElabM (NameMap Name) := do
    if ns.contains n then return ns
    if n == ``FreeTriple.dense then throwError "Generation required by S2"
    if !src.isPrefixOf n then return ns
    let some c := env.find? n | throwError "Unknown declaration {n}"
    if !c.type.containsConst (· == ``FreeTriple) then return ns
    let fuel+1 := fuel | throwError "S2 dependency depth exceeded at {n}"
    let mut ns := ns
    for dep in c.getUsedConstantsAsSet do
      ns ← visit fuel dep ns
    let rename (e : Expr) := e.replace fun
      | .const d us => (ns.find? d).map (fun d' => mkConst d' us)
      | _ => none
    let name := n.replacePrefix src dst
    match c with
    | .thmInfo t =>
      liftCoreM <| addDecl (.thmDecl
        { t with name, all := [name], type := rename t.type, value := rename t.value })
    | .defnInfo d =>
      unless d.safety == .safe do throwError "Invalid S2 definition {n}"
      liftCoreM <| addDecl (.defnDecl
        { d with name, all := [name], type := rename d.type, value := rename d.value })
    | _ => throwError "Unexpected kind of S2 declaration {n}"
    return ns.insert n name
  for n in [``concrete_proximity, ``concrete_free, ``rows_orth, ``rowA_kill, ``rowB_spec,
      ``ambient_compatible, ``ambient_diagonal, ``ambient_relative, ``small_le_corner,
      ``corner_le_small, ``rows_compression_atomless, ``rows_T_atomless] do
    names ← visit 500 n names

namespace Relative

variable (T : LocalTriple F) (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

/-- The bounded part of the L²-closed algebra generated by the original three signs. -/
def algebra := closureAlg F (StarAlgebra.adjoin ℂ (Set.range T.X₀))

theorem inside :
    cornerW T e he hu ∈ algebra T ∧ ∀ i, rows T e he hu i ∈ algebra T := by
  let N := algebra T
  have hn : Closed₂ F N := closureAlg_closed F _
  have hX (i : Fin 3) : T.X₀ i ∈ N :=
    mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ ⟨i,rfl⟩)
  have first : originalAlgebra T ≤ N := by
    apply closed_le hn
    apply StarAlgebra.adjoin_le
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl|rfl
    · exact hX 0
    exact hX 1
  have hp := (pair_in_original T e he hu).trans first
  obtain ⟨hE,hA,hB,_⟩ := pairAlgebra_mem T e he hu
  have hE' := hp hE
  refine ⟨N.sub_mem N.one_mem hE', ?_⟩
  intro i
  fin_cases i
  · exact hp hA
  · exact hp hB
  have hC : originalQ T 2 ∈ N := by
    unfold originalQ positiveHalf
    rw [← Complex.coe_smul]
    exact N.smul_mem (N.add_mem N.one_mem (hX 2)) _
  exact N.sub_mem hC (hn.ls (N.mul_mem hC hE'))

/-- Restrict the density step to y in the generated algebra. -/
theorem generated_inside {y : M} (hy : y ∈ algebra T) (hw : InCorner (cornerW T e he hu) y) :
    Generated F (cornerAlg T e he hu) y := by
  let D := ambientColors T e he hu
  have hin : algebra T ≤ closureAlg F (colorsAlg D) := by
    apply closed_le (closureAlg_closed F _)
    apply le_trans _ (sub_closure F _)
    apply StarAlgebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    fin_cases i
    · exact color_mem (D:=D) (i:=false) (mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp)))
    · exact color_mem (D:=D) (i:=false) (mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp)))
    · exact color_mem (D:=D) (i:=true) (mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp)))
  have h := generated_compression (ambient_compatible T e he hu)
    (ambient_diagonal T e he hu) (ambient_relative T e he hu)
    (small_le_corner T e he hu) (corner_le_small T e he hu) (hin hy)
  unfold cornerW at hw
  rwa [comp,hw.1,hw.2] at h

theorem pair_inside (i j : Fin 3) {y : M} (hy : y ∈ algebra T)
    (hw : InCorner (cornerW T e he hu) y) :
    let w := cornerW T e he hu
    let q := rows T e he hu
    Generated F (closureAlg F (StarAlgebra.adjoin ℂ ({w,q i,q j} : Set M))) y := by
  have hd := ambient_diagonal T e he hu
  obtain ⟨hw',ht⟩ := cornerW_spec T e he hu
  dsimp only
  rw [← pair_alphabet]
  apply alphabet_generated hw' (by rw [cornerW,sub_sub_cancel]; exact hd.2.1) hd.2.2.1
    (fun k => (rows_spec T e he hu k).1) (p:=↑((1-bias e)/2)) _ (rows_free T e he hu) _
    (generated_inside T e he hu hy hw)
  intro k
  rw [(rows_spec T e he hu k).2,ht,mul_comm]
  exact_mod_cast (mass_balance e hu).symm

/-- Produce the internal kernel slice, eigenvector test and commutant conclusion
for the transfer. Only the commutant conclusion needs y in the smaller algebra. -/
theorem internal_pair (i j : Fin 3) (hij : i ≠ j) :
    let w := cornerW T e he hu
    let q := rows T e he hu
    let R := Ch16.reflectIn w (q i) * Ch16.reflectIn w (q j)
    ∃ f ∈ algebra T, Piece f w ∧ F.tr f = e ∧ q i*f = 0 ∧ q j*f = 0 ∧
      (∀ lam : ℂ, ∀ z ∈ algebra T, (w-f)*z = z → R*z = lam • z → z = 0) ∧
      (∀ z ∈ algebra T, InCorner (w-f) z → z*R = R*z →
        InL2Closure F (StarAlgebra.adjoin ℂ ({w,q i,q j} : Set M)) z) := by
  let w := cornerW T e he hu
  let q := rows T e he hu
  let A := closureAlg F (StarAlgebra.adjoin ℂ ({w,q i,q j} : Set M))
  have hA : Closed₂ F A := closureAlg_closed F _
  obtain ⟨hw,htw⟩ := cornerW_spec T e he hu
  obtain ⟨hb,htb⟩ := rows_spec T e he hu i
  obtain ⟨hc,htc⟩ := rows_spec T e he hu j
  obtain ⟨f,hf,ht,h₁,h₂,_⟩ := rows_pair_f T e he hu i j hij
  have hw' : w ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hb' : q i ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hc' : q j ∈ A := mem_closure₂ F (StarAlgebra.subset_adjoin ℂ _ (by simp))
  have hdis := (compression_disjoint F hb.proj hc.proj
    (rows_compression_atomless T e he hu i j hij)).1
  have hf' := zero_piece_mem hA hw hb hc hf h₁ h₂ hdis
    (by rw [ht,htw,htb,htc]; ring) hw' hb' hc'
  have hfN : f ∈ algebra T := by
    obtain ⟨hwN,hqN⟩ := inside T e he hu
    exact zero_piece_mem (closureAlg_closed F _) hw hb hc hf h₁ h₂ hdis
      (by rw [ht,htw,htb,htc]; ring) hwN (hqN i) (hqN j)
  have hd := rows_T_atomless T e he hu i j hij hf ht h₁ h₂
  refine ⟨f,hfN,hf,ht,h₁,h₂,fun lam _ _ => pair_eigen_zero hw hb hc hf hd lam,?_⟩
  intro y hyN hy h
  have hz := hf.compl hw
  have hyw : InCorner w y :=
    ⟨by rw [← hy.1,← mul_assoc,hz.left],by rw [← hy.2,mul_assoc,hz.right]⟩
  have hR := commutes_real hw hb hc hyw h
  have hT : pairT w f (q i) (q j)*y = y*pairT w f (q i) (q j) := by
    change (w-f)*y=y ∧ y*(w-f)=y at hy
    change pairReal w (q i) (q j)*y=y*pairReal w (q i) (q j) at hR
    rw [pairT,comp,mul_assoc _ (w-f),hy.1,mul_assoc,hR,← mul_assoc,hy.1,
      ← mul_assoc y,← mul_assoc y,hy.2,← hR,mul_assoc,hy.2]
  have hs := pairT_sa hw hf (q i) (q j)
  have hm := pairT_mem hb hc hw hw' hb' hc' hf'
  have hk : InCorner (w-f) (pairT w f (q i) (q j)) := corner_comp hz.proj _
  exact diffuse_intertwiner hA hz.proj (A.sub_mem hw' hf') hs hs hm hm (hk.1.trans hk.2.symm)
    (diffuse_of_mass F hs hd) hy.1 hT (pair_inside T e he hu i j hyN hyw)

end Relative

/-! ## Transfer to the given free group factor -/

section Embedded
variable {ι : Type u} (D : GroupVNAData (FreeGroup ι)) {a b : ι} (hab : a ≠ b)
  (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12)

def embeddedTriple (hab : a ≠ b) : LocalTriple D.F :=
  ⟨Ch16.triple D a b, (Ch16.free_reflections D hab).1, (Ch16.free_reflections D hab).2⟩

theorem embedded_algebra :
    (Relative.algebra (embeddedTriple D hab) : Set D.M) = Ch16.subalg D a b :=
  Set.ext fun _ => (Ch16.subalg_eq_adjoin D hab).symm

/-- The data live on D.M throughout. Only the two final fields invoke
the transfer from the reflection algebra to the ambient factor. -/
def buildWitnessInSubfactor (hab : a ≠ b) (e : ℝ) (he : 0 < e) (hu : e ≤ (10:ℝ)⁻¹ ^ 12) :
    CommonPieceWitness D.F e := by
  let T := embeddedTriple D hab
  let w := Relative.cornerW T e he hu
  let q := Relative.rows T e he hu
  have hw : Projection w := (Relative.cornerW_spec T e he hu).1
  have hq (i) : Piece (q i) w := (Relative.rows_spec T e he hu i).1
  have mem : w ∈ Ch16.subalg D a b ∧ ∀ i, q i ∈ Ch16.subalg D a b := by
    rw [← embedded_algebra D hab]
    exact Relative.inside T e he hu
  have h := Relative.concrete_free D.F T e he hu
  refine {
    he_pos := he
    he_le := hu
    E := Relative.topE T e he hu
    f := Relative.topF T e he hu
    w := w
    q := q
    Q := Relative.inputs T e he hu
    X := Relative.reflections T e he hu
    projE := h.1
    projf := h.2.2.1.proj
    projq := fun i => (hq i).proj
    trE := h.2.1
    trf := h.2.2.2.1
    w_def := rfl
    f_in_w := h.2.2.1
    orth_Eq := Relative.rows_orth T e he hu
    trq := fun i => (h.2.2.2.2.1 i).2
    Q_def := fun _ => rfl
    X_def := fun _ => rfl
    hX := h.2.2.2.2.2.1
    free_q := h.2.2.2.2.2.2.1
    pair_f := h.2.2.2.2.2.2.2
    pair_commutant_in_subalg := Ch16.pair_commutant_field D hab hw hq mem.1 mem.2 ?_
    antidiag_perp_zero := Ch16.antidiag_perp_field D hab hw (fun i => (hq i).proj) mem.1 mem.2 ?_
  }
  · rw [← embedded_algebra D hab]
    exact Relative.internal_pair T e he hu
  · intro H y I _ hs hm hI ha hy hyw ho hanti
    rw [← embedded_algebra D hab] at hy
    exact antidiagonal_zero hI.measurableSet hs hm ha
      (Relative.generated_inside T e he hu hy hyw) ho hanti

theorem embedded_rows :
    let T := embeddedTriple D hab
    let W := buildWitnessInSubfactor D hab e he hu
    let B := Relative.originalQ T 1
    let C := Relative.originalQ T 2
    let U := S5.lam D (FreeGroup.of a)
    let V := S5.lam D (FreeGroup.of b)
    S5.Rows W B C ∧ D.F.tr B = 1/2 ∧ W.Q 0 * U = U * W.Q 0 ∧ B * V = V * B ∧
      S5.sym C = U^2 * (V^2 * S5.sym (W.Q 0) * star (V^2)) * star (U^2) := by
  let T := embeddedTriple D hab
  let W := buildWitnessInSubfactor D hab e he hu
  have prox := Relative.concrete_proximity D.F T e he hu
  dsimp only [pairT] at prox
  rw [sub_sub (1:D.M) (Relative.topE T e he hu) (Relative.topF T e he hu)] at prox
  obtain ⟨_,_,_,_,hQ,hL,hx,hd,hp⟩ := prox
  have hl := Relative.topL_spec T e he hu
  have h₀ : W.Q 0 = positiveHalf (Ch16.triple D a b 0) := hQ
  have first : Ch16.triple D a b 0 = Semicircle.phase D.F (Semicircle.imag (D.U a)) :=
    (Ch16.X_A (Ch16.ambient D) a b).trans (Ch16.ambient_A D a)
  have second : Ch16.triple D a b 1 = Semicircle.phase D.F (Semicircle.imag (D.U b)) :=
    (Ch16.X_B (Ch16.ambient D) a b).trans (Ch16.ambient_A D b)
  refine ⟨original_rows W (Relative.originalQ T 0) _ _ (Relative.originalQ_proj T 0)
    (Relative.originalQ_proj T 1) (Relative.originalQ_proj T 2) (Relative.originalQ_tr T 2)
    (Relative.topE_spec T e he hu).1 hl.1 hl.2.2.2.1 (Relative.original_atomless T 0 1 (by decide))
    (Relative.rowA_kill T e he hu) (Relative.rowB_spec T e he hu).2.2.2.1 hL hx hd hp,
    Relative.originalQ_tr T 1, ?_, ?_, ?_⟩
  · dsimp only
    rw [h₀,first]
    exact sign_comm D a
  · dsimp only [Relative.originalQ,embeddedTriple]
    rw [second]
    exact sign_comm D b
  · dsimp only [Relative.originalQ,embeddedTriple]
    rw [h₀,sym_positiveHalf,sym_positiveHalf]
    exact third_sign D a b

end Embedded

/-- Two specified generators of a countable free basis. -/
theorem freeGroup_exact_five_of_microstates
    {ι : Type u} [Countable ι] (a b : ι) (hab : a ≠ b)
    (D : GroupVNAData (FreeGroup ι))
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12)
    (hMicro : MicrostatesKerLowerBound D.F (Classical.choice (FactsV2.tensorOpExists D.F))
      (S5.pairGen D FreeGroup.of a b) 2) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (n : ℕ) (E : Fin n → D.M), Row X_e 1 E → 5 ≤ n) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F := by
  let T := embeddedTriple D hab
  let W := buildWitnessInSubfactor D hab e he_pos he_le
  obtain ⟨o,ht,h₁,h₂,h₃⟩ := embedded_rows D hab e he_pos he_le
  exact ⟨W.X, W.hX, Bridge345.no_row_four_of_freeGroup_microstates D FreeGroup.of a b
    freeBasis_of hab e W (Relative.originalQ T 1) (Relative.originalQ T 2)
    o ht h₁ h₂ h₃ hMicro⟩

theorem freeGroup_fin_exact_five_of_microstates
    (n : ℕ) (hn : 2 ≤ n) (D : GroupVNAData (FreeGroup (Fin n)))
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12)
    (hMicro : MicrostatesKerLowerBound D.F (Classical.choice (FactsV2.tensorOpExists D.F))
      (S5.pairGen D FreeGroup.of ⟨0,by omega⟩ ⟨1,by omega⟩) 2) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (m : ℕ) (E : Fin m → D.M), Row X_e 1 E → 5 ≤ m) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F :=
  freeGroup_exact_five_of_microstates ⟨0,by omega⟩ ⟨1,by omega⟩
    (fun h => Nat.zero_ne_one (congrArg Fin.val h)) D e he_pos he_le hMicro

theorem freeGroup_nat_exact_five_of_microstates
    (D : GroupVNAData (FreeGroup ℕ))
    (e : ℝ) (he_pos : 0 < e) (he_le : e ≤ (10 : ℝ)⁻¹ ^ 12)
    (hMicro : MicrostatesKerLowerBound D.F (Classical.choice (FactsV2.tensorOpExists D.F))
      (S5.pairGen D FreeGroup.of 0 1) 2) :
    ∃ X_e : Fin 3 → D.M,
      SymInput D.F.tr X_e ∧
      ¬ OrdinaryZero X_e 4 ∧
      (∀ (m : ℕ) (E : Fin m → D.M), Row X_e 1 E → 5 ≤ m) ∧
      EqualZero D.F.tr X_e 5 ∧ Bridge345.ExactFiveFactor D.F :=
  freeGroup_exact_five_of_microstates 0 1 Nat.zero_ne_one D e he_pos he_le hMicro

#v2_audit sym_positiveHalf
#v2_audit trace_cut
#v2_audit original_rows
#v2_audit witness_rows
#v2_audit freeTriple_exact_five_of_microstates
#v2_audit freeZ2Triple_exact_five_of_microstates
#v2_audit freeZ2Triple_canonical_of_microstates
#v2_audit exists_freeZ2Triple_exact_five_of_microstates
#v2_audit read_of
#v2_audit reduce_follows
#v2_audit freeBasis_of
#v2_audit sign_comm
#v2_audit square_U
#v2_audit third_sign
#v2_audit eigen_star
#v2_audit pair_eigen_zero
#v2_audit Relative.inside
#v2_audit Relative.generated_inside
#v2_audit Relative.pair_inside
#v2_audit Relative.internal_pair
#v2_audit embeddedTriple
#v2_audit embedded_algebra
#v2_audit buildWitnessInSubfactor
#v2_audit embedded_rows
#v2_audit freeGroup_exact_five_of_microstates
#v2_audit freeGroup_fin_exact_five_of_microstates
#v2_audit freeGroup_nat_exact_five_of_microstates

end Compression.LowerFive.PreMain
