import LowerFive.Spec
import LowerFive.Mathlib.GroupTheory.FreeGroup.Reduce
import LowerFive.Mathlib.GroupTheory.CoprodI
import Mathlib.Algebra.Group.PUnit
import Mathlib.Data.ZMod.Basic

/-! V03. The group factor of a countable ICC group. Reduced words use
`Monoid.CoprodI.Word`, including its normal form equivalence. -/
noncomputable section
namespace Compression.LowerFive
open Book Library Monoid CoprodI
universe u v

axiom FactsV2.groupVNAExists {Γ : Type u} [Group Γ] [Countable Γ] :
    IsICC Γ → Nonempty (GroupVNAData Γ)

/-- The trivial group cannot be used to obtain an II₁ factor via V03. -/
theorem FactsV2.not_isICC_punit : ¬ IsICC PUnit := by
  intro h
  obtain ⟨a, b, hab⟩ := h.1.exists_pair_ne
  exact hab (Subsingleton.elim a b)

/-- No finite group satisfies `IsICC`. -/
theorem FactsV2.not_isICC_finite (Γ : Type u) [Group Γ] [Finite Γ] : ¬ IsICC Γ := by
  intro h
  letI : Nontrivial Γ := h.1
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  exact h.2 g hg (Set.toFinite _)

/-- No abelian group satisfies `IsICC`. -/
theorem FactsV2.not_isICC_abelian (Γ : Type u) [CommGroup Γ] : ¬ IsICC Γ := by
  intro h
  letI : Nontrivial Γ := h.1
  obtain ⟨g, hg⟩ := exists_ne (1 : Γ)
  apply h.2 g hg
  apply (Set.finite_singleton g).subset
  rintro x ⟨k, rfl⟩
  simp [mul_comm k g, mul_assoc]

section Growth
variable {Γ : Type u} [Group Γ]

theorem icc_of_growth (d : Γ → ℕ) (hnt : Nontrivial Γ)
    (grow : ∀ x : Γ, x ≠ 1 → ∃ y : Γ, d x < d (y * x * y⁻¹)) : IsICC Γ := by
  refine ⟨hnt, ?_⟩
  intro x hx hf
  let S := {z : Γ | ∃ g, z = g * x * g⁻¹}
  have hs : S.Nonempty := ⟨x, 1, by simp⟩
  obtain ⟨z, ⟨g, rfl⟩, hz⟩ := Set.exists_max_image S d hf hs
  have hn : g * x * g⁻¹ ≠ 1 := by
    intro h
    apply hx
    simpa [mul_assoc] using congrArg (fun z => g⁻¹ * z * g) h
  obtain ⟨y, hy⟩ := grow _ hn
  have hm : y * (g * x * g⁻¹) * y⁻¹ ∈ S := ⟨y*g, by simp [mul_assoc]⟩
  exact not_le_of_gt hy (hz _ hm)

theorem IsICC.of_equiv {Δ : Type v} [Group Δ] (e : Γ ≃* Δ) (h : IsICC Δ) : IsICC Γ := by
  obtain ⟨a, b, hab⟩ := h.1.exists_pair_ne
  refine ⟨nontrivial_of_ne (e.symm a) (e.symm b) (e.symm.injective.ne hab), ?_⟩
  intro x hx hf
  apply h.2 (e x) (fun he => hx (e.injective (he.trans (map_one e).symm)))
  apply (hf.image e).subset
  rintro z ⟨y, rfl⟩
  exact ⟨_, ⟨e.symm y, rfl⟩, by simp⟩

theorem coprod_nontrivial {α : Type u} {G : α → Type v} [∀ i, Group (G i)]
    (i : α) (x : G i) (hx : x ≠ 1) : Nontrivial (CoprodI G) :=
  nontrivial_of_ne _ _ ((CoprodI.of_injective (M := G) i).ne hx)

variable {α : Type u} {G : α → Type v} [∀ i, Group (G i)] [DecidableEq α]
  [∀ i, DecidableEq (G i)]

def syllables (x : CoprodI G) := (Word.equiv x).toList.length

theorem word_prod_normal (w : Word G) : Word.equiv w.prod = w :=
  Word.equiv.apply_symm_apply w

theorem word_normal_prod (x : CoprodI G) : (Word.equiv x).prod = x :=
  Word.equiv.symm_apply_apply x

theorem syllables_prod {i j : α} (w : NeWord G i j) :
    syllables w.prod = w.toList.length := by
  rw [syllables, NeWord.prod, word_prod_normal]
  rfl

theorem neWord_exists (x : CoprodI G) (hx : x ≠ 1) :
    ∃ i j, ∃ (w : NeWord G i j), w.prod = x := by
  have h : Word.equiv x ≠ Word.empty := fun e =>
    hx ((word_normal_prod x).symm.trans (congrArg Word.prod e))
  obtain ⟨i,j,w,hw⟩ := NeWord.of_word _ h
  exact ⟨i,j,w, by rw [NeWord.prod, hw, word_normal_prod]⟩

theorem grow_disjoint {i j k : α} (w : NeWord G i j) (x : G k)
    (h : x ≠ 1) (hi : k ≠ i) (hj : j ≠ k) :
    ∃ y, syllables w.prod < syllables (y * w.prod * y⁻¹) := by
  let a : NeWord G k k := .singleton x h
  refine ⟨a.prod, ?_⟩
  rw [← NeWord.inv_prod, ← NeWord.append_prod (hne := hi), ← NeWord.append_prod (hne := hj),
    syllables_prod, syllables_prod]
  simp [a, NeWord.inv]
  omega

omit [DecidableEq α] [∀ i, DecidableEq (G i)] in
theorem replace_length {i j : α} (w : NeWord G i j) (x : G i) (h : x ≠ 1) :
    (w.replaceHead x h).toList.length = w.toList.length := by
  induction w <;> simp [NeWord.replaceHead, *]

theorem grow_end {i j : α} (w : NeWord G i j) (x : G i)
    (h : x ≠ 1) (hh : x * w.head ≠ 1) (hj : j ≠ i) :
    ∃ y, syllables w.prod < syllables (y * w.prod * y⁻¹) := by
  let a : NeWord G i i := .singleton x h
  refine ⟨a.prod, ?_⟩
  have he : a.prod * w.prod * a.prod⁻¹ = ((w.mulHead x hh).append hj a.inv).prod := by
    simp only [NeWord.append_prod, NeWord.mulHead_prod, NeWord.inv_prod, a,
      NeWord.prod_singleton]
  rw [he, syllables_prod, syllables_prod]
  simp [NeWord.mulHead, replace_length, a, NeWord.inv]

end Growth

abbrev Two := Multiplicative (ZMod 2)
def flip2 : Two := Multiplicative.ofAdd 1
theorem flip2_ne : flip2 ≠ 1 := by decide
theorem flip2_sq : flip2 * flip2 = 1 := by decide
theorem eq_flip2 (x : Two) (hx : x ≠ 1) : x = flip2 := by
  have h : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
  exact congrArg Multiplicative.ofAdd (h x.toAdd hx)

abbrev Z2TripleGroup := CoprodI (fun _ : Fin 3 => Two)
def reflection (i : Fin 3) : Z2TripleGroup := CoprodI.of (i := i) flip2

theorem reflection_sq (i : Fin 3) : reflection i * reflection i = 1 := by
  rw [reflection, ← map_mul, flip2_sq, map_one]

instance countableTriple : Countable Z2TripleGroup := by
  have hi : Function.Injective (fun x : Z2TripleGroup => (Word.equiv x).toList) :=
    fun _ _ h => Word.equiv.injective (Word.ext h)
  exact hi.countable

theorem z2TripleICC : IsICC Z2TripleGroup := by
  refine icc_of_growth syllables (coprod_nontrivial 0 flip2 flip2_ne) ?_
  intro x hx
  obtain ⟨i,j,w,rfl⟩ := neWord_exists x hx
  have h : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ b ≠ c := by decide
  obtain ⟨k, hi, hj⟩ := h i j
  exact grow_disjoint w (k := k) flip2 flip2_ne hi hj

def tripleWord (l : List (Fin 3)) (hl : l.Chain' (· ≠ ·)) : Word (fun _ : Fin 3 => Two) where
  toList := l.map fun i => ⟨i,flip2⟩
  ne_one := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    exact flip2_ne
  chain_ne := (List.chain'_map _).mpr hl

theorem reflection_reduced (l : List (Fin 3)) (hne : l ≠ []) (hl : l.Chain' (· ≠ ·)) :
    (l.map reflection).prod ≠ 1 := by
  have h : (tripleWord l hl).prod = (l.map reflection).prod := by
    rw [Word.prod, tripleWord]
    simp only [List.map_map]
    rfl
  rw [← h]
  intro e
  have hw : tripleWord l hl = Word.empty := Word.equiv.symm.injective e
  have hnil := congrArg Word.toList hw
  simp [tripleWord] at hnil
  exact hne hnil

def letters (x : Z2TripleGroup) := (Word.equiv x).toList.map Sigma.fst

theorem letters_prod (x : Z2TripleGroup) : ((letters x).map reflection).prod = x := by
  rw [letters, List.map_map]
  conv_rhs => rw [← word_normal_prod x]
  unfold Word.prod
  congr 1
  apply List.map_congr_left
  intro a ha
  dsimp [reflection]
  rw [eq_flip2 _ ((Word.equiv x).ne_one a ha)]

instance freeCountable (α : Type u) [Countable α] : Countable (FreeGroup α) := by
  classical
  exact FreeGroup.toWord_injective.countable

theorem free_of_zpow_ne {α : Type u} (i : α) (k : ℤ) (hk : k ≠ 0) :
    (FreeGroup.of i) ^ k ≠ 1 := by
  intro h
  let f := FreeGroup.lift (fun _ : α => Multiplicative.ofAdd (1 : ℤ))
  have e := congrArg f h
  rw [map_one f, map_zpow f, show f (FreeGroup.of i) = Multiplicative.ofAdd (1 : ℤ)
    from FreeGroup.lift.of] at e
  have he := congrArg Multiplicative.toAdd e
  apply hk
  simpa using he

theorem freeGroupICC {α : Type u} (h2 : ∃ a b : α, a ≠ b) : IsICC (FreeGroup α) := by
  classical
  obtain ⟨a,b,h⟩ := h2
  let t := FreeGroup.of ()
  have ht : t ≠ 1 := by simp [t]
  apply IsICC.of_equiv freeGroupEquivCoprodI
  refine icc_of_growth syllables (coprod_nontrivial a t ht) ?_
  intro x hx
  obtain ⟨i,j,w,rfl⟩ := neWord_exists x hx
  by_cases e : i = j
  · subst j
    by_cases hi : a = i
    · subst a
      exact grow_disjoint w (k := b) t ht h.symm h
    exact grow_disjoint w (k := a) t ht hi (Ne.symm hi)
  by_cases hh : t * w.head = 1
  · have ht' : t*t ≠ 1 := by simpa [t, sq] using free_of_zpow_ne () 2 (by decide)
    exact grow_end w (t*t) ht' (by rw [mul_assoc, hh, mul_one]; exact ht) (Ne.symm e)
  exact grow_end w t ht hh (Ne.symm e)

theorem freeGroupICC_cardinal (α : Type u) (h : 2 ≤ Cardinal.mk α) : IsICC (FreeGroup α) :=
  freeGroupICC (Cardinal.two_le_iff.mp h)

theorem freeGroupFactor (ι : Type u) [Countable ι] (h2 : ∃ a b : ι, a ≠ b) :
    Nonempty (GroupVNAData (FreeGroup ι)) :=
  FactsV2.groupVNAExists (freeGroupICC h2)

def GroupVNAData.U {ι : Type u} (G : GroupVNAData (FreeGroup ι)) (i : ι) :=
  G.lam (FreeGroup.of i)

theorem GroupVNAData.haar {ι : Type u} (G : GroupVNAData (FreeGroup ι)) (i : ι)
    (k : ℤ) (hk : k ≠ 0) : G.F.tau ((G.U i ^ k : unitary G.M) : G.M) = 0 := by
  rw [GroupVNAData.U, ← map_zpow]
  exact G.tau_lam_ne _ (free_of_zpow_ne i k hk)

def GroupVNAData.rep {Γ : Type u} [Group Γ] (G : GroupVNAData Γ) : Γ →* G.M :=
  (unitary G.M).subtype.comp G.lam

theorem GroupVNAData.rep_inv {Γ : Type u} [Group Γ] (G : GroupVNAData Γ) (x : Γ) :
    G.rep x⁻¹ = star (G.rep x) := by
  change (G.lam x⁻¹ : G.M) = star (G.lam x : G.M)
  rw [map_inv]
  rfl

def GroupVNAData.triple (G : GroupVNAData Z2TripleGroup) : FreeTriple G.F where
  X₀ := G.rep ∘ reflection
  hX₀ := by
    intro i
    have hi : reflection i ≠ 1 := by
      simpa using reflection_reduced [i] (by simp) (by simp)
    have hi' : (reflection i)⁻¹ = reflection i := inv_eq_of_mul_eq_one_right (reflection_sq i)
    refine ⟨?_, ?_, ?_⟩
    · exact (G.rep_inv _).symm.trans (congrArg G.rep hi')
    · simp only [Function.comp_apply, ← map_mul, reflection_sq, map_one]
    · exact congrArg Complex.re (G.tau_lam_ne _ hi)
  free_words := by
    intro l hn hc
    rw [← List.map_map, List.prod_hom]
    exact G.tau_lam_ne _ (reflection_reduced l hn hc)
  dense := by
    classical
    intro x ε hε
    obtain ⟨s,c,hs⟩ := G.dense x ε hε
    let e : Z2TripleGroup ↪ List (Fin 3) :=
      ⟨letters, fun x y h => by rw [← letters_prod x, h, letters_prod]⟩
    refine ⟨s.map e, fun l => c (l.map reflection).prod, ?_⟩
    rw [Finset.sum_map]
    simp only [e, Function.Embedding.coeFn_mk, ← List.map_map, List.prod_hom, letters_prod]
    exact hs

theorem freeZ2TripleFactor :
    ∃ (P : Type) (_ : CStarAlgebra P) (_ : WStarAlgebra P) (F : II1 P), Nonempty (FreeTriple F) := by
  obtain ⟨G⟩ := FactsV2.groupVNAExists z2TripleICC
  exact ⟨G.M, G.cstar, G.wstar, G.F, ⟨G.triple⟩⟩

end Compression.LowerFive
