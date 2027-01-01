import LowerFive.S6_Lifting

/-! The two word laws needed for bounded lifting. For a free group the
sampling maps can be trivial on all generators outside a finite subset. -/
noncomputable section
namespace Compression.LowerFive.Ch06
open Compression Compression.Book Compression.Library StarPoly Filter Topology
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000
universe u v
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M] {F : II1 M} {T : TensorOpData F}
  {n m k N : ℕ} {hN : 0 < N}

open scoped Matrix.L2OpNorm

variable {α : Type v} {s : α → ℕ} {L : Filter α}

omit [WStarAlgebra M] in
theorem unit_bound {a : M} (h : star a*a = 1) : ‖a‖ ≤ 1 := by
  have h1 := CStarRing.norm_star_mul_self (x := (1:M))
  rw [star_one,one_mul] at h1
  have h2 := CStarRing.norm_star_mul_self (x := a)
  rw [h] at h2
  have hu : ‖(1:M)‖ ≤ 1 := by nlinarith
  nlinarith

theorem trn_one (hn : 0 < n) : trn (1 : Mat n) = 1 := by
  have h : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [trn, Matrix.trace_one, Fintype.card_fin, div_self h]

def symWords (G : FreeTriple F) (X : ∀ i, Fin 3 → Mat (s i)) (x : M) (Y : ∀ i, Mat (s i)) :=
  ∃ w : List (Fin 3), x = (w.map G.X₀).prod ∧ Y = fun i => (w.map (X i)).prod

def Reflections (X : ∀ i, Fin 3 → Mat (s i)) :=
  ∀ i j, star (X i j) = X i j ∧ X i j * X i j = 1

def ReflectionMoments (L : Filter α) (X : ∀ i, Fin 3 → Mat (s i)) :=
  ∀ w : List (Fin 3), w ≠ [] → w.Chain' (· ≠ ·) →
    Tendsto (fun i => trn (w.map (X i)).prod) L (𝓝 0)

theorem word_reduce (w : List (Fin 3)) :
    ∃ t : List (Fin 3), t.Chain' (· ≠ ·) ∧
    ∀ {A : Type u} [Monoid A] (x : Fin 3 → A), (∀ j, x j * x j = 1) →
      (w.map x).prod = (t.map x).prod := by
  induction w with
  | nil => exact ⟨[], by simp, fun _ _ => rfl⟩
  | cons j w ih =>
    obtain ⟨t,ht,he⟩ := ih
    cases t with
    | nil =>
      refine ⟨[j], by simp, ?_⟩
      intro A _ x hx
      rw [List.map_cons,List.prod_cons,he x hx]; rfl
    | cons k t =>
      by_cases h : j = k
      · subst k
        refine ⟨t,?_,?_⟩
        · cases t with
          | nil => simp
          | cons i t => exact (List.chain'_cons.mp ht).2
        intro A _ x hx
        rw [List.map_cons,List.prod_cons,he x hx,List.map_cons,List.prod_cons,← mul_assoc,
          hx,one_mul]
      · refine ⟨j::k::t,List.chain'_cons.mpr ⟨h,ht⟩,?_⟩
        intro A _ x hx
        rw [List.map_cons,List.prod_cons,he x hx]; rfl

omit [WStarAlgebra M] in
theorem word_star (x : Fin 3 → M) (hx : ∀ j, star (x j) = x j) (w : List (Fin 3)) :
    star (w.map x).prod = (w.reverse.map x).prod := by
  induction w with
  | nil => simp
  | cons j w ih => simp [ih,hx]

omit [WStarAlgebra M] in
theorem word_unit (x : Fin 3 → M) (hx : ∀ j, star (x j) = x j ∧ x j*x j = 1)
    (w : List (Fin 3)) : star (w.map x).prod * (w.map x).prod = 1 := by
  induction w with
  | nil => simp
  | cons j w ih =>
    rw [List.map_cons,List.prod_cons,star_mul,(hx j).1,mul_assoc,
      ← mul_assoc (x j), (hx j).2,one_mul,ih]

theorem sym_law (G : FreeTriple F) {X : ∀ i, Fin 3 → Mat (s i)} (hX : Reflections X)
    (hn : ∀ᶠ i in L, 0 < s i) (hw : ReflectionMoments L X) : WordLaw F L (symWords G X) := by
  refine ⟨⟨[],rfl,rfl⟩,?_,?_,?_⟩
  · rintro _ _ _ _ ⟨w,rfl,rfl⟩ ⟨t,rfl,rfl⟩
    exact ⟨w++t, by simp, funext fun i => by simp⟩
  · rintro _ _ ⟨w,rfl,rfl⟩
    exact ⟨w.reverse,word_star _ (fun j => (G.hX₀ j).1) _,
      funext fun i => word_star _ (fun j => (hX i j).1) _⟩
  · rintro _ _ ⟨w,rfl,rfl⟩
    refine ⟨fun i => unit_bound (word_unit _ (hX i) _),?_⟩
    let z : Fin 3 → M × (∀ i, Mat (s i)) := fun j => (G.X₀ j, fun i => X i j)
    have hz (j) : z j * z j = 1 := Prod.ext (G.hX₀ j).2.1 (funext fun i => (hX i j).2)
    obtain ⟨t,ht,he⟩ := word_reduce w
    have eq := he z hz
    have h₁ (u : List (Fin 3)) : (u.map z).prod.1 = (u.map G.X₀).prod := by
      induction u with
      | nil => rfl
      | cons j u ih => simp only [List.map_cons,List.prod_cons,Prod.fst_mul,ih,z]
    have h₂ (u : List (Fin 3)) (i) : (u.map z).prod.2 i = (u.map (X i)).prod := by
      induction u with
      | nil => rfl
      | cons j u ih => simp only [List.map_cons,List.prod_cons,Prod.snd_mul,Pi.mul_apply,ih,z]
    have e1 := (h₁ w).symm.trans ((congrArg Prod.fst eq).trans (h₁ t))
    have e2 (i) := (h₂ w i).symm.trans ((congrArg (fun y => y.2 i) eq).trans (h₂ t i))
    simp only [e1,e2]
    by_cases h : t = []
    · subst t
      simp only [List.map_nil,List.prod_nil,F.one]
      exact tendsto_const_nhds.congr' (hn.mono fun i hi => (trn_one hi).symm)
    · rw [G.free_words t h ht]
      exact hw t h ht

theorem dense_of_words {ι : Type*} {S : M → (∀ i, Mat (s i)) → Prop}
    (f : ι → M) (g : ι → ∀ i, Mat (s i)) (h : ∀ j, S (f j) (g j))
    (hd : ∀ y ε, 0 < ε → ∃ (t : Finset ι) (c : ι → ℂ),
      F.n2 (y - ∑ j ∈ t, c j • f j) < ε) : DenseWords F S := by
  intro y ε hε
  obtain ⟨t,c,hc⟩ := hd y ε hε
  refine ⟨_,_,Hull.sum t (fun j => (Hull.word (h j)).smul (c j)),?_⟩
  rw [← neg_sub y,n2_neg]
  exact hc

theorem sym_dense (G : FreeTriple F) (X : ∀ i, Fin 3 → Mat (s i)) :
    DenseWords F (symWords G X) :=
  dense_of_words (fun w : List (Fin 3) => (w.map G.X₀).prod)
    (fun w i => (w.map (X i)).prod) (fun w => ⟨w,rfl,rfl⟩) G.dense

section Group
variable {Γ : Type u} [Group Γ]

def groupWords (D : GroupVNAData Γ) (U : ∀ i, Γ →* unitary (Mat (s i))) (x : D.M)
    (X : ∀ i, Mat (s i)) :=
  ∃ g : Γ, x = D.lam g ∧ X = fun i => (U i g : Mat (s i))

def GroupMoments (L : Filter α) (U : ∀ i, Γ →* unitary (Mat (s i))) :=
  ∀ g : Γ, g ≠ 1 → Tendsto (fun i => trn (U i g : Mat (s i))) L (𝓝 0)

theorem group_law (D : GroupVNAData Γ) {U : ∀ i, Γ →* unitary (Mat (s i))}
    (hn : ∀ᶠ i in L, 0 < s i) (hw : GroupMoments L U) : WordLaw D.F L (groupWords D U) := by
  refine ⟨⟨1,by simp,by simp; rfl⟩,?_,?_,?_⟩
  · rintro _ _ _ _ ⟨g,rfl,rfl⟩ ⟨h,rfl,rfl⟩
    exact ⟨g*h,by rw [map_mul]; rfl,funext fun i => by rw [map_mul]; rfl⟩
  · rintro _ _ ⟨g,rfl,rfl⟩
    exact ⟨g⁻¹,by rw [map_inv]; rfl,funext fun i => by rw [map_inv]; rfl⟩
  · rintro _ _ ⟨g,rfl,rfl⟩
    refine ⟨fun i => unit_bound (U i g).property.1,?_⟩
    by_cases hg : g = 1
    · subst g
      rw [D.tau_lam_one]
      exact tendsto_const_nhds.congr' (hn.mono fun i hi => by dsimp only; rw [map_one]; exact (trn_one hi).symm)
    · rw [D.tau_lam_ne g hg]
      exact hw g hg

theorem group_dense (D : GroupVNAData Γ) (U : ∀ i, Γ →* unitary (Mat (s i))) :
    DenseWords D.F (groupWords D U) :=
  dense_of_words (fun g => (D.lam g : D.M)) (fun g i => (U i g : Mat (s i)))
    (fun g => ⟨g,rfl,rfl⟩) D.dense

end Group

end Compression.LowerFive.Ch06
