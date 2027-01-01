import LowerFive.Transfer
import LowerFive.ReflectionGroup
import LowerFive.Semicircle
import LowerFive.CoarseAction

/-! Chapter 16 in the given free group factor. The alternative group basis is
constructed on the same carrier with exactly the same trace. -/
noncomputable section
namespace Compression.LowerFive.Ch16
open Library Book Monoid Monoid.CoprodI Semicircle
universe u
variable {α : Type u}

def toFree : Base α →* FreeGroup α := CoprodI.lift fun i => zpowersHom _ (FreeGroup.of i)
def fromFree : FreeGroup α →* Base α := FreeGroup.lift fun i => z i unitZ

theorem toFree_z (i : α) (k : Z) : toFree (z i k) = FreeGroup.of i ^ k.toAdd := by
  rw [toFree,z,CoprodI.lift_of]
  rfl

theorem from_to (x : Base α) : fromFree (toFree x) = x := by
  induction x using CoprodI.induction_on with
  | one => simp
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  | of i k =>
    change fromFree (toFree (z i k)) = z i k
    rw [toFree_z, map_zpow, fromFree, FreeGroup.lift.of, ← map_zpow]
    have he : unitZ ^ k.toAdd = k := by
      apply Multiplicative.toAdd.injective
      simp [unitZ]
    rw [he]

theorem to_from (x : FreeGroup α) : toFree (fromFree x) = x := by
  induction x using FreeGroup.induction_on with
  | C1 => simp
  | Cp i =>
    change toFree (fromFree (FreeGroup.of i)) = _
    rw [fromFree,FreeGroup.lift.of,toFree_z]
    exact zpow_one _
  | Ci i hi => rw [map_inv,map_inv,hi]
  | Cm x y hx hy => rw [map_mul,map_mul,hx,hy]

variable (V : GroupVNAData (FreeGroup α))

def realize : G α →* unitary V.M := CoprodI.lift (fun i => circle V.F (V.U i))

def model (g : G α) : V.M := realize V g

theorem model_mul (g h : G α) : model V (g*h) = model V g * model V h :=
  congrArg Subtype.val (map_mul (realize V) g h)

theorem model_of (i : α) (p : Two × Z) :
    model V (CoprodI.of (i := i) p) = (circle V.F (V.U i) p : V.M) := by
  rw [model,realize,CoprodI.lift_of]

def baseRep : Base α →* V.M := V.rep.comp toFree

theorem base_z (i : α) (n : Z) : baseRep V (z i n) = power (V.U i) n.toAdd := by
  rw [baseRep,MonoidHom.comp_apply,toFree_z]
  exact congrArg Subtype.val (map_zpow V.lam _ _)

def reduced (i j : α) : Set V.M :=
  {x | ∃ w : NeWord (fun _ : α => Z) i j, baseRep V w.prod = x}

theorem model_reduced {i j : α} (w : NeWord (fun _ : α => Two × Z) i j) :
    Cl V.F (reduced V i j) (model V w.prod) := by
  induction w with
  | @singleton i p hp =>
    rw [NeWord.prod_singleton,model_of]
    apply (circle_span (V.U i) (V.haar i) hp).bind
    rintro _ ⟨n,hn,rfl⟩
    apply member
    refine ⟨.singleton (Multiplicative.ofAdd n) (fun e => hn (congrArg Multiplicative.toAdd e)),?_⟩
    exact base_z V i (Multiplicative.ofAdd n)
  | append l h r hl hr =>
    rw [NeWord.append_prod,model_mul]
    apply hl.mul hr
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact member ⟨x.append h y,by rw [NeWord.append_prod,map_mul]⟩

theorem nonempty_ne_one {i j : α} (w : NeWord (fun _ : α => Z) i j) : w.prod ≠ 1 := by
  classical
  intro h
  have he := syllables_prod w
  rw [h] at he
  have hz : syllables (1:Base α) = 0 := by
    rw [← Word.prod_empty,syllables,word_prod_normal]
    rfl
  rw [hz] at he
  exact w.toList_ne_nil (List.length_eq_zero_iff.mp he.symm)

theorem model_trace (g : G α) (hg : g ≠ 1) : V.F.tau (model V g) = 0 := by
  classical
  obtain ⟨i,j,w,rfl⟩ := neWord_exists g hg
  apply (model_reduced V w).trace_zero
  rintro _ ⟨v,rfl⟩
  apply V.tau_lam_ne
  intro e
  apply nonempty_ne_one v
  rw [← from_to v.prod,e,map_one]

theorem base_generated (x : Base α) : Cl V.F (Set.range (model V)) (baseRep V x) := by
  induction x using CoprodI.induction_on with
  | one =>
    rw [map_one]
    exact member ⟨1,congrArg Subtype.val (map_one (realize V))⟩
  | of i p =>
    change Cl _ _ (baseRep V (z i p))
    rw [base_z]
    apply (circle_generates (V.U i) (V.haar i) p.toAdd).bind
    rintro _ ⟨q,rfl⟩
    exact member ⟨_,model_of V i q⟩
  | mul x y hx hy =>
    rw [map_mul]
    apply hx.mul hy
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩
    exact member ⟨a*b,model_mul V a b⟩

theorem model_dense (x : V.M) (ε : ℝ) (hε : 0 < ε) :
    ∃ (s : Finset (G α)) (c : G α → ℂ),
      V.F.n2 (x - ∑ g ∈ s, c g • model V g) < ε := by
  have hx : Cl V.F (Set.range V.rep) x := by
    apply Metric.mem_closure_iff.mpr
    intro r hr
    obtain ⟨s,c,h⟩ := V.dense x r hr
    refine ⟨ι V.F (∑ g ∈ s, c g • V.rep g),?_,?_⟩
    · rw [map_sum]
      apply Submodule.sum_mem
      intro i _
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_,Set.mem_range_self i,rfl⟩)
    · rw [dist_eq_norm,← map_sub,norm_ι]; exact h
  have hy : Cl V.F (Set.range (model V)) x := by
    apply hx.bind
    rintro _ ⟨g,rfl⟩
    have hg := base_generated V (fromFree g)
    rwa [baseRep,MonoidHom.comp_apply,to_from] at hg
  change ι V.F x ∈ closure (Submodule.span ℂ (ι V.F '' Set.range (model V)) : Set (L2 V.F)) at hy
  rw [← Set.range_comp] at hy
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hy ε hε
  obtain ⟨c,rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hy
  refine ⟨c.support,c,?_⟩
  rw [← norm_ι,map_sub,map_sum]
  simp_rw [map_smul]
  rw [dist_eq_norm] at hxy
  exact hxy

/-- Same tracial factor, now with the group basis of the product of the two-circle groups. -/
def ambient : GroupVNAData (G α) where
  M := V.M
  F := V.F
  lam := realize V
  tau_lam_one := by rw [map_one]; exact V.F.one
  tau_lam_ne := model_trace V
  dense := model_dense V

theorem ambient_A (i : α) : A (ambient V) i = phase V.F (imag (V.U i)) := by
  have he := circle_flip (V.U i) V.F 0
  simp [power] at he
  exact (model_of V i (flip2,1)).trans he

theorem ambient_U (i : α) : U (ambient V) i = power (V.U i) 2 :=
  (model_of V i (1,unitZ)).trans (circle_fst (V.U i) V.F 1)

def triple (a b : α) : Fin 3 → V.M := X (ambient V) a b

theorem free_reflections {a b : α} (h : a ≠ b) :
    SymInput V.F.tr (triple V a b) ∧ ∀ l : List (Fin 3), l ≠ [] → l.Chain' (· ≠ ·) →
      V.F.tau (l.map (triple V a b)).prod = 0 :=
  ⟨X_sym _ _ _ h,X_free (ambient V) a b h⟩

theorem outside_shift (a b : α) : shift a unitZ ∉ H a b := by
  rintro ⟨x,e⟩
  have h := (phi_spec a b x).1
  rw [e,drop_shift] at h
  have he := congrArg (exponent a) h
  rw [exponent_z,map_one] at he
  exact unitZ_ne he

theorem small {a b : α} (h : a ≠ b) : DoubleCoset.Small (H a b) := by
  intro x
  exact Set.finite_of_encard_le_coe (k := 2) (by
    simpa only [Nat.cast_ofNat] using double_coset_stabilizer h x.property)

def subalg (a b : α) : Set V.M := DoubleCoset.algebra (H a b) (ambient V)

def coarse_embed {a b : α} (h : a ≠ b) (T : TensorOpData V.F) :
    CoarseEmbedding T (subalg V a b) (perp V.F (subalg V a b))
      (DoubleCoset.Cosets (H a b)) :=
  DoubleCoset.coarse (H a b) (ambient V) T (small h) ⟨_,outside_shift a b⟩

theorem H_generated (a b : α) :
    H a b = Subgroup.closure (Set.range (fun i => φ a b (reflection i))) := by
  apply le_antisymm
  · rintro x ⟨w,rfl⟩
    induction w using CoprodI.induction_on with
    | one => rw [map_one]; exact Subgroup.one_mem _
    | of i t =>
      by_cases ht : t = 1
      · rw [ht,map_one,map_one]; exact Subgroup.one_mem _
      rw [eq_flip2 t ht]
      exact Subgroup.subset_closure ⟨i,rfl⟩
    | mul w z hw hz => rw [map_mul]; exact Subgroup.mul_mem _ hw hz
  · apply (Subgroup.closure_le _).mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨reflection i,rfl⟩

section Mixed
variable [DecidableEq α] (a b : α)

def allowed (i : α) : Subgroup Two := if i = a ∨ i = b then ⊤ else ⊥
abbrev Factor (i : α) := (allowed a b i) × Z
abbrev Mixed := CoprodI (Factor a b)

theorem extra_cyclic (i : α) (ha : i ≠ a) (hb : i ≠ b) :
    Nonempty (Factor a b i ≃* Z) := by
  have hh : ∀ t : allowed a b i, t = 1 := by
    intro t
    have h := t.property
    simp [allowed,ha,hb] at h
    exact h
  refine ⟨MulEquiv.ofBijective (MonoidHom.snd _ _) ⟨?_,fun n => ⟨(1,n),rfl⟩⟩⟩
  exact fun x y h => Prod.ext ((hh x.1).trans (hh y.1).symm) h

def permit (i : α) : Two →* allowed a b i := by
  by_cases h : i = a ∨ i = b
  · exact (MonoidHom.id _).codRestrict _ (by intro t; simp [allowed,h])
  exact 1

def mixedIn : Mixed a b →* G α :=
  CoprodI.lift fun i => (CoprodI.of (i := i)).comp
    ((allowed a b i).subtype.prodMap (MonoidHom.id _))

def restrictG : G α →* Mixed a b :=
  CoprodI.lift fun i => (CoprodI.of (i := i)).comp
    ((permit a b i).prodMap (MonoidHom.id _))

theorem mixed_left (x : Mixed a b) : restrictG a b (mixedIn a b x) = x := by
  induction x using CoprodI.induction_on with
  | one => simp
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  | of i p =>
    rcases p with ⟨t,n⟩
    have e : permit a b i t.val = t := by
      by_cases hi : i = a ∨ i = b
      · simp only [permit,dif_pos hi]; rfl
      · have ht := t.property
        simp [allowed,hi] at ht
        rw [ht]; exact map_one (permit a b i)
    rw [mixedIn, CoprodI.lift_of,MonoidHom.comp_apply,restrictG,CoprodI.lift_of,MonoidHom.comp_apply]
    exact congrArg (CoprodI.of (M := Factor a b) (i := i)) (Prod.ext e rfl)

theorem mixed_injective : Function.Injective (mixedIn a b) :=
  Function.LeftInverse.injective (g := restrictG a b) (mixed_left a b)

theorem mixed_first (i : α) (hi : i = a ∨ i = b) (p : Two × Z) :
    mixedIn a b (restrictG a b (CoprodI.of (i := i) p)) = CoprodI.of (i := i) p := by
  rw [restrictG,CoprodI.lift_of,MonoidHom.comp_apply,mixedIn,CoprodI.lift_of,MonoidHom.comp_apply]
  simp only [permit,dif_pos hi]
  rfl

theorem mixed_phi (x : Z2TripleGroup) : mixedIn a b (restrictG a b (φ a b x)) = φ a b x := by
  have hA := mixed_first a b a (Or.inl rfl)
  have hB := mixed_first a b b (Or.inr rfl)
  have he : mixedIn a b (restrictG a b (travel a b)) = travel a b := by
    rw [travel,map_mul,map_mul]
    exact congrArg₂ (· * ·) (hA (1,unitZ)) (hB (1,unitZ))
  induction x using CoprodI.induction_on with
  | one => simp
  | mul x y hx hy => rw [map_mul,map_mul,map_mul,hx,hy]
  | of i c =>
    rw [φ,CoprodI.lift_of]
    fin_cases i
    · exact hA (c,1)
    · exact hB (c,1)
    · change mixedIn a b (restrictG a b (travel a b * bit a c * (travel a b)⁻¹)) = _
      rw [map_mul,map_mul,map_inv,map_mul,map_mul,map_inv,he,
        show mixedIn a b (restrictG a b (bit a c)) = bit a c from hA (c,1)]
      rfl

def mixedPhi := (restrictG a b).comp (φ a b)

theorem mixed_embedding (h : a ≠ b) : Function.Injective (mixedPhi a b) := by
  intro x y e
  have he := congrArg (mixedIn a b) e
  simp only [mixedPhi,MonoidHom.comp_apply,mixed_phi] at he
  exact phi_injective h he

theorem mixed_stabilizer (h : a ≠ b) {g : Mixed a b} (hg : g ∉ (mixedPhi a b).range) :
    {x | x ∈ (mixedPhi a b).range ∧ g⁻¹*x*g ∈ (mixedPhi a b).range}.encard ≤ 2 := by
  have he : mixedIn a b g ∉ H a b := by
    rintro ⟨w,hw⟩
    exact hg ⟨w,by rw [mixedPhi,MonoidHom.comp_apply,hw,mixed_left]⟩
  have hl (x : Mixed a b) (hx : x ∈ (mixedPhi a b).range) : mixedIn a b x ∈ H a b := by
    obtain ⟨w,rfl⟩ := hx
    exact ⟨w,(mixed_phi a b w).symm⟩
  rw [← (mixed_injective a b).injOn.encard_image]
  refine (Set.encard_le_encard ?_).trans (double_coset_stabilizer h he)
  rintro _ ⟨x,⟨hx,hy⟩,rfl⟩
  exact ⟨hl _ hx,by simpa only [map_mul,map_inv] using hl _ hy⟩

end Mixed


section Corners
variable {M : Type*} [CStarAlgebra M] {w p q f : M}

/-- A reflection supported by g. -/
def reflectIn (g p : M) := (2:ℝ) • p - g

theorem reflection_in_corner {g : M} (hg : Projection g) (hp : Piece p g) :
    InCorner g (reflectIn g p) ∧ star (reflectIn g p) = reflectIn g p ∧
      reflectIn g p * reflectIn g p = g := by
  unfold reflectIn
  rw [two_smul]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [mul_sub,mul_add,hp.left,hg.sq]
  · rw [sub_mul,add_mul,hp.right,hg.sq]
  · rw [star_sub,star_add,hp.proj.sa,hg.sa]
  · simp only [sub_mul,mul_sub,add_mul,mul_add,hp.left,hp.right,hg.sq,hp.proj.sq]
    abel

theorem remove_slice (hp : Piece p w) (hf : Piece f w) (he : p*f = 0) :
    Piece p (w-f) := by
  have he' := congrArg star he
  rw [star_mul,hp.proj.sa,hf.proj.sa,star_zero] at he'
  exact ⟨hp.proj,by rw [mul_sub,hp.right,he,sub_zero],by rw [sub_mul,hp.left,he',sub_zero]⟩

theorem corner_annihilates (hf : Piece f w) (hx : InCorner (w-f) p) :
    p*f = 0 ∧ f*p = 0 := by
  constructor
  · calc
      p*f = (p*(w-f))*f := by rw [hx.2]
      _ = 0 := by rw [mul_assoc,sub_mul,hf.left,hf.proj.sq,sub_self,mul_zero]
  · calc
      f*p = f*((w-f)*p) := by rw [hx.1]
      _ = 0 := by rw [← mul_assoc,mul_sub,hf.right,hf.proj.sq,sub_self,zero_mul]

theorem pair_restriction (hw : Projection w) (hp : Piece p w) (hq : Piece q w)
    (hf : Piece f w) (hpf : p*f = 0) (hqf : q*f = 0) :
    let g := w-f
    let U := reflectIn g p * reflectIn g q
    InCorner g U ∧ U*star U = g ∧ star U*U = g ∧
    reflectIn w p * reflectIn w q = U+f := by
  have hg := (hf.compl hw).proj
  obtain ⟨ha,sa,aa⟩ := reflection_in_corner hg (remove_slice hp hf hpf)
  obtain ⟨hb,sb,bb⟩ := reflection_in_corner hg (remove_slice hq hf hqf)
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · rw [← mul_assoc,ha.1]
  · rw [mul_assoc,hb.2]
  · rw [star_mul,sa,sb,← mul_assoc,mul_assoc _ (reflectIn _ q) (reflectIn _ q),bb,ha.2,aa]
  · rw [star_mul,sa,sb,← mul_assoc,mul_assoc _ (reflectIn _ p) (reflectIn _ p),aa,hb.2,bb]
  · have e (x : M) : reflectIn w x = reflectIn (w-f) x - f := by unfold reflectIn; abel
    rw [e p,e q,sub_mul,mul_sub,(corner_annihilates hf ha).1,
      mul_sub,(corner_annihilates hf hb).2,hf.proj.sq,sub_zero,_root_.zero_sub,sub_neg_eq_add]

end Corners

section Transfer
variable {a b : α}

def subgroupWords (a b : α) := Set.range (fun h : H a b => (ambient V).rep h.val)

theorem subalg_iff {x : V.M} : x ∈ subalg V a b ↔ Cl V.F (subgroupWords V a b) x := by
  unfold Cl closedSpan subgroupWords
  rw [← Set.range_comp]
  rfl

theorem words_mul (a b : α) : MultiplicativeSet (subgroupWords V a b) := by
  refine ⟨⟨1,map_one (ambient V).rep⟩,?_⟩
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact ⟨x*y,map_mul (ambient V).rep x.val y.val⟩

theorem subalg_mul (a b : α) : MultiplicativeSet (subalg V a b) := by
  exact ⟨(subalg_iff V).mpr (member (words_mul V a b).1),
    fun _ hx _ hy => (subalg_iff V).mpr
      (cl_mul (words_mul V a b) ((subalg_iff V).mp hx) ((subalg_iff V).mp hy))⟩

theorem subalg_closed (a b : α) (x : V.M) (h : Cl V.F (subalg V a b) x) :
    x ∈ subalg V a b :=
  (subalg_iff V).mpr (h.bind fun _ hs => (subalg_iff V).mp hs)

theorem triple_mem (a b : α) (i : Fin 3) : triple V a b i ∈ subalg V a b :=
  (subalg_iff V).mpr (member ⟨⟨_,reflection i,rfl⟩,rfl⟩)


/-- The three concrete symmetries generate a faithful copy of the group. -/
def representation (a b : α) : Z2TripleGroup →* unitary V.M :=
  (ambient V).lam.comp (φ a b)

theorem representation_injective (h : a ≠ b) : Function.Injective (representation V a b) := by
  intro x y e
  by_contra hn
  have hx : φ a b (x * y⁻¹) ≠ 1 := fun hx => hn
    (mul_inv_eq_one.mp (phi_injective h (hx.trans (map_one _).symm)))
  have ht := (ambient V).tau_lam_ne _ hx
  change V.F.tau (representation V a b (x*y⁻¹) : V.M) = 0 at ht
  rw [map_mul,map_inv,e,mul_inv_cancel] at ht
  exact one_ne_zero (V.F.one.symm.trans ht)

theorem subgroupWords_eq (a b : α) :
    subgroupWords V a b = Set.range (fun l : List (Fin 3) => (l.map (triple V a b)).prod) := by
  have hl (l : List (Fin 3)) :
      (l.map (triple V a b)).prod = (ambient V).rep (φ a b (l.map reflection).prod) := by
    change (l.map ((ambient V).rep ∘ φ a b ∘ reflection)).prod = _
    rw [← List.map_map, List.prod_hom, ← List.map_map, List.prod_hom]
  ext x
  constructor
  · rintro ⟨⟨_,w,rfl⟩,rfl⟩
    exact ⟨letters w, by dsimp only; rw [hl,letters_prod]⟩
  · rintro ⟨l,rfl⟩
    exact ⟨⟨_,(l.map reflection).prod,rfl⟩,(hl l).symm⟩

theorem adjoin_inside {S : Set V.M} (hs : ∀ x ∈ S, x ∈ subalg V a b ∧ star x ∈ subalg V a b) :
    (StarAlgebra.adjoin ℂ S : Set V.M) ⊆ subalg V a b := by
  have hm := subalg_mul V a b
  have hc := subalg_closed V a b
  have hadd {x y} (hx : x ∈ subalg V a b) (hy : y ∈ subalg V a b) : x+y ∈ subalg V a b :=
    hc _ ((member hx).add (member hy))
  have hsc (r : ℂ) : algebraMap ℂ V.M r ∈ subalg V a b := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact hc _ ((member hm.1).smul r)
  intro x hx
  suffices x ∈ subalg V a b ∧ star x ∈ subalg V a b from this.1
  induction hx using StarAlgebra.adjoin_induction with
  | mem x h => exact hs x h
  | algebraMap r => exact ⟨hsc r,by rw [← algebraMap_star_comm]; exact hsc _⟩
  | add x y _ _ hx hy => exact ⟨hadd hx.1 hy.1,by rw [star_add]; exact hadd hx.2 hy.2⟩
  | mul x y _ _ hx hy =>
    exact ⟨hm.2 _ hx.1 _ hy.1,by rw [star_mul]; exact hm.2 _ hy.2 _ hx.2⟩
  | star x _ hx => exact ⟨hx.2,by rw [star_star]; exact hx.1⟩

theorem subalg_eq_adjoin (h : a ≠ b) {x : V.M} :
    x ∈ subalg V a b ↔
      InL2Closure V.F (StarAlgebra.adjoin ℂ (Set.range (triple V a b)) : Set V.M) x := by
  let C := StarAlgebra.adjoin ℂ (Set.range (triple V a b))
  rw [← cl_iff_inL2Closure]
  constructor
  · intro hx
    rw [subalg_iff,subgroupWords_eq] at hx
    apply hx.bind
    rintro _ ⟨l,rfl⟩
    apply member
    change (l.map (triple V a b)).prod ∈ C
    induction l with
    | nil => exact C.one_mem
    | cons i l ih =>
      rw [List.map_cons,List.prod_cons]
      exact C.mul_mem (StarAlgebra.subset_adjoin _ _ ⟨i,rfl⟩) ih
  · have hd : (C : Set V.M) ⊆ subalg V a b := by
      apply adjoin_inside
      rintro _ ⟨i,rfl⟩
      exact ⟨triple_mem V a b i,by rw [((free_reflections V h).1 i).1]; exact triple_mem V a b i⟩
    exact fun hx => subalg_closed V a b _ (hx.bind fun _ hy => member (hd hy))

theorem pair_commutant_in_subalg (h : a ≠ b) {g u y : V.M}
    (hg : Projection g) (hgb : g ∈ subalg V a b) (hu : InCorner g u)
    (h1 : u * star u = g) (h2 : star u * u = g)
    (hs : u ∈ subalg V a b) (ht : star u ∈ subalg V a b) (ha : AtomlessIn g u)
    (C : Set V.M)
    (base : ∀ z ∈ subalg V a b, InCorner g z → z * u = u * z → InL2Closure V.F C z)
    (hy : InCorner g y) (he : y * u = u * y) : InL2Closure V.F C y := by
  obtain ⟨T⟩ := FactsV2.tensorOpExists V.F
  exact pair_commutant_transfer (coarse_embed V h T) (subalg_mul V a b) (subalg_closed V a b)
    hg hgb hu h1 h2 hs ht ha C base hy he

theorem antidiag_perp_zero (h : a ≠ b) {g S y : V.M} {I : Set ℝ}
    (C : StarSubalgebra ℂ V.M) (hCB : (C : Set V.M) ⊆ subalg V a b)
    (hS : star S = S) (hs : InL2Closure V.F (C : Set V.M) S)
    (hI : IsOpen I) (ha : ∀ t ∈ I, V.F.tr (V.F.spectral S {t}) = 0)
    (hg : InCorner g S)
    (base : ∀ z ∈ subalg V a b, InCorner g z → L2OrthogonalTo V.F (C : Set V.M) z →
      S*z = -z*S → V.F.spectral S I * z = 0)
    (hy : InCorner g y) (ho : L2OrthogonalTo V.F (C : Set V.M) y)
    (he : S*y = -y*S) : V.F.spectral S I * y = 0 := by
  obtain ⟨T⟩ := FactsV2.tensorOpExists V.F
  exact antidiag_transfer (coarse_embed V h T) (subalg_mul V a b) (subalg_closed V a b)
    C hCB hS hs hI ha hg base hy ho he


/-- The zero slice and the no-eigenvector test are supplied entirely inside
the smaller algebra. The conclusion quantifies over all ambient slices
and all ambient elements, in the form needed by CommonPieceWitness. -/
theorem pair_commutant_field (h : a ≠ b) {w : V.M} {e : ℝ} {q : Fin 3 → V.M}
    (hw : Projection w) (hq : ∀ i, Piece (q i) w)
    (hb : w ∈ subalg V a b) (hqb : ∀ i, q i ∈ subalg V a b)
    (base : ∀ i j, i ≠ j → ∃ f ∈ subalg V a b, Piece f w ∧ V.F.tr f = e ∧
      q i * f = 0 ∧ q j * f = 0 ∧
      (∀ lam : ℂ, ∀ z ∈ subalg V a b, (w-f)*z = z →
        reflectIn w (q i) * reflectIn w (q j) * z = lam • z → z = 0) ∧
      (∀ z ∈ subalg V a b, InCorner (w-f) z →
        z * (reflectIn w (q i) * reflectIn w (q j)) = reflectIn w (q i) * reflectIn w (q j) * z →
        InL2Closure V.F (StarAlgebra.adjoin ℂ ({w,q i,q j} : Set V.M) : Set V.M) z)) :
    ∀ (i j : Fin 3), i ≠ j → ∀ f : V.M,
    Piece f w → V.F.tr f = e → q i * f = 0 → q j * f = 0 →
    ∀ y : V.M, InCorner (w-f) y →
      let u := (2 : ℝ) • q i - w
      let v := (2 : ℝ) • q j - w
      y * (u * v) = (u * v) * y →
      InL2Closure V.F (StarAlgebra.adjoin ℂ ({w,q i,q j} : Set V.M) : Set V.M) y := by
  intro i j hij k hk htk hik hjk
  obtain ⟨f,hfb,hf,ht,hif,hjf,ha,hbase⟩ := base i j hij
  let g := w-f
  let U := reflectIn g (q i) * reflectIn g (q j)
  have hg : Projection g := (hf.compl hw).proj
  obtain ⟨hu,h1,h2,he⟩ := pair_restriction hw (hq i) (hq j) hf hif hjf
  change reflectIn w (q i) * reflectIn w (q j) = U+f at he
  have hc := subalg_closed V a b
  have hm := subalg_mul V a b
  have hgb : g ∈ subalg V a b := by
    unfold g
    rw [sub_eq_add_neg]
    exact hc _ ((member hb).add (member hfb).neg)
  have hr (l : Fin 3) : reflectIn g (q l) ∈ subalg V a b := by
    unfold reflectIn
    rw [two_smul,sub_eq_add_neg]
    exact hc _ (((member (hqb l)).add (member (hqb l))).add (member hgb).neg)
  have hU : U ∈ subalg V a b := hm.2 _ (hr i) _ (hr j)
  have hUs : star U ∈ subalg V a b := by
    have sa (l : Fin 3) : star (reflectIn g (q l)) = reflectIn g (q l) := by
      unfold reflectIn
      rw [two_smul,star_sub,star_add,(hq l).proj.sa,hg.sa]
    unfold U
    rw [star_mul,sa,sa]
    exact hm.2 _ (hr j) _ (hr i)
  have hfg : f * g = 0 := by unfold g; rw [mul_sub,hf.right,hf.proj.sq,sub_self]
  have hd : AtomlessIn g U := by
    apply atomless_of_internal V.F hm hc hg hgb hu hU hUs
    intro lam z hz hgz hez
    apply ha lam _ hz hgz
    rw [he,add_mul,hez,show f*z = 0 by rw [← hgz,← mul_assoc,hfg,zero_mul],add_zero]
  have heq : k = f := by
    have hak : reflectIn w (q i) * reflectIn w (q j) * k = k := by
      have act (l : Fin 3) (hl : q l * k = 0) : reflectIn w (q l) * k = -k := by
        rw [reflectIn,sub_mul,smul_mul_assoc,hl,smul_zero,hk.left,_root_.zero_sub]
      rw [mul_assoc,act j hjk,mul_neg,act i hik,neg_neg]
    rw [he,add_mul] at hak
    have hgk : g*k = 0 := by
      apply hd 1 _ (by rw [← mul_assoc,hg.sq])
      rw [one_smul,← mul_assoc,hu.2]
      change U*k = (w-f)*k
      rw [sub_mul,hk.left,eq_sub_iff_add_eq]
      exact hak
    have hh : f*k = k := by
      unfold g at hgk
      rw [sub_mul,hk.left,sub_eq_zero] at hgk
      exact hgk.symm
    have hh' := congrArg star hh
    rw [star_mul,hk.proj.sa,hf.proj.sa] at hh'
    exact V.F.piece_eq ⟨hk.proj,hh',hh⟩ hf.proj (htk.trans ht.symm)
  subst k
  have commute (z : V.M) (hz : InCorner (w-f) z) :
      z * (reflectIn w (q i) * reflectIn w (q j)) = reflectIn w (q i) * reflectIn w (q j) * z ↔
      z * U = U * z := by
    rw [he,mul_add,add_mul,(corner_annihilates hf hz).1,(corner_annihilates hf hz).2,
      add_zero,add_zero]
  intro y hy u v he'
  exact pair_commutant_in_subalg V h hg hgb hu h1 h2 hU hUs hd _
    (fun z hz hgz hcz => hbase _ hz hgz ((commute z hgz).mpr hcz))
    hy ((commute y hy).mp he')


/-- The anti-diagonal field for the four specified generators. The smaller
factor only needs the statement in w, even for ambient subcorners. -/
theorem antidiag_perp_field (h : a ≠ b) {w : V.M} {q : Fin 3 → V.M}
    (hw : Projection w) (hq : ∀ i, Projection (q i))
    (hb : w ∈ subalg V a b) (hqb : ∀ i, q i ∈ subalg V a b)
    (base : ∀ H y : V.M, ∀ I : Set ℝ,
      InCorner w H → star H = H →
      InL2Closure V.F (StarAlgebra.adjoin ℂ ({w,q 0,q 1,q 2} : Set V.M) : Set V.M) H →
      IsOpen I → (∀ t ∈ I, V.F.tr (V.F.spectral H {t}) = 0) →
      y ∈ subalg V a b → InCorner w y →
      L2OrthogonalTo V.F (StarAlgebra.adjoin ℂ ({w,q 0,q 1,q 2} : Set V.M) : Set V.M) y →
      H*y = -y*H → V.F.spectral H I * y = 0) :
    ∀ g H y : V.M, ∀ I : Set ℝ,
      Piece g w → InCorner g H → star H = H →
      InL2Closure V.F (StarAlgebra.adjoin ℂ ({w,q 0,q 1,q 2} : Set V.M) : Set V.M) H →
      IsOpen I → (∀ t ∈ I, V.F.tr (V.F.spectral H {t}) = 0) →
      InCorner g y →
      L2OrthogonalTo V.F (StarAlgebra.adjoin ℂ ({w,q 0,q 1,q 2} : Set V.M) : Set V.M) y →
      H*y = -y*H → V.F.spectral H I * y = 0 := by
  intro g H y I hg hgH hH hC hI ha hy ho he
  let C := StarAlgebra.adjoin ℂ ({w,q 0,q 1,q 2} : Set V.M)
  have hs : (C : Set V.M) ⊆ subalg V a b := by
    apply adjoin_inside
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hb,by rw [hw.sa]; exact hb⟩
    · exact ⟨hqb 0,by rw [(hq 0).sa]; exact hqb 0⟩
    · exact ⟨hqb 1,by rw [(hq 1).sa]; exact hqb 1⟩
    · exact ⟨hqb 2,by rw [(hq 2).sa]; exact hqb 2⟩
  have liftCorner {x : V.M} (hx : InCorner g x) : InCorner w x := by
    constructor
    · calc
        w*x = w*(g*x) := by rw [hx.1]
        _ = x := by rw [← mul_assoc,hg.left,hx.1]
    · calc
        x*w = (x*g)*w := by rw [hx.2]
        _ = x := by rw [mul_assoc,hg.right,hx.2]
  exact antidiag_perp_zero V h C hs hH hC hI ha hgH
    (fun z hz hgz => base H z I (liftCorner hgH) hH hC hI ha hz (liftCorner hgz)) hy ho he

end Transfer

/-- Simultaneous realization on the given free group index type. -/
theorem chapter16 (ι : Type u) [Countable ι] (h2 : ∃ a b : ι, a ≠ b) :
    ∃ (V : GroupVNAData (FreeGroup ι)) (a b : ι) (T : TensorOpData V.F), a ≠ b ∧
      Function.Injective (representation V a b) ∧
      SymInput V.F.tr (triple V a b) ∧
      (∀ l : List (Fin 3), l ≠ [] → l.Chain' (· ≠ ·) →
        V.F.tau (l.map (triple V a b)).prod = 0) ∧
      Nonempty (CoarseEmbedding T (subalg V a b) (perp V.F (subalg V a b))
        (DoubleCoset.Cosets (H a b))) := by
  obtain ⟨V⟩ := freeGroupFactor ι h2
  obtain ⟨T⟩ := FactsV2.tensorOpExists V.F
  obtain ⟨a,b,h⟩ := h2
  exact ⟨V,a,b,T,h,representation_injective V h,(free_reflections V h).1,
    (free_reflections V h).2,⟨coarse_embed V h T⟩⟩

theorem fin_generators (n : ℕ) (hn : 2 ≤ n) : ∃ a b : Fin n, a ≠ b :=
  ⟨⟨0,by omega⟩,⟨1,by omega⟩, fun e => Nat.zero_ne_one (congrArg Fin.val e)⟩

theorem nat_generators : ∃ a b : ℕ, a ≠ b := ⟨0,1,Nat.zero_ne_one⟩

end Compression.LowerFive.Ch16
