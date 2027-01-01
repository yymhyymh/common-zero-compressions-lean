import LowerFive.Spec


/-! Two free generators suffice to move a finite set of nonidentity group
elements away from another finite set by a single conjugation. -/
noncomputable section
open Compression Compression.Book Compression.Library
namespace Compression.LowerFive
open StarPoly
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
universe u
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
  {F : II1 M} {T : TensorOpData F} {e : ℝ} {m n r : ℕ}
namespace S5


variable {ι : Type u} {Γ : Type u} [Group Γ]


def letter (g : ι → Γ) (p : ι × Bool) := if p.2 then g p.1 else (g p.1)⁻¹

def readWord (g : ι → Γ) (l : List (ι × Bool)) := (l.map (letter g)).prod

def follows (p q : ι × Bool) : Prop := p.1 = q.1 → p.2 = q.2

/-- A free basis, specified by existence and uniqueness of reduced words.
There is no finiteness assumption on the index type. -/
def FreeBasis (g : ι → Γ) : Prop :=
  ∀ x : Γ, ∃! l, List.Chain' follows l ∧ readWord g l = x

theorem first_letter {g : ι → Γ} (hg : FreeBasis g) {a : ι} {b : ι × Bool}
    {l : List (ι × Bool)} (hl : List.Chain' follows (b :: l)) {k : ℕ} (hk : 0 < k)
    (h : Commute (g a ^ k) (readWord g (b :: l))) : a = b.1 := by
  by_contra hab
  let s := ((b :: l).getLast (by simp)).2
  let w := List.replicate k (a,s)
  have hw : List.Chain' follows w := List.chain'_replicate_of_rel _ (fun _ => rfl)
  have h₁ : List.Chain' follows (w ++ b :: l) := by
    apply hw.append hl
    intro x hx y hy
    have hx' : x = (a,s) := List.mem_replicate.mp (List.mem_of_mem_getLast? hx) |>.2
    have hy' : y = b := by simpa [eq_comm] using hy
    subst x y
    exact fun he => (hab he).elim
  have h₂ : List.Chain' follows ((b :: l) ++ w) := by
    apply hl.append hw
    intro x hx y hy
    have hy' : y = (a,s) := List.mem_replicate.mp (List.mem_of_mem_head? hy) |>.2
    have hx' : x = (b :: l).getLast (by simp) := by
      rw [List.getLast?_eq_getLast (by simp)] at hx
      exact (Option.mem_some_iff.mp hx).symm
    rw [hx',hy']
    exact fun _ => rfl
  have hc : Commute (readWord g w) (readWord g (b :: l)) := by
    simp only [w,readWord,List.map_replicate,List.prod_replicate,letter]
    change Commute ((if s then g a else (g a)⁻¹) ^ k) (readWord g (b :: l))
    split
    · exact h
    · rw [inv_pow]
      exact h.inv_left
  have prod (u v : List (ι × Bool)) :
      readWord g (u++v) = readWord g u * readWord g v := by simp [readWord]
  have he := (hg (readWord g w * readWord g (b :: l))).unique
    (show List.Chain' follows (w ++ b :: l) ∧ _ from ⟨h₁,prod _ _⟩)
    (show List.Chain' follows ((b :: l) ++ w) ∧ _ from ⟨h₂,(prod _ _).trans hc.eq.symm⟩)
  have hh := congrArg List.head? he
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [w,List.replicate_succ,List.cons_append,List.head?_cons,Option.some.injEq] at hh
  exact hab (congrArg Prod.fst hh)

theorem no_common_power {g : ι → Γ} (hg : FreeBasis g) {a b : ι} (hab : a ≠ b)
    {x : Γ} (hx : x ≠ 1) {k l : ℕ} (hk : 0 < k) (hl : 0 < l)
    (ha : Commute (g a ^ k) x) (hb : Commute (g b ^ l) x) : False := by
  obtain ⟨w,⟨hw,rfl⟩,_⟩ := hg x
  cases w with
  | nil => exact hx rfl
  | cons y t => exact hab ((first_letter hg hw hk ha).trans (first_letter hg hw hl hb).symm)

def twist (a x : Γ) := a*x*a⁻¹

theorem twist_mul (a b x : Γ) : twist (a*b) x = twist a (twist b x) := by
  simp [twist,mul_assoc]

theorem twist_pow_inj {a x : Γ} (h : ∀ k : ℕ, 0 < k → ¬ Commute (a^k) x) :
    Function.Injective (fun i : ℕ => twist (a^i) x) := by
  have hne (i j : ℕ) (hij : i < j) : twist (a^i) x ≠ twist (a^j) x := by
    intro he
    let k := j - i
    have hk : 0 < k := Nat.sub_pos_of_lt hij
    have hk' : j = i + k := by unfold k; omega
    rw [hk',pow_add,twist_mul] at he
    have ht := mul_left_cancel (mul_right_cancel he)
    apply h _ hk
    unfold twist at ht
    exact ((mul_inv_eq_iff_eq_mul.mp ht.symm) : _)
  intro i j he
  rcases lt_trichotomy i j with hlt|rfl|hgt
  · exact (hne i j hlt he).elim
  · rfl
  · exact (hne j i hgt he.symm).elim

theorem twist_ne {x : Γ} (hx : x ≠ 1) (a : Γ) : twist a x ≠ 1 := by
  intro he
  have h : a*x = a*1 := by rw [mul_one,← mul_inv_eq_one]; exact he
  exact hx (mul_left_cancel h)

theorem twist_comm {x a : Γ} {k : ℕ} (hx : Commute (a^k) x) (j : ℕ) :
    Commute (a^k) (twist (a^j) x) :=
  (((Commute.refl a).pow_pow k j).mul_right hx).mul_right ((Commute.refl a).pow_pow k j).inv_right






variable {g : ι → Γ} {a b : ι}

theorem bad_pairs [DecidableEq Γ] (hg : FreeBasis g) (hab : a ≠ b)
    (N : ℕ) (x y : Γ) (hy : y ≠ 1) :
    ((Finset.univ : Finset (Fin N × Fin N)).filter
      (fun ij => twist (g a ^ ij.1.val * g b ^ ij.2.val) y = x)).card ≤ N := by
  classical
  have hcard : N = (Finset.univ : Finset (Fin N)).card := by simp
  conv_rhs => rw [hcard]
  by_cases hv : ∀ k : ℕ, 0 < k → ¬ Commute (g b ^ k) y
  · apply Finset.card_le_card_of_injOn Prod.fst (fun _ _ => Finset.mem_univ _)
    rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' he
    change i = i' at he
    subst i'
    have ht := (Finset.mem_filter.mp hij).2.trans (Finset.mem_filter.mp hij').2.symm
    rw [twist_mul,twist_mul] at ht
    have h := twist_pow_inj hv (mul_left_cancel (mul_right_cancel ht))
    exact Prod.ext rfl (Fin.ext h)
  · push_neg at hv
    obtain ⟨k,hk,h⟩ := hv
    apply Finset.card_le_card_of_injOn Prod.snd (fun _ _ => Finset.mem_univ _)
    rintro ⟨i,j⟩ hij ⟨i',j'⟩ hij' he
    change j = j' at he
    subst j'
    have ht := (Finset.mem_filter.mp hij).2.trans (Finset.mem_filter.mp hij').2.symm
    rw [twist_mul,twist_mul] at ht
    have hp (l : ℕ) (hl : 0 < l) : ¬ Commute (g a ^ l) (twist (g b ^ j.val) y) :=
      fun hu => no_common_power hg hab (twist_ne hy _) hl hk hu (twist_comm h _)
    exact Prod.ext (Fin.ext (twist_pow_inj hp ht)) rfl

theorem escape (hg : FreeBasis g) (hab : a ≠ b) (s t : Finset Γ) :
    ∃ i j : ℕ, ∀ x ∈ s, ∀ y ∈ t, y ≠ 1 → twist (g a ^ i * g b ^ j) y ≠ x := by
  classical
  let D := s ×ˢ (t.erase 1)
  let N := D.card + 1
  let bad (p : Γ × Γ) := (Finset.univ : Finset (Fin N × Fin N)).filter
    (fun ij => twist (g a ^ ij.1.val * g b ^ ij.2.val) p.2 = p.1)
  have hc : (D.biUnion bad).card < (Finset.univ : Finset (Fin N × Fin N)).card := by
    apply lt_of_le_of_lt (Finset.card_biUnion_le_card_mul D bad N ?_)
    · simp only [Finset.card_univ,Fintype.card_prod,Fintype.card_fin]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.succ_pos _)
    intro p hp
    exact bad_pairs hg hab N _ _ (Finset.mem_erase.mp (Finset.mem_product.mp hp).2).1
  have hex : ∃ ij, ij ∉ D.biUnion bad := by
    by_contra! h
    exact not_le_of_gt hc (Finset.card_le_card (fun i _ => h i))
  obtain ⟨ij,hij⟩ := hex
  refine ⟨ij.1.val,ij.2.val,?_⟩
  intro x hx y hy hy' he
  exact hij (Finset.mem_biUnion.mpr ⟨(x,y),Finset.mem_product.mpr
    ⟨hx,Finset.mem_erase.mpr ⟨hy',hy⟩⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩)

end S5
end Compression.LowerFive

