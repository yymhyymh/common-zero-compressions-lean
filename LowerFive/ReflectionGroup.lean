import LowerFive.GNS
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-! Chapter 16. Read a word from right to left. The integer syllables
determine a position in a free group. An involution at that position is
labelled by the coset modulo the integer subgroup of its own colour. -/
noncomputable section
namespace Compression.LowerFive.Ch16
open Monoid Monoid.CoprodI Book Library
universe u
variable {α : Type u}

abbrev Z := Multiplicative ℤ
abbrev G (α : Type u) := CoprodI (fun _ : α => Two × Z)
abbrev Base (α : Type u) := CoprodI (fun _ : α => Z)
abbrev Words (α : Type u) := CoprodI (fun _ : α => Two)

def z (i : α) : Z →* Base α := CoprodI.of (M := fun _ : α => Z) (i := i)
def letter (i : α) : Two →* Words α := CoprodI.of (M := fun _ : α => Two) (i := i)
def bit (i : α) : Two →* G α := (CoprodI.of (i := i)).comp (MonoidHom.inl Two Z)
def shift (i : α) : Z →* G α := (CoprodI.of (i := i)).comp (MonoidHom.inr Two Z)
def drop : G α →* Base α := CoprodI.lift (fun i => (z i).comp (MonoidHom.snd Two Z))
def put : Base α →* G α := CoprodI.lift shift

theorem drop_of (i : α) (a : Two × Z) :
    drop (CoprodI.of (M := fun _ : α => Two × Z) (i := i) a) = z i a.2 :=
  CoprodI.lift_of _ _

theorem put_z (i : α) (n : Z) : put (z i n) = shift i n := CoprodI.lift_of shift (i := i) n

theorem drop_bit (i : α) (b : Two) : drop (bit i b) = 1 :=
  (drop_of i (b,1)).trans (map_one _)

theorem drop_shift (i : α) (n : Z) : drop (shift i n) = z i n := drop_of i (1,n)

theorem shift_bit (i : α) (n : Z) (b : Two) :
    shift i n * bit i b = CoprodI.of (i := i) (b,n) := by
  change CoprodI.of (M := fun _ : α => Two × Z) (i := i) (1,n) *
    CoprodI.of (i := i) (b,1) = _
  rw [← map_mul]
  simp

theorem bit_shift (i : α) (b : Two) (n : Z) :
    bit i b * shift i n = CoprodI.of (i := i) (b,n) := by
  change CoprodI.of (M := fun _ : α => Two × Z) (i := i) (b,1) *
    CoprodI.of (i := i) (1,n) = _
  rw [← map_mul]
  simp

abbrev Label (α : Type u) := Σ i : α, Base α ⧸ (z i).range
abbrev W (α : Type u) := Words (Label α)
def tag (f : Base α) (i : α) : Label α := ⟨i, QuotientGroup.mk f⟩

theorem tag_shift (f : Base α) (i : α) (n : Z) : tag (f * z i n) i = tag f i := by
  unfold tag
  exact congrArg (Sigma.mk i) (QuotientGroup.mk_mul_of_mem (s := (z i).range) f ⟨n,rfl⟩)

theorem tag_eq_iff {f g : Base α} {i : α} :
    tag f i = tag g i ↔ ∃ n, g = f * z i n := by
  constructor
  · intro h
    have he : (QuotientGroup.mk f : Base α ⧸ (z i).range) = QuotientGroup.mk g :=
      by have he := Sigma.mk.inj h; exact eq_of_heq he.2
    obtain ⟨n,hn⟩ := QuotientGroup.eq.mp he
    exact ⟨n, by rw [hn,mul_inv_cancel_left]⟩
  · rintro ⟨n,rfl⟩
    exact (tag_shift f i n).symm

def step (i : α) : Two × Z →* Function.End (Base α × W α) where
  toFun a p := (p.1 * z i (a.2)⁻¹, letter (tag p.1 i) a.1 * p.2)
  map_one' := by
    funext p
    change (p.1 * z i (1:Z)⁻¹, letter (tag p.1 i) 1 * p.2) = p
    simp
  map_mul' := by
    rintro ⟨b,m⟩ ⟨c,n⟩
    funext p
    change (p.1 * z i (m*n)⁻¹, letter (tag p.1 i) (b*c) * p.2) =
      (p.1 * z i n⁻¹ * z i m⁻¹,
        letter (tag (p.1 * z i n⁻¹) i) b * (letter (tag p.1 i) c * p.2))
    rw [tag_shift, mul_inv_rev, map_mul, map_mul, mul_assoc, mul_assoc]

def readWord : G α →* Function.End (Base α × W α) := CoprodI.lift step
def code (g : G α) (f : Base α) := (readWord g (f,1)).2

theorem end_mul {β : Type*} (f g : Function.End β) (x : β) : (f*g) x = f (g x) := rfl
theorem end_one {β : Type*} (x : β) : (1 : Function.End β) x = x := rfl

theorem read_spec (g : G α) (f : Base α) (w : W α) :
    readWord g (f,w) = (f * (drop g)⁻¹, code g f * w) := by
  induction g using CoprodI.induction_on generalizing f w with
  | one =>
    simp [code, end_one]
  | of i a =>
    rw [drop_of,code,readWord,CoprodI.lift_of]
    change (f * z i a.2⁻¹, letter (tag f i) a.1 * w) =
      (f * (z i a.2)⁻¹, letter (tag f i) a.1 * 1 * w)
    rw [map_inv,mul_one]
  | mul x y hx hy =>
    rw [code, map_mul readWord, map_mul drop, end_mul, end_mul, hy, hy, hx, hx, mul_one, mul_inv_rev]
    simp only [mul_assoc]

theorem code_mul (x y : G α) (f : Base α) :
    code (x*y) f = code x (f * (drop y)⁻¹) * code y f := by
  change (readWord (x*y) (f,1)).2 = _
  rw [map_mul,end_mul,read_spec y,read_spec x,mul_one]

theorem code_of (i : α) (b : Two) (n : Z) (f : Base α) :
    code (CoprodI.of (i := i) (b,n)) f = letter (tag f i) b := by
  rw [code,readWord,CoprodI.lift_of]
  exact mul_one _

theorem code_shift (i : α) (n : Z) (f : Base α) : code (shift i n) f = 1 :=
  (code_of i 1 n f).trans (map_one _)

theorem code_bit (i : α) (b : Two) (f : Base α) : code (bit i b) f = letter (tag f i) b :=
  code_of i b 1 f

def conjugateBit (i : α) (f : Base α) : Two →* G α :=
  (MulAut.conj (put f)).toMonoidHom.comp (bit i)

theorem conjugateBit_eq {i : α} {f g : Base α} (h : tag f i = tag g i) :
    conjugateBit i f = conjugateBit i g := by
  obtain ⟨n,rfl⟩ := tag_eq_iff.mp h
  ext b
  simp only [conjugateBit, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    map_mul put, put_z, mul_inv_rev]
  have e : Commute (shift i n) (bit i b) := (shift_bit i n b).trans (bit_shift i b n).symm
  rw [mul_assoc (put f) (shift i n), ← mul_assoc _ _ (put f)⁻¹, mul_assoc (put f) (_ * _) _, e.mul_inv_cancel]

def expand : W α →* G α := CoprodI.lift (fun l => conjugateBit l.1 l.2.out)

theorem expand_tag (f : Base α) (i : α) (b : Two) :
    expand (letter (tag f i) b) = put f * bit i b * (put f)⁻¹ := by
  rw [expand,letter,CoprodI.lift_of]
  have hh : tag ((QuotientGroup.mk f : Base α ⧸ (z i).range).out) i = tag f i :=
    congrArg (Sigma.mk i) (Quotient.out_eq _)
  exact DFunLike.congr_fun (conjugateBit_eq hh) b

theorem expand_code (g : G α) (f : Base α) :
    expand (code g f) = put (f * (drop g)⁻¹) * g * (put f)⁻¹ := by
  induction g using CoprodI.induction_on generalizing f with
  | one => simp [code,end_one]
  | of i a =>
    obtain ⟨b,n⟩ := a
    rw [code_of, expand_tag, drop_of, map_mul, map_inv, put_z, ← shift_bit i n b, ← mul_assoc,
      mul_assoc (put f) (shift i n)⁻¹, inv_mul_cancel, mul_one]
  | mul x y hx hy =>
    rw [code_mul,map_mul,hx,hy,map_mul drop,mul_inv_rev,← mul_assoc f]
    group

def unitZ : Z := Multiplicative.ofAdd 1
theorem unitZ_ne : unitZ ≠ 1 := by decide

def path (a b : α) := z a unitZ * z b unitZ
def travel (a b : α) := shift a unitZ * shift b unitZ
def marks (a b : α) (f : Base α) : Fin 3 → Label α :=
  ![tag f a, tag f b, tag (f * path a b) a]

def components (a b : α) : Fin 3 → Two →* G α :=
  ![bit a, bit b, (MulAut.conj (travel a b)).toMonoidHom.comp (bit a)]

def φ (a b : α) : Z2TripleGroup →* G α := CoprodI.lift (components a b)
def relabel (p : Fin 3 → α) : Z2TripleGroup →* Words α :=
  CoprodI.lift fun i => letter (p i)

theorem drop_travel (a b : α) : drop (travel a b) = path a b := by
  rw [travel, path, map_mul, drop_shift, drop_shift]

theorem code_travel (a b : α) (f : Base α) : code (travel a b) f = 1 := by
  rw [travel, code_mul, code_shift, code_shift, mul_one]

theorem code_inv (x : G α) (f : Base α) :
    code x⁻¹ f = (code x (f * drop x))⁻¹ := by
  have he := code_mul x x⁻¹ f
  rw [mul_inv_cancel, map_inv, inv_inv] at he
  have h1 : code (1:G α) f = 1 := by simp [code,end_one]
  rw [h1] at he
  exact (inv_eq_of_mul_eq_one_right he.symm).symm

theorem code_conj {x : G α} (hx : drop x = 1) (g : G α) (f : Base α) :
    code (g*x*g⁻¹) f =
      code g (f*drop g) * code x (f*drop g) * (code g (f*drop g))⁻¹ := by
  rw [code_mul, map_inv, inv_inv, code_mul, hx, inv_one, mul_one, code_inv]

theorem phi_spec (a b : α) (x : Z2TripleGroup) :
    drop (φ a b x) = 1 ∧ ∀ f : Base α, code (φ a b x) f = relabel (marks a b f) x := by
  induction x using CoprodI.induction_on with
  | one => simp [code, end_one]
  | mul x y hx hy =>
    rw [map_mul,map_mul drop,hx.1,hy.1,mul_one]
    exact ⟨rfl, fun f => by rw [code_mul,hy.1,inv_one,mul_one,hx.2,hy.2,map_mul]⟩
  | of i c =>
    rw [φ,CoprodI.lift_of]
    fin_cases i
    · exact ⟨drop_bit a c, fun f => by rw [relabel,CoprodI.lift_of]; exact code_bit a c f⟩
    · exact ⟨drop_bit b c, fun f => by rw [relabel,CoprodI.lift_of]; exact code_bit b c f⟩
    · change drop (travel a b * bit a c * (travel a b)⁻¹) = 1 ∧
        ∀ f, code (travel a b * bit a c * (travel a b)⁻¹) f = _
      constructor
      · rw [map_mul, map_mul, map_inv, drop_bit, mul_one, mul_inv_cancel]
      · intro f
        rw [code_conj (drop_bit a c),code_travel,one_mul,inv_one,mul_one,
          code_bit,drop_travel,relabel,CoprodI.lift_of]
        rfl

def erase (p : Fin 3 → α) : Words α →* Z2TripleGroup := by
  classical
  exact CoprodI.lift fun i => if h : i ∈ Set.range p then
    letter (Classical.choose h) else 1

theorem erase_letter (p : Fin 3 → α) (hp : Function.Injective p) (i : Fin 3) (c : Two) :
    erase p (letter (p i) c) = letter i c := by
  classical
  have h : p i ∈ Set.range p := ⟨i,rfl⟩
  rw [erase,letter,CoprodI.lift_of,dif_pos h, hp (Classical.choose_spec h)]

theorem erase_relabel (p : Fin 3 → α) (hp : Function.Injective p) (x : Z2TripleGroup) :
    erase p (relabel p x) = x := by
  induction x using CoprodI.induction_on with
  | one => rw [map_one, map_one]
  | mul x y hx hy => rw [map_mul,map_mul,hx,hy]
  | of i c => rw [relabel,CoprodI.lift_of,erase_letter p hp]; rfl

def exponent (b : α) : Base α →* Z := by
  classical
  exact CoprodI.lift (fun i => if i = b then MonoidHom.id Z else 1)

theorem exponent_z (i : α) (n : Z) : exponent i (z i n) = n := by
  rw [exponent,z,CoprodI.lift_of,if_pos rfl]; rfl

theorem exponent_other {i j : α} (h : i ≠ j) (n : Z) : exponent j (z i n) = 1 := by
  rw [exponent,z,CoprodI.lift_of,if_neg h]; rfl

theorem marks_injective {a b : α} (h : a ≠ b) (f : Base α) :
    Function.Injective (marks a b f) := by
  have h1 : tag f a ≠ tag f b := fun e => h (congrArg Sigma.fst e)
  have h2 : tag (f*path a b) a ≠ tag f b := fun e => h (congrArg Sigma.fst e)
  have h3 : tag f a ≠ tag (f*path a b) a := by
    intro e
    obtain ⟨n,hn⟩ := tag_eq_iff.mp e
    have h' := congrArg (exponent b) (mul_left_cancel hn)
    rw [path,map_mul,exponent_z,exponent_other h,exponent_other h,one_mul] at h'
    exact unitZ_ne h'
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h1 e).elim | exact (h1 e.symm).elim | exact (h2 e).elim | exact (h2 e.symm).elim | exact (h3 e).elim | exact (h3 e.symm).elim

theorem phi_injective {a b : α} (h : a ≠ b) : Function.Injective (φ a b) := by
  intro x y e
  have he := (phi_spec a b x).2 1
  rw [e,(phi_spec a b y).2] at he
  have h' := congrArg (erase (marks a b 1)) he
  rw [erase_relabel _ (marks_injective h 1),erase_relabel _ (marks_injective h 1)] at h'
  exact h'.symm

section Normal
variable [DecidableEq α]

theorem relabel_support (p : Fin 3 → α) (hp : Function.Injective p)
    (g : Words α) (hg : g ∈ (relabel p).range) :
    ∀ x ∈ (Word.equiv g).toList, x.1 ∈ Set.range p := by
  obtain ⟨x,rfl⟩ := hg
  let w := Word.equiv x
  let f : (Σ _ : Fin 3, Two) → (Σ _ : α, Two) := fun s => ⟨p s.1,s.2⟩
  let v : Word (fun _ : α => Two) :=
    { toList := w.toList.map f
      ne_one := by
        intro a ha
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
        exact w.ne_one b hb
      chain_ne := by
        rw [List.chain'_map]
        exact w.chain_ne.imp (fun _ _ h e => h (hp e)) }
  have he : relabel p x = v.prod := by
    conv_lhs => rw [← word_normal_prod x]
    unfold Word.prod
    rw [map_list_prod, List.map_map]
    dsimp only [v, w]
    rw [List.map_map]
    congr 1
  rw [he,word_prod_normal]
  intro a ha
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp ha
  exact ⟨b.1,rfl⟩

theorem ne_support (p : Fin 3 → α) (hp : Function.Injective p) {i j : α}
    (w : NeWord (fun _ : α => Two) i j) (hw : w.prod ∈ (relabel p).range) :
    ∀ a ∈ w.toList, a.1 ∈ Set.range p := by
  have h := relabel_support p hp _ hw
  rw [NeWord.prod,word_prod_normal] at h
  exact h

theorem remove_head {i j : α} (w : NeWord (fun _ : α => Two) i j) :
    ∃ g : Words α, w.prod = letter i w.head * g ∧ syllables g < syllables w.prod := by
  have hl := w.toList_head?
  obtain ⟨l,he⟩ := List.head?_eq_some_iff.mp hl
  have hn := w.toWord.ne_one
  have hc := w.toWord.chain_ne
  change ∀ a ∈ w.toList, a.snd ≠ 1 at hn
  change List.Chain' _ w.toList at hc
  rw [he] at hn hc
  let t : Word (fun _ : α => Two) :=
    ⟨l, fun x hx => hn x (List.mem_cons_of_mem _ hx), hc.tail⟩
  refine ⟨t.prod, ?_, ?_⟩
  · change (w.toList.map fun s => letter s.1 s.2).prod = _
    rw [he,List.map_cons,List.prod_cons]
    rfl
  · rw [syllables_prod,syllables,word_prod_normal,he]
    exact Nat.lt_succ_self _

/-- A free factor on a subset of the letters is malnormal. -/
theorem relabel_malnormal (p : Fin 3 → α) (hp : Function.Injective p)
    (g x : Words α) (hx : x ∈ (relabel p).range) (hn : x ≠ 1)
    (hy : g⁻¹*x*g ∈ (relabel p).range) : g ∈ (relabel p).range := by
  by_cases hg : g = 1
  · rw [hg]; exact Subgroup.one_mem _
  obtain ⟨i,j,w,hw⟩ := neWord_exists g hg
  by_cases hi : i ∈ Set.range p
  · obtain ⟨t,ht⟩ := hi
    obtain ⟨v,hv,hlt⟩ := remove_head w
    have he : g = letter i w.head * v := hw.symm.trans hv
    have ha : letter i w.head ∈ (relabel p).range := by
      refine ⟨letter t w.head, ?_⟩
      rw [relabel, letter, CoprodI.lift_of, ht]
    have hb := (relabel p).range.mul_mem
      ((relabel p).range.mul_mem ((relabel p).range.inv_mem ha) hx) ha
    have hv' : v⁻¹ * ((letter i w.head)⁻¹*x*letter i w.head) * v ∈ (relabel p).range := by
      rw [he,mul_inv_rev] at hy
      simpa only [mul_assoc] using hy
    have hn' : (letter i w.head)⁻¹ * x * letter i w.head ≠ 1 := by
      intro e
      apply hn
      simpa only [mul_assoc,mul_inv_cancel,one_mul,mul_one,mul_inv_cancel_left,inv_mul_cancel_left]
        using congrArg (fun y => letter i w.head * y * (letter i w.head)⁻¹) e
    rw [he]
    exact (relabel p).range.mul_mem ha (relabel_malnormal p hp v _ hb hn' hv')
  · obtain ⟨k,l,u,rfl⟩ := neWord_exists x hn
    have h := ne_support p hp _ hx
    have hik : i ≠ k := fun e => hi (e.symm ▸ h _ (List.mem_of_mem_head? u.toList_head?))
    have hli : l ≠ i := fun e => hi (e ▸ h _ (List.mem_of_mem_getLast? u.toList_getLast?))
    let r := (w.inv.append hik u).append hli w
    have hr : r.prod ∈ (relabel p).range := by
      simpa only [r,NeWord.append_prod,NeWord.inv_prod,hw] using hy
    have hs := ne_support p hp r hr
    exact (hi (hs ⟨i,w.head⟩ (List.mem_append_right _ (List.mem_of_mem_head? w.toList_head?)))).elim
termination_by syllables g
decreasing_by rw [hw] at hlt; exact hlt

end Normal

section Overlap
variable {a b : α} (h : a ≠ b) {f : Base α}
include h

theorem no_swap {m n : Z} (hm : m ≠ 1) (hn : n ≠ 1) :
    z a m * z b n ≠ z b n * z a m := by
  classical
  let A : NeWord (fun _ : α => Z) a a := .singleton m hm
  let B : NeWord (fun _ : α => Z) b b := .singleton n hn
  intro e
  have he : (A.append h B).prod = (B.append h.symm A).prod := by
    rw [NeWord.append_prod,NeWord.append_prod,show A.prod = z a m from rfl,
      show B.prod = z b n from rfl]
    exact e
  have eq := congrArg Word.equiv he
  rw [NeWord.prod,NeWord.prod,word_prod_normal,word_prod_normal] at eq
  have hh := congrArg (fun w => w.toList.head?.map Sigma.fst) eq
  exact h (Option.some.inj hh)

theorem tag_ac {g : Base α} (hmem : tag g a ∈ Set.range (marks a b 1)) :
    (∃ m, g = z a m) ∨ (∃ m, g = path a b * z a m) := by
  obtain ⟨i,hi⟩ := hmem
  fin_cases i
  · change tag (1:Base α) a = tag g a at hi
    left
    simpa only [one_mul] using tag_eq_iff.mp hi
  · exact (h.symm (congrArg Sigma.fst hi)).elim
  · change tag (1*path a b) a = tag g a at hi
    rw [one_mul] at hi
    exact Or.inr (tag_eq_iff.mp hi)

theorem tag_b (hmem : tag f b ∈ Set.range (marks a b 1)) : ∃ m, f = z b m := by
  obtain ⟨i,hi⟩ := hmem
  fin_cases i
  · exact (h (congrArg Sigma.fst hi)).elim
  · change tag (1:Base α) b = tag f b at hi
    simpa only [one_mul] using tag_eq_iff.mp hi
  · exact (h (congrArg Sigma.fst hi)).elim

theorem meet_AB (ha : tag f a ∈ Set.range (marks a b 1))
    (hb : tag f b ∈ Set.range (marks a b 1)) : f = 1 := by
  obtain ⟨n,rfl⟩ := tag_b h hb
  rcases tag_ac h ha with ⟨m,e⟩ | ⟨m,e⟩
  · have he := congrArg (exponent b) e
    rw [exponent_z,exponent_other h] at he
    rw [he,map_one]
  · have he := congrArg (exponent b) e
    have hm := congrArg (exponent a) e
    rw [path,map_mul,map_mul,exponent_z,exponent_z,exponent_other h,
      exponent_other h,one_mul,mul_one] at he
    rw [path,map_mul,map_mul,exponent_other h.symm,exponent_z,exponent_other h.symm,
      exponent_z,mul_one] at hm
    subst n
    have hm' : m = unitZ⁻¹ := (inv_eq_of_mul_eq_one_right hm.symm).symm
    rw [hm',map_inv,path,eq_mul_inv_iff_mul_eq] at e
    exact (no_swap h unitZ_ne unitZ_ne e.symm).elim

theorem meet_BC (hb : tag f b ∈ Set.range (marks a b 1))
    (hc : tag (f*path a b) a ∈ Set.range (marks a b 1)) : f = 1 := by
  obtain ⟨n,rfl⟩ := tag_b h hb
  rcases tag_ac h hc with ⟨m,e⟩ | ⟨m,e⟩
  · have he := congrArg (exponent b) e
    have hm := congrArg (exponent a) e
    rw [path,map_mul,map_mul,exponent_z,exponent_z,exponent_other h,
      exponent_other h,one_mul] at he
    rw [path,map_mul,map_mul,exponent_other h.symm,exponent_z,exponent_other h.symm,
      exponent_z,one_mul,mul_one] at hm
    subst m
    have he' : n = unitZ⁻¹ := eq_inv_of_mul_eq_one_left he
    rw [he',map_inv,path,inv_mul_eq_iff_eq_mul] at e
    exact (no_swap h unitZ_ne unitZ_ne e).elim
  · have he := congrArg (exponent b) e
    simp only [map_mul, path, exponent_z, exponent_other h, one_mul, mul_one] at he
    rw [mul_eq_right.mp he,map_one]

theorem meet_AC (ha : tag f a ∈ Set.range (marks a b 1))
    (hc : tag (f*path a b) a ∈ Set.range (marks a b 1)) : f = 1 := by
  rcases tag_ac h ha with ⟨n,rfl⟩ | ⟨n,rfl⟩ <;>
    rcases tag_ac h hc with ⟨m,e⟩ | ⟨m,e⟩
  · have he := congrArg (exponent b) e
    simp only [path,map_mul,exponent_z,exponent_other h,one_mul] at he
    exact (unitZ_ne he).elim
  · have he := congrArg (exponent a) e
    simp only [path,map_mul,exponent_z,exponent_other h.symm,mul_one] at he
    rw [mul_comm unitZ] at he
    have hn := mul_right_cancel he
    subst m
    by_cases hn' : n = 1
    · rw [hn', map_one]
    have ha' : Commute (z a n) (z a unitZ) := by
      rw [Commute,SemiconjBy,← map_mul,← map_mul,mul_comm]
    rw [path,← mul_assoc,ha'.eq,mul_assoc,mul_assoc] at e
    exact (no_swap h hn' unitZ_ne (mul_left_cancel e)).elim
  · have he := congrArg (exponent b) e
    simp only [path,map_mul,exponent_z,exponent_other h,one_mul,mul_one] at he
    have hv : unitZ*unitZ ≠ 1 := by decide
    exact (hv he).elim
  · have he := congrArg (exponent b) e
    simp only [path,map_mul,exponent_z,exponent_other h,one_mul,mul_one] at he
    exact (unitZ_ne (mul_eq_right.mp he)).elim

theorem mark_overlap (hf : f ≠ 1) :
    {i : Fin 3 | marks a b f i ∈ Set.range (marks a b 1)}.Subsingleton := by
  intro i hi j hj
  fin_cases i <;> fin_cases j <;> first
    | rfl
    | exact (hf (meet_AB h hi hj)).elim
    | exact (hf (meet_AB h hj hi)).elim
    | exact (hf (meet_AC h hi hj)).elim
    | exact (hf (meet_AC h hj hi)).elim
    | exact (hf (meet_BC h hi hj)).elim
    | exact (hf (meet_BC h hj hi)).elim
end Overlap

theorem erase_small (p q : Fin 3 → α) (hp : Function.Injective p)
    (h : {i | q i ∈ Set.range p}.Subsingleton) :
    ∃ j : Fin 3, ∀ x : Z2TripleGroup,
      erase p (relabel q x) = 1 ∨ erase p (relabel q x) = reflection j := by
  classical
  have hex : ∃ j, ∀ i, q i ∈ Set.range p → q i = p j := by
    by_cases hh : ∃ i, q i ∈ Set.range p
    · obtain ⟨i,j,e⟩ := hh
      exact ⟨j, fun k hk => (congrArg q (h hk ⟨j,e⟩)).trans e.symm⟩
    exact ⟨0, fun k hk => (hh ⟨k,hk⟩).elim⟩
  obtain ⟨j,hj⟩ := hex
  refine ⟨j, ?_⟩
  intro x
  induction x using CoprodI.induction_on with
  | one => simp
  | of i c =>
    rw [relabel,CoprodI.lift_of]
    by_cases hm : q i ∈ Set.range p
    · rw [hj i hm, erase_letter p hp]
      by_cases hc : c = 1
      · exact Or.inl (by rw [hc, map_one])
      exact Or.inr (by rw [eq_flip2 c hc]; rfl)
    · left
      rw [erase,letter,CoprodI.lift_of,dif_neg hm]
      rfl
  | mul x y hx hy =>
    rw [map_mul,map_mul]
    rcases hx with h1|h1 <;> rcases hy with h2|h2 <;> simp [h1,h2,reflection_sq]

def H (a b : α) := (φ a b).range

def stabilizer (a b : α) (g : G α) : Set (G α) :=
  {x | x ∈ H a b ∧ g⁻¹ * x * g ∈ H a b}

theorem stabilizer_pair {a b : α} (h : a ≠ b) {g : G α} (hg : g ∉ H a b) :
    ∃ z, stabilizer a b g ⊆ {1,z} := by
  classical
  let p := marks a b 1
  let w := code g (drop g)
  have hp : Function.Injective p := marks_injective h 1
  have main (x : G α) (hx : x ∈ stabilizer a b g) :
      ∃ u v : Z2TripleGroup, x = φ a b u ∧
        relabel p u = w * relabel (marks a b (drop g)) v * w⁻¹ := by
    obtain ⟨⟨u,rfl⟩,v,hv⟩ := hx
    have he : φ a b u = g * φ a b v * g⁻¹ := by rw [hv]; group
    refine ⟨u,v,rfl,?_⟩
    unfold p
    rw [ ← (phi_spec a b u).2, he,
        code_conj (phi_spec a b v).1,one_mul,(phi_spec a b v).2]
  by_cases hd : drop g = 1
  · refine ⟨1, fun x hx => ?_⟩
    obtain ⟨u,v,rfl,he⟩ := main x hx
    rw [hd] at he
    by_cases hu : relabel p u = 1
    · have hu' : u = 1 := by rw [← erase_relabel p hp u,hu,map_one]
      simp [hu']
    have hv : w⁻¹ * relabel p u * w ∈ (relabel p).range := by
      rw [he]
      exact ⟨v,by change relabel p v = w⁻¹ * (w * relabel p v * w⁻¹) * w; group⟩
    obtain ⟨k,hk⟩ := relabel_malnormal p hp w (relabel p u) ⟨u,rfl⟩ hu hv
    exfalso
    apply hg
    refine ⟨k, ?_⟩
    have he' : code (φ a b k) 1 = code g 1 := by
      rw [(phi_spec a b k).2]
      simpa only [w,hd,p] using hk
    have e := congrArg expand he'
    simpa only [expand_code,(phi_spec a b k).1,hd,inv_one,mul_one,map_one,one_mul] using e
  · obtain ⟨j,hj⟩ := erase_small p (marks a b (drop g)) hp (mark_overlap h hd)
    refine ⟨φ a b (erase p w * reflection j * (erase p w)⁻¹), fun x hx => ?_⟩
    obtain ⟨u,v,rfl,he⟩ := main x hx
    have hc := congrArg (erase p) he
    rw [erase_relabel p hp, map_mul, map_mul, map_inv] at hc
    rcases hj v with hv|hv
    · rw [hv, mul_one, mul_inv_cancel] at hc
      simp [hc]
    · rw [hv] at hc
      exact Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr (congrArg _ hc))

theorem double_coset_stabilizer {a b : α} (h : a ≠ b) {g : G α} (hg : g ∉ H a b) :
    (stabilizer a b g).encard ≤ 2 := by
  obtain ⟨z,hz⟩ := stabilizer_pair h hg
  refine (Set.encard_le_encard hz).trans ?_
  by_cases he : (1:G α) = z
  · simp [← he]
  · rw [Set.encard_insert_of_not_mem (by simpa using he : (1:G α) ∉ ({z} : Set (G α))),
      Set.encard_singleton, one_add_one_eq_two]

instance countableG [Countable α] : Countable (G α) := by
  classical
  letI : Countable Z := Multiplicative.toAdd.injective.countable
  have hi : Function.Injective (fun x : G α => (Word.equiv x).toList) :=
    fun _ _ h => Word.equiv.injective (Word.ext h)
  exact hi.countable

theorem ambientICC {a b : α} (h : a ≠ b) : IsICC (G α) := by
  classical
  let t : Two × Z := (flip2,1)
  have ht : t ≠ 1 := fun e => flip2_ne (congrArg Prod.fst e)
  refine icc_of_growth syllables (coprod_nontrivial a t ht) ?_
  intro x hx
  obtain ⟨i,j,w,rfl⟩ := neWord_exists x hx
  by_cases hi : i = j
  · subst j
    by_cases ha : a = i
    · subst a
      exact grow_disjoint w (k := b) t ht h.symm h
    exact grow_disjoint w (k := a) t ht ha (Ne.symm ha)
  by_cases hw : t * w.head = 1
  · have hh : w.head = t := (inv_eq_of_mul_eq_one_right hw).symm.trans
      (inv_eq_of_mul_eq_one_right (Prod.ext flip2_sq (one_mul _)))
    refine grow_end w (1,unitZ) (fun e => unitZ_ne (congrArg Prod.snd e)) ?_ (Ne.symm hi)
    rw [hh]
    exact fun e => flip2_ne ((one_mul flip2).symm.trans (congrArg Prod.fst e))
  exact grow_end w t ht hw (Ne.symm hi)

theorem ambientFactor [Countable α] {a b : α} (h : a ≠ b) :
    Nonempty (GroupVNAData (G α)) := FactsV2.groupVNAExists (ambientICC h)

section Realization
variable (V : GroupVNAData (G α)) (a b : α)

def X (i : Fin 3) : V.M := V.rep (φ a b (reflection i))
def A : V.M := V.rep (bit a flip2)
def U : V.M := V.rep (shift a unitZ)

theorem X_A : X V a b 0 = A V a := by
  rw [X,reflection,φ,CoprodI.lift_of]
  rfl

theorem X_B : X V a b 1 = A V b := by
  rw [X,reflection,φ,CoprodI.lift_of]
  rfl

theorem X_C : X V a b 2 = U V a * U V b * A V a * star (U V b) * star (U V a) := by
  rw [X,reflection,φ,CoprodI.lift_of]
  change V.rep (travel a b * bit a flip2 * (travel a b)⁻¹) = _
  simp only [travel,map_mul,GroupVNAData.rep_inv,star_mul,U,A,mul_assoc]

theorem X_free (h : a ≠ b) (l : List (Fin 3)) (hn : l ≠ []) (hc : l.Chain' (· ≠ ·)) :
    V.F.tau (l.map (X V a b)).prod = 0 := by
  change V.F.tau (l.map (V.rep ∘ φ a b ∘ reflection)).prod = 0
  rw [← List.map_map,List.prod_hom,← List.map_map,List.prod_hom]
  exact V.tau_lam_ne _ (fun e => reflection_reduced l hn hc
    (phi_injective h (e.trans (map_one _).symm)))

theorem X_sym (h : a ≠ b) : SymInput V.F.tr (X V a b) := by
  intro i
  have he : φ a b (reflection i) * φ a b (reflection i) = 1 := by
    rw [← map_mul,reflection_sq,map_one]
  refine ⟨?_,?_,?_⟩
  · unfold X
    rw [← GroupVNAData.rep_inv,inv_eq_of_mul_eq_one_right he]
  · unfold X
    rw [← map_mul,he,map_one]
  · have ht := X_free V a b h [i] (by simp) (by simp)
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at ht
    exact congrArg Complex.re ht
end Realization

end Compression.LowerFive.Ch16
