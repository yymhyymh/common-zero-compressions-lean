import LowerFive.S3_Inner
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}

open scoped Classical

def ScalarSquares (S : Finset M) (p : M) : Prop :=
  ∀ x ∈ S, ∃ t : ℝ, x*x*p=t • p

theorem right_square {x y : M} (h : x*y=y*x ∨ x*y= -(y*x)) : x*x*y=y*(x*x) := by
  rcases h with h|h
  · rw [mul_assoc,h,← mul_assoc,h,mul_assoc]
  · rw [mul_assoc,h,mul_neg,← mul_assoc,h,neg_mul,neg_neg,mul_assoc]

/-- A finite joint spectral partition. On every cell of trace greater
than δ all the squares are scalar, including the zero coordinates. -/
theorem joint_cells (F : II1 M) (A : Finset M)
    (sa : ∀ x ∈ A, star x=x) (rel : ∀ x ∈ A, ∀ y ∈ A, x*y=y*x ∨ x*y= -(y*x))
    {δ : ℝ} (hd : 0<δ) (S : Finset M) (sub : S ⊆ A) :
    ∃ n : ℕ, ∃ p : Fin n → M, Partition 1 p ∧ (∀ i, ∀ y ∈ A,p i*y=y*p i) ∧
      ∀ i, ScalarSquares S (p i) ∨ F.tr (p i) ≤ δ := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨1,fun _ => 1,⟨fun _ => oneP,fun i j h => (h (Subsingleton.elim i j)).elim,by simp⟩,by simp,fun _ => .inl (by simp [ScalarSquares])⟩
  | @insert x s h ih =>
    have ax := sub (Finset.mem_insert_self _ _)
    obtain ⟨n,p,hp,cp,sp⟩ := ih (Finset.Subset.trans (Finset.subset_insert _ _) sub)
    obtain ⟨m,q,_,hq,_,cq,_⟩ := two_windows F
      (show star (x*x)=x*x by rw [star_mul,sa x ax]) hd
    have qc (j) (y : M) (hy : y ∈ A) : q j*y=y*q j :=
      (cq y (right_square (rel x ax y hy)) j).1
    have pq (i j) : q j*p i=p i*q j := (cq (p i) (by
      rw [mul_assoc,← cp i x ax,← mul_assoc,← cp i x ax,mul_assoc]) j).1
    let f := (Fintype.equivFin (Fin n × Fin m)).symm
    let r (a : Fin n × Fin m) := p a.1 * q a.2
    have ps (i j) : Projection (p i*q j) := by
      constructor
      · rw [mul_assoc,← mul_assoc (q j),pq,mul_assoc (p i) (q j),(hq.parts.proj j).sq,
          ← mul_assoc,(hp.proj i).sq]
      · rw [star_mul,(hp.proj i).sa,(hq.parts.proj j).sa,pq]
    refine ⟨_,fun a => r (f a),⟨fun _ => ps _ _,?_,?_⟩,?_,?_⟩
    · intro a b ab
      have neq : f a ≠ f b := fun h => ab (f.injective h)
      unfold r
      rw [mul_assoc,← mul_assoc (q _),pq,← mul_assoc,← mul_assoc]
      by_cases e : (f a).1=(f b).1
      · have e' : (f a).2≠(f b).2 := fun he => neq (Prod.ext e he)
        rw [mul_assoc _ (q _) (q _),hq.parts.sep _ _ e',mul_zero]
      · rw [hp.sep _ _ e,zero_mul,zero_mul]
    · rw [Equiv.sum_comp f r,Fintype.sum_prod_type]
      simp only [r,← Finset.mul_sum,hq.parts.tot,mul_one,hp.tot]
    · intro a y hy
      unfold r
      rw [mul_assoc,qc _ y hy,← mul_assoc,cp _ y hy,mul_assoc]
    · intro a
      dsimp only
      generalize f a = v
      obtain ⟨i,j⟩ := v
      change ScalarSquares _ (p i*q j) ∨ F.tr (p i*q j) ≤ δ
      rcases sp i with s1|s1
      · rcases hq.resolve j with s2|s2
        · left
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl|hy
          · obtain ⟨t,ht⟩ := s2
            exact ⟨t,by rw [← pq,← mul_assoc,ht,smul_mul_assoc]⟩
          · obtain ⟨t,ht⟩ := s1 _ hy
            exact ⟨t,by rw [← mul_assoc,ht,smul_mul_assoc]⟩
        · exact .inr ((F.piece_trace (subOfFix (ps i j) (hq.parts.proj j)
            (by rw [← mul_assoc,pq,mul_assoc,(hq.parts.proj j).sq])) (hq.parts.proj j)).trans s2)
      · exact .inr ((F.piece_trace (subOfFix (ps i j) (hp.proj i)
          (by rw [← mul_assoc,(hp.proj i).sq])) (hp.proj i)).trans s1)


structure FlipAt (x p u : M) : Prop where
  sa : star u=u
  sq : u*u=p
  left : p*u=u
  right : u*p=u
  value : ∃ t : ℝ, x*p=t • u
  form : u=p ∨ ∃ s : ℝ, u=s • (x*p)

theorem normalize_flip (F : II1 M) {x p : M} (hp : Projection p) (sx : star x=x)
    (c : p*x=x*p) {t : ℝ} (ht : x*x*p=t • p) : ∃ u, FlipAt x p u := by
  have e : star (x*p)=x*p := by rw [star_mul,hp.sa,sx,c]
  have a : x*p*(x*p)=t • p := by
    rw [← mul_assoc,mul_assoc x p,c,← mul_assoc,ht,smul_mul_assoc,hp.sq]
  by_cases pos : 0<t
  · let s := Real.sqrt t
    have hs : s≠0 := (Real.sqrt_pos.mpr pos).ne'
    have st : s*s=t := Real.mul_self_sqrt pos.le
    refine ⟨s⁻¹ • (x*p),?_,?_,?_,?_,?_,?_⟩
    · rw [star_smul,star_trivial,e]
    · rw [smul_mul_assoc,mul_smul_comm,a,smul_smul,smul_smul,mul_assoc,
        show s⁻¹ * (s⁻¹ * t)=1 by rw [← st,inv_mul_cancel_left₀ hs,inv_mul_cancel₀ hs],one_smul]
    · rw [mul_smul_comm,← mul_assoc,c,mul_assoc,hp.sq]
    · rw [smul_mul_assoc,mul_assoc,hp.sq]
    · exact ⟨s,by rw [smul_smul,mul_inv_cancel₀ hs,one_smul]⟩
    · exact .inr ⟨_,rfl⟩
  · have z : x*p=0 := by
      apply F.faithful
      change F.tr (star (x*p)*(x*p))=0
      have v : F.tr (t • p) ≤ 0 := by
        rw [map_smul,smul_eq_mul]
        exact mul_nonpos_of_nonpos_of_nonneg (not_lt.mp pos) (F.traceFacts.nonneg hp)
      rw [e,a]
      exact le_antisymm v (by rw [← a]; simpa only [e] using (show 0 ≤ F.tr (star (x*p)*(x*p)) from F.positive _))
    exact ⟨p,hp.sa,hp.sq,hp.sq,hp.sq,⟨0,by rw [z,zero_smul]⟩,.inl rfl⟩

theorem flips_rel {x y p u v : M} (hp : Projection p) (cx : p*x=x*p) (cy : p*y=y*p)
    (i : FlipAt x p u) (j : FlipAt y p v) (h : x*y=y*x ∨ x*y= -(y*x)) :
    u*v=v*u ∨ u*v= -(v*u) := by
  rcases i.form with rfl|⟨r,rfl⟩
  · exact .inl (j.left.trans j.right.symm)
  rcases j.form with rfl|⟨s,rfl⟩
  · exact .inl (i.right.trans i.left.symm)
  have eq : x*p*(y*p)=x*y*p := by rw [← mul_assoc,mul_assoc x p,cy,← mul_assoc,mul_assoc _ p p,hp.sq]
  have eq' : y*p*(x*p)=y*x*p := by rw [← mul_assoc,mul_assoc y p,cx,← mul_assoc,mul_assoc _ p p,hp.sq]
  rw [smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_smul_comm,eq,eq',smul_comm r s]
  rcases h with h|h
  · exact .inl (by rw [h])
  · exact .inr (by rw [h,neg_mul,smul_neg,smul_neg])


/-- Signed increasing subwords in the normalized coordinates. Multiplication
by each generator permutes this finite set, also for a nonfaithful image. -/
theorem signed_words {S : Finset M} {p : M} (hp : Projection p)
    (c : ∀ x ∈ S, p*x=x*p)
    (rel : ∀ x ∈ S, ∀ y ∈ S, x*y=y*x ∨ x*y= -(y*x))
    (u : M → M) (hu : ∀ x ∈ S, FlipAt x p (u x)) :
    ∃ G : Finset M, p ∈ G ∧ (∀ g ∈ G, -g ∈ G) ∧
      (∀ g ∈ G, p*g=g ∧ g*p=g ∧ g*star g=p) ∧
      ∀ x ∈ S, ∀ g ∈ G, u x*g ∈ G := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨{p,-p},by simp,?_,?_,by simp⟩
    · intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl|rfl <;> simp
    · intro g hg
      simp only [Finset.mem_insert,Finset.mem_singleton] at hg
      rcases hg with rfl|rfl <;> simp [hp.sa,hp.sq]
  | @insert x S _ ih =>
    have sub : S ⊆ insert x S := Finset.subset_insert _ _
    have hx := hu x (Finset.mem_insert_self _ _)
    obtain ⟨G,pg,sg,hg,cl⟩ := ih (fun z hz => c _ (sub hz))
      (fun y hy z hz => rel _ (sub hy) _ (sub hz)) (fun z hz => hu _ (sub hz))
    let G' := G ∪ G.image (u x * ·)
    have l {g} (h : g ∈ G) : g ∈ G' := Finset.mem_union_left _ h
    have r {g} (h : g ∈ G) : u x*g ∈ G' := Finset.mem_union_right _ (Finset.mem_image_of_mem _ h)
    refine ⟨G',l pg,?_,?_,?_⟩
    · intro g h
      rcases Finset.mem_union.mp h with h|h
      · exact l (sg g h)
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      rw [← mul_neg]; exact r (sg a ha)
    · intro g h
      rcases Finset.mem_union.mp h with h|h
      · exact hg g h
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨_,ap,sa⟩ := hg a ha
      exact ⟨by rw [← mul_assoc,hx.left],by rw [mul_assoc,ap],
        by rw [star_mul,hx.sa,mul_assoc,← mul_assoc a,sa,hx.left,hx.sq]⟩
    · intro y hy g h
      rcases Finset.mem_insert.mp hy with rfl|hy
      · rcases Finset.mem_union.mp h with h|h
        · exact r h
        obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
        rw [← mul_assoc,hx.sq,(hg _ ha).1]; exact l ha
      rcases Finset.mem_union.mp h with h|h
      · exact l (cl y hy g h)
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
      have t := flips_rel hp (c y (sub hy)) (c x (Finset.mem_insert_self _ _))
        (hu y (sub hy)) hx (rel _ (sub hy) x (Finset.mem_insert_self _ _))
      rw [← mul_assoc]
      rcases t with t|t
      · rw [t,mul_assoc]; exact r (cl _ hy _ ha)
      · rw [t,neg_mul,mul_assoc,← mul_neg]; exact r (sg _ (cl _ hy _ ha))

