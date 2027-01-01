import LowerFive.S3_Freeze
import LowerFive.S3_SquareCut
noncomputable section
open Compression Compression.Book Compression.Library Compression.Work
namespace Compression.LowerFive.Ch07_11
universe u
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
variable {M : Type u} [CStarAlgebra M] [WStarAlgebra M]
variable {F : II1 M} {e : ℝ} {W : CommonPieceWitness F e} {P : Fin 4 → M}
open StarPoly MulOpposite
variable {T : TensorOpData F} {N : ℕ} {hn : 0 < N} (B : MatrixFactorData T.FA N hn)

open scoped Classical
def generators (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (U : M) :=
  insert (W.Q a) (insert U (Finset.univ.image (Tj W P a)))

def CentralCut (W : CommonPieceWitness F e) (P : Fin 4 → M) (a : Fin 3) (U : M) :=
  Piece U (G W P a) ∧ ∀ j, U*Tj W P a j=Tj W P a j*U

theorem gen_rel (hP : Row W.X 1 P) {a : Fin 3} {U : M} (hu : CentralCut W P a U) :
    (∀ x ∈ generators W P a U, star x=x) ∧
    (∀ x ∈ generators W P a U, ∀ y ∈ generators W P a U, x*y=y*x ∨ x*y= -(y*x)) := by
  have uq := hu.1.trans (G_piece hP a)
  simp only [generators,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro _ (rfl|rfl|⟨i,rfl⟩)
    · exact (qHalf W a).1.sa
    · exact hu.1.proj.sa
    · exact Tj_sa hP a i
  · rintro _ (rfl|rfl|⟨i,rfl⟩) _ (rfl|rfl|⟨j,rfl⟩)
    · exact .inl rfl
    · exact .inl (uq.left.trans uq.right.symm)
    · exact .inl ((Tj_corner W P a j).1.trans (Tj_corner W P a j).2.symm)
    · exact .inl (uq.right.trans uq.left.symm)
    · exact .inl rfl
    · exact .inl (hu.2 j)
    · exact .inl ((Tj_corner W P a i).2.trans (Tj_corner W P a i).1.symm)
    · exact .inl (hu.2 i).symm
    · by_cases h : i=j
      · rw [h]; exact .inl rfl
      · exact .inr (eq_neg_of_add_eq_zero_left ((clifford hP a).2 i j h))

theorem gen_scalar (hP : Row W.X 1 P) {a : Fin 3} {U : M} (hu : CentralCut W P a U)
    (i : EndIndex) {x : M} (hx : x ∈ generators W P a U) :
    ∃ t : ℝ, x * atom W P a i = t • atom W P a i ∧ atom W P a i * x = t • atom W P a i := by
  have sx := (gen_rel hP hu).1 x hx
  suffices ∃ t : ℝ, x * atom W P a i = t • atom W P a i by
    obtain ⟨t,ht⟩ := this
    exact ⟨t,ht,by simpa only [star_mul,star_smul,sx,(atomPiece hP a i).proj.sa,star_trivial]
      using congrArg star ht⟩
  simp only [generators,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at hx
  rcases hx with rfl|rfl|⟨j,rfl⟩
  · exact ⟨1,by rw [one_smul,(atomPiece hP a i).left]⟩
  · exact ⟨0,by rw [← hu.1.right,mul_assoc,G_kill hP,mul_zero,zero_smul]⟩
  · by_cases e : j=i.1
    · subst j; exact ⟨_,atom_eigen hP a i⟩
    · exact ⟨0,by rw [zero_smul,atom_kill hP _ _ _ e]⟩

theorem scalar_fixes {p x : M} (ht : ∃ t : ℝ, x*p=t • p ∧ p*x=t • p)
    (v : B.MN) : innerJet B (box B p p*v) x=0 := by
  obtain ⟨t,h,k⟩ := ht
  rw [innerJet,right_box,left_box,h,k,box,box,r_scale,l_scale,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,sub_self]

theorem gauge (hP : Row W.X 1 P) {a : Fin 3} {U : M} (hu : CentralCut W P a U)
    (w : EndIndex → B.MN) (pw : ∀ i, pin B*w i=w i)
    (bw : ∀ i, box B (atom W P a i) (atom W P a i)*w i=w i)
    {v : B.MN} (pv : pin B*v=v) :
    ∃ u, pin B*u=u ∧ (∀ i, box B (atom W P a i) (atom W P a i)*u=w i) ∧
      ∀ x ∈ generators W P a U, innerJet B u x=innerJet B v x := by
  let p (i) := box B (atom W P a i) (atom W P a i)
  let z (i) := p i*(w i-v)
  refine ⟨v+∑ i,z i,?_,?_,?_⟩
  · rw [mul_add,pv,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => box_pin B _ _ (by rw [mul_sub,pw,pv])
  · intro i
    rw [mul_add,Finset.mul_sum,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · have sq := (boxP B (atomPiece hP a i).proj (atomPiece hP a i).proj).sq
      show p i*v+p i*(p i*(w i-v))=w i
      rw [← mul_assoc,show p i*p i=p i from sq,mul_sub,show p i*w i=w i from bw i]; abel
    · intro j _ hj
      unfold z p
      rw [← mul_assoc,box_mul,(atom_family hP a).sep i j hj.symm,box,l_zero,zero_mul,zero_mul]
  · intro x hx
    have hz (i) : Rop B x * z i=L B x * z i :=
      sub_eq_zero.mp (scalar_fixes B (gen_scalar hP hu i hx) (w i-v))
    simp only [innerJet,mul_add,Finset.mul_sum,hz,add_sub_add_right_eq_sub]


theorem freeze_rows
    (F : II1 M) (T : TensorOpData F)
    (hMF : ∀ (N : ℕ) (hN : 0 < N), Nonempty (MatrixFactorData T.FA N hN))
    (e : ℝ) (W : CommonPieceWitness F e) (P : Fin 4 → M) (hP : Row W.X 1 P)
    (hBase : BaseDerivLowerBound F T e W P)
    (U : Fin 3 → M) (hu : ∀ a, CentralCut W P a (U a))
    (s : Finset (Rule M)) {δ : ℝ} (hd : 0 < δ) :
    ∃ (N : ℕ) (hn : 0 < N) (B : MatrixFactorData T.FA N hn) (d : M → B.MN)
      (w : Tags → B.MN) (v : Fin 3 → B.MN),
      Pinned B d ∧ Checks B d s ∧ (∀ l, d (P l)=0) ∧
      (∀ i, pin B*w i=w i) ∧ (∀ i, box B (source W P i) (source W P i)*w i=w i) ∧
      (∀ a, pin B*v a=v a) ∧ (∀ a i, box B (atom W P a i) (atom W P a i)*v a=w (some (a,i))) ∧
      (∀ a, ∀ x ∈ generators W P a (U a), adjust B d (v a) x=0) ∧
      ∀ b, Pay B b (fun y => (∀ i, d (base W P i)*y=0) ∧ ∀ i, w i*y=0) →
        3/2-e-e^2 + (e^2 + ∑ a, c W P a) - (1 - ∑ l, F.tr (P l)^2) - δ ≤ b := by
  choose f hf using fun a => finite_inner T _ (gen_rel hP (hu a)).1 (gen_rel hP (hu a)).2
    (show 0 < δ/3 by positivity)
  let S := flagRules P ∪ (s ∪ Finset.univ.biUnion f)
  obtain ⟨n,hn,B,d,hsize,pd,ck,h⟩ := finite_table F T hMF e W P hP hBase S
  obtain ⟨w,pw,bw,lower⟩ := with_sources B hP hsize pd h
  have pf := flag_price B hP.toPartition (fun r hr => ck r (Finset.mem_union_left _ hr)) pd
  obtain ⟨u,pu,lu⟩ := Pay.restrict B _ pf lower
  let d' := fun x => d x*u
  have pd' : Pinned B d' := fun x => by unfold d'; rw [← mul_assoc,pd]
  have ck' : Checks B d' S := adjust_right B ck u
  have ca (a) : Checks B d' (f a) := fun r hr =>
    ck' r (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hr⟩)))
  choose v pv pay using fun a => hf a B d' pd' (ca a)
  have pn (i) : pin B*(w i*u)=w i*u := by rw [← mul_assoc,pw]
  have bn (i) : box B (source W P i) (source W P i)*(w i*u)=w i*u := by rw [← mul_assoc,bw]
  choose z pz bz hz using fun a => gauge B hP (hu a) (fun i => w (some (a,i))*u)
    (fun i => pn _) (fun i => bn (some (a,i))) (pv a)
  have pc := pay_sum pay
  have he : (∑ _ : Fin 3, δ/3) = δ := by rw [Fin.sum_univ_three]; ring
  rw [he] at pc
  obtain ⟨t,pt,lt⟩ := Pay.restrict B _ pc lu
  refine ⟨n,hn,B,fun x => d' x*t,fun i => w i*u*t,fun a => z a*t,
    fun x => by rw [← mul_assoc,pd'],?_,?_,fun i => by rw [← mul_assoc,pn],
    fun i => by rw [← mul_assoc,bn],fun a => by rw [← mul_assoc,pz],
    fun a i => by rw [← mul_assoc,bz],?_,?_⟩
  · exact adjust_right B (fun r hr => ck' r
      (Finset.mem_union_right _ (Finset.mem_union_left _ hr))) t
  · intro l
    dsimp only [d']
    rw [pu l,zero_mul]
  · intro a x hx
    have h0 := pt a x hx
    rw [adjust,← hz a x hx,innerJet,sub_mul,sub_mul,mul_assoc (Rop _ _),mul_assoc (L _ _)] at h0
    exact h0
  · intro b hb
    apply lt
    apply hb.mono le_rfl
    intro y hy
    simp only [d',mul_assoc] at hy
    exact hy

