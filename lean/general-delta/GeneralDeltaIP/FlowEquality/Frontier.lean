import GeneralDeltaIP.FlowEquality.Access

/-! # The smallest source side of a minimum separator -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open DirectedPaths Finset
open scoped Classical

namespace Cut

variable {U : Type} [DecidableEq U] [Fintype U]
  {D : Digraph U} {S T X R W : Finset U} {k : ℕ}

def front (D : Digraph U) (S R : Finset U) :=
  univ.filter fun x ↦ x ∈ S ∨ ∃ y ∈ R, D.Adj y x

def rim (D : Digraph U) (S R : Finset U) := front D S R \ R
def seen (D : Digraph U) (S X : Finset U) := univ.filter (Access D S X)

@[simp] theorem front_mem {x} :
    x ∈ front D S R ↔ x ∈ S ∨ ∃ y ∈ R, D.Adj y x := by simp [front]

omit [DecidableEq U] in
@[simp] theorem seen_mem {x} : x ∈ seen D S X ↔ Access D S X x := by simp [seen]

theorem stopped {x} (a : Access D S (rim D S R) x) : x ∈ R := by
  induction a with
  | start h out =>
    exact by_contra fun no ↦ out (mem_sdiff.mpr ⟨front_mem.mpr (Or.inl h),no⟩)
  | step _ e out ih =>
    exact by_contra fun no ↦ out (mem_sdiff.mpr
      ⟨front_mem.mpr (Or.inr ⟨_,ih,e⟩),no⟩)

theorem rim_subset : rim D S (seen D S X) ⊆ X := by
  intro x hx
  obtain ⟨f,no⟩ := mem_sdiff.mp hx
  by_contra out
  apply no
  rw [seen_mem]
  rcases front_mem.mp f with h|⟨y,hy,edge⟩
  · exact .start h out
  exact .step (seen_mem.mp hy) edge out

theorem lower (bound : ∀ X, Cuts D S T X → k ≤ X.card) (h : Disjoint R T) :
    k ≤ (rim D S R).card :=
  bound _ fun _ ht a ↦ disjoint_left.mp h (stopped a) ht

omit [DecidableEq U] in
theorem disjoint (cut : Cuts D S T X) : Disjoint (seen D S X) T :=
  disjoint_left.mpr fun _ hx ht ↦ cut _ ht (seen_mem.mp hx)

theorem submod :
    (rim D S (R ∩ W)).card + (rim D S (R ∪ W)).card ≤
      (rim D S R).card + (rim D S W).card := by
  let F := fun L ↦ front D S L ∪ L
  have mono {A B} (h : A ⊆ B) : F A ⊆ F B := by
    intro x hx
    rcases mem_union.mp hx with p|m
    · exact mem_union_left _ (front_mem.mpr ((front_mem.mp p).imp_right
        (fun ⟨y,hy,e⟩ ↦ ⟨y,h hy,e⟩)))
    exact mem_union_right _ (h m)
  have le : F (R ∪ W) ⊆ F R ∪ F W := by
    intro x hx
    simp only [F,mem_union,front_mem] at hx ⊢
    rcases hx with (m|⟨y,a|b,e⟩)|(a|b)
    · exact Or.inl (Or.inl (Or.inl m))
    · exact Or.inl (Or.inl (Or.inr ⟨y,a,e⟩))
    · exact Or.inr (Or.inl (Or.inr ⟨y,b,e⟩))
    · exact Or.inl (Or.inr a)
    exact Or.inr (Or.inr b)
  have i : F (R ∩ W) ⊆ F R ∩ F W :=
    subset_inter (mono inter_subset_left) (mono inter_subset_right)
  have eq (A) : (rim D S A).card + A.card = (F A).card := card_sdiff_add_card _ _
  have := card_union_add_card_inter (F R) (F W)
  have := card_union_add_card_inter R W
  have := card_le_card le
  have := card_le_card i
  have := eq R
  have := eq W
  have := eq (R ∩ W)
  have := eq (R ∪ W)
  omega

def Smallest (D : Digraph U) (S T R : Finset U) (k : ℕ) : Prop :=
  Disjoint R T ∧ (rim D S R).card = k ∧
    ∀ W, Disjoint W T → (rim D S W).card ≤ k → R ⊆ W

theorem smallest (bound : ∀ X, Cuts D S T X → k ≤ X.card)
    (some : ∃ X, Cuts D S T X ∧ X.card ≤ k) :
    ∃ R, Smallest D S T R k := by
  let F := univ.filter fun L ↦ Disjoint L T ∧ (rim D S L).card ≤ k
  obtain ⟨X,cut,size⟩ := some
  have non : F.Nonempty := ⟨seen D S X, mem_filter.mpr
    ⟨mem_univ _,disjoint cut,(card_le_card rim_subset).trans size⟩⟩
  obtain ⟨R,hR,min⟩ := exists_min_image F card non
  obtain ⟨_,avoid,le⟩ := mem_filter.mp hR
  refine ⟨R,avoid,le.antisymm (lower bound avoid),?_⟩
  intro W safe lim
  have hi := Disjoint.mono_left (inter_subset_left (s₂ := W)) avoid
  have hu := lower bound (disjoint_union_left.mpr ⟨avoid,safe⟩)
  have sub : (rim D S (R ∩ W)).card ≤ k := by
    have edge := submod (D := D) (S := S) (R := R) (W := W)
    omega
  have eq := eq_of_subset_of_card_le inter_subset_left
    (min (R ∩ W) (mem_filter.mpr ⟨mem_univ _,hi,sub⟩))
  exact eq ▸ (inter_subset_right (s₁ := R) (s₂ := W))

theorem shields (bound : ∀ X, Cuts D S T X → k ≤ X.card) :
    ∃ Y : Finset U, Y.card ≤ k ∧ ∀ X, Cuts D S T X → X.card ≤ k →
      ∀ x ∈ X, ¬Access D S Y x := by
  by_cases h : ∃ X, Cuts D S T X ∧ X.card ≤ k
  · obtain ⟨R,_,size,min⟩ := smallest bound h
    refine ⟨rim D S R,size.le,?_⟩
    intro X cut le x hx a
    exact (seen_mem.mp (min _ (disjoint cut)
      ((card_le_card rim_subset).trans le) (stopped a))).out hx
  exact ⟨∅,by simp,fun X cut le ↦ (h ⟨X,cut,le⟩).elim⟩

end Cut
end GroupOptimization.GeneralDeltaIP.Flow.Equality
