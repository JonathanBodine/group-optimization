import GeneralDeltaIP.AstraDisk.StarPair

/-! # The two-page drawing with a private midpoint and two straight pieces per half-edge -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Book

variable {E V F : Type} {a b : E → V} {c d : E → F}
    {i j : Port E} {A : List (Port E)} {z : Plane} {x : F}
    {L : List (Record E F)}

lemma owner_exists {v} (m : v ∈ active a b) : ∃ i, owner a b i = v := by
  rcases m with ⟨e,rfl⟩|⟨e,rfl⟩
  · exact ⟨(e,false),rfl⟩
  exact ⟨(e,true),rfl⟩

lemma Fold.upper (h : Fold a b A) : InjOn (upper A a b) (active a b) := by
  intro u m v n eq
  obtain ⟨i,rfl⟩ := owner_exists m
  obtain ⟨j,rfl⟩ := owner_exists n
  apply h.top.left_inj
  simpa [Book.upper,pivot] using congrArg (fun p : Plane ↦ p 0) eq

lemma Fold.lower (h : Fold a b A) : Injective (Book.lower A) := by
  intro u v eq
  apply h.bottom.left_inj (i := (u,false)) (j := (v,false))
  simpa [Book.lower,pivot] using congrArg (fun p : Plane ↦ p 0) eq

lemma above_below (A : List (Port E)) (a b : E → V) (v e) :
    upper A a b v ≠ lower A e := by
  intro eq
  have pos := upper_above A a b v
  rw [eq] at pos
  exact pos.not_gt (lower_below _ _)

lemma Fold.up (h : Fold a b A) {v} (m : v ∈ active a b)
    (l : Book.upper A a b v ∈ bend A a b i) : owner a b i = v := by
  obtain ⟨j,rfl⟩ := owner_exists m
  by_cases e : j = i
  · exact congrArg _ e.symm
  exact ((h.meet e (Arm.left (bend_arm A a b j).2) l).resolve_right
    (fun p ↦ above_below _ _ _ _ _ p.2)).1.symm

lemma Fold.down (h : Fold a b A) {e} (l : Book.lower A e ∈ bend A a b i) : i.1 = e := by
  by_cases v : (e,false) = i
  · exact congrArg Prod.fst v.symm
  exact ((h.meet v (Arm.right (bend_arm A a b (e,false)).2) l).resolve_left
    (fun p ↦ above_below _ _ _ _ _ p.2.symm)).1.symm

def points (A : List (Port E)) (a b : E → V) :=
  upper A a b '' active a b ∪ range (lower A)

lemma Fold.draw [Finite E] (h : Fold a b A) :
    Drawing (Book.upper A a b ∘ owner a b) (Book.lower A ∘ Prod.fst)
      (bend A a b) (points A a b) := by
  refine ⟨(((finite_range a).union (finite_range b)).image _).union (finite_range _),
    bend_arm _ _ _,?_,?_⟩
  · intro i
    refine Subset.antisymm ?_ (insert_subset ⟨.inl (mem_image_of_mem _ (owner_mem a b _)),
      Arm.left (bend_arm A a b i).2⟩ (singleton_subset_iff.mpr
        ⟨.inr (mem_range_self _),Arm.right (bend_arm A a b i).2⟩))
    rintro _ ⟨⟨v,m,rfl⟩|⟨e,rfl⟩,l⟩
    · exact .inl (congrArg _ (h.up m l).symm)
    exact .inr (congrArg _ (h.down l).symm)
  rintro i j ne z ⟨m,n⟩
  rcases h.meet ne m n with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .inl (mem_image_of_mem _ (owner_mem a b _))
  exact .inr (mem_range_self _)

def leftEnd (a b : E → V) (e : E) : active a b := ⟨a e,.inl (mem_range_self _)⟩
def rightEnd (a b : E → V) (e : E) : active a b := ⟨b e,.inr (mem_range_self _)⟩

lemma Fold.picture [Finite E] (h : Fold a b A) :
    Rings.Picture (leftEnd a b) (rightEnd a b) (Book.upper A a b ∘ Subtype.val)
      (Book.lower A) (bend A a b) := by
  refine ⟨fun x y e ↦ Subtype.ext (h.upper x.property y.property e),h.lower,?_,?_⟩
  · apply disjoint_left.mpr
    rintro _ ⟨i,rfl⟩ ⟨e,k⟩
    exact above_below _ _ _ _ _ k.symm
  have eq : firstEnd (Book.upper A a b ∘ Subtype.val ∘ leftEnd a b)
      (Book.upper A a b ∘ Subtype.val ∘ rightEnd a b) = Book.upper A a b ∘ owner a b := by
    funext ⟨e,d⟩
    cases d <;> rfl
  have v : range (Book.upper A a b ∘ (Subtype.val : active a b → V)) =
      Book.upper A a b '' active a b := by rw [range_comp,Subtype.range_coe]
  rw [v,Function.comp_assoc,Function.comp_assoc,eq]
  exact h.draw

end Book

end GroupOptimization.GeneralDeltaIP.Astra.Disk
