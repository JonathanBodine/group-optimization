import GeneralDeltaIP.FlowEquality.Near
import GeneralDeltaIP.FlowEquality.Count

/-! # Bounded deletion blocking all accessible bad edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow.Equality

open Finset DirectedPaths
open scoped Classical

variable {U V I : Type} [DecidableEq U] {D : Digraph U} {S T X Z C : Finset U}
  {k : ℕ} {x y : U}

private theorem minimal (cut : Cuts D S T C) :
    ∃ W ⊆ C, Essential D S T W := by
  let F := C.powerset.filter (Cuts D S T)
  have non : F.Nonempty := ⟨C,mem_filter.mpr ⟨mem_powerset.mpr le_rfl,cut⟩⟩
  obtain ⟨W,m,min⟩ := exists_min_image F card non
  obtain ⟨sub,c⟩ := mem_filter.mp m
  rw [mem_powerset] at sub
  refine ⟨W,sub,c,?_⟩
  intro v hv co
  exact (card_erase_lt_of_mem hv).not_ge (min _ (mem_filter.mpr
    ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),co⟩))

private theorem forced (lower : ∀ X, Cuts D S T X → k ≤ X.card)
    (cover : ∀ W, Essential D S T W → W.card ≤ k+1 → ∀ x ∈ W, ¬Access D S Z x)
    (sub : Z ⊆ X) (ax : Access D S X x) (ay : Access D S X y)
    (cut : Cuts D S (insert x (insert y T)) C) (lim : C.card ≤ k+1) :
    ∃ w, Dom D S X w x ∧ Dom D S X w y := by
  obtain ⟨W,le,ess⟩ := minimal (T := T) (C := C) (D := D) (S := S)
    (fun v hv ↦ cut v (mem_insert_of_mem (mem_insert_of_mem hv)))
  have safe := cover W ess ((card_le_card le).trans lim)
  have one : (C \ W).card ≤ 1 := by
    rw [card_sdiff_of_subset le]
    have := lower W ess.1
    omega
  have out : (C \ W).Nonempty := by
    by_contra empty
    have inc : C ⊆ W := fun i hi ↦ by_contra fun no ↦ empty ⟨i,mem_sdiff.mpr ⟨hi,no⟩⟩
    exact cut x (mem_insert_self ..) ((ax.shrink sub).avoid safe |>.shrink
      (inc.trans subset_union_right))
  obtain ⟨w,m⟩ := out
  have elim (v) (hv : v ∈ insert x (insert y T)) (reach : Access D S (insert w X) v) :
      False := by
    have a : Access D S (insert w X ∪ W) v :=
      reach.avoid (fun u hu acc ↦ safe u hu (acc.shrink (sub.trans (subset_insert ..))))
    apply cut v hv
    apply a.shrink
    intro i hi
    by_cases inside : i ∈ W
    · exact mem_union_right _ inside
    exact mem_union_left _ (mem_insert.mpr
      (Or.inl (card_le_one.mp one _ (mem_sdiff.mpr ⟨hi,inside⟩) _ m)))
  exact ⟨w,⟨ax,elim _ (mem_insert_self ..)⟩,ay,elim _ (mem_insert_of_mem (mem_insert_self ..))⟩

theorem ends_edge (f : I → Dart V) (e : I ⊕ V) :
    Edge (directed f) (leftEnd f e) (rightEnd f e) := by
  cases e with
  | inr v => exact Or.inl rfl
  | inl i =>
    refine Or.inr ⟨i,Or.inl ⟨rfl,?_⟩⟩
    exact mate_twice _

theorem guard : Guard := by
  intro V I _ _ f S bad p d pack bound
  let F := univ.filter fun A ↦ (∀ e ∈ A, bad e) ∧ (ends f A).card = 2*A.card ∧
      Joins (directed f) S (ends f A) (2*A.card)
  have non : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp,by simp [ends],?_⟩⟩
    rw [accessMenger]
    simp
  obtain ⟨A,m,max⟩ := exists_max_image F card non
  obtain ⟨_,wrong,count,joins⟩ := mem_filter.mp m
  have small := bound _ wrong count joins
  have lower := accessMenger.mp joins
  obtain ⟨Z,size,cover⟩ := nearCuts _ _ _ _ lower
  let X := sites (ends f A ∪ Z)
  have yz : ends f A ∪ Z ⊆ both X := both_sites _
  obtain ⟨Y,sy,block⟩ := dominatorGuard f S X p pack
  refine ⟨X ∪ Y,?_,?_⟩
  · have sx : X.card ≤ (ends f A).card + Z.card := card_image_le.trans (card_union_le _ _)
    have hmul := Nat.mul_le_mul (show 2*A.card ≤ 2*d by omega)
      (show 2*A.card+1 ≤ 2*d+1 by omega)
    apply (card_union_le _ _).trans
    unfold guardCost
    omega
  intro e badE l r
  let x := leftEnd f e
  let y := rightEnd f e
  have sub : both X ⊆ both (X ∪ Y) := fun i hi ↦ in_both.mpr (mem_union_left _ (in_both.mp hi))
  have a := l.shrink sub
  have b := r.shrink sub
  have xout : x ∉ ends f A := fun hit ↦ a.out (yz (mem_union_left _ hit))
  have yout : y ∉ ends f A := fun hit ↦ b.out (yz (mem_union_left _ hit))
  have diff : x ≠ y := edge_distinct f (ends_edge f e)
  have fresh : e ∉ A := fun he ↦ xout (mem_union_left _ (mem_image_of_mem _ he))
  have eq : ends f (insert e A) = insert x (insert y (ends f A)) := by
    rw [ends,image_insert,image_insert,insert_union,union_insert]
    rfl
  have lim : ¬Joins (directed f) S (ends f (insert e A)) (2*(insert e A).card) := by
    intro j
    have c : (ends f (insert e A)).card = 2*(insert e A).card := by
      rw [eq,card_insert_of_notMem (by simp [xout,diff]),card_insert_of_notMem yout,
        count,card_insert_of_notMem fresh]
      omega
    have le := max _ (mem_filter.mpr ⟨mem_univ _,fun i hi ↦ (mem_insert.mp hi).elim (fun t ↦ t ▸ badE) (wrong i),c,j⟩)
    rw [card_insert_of_notMem fresh] at le
    omega
  rw [accessMenger,eq,card_insert_of_notMem fresh] at lim
  push Not at lim
  obtain ⟨C,cut,lt⟩ := lim
  obtain ⟨w,da,db⟩ := forced lower cover (subset_union_right.trans yz) a b cut (by omega)
  exact block w _ _ (ends_edge f e) da db l

end GroupOptimization.GeneralDeltaIP.Flow.Equality
