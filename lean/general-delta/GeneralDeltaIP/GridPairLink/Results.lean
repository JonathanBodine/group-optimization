import GeneralDeltaChallenges.GridPairColumns
import GeneralDeltaIP.GridDirect.Results
import GeneralDeltaIP.GridCapacity.Results
import GeneralDeltaIP.GridMaximum.Results
import GeneralDeltaIP.GridPrune.Results

/-! # Linking two independent circuit spans after pinning the other circuits -/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Mark Block
open scoped Classical

variable {E : Type} {P : Set (Set E)} {C D : Set E}

theorem Pieces.omit_pair (p : Pieces P) (c : C ∈ P) (d : D ∈ P) :
    (⋃₀ P) \ (C ∪ D) = ⋃₀ (P \ {C,D}) := by
  refine Set.Subset.antisymm ?_ ?_
  · rintro i ⟨⟨S,s,hi⟩,off⟩
    refine ⟨S,⟨s,?_⟩,hi⟩
    rintro (rfl|rfl)
    · exact off (.inl hi)
    exact off (.inr hi)
  rintro i ⟨S,⟨s,ne⟩,hi⟩
  refine ⟨⟨S,s,hi⟩,?_⟩
  rintro (ic|id)
  · exact Set.disjoint_left.mp (p.apart S s C c (fun eq ↦ ne (.inl eq))) hi ic
  exact Set.disjoint_left.mp (p.apart S s D d (fun eq ↦ ne (.inr eq))) hi id

theorem testPair : TestPair := by
  rintro E _ U P C D dir ⟨c,d,ne⟩
  change C ∈ P at c
  change D ∈ P at d
  change C ≠ D at ne
  have removed := dir.toPieces.omit_pair c d
  have pair := (pinDirect U P dir).2 (P \ {C,D}) Set.sdiff_subset
  have sub : ({C,D} : Set (Set E)) ⊆ P :=
    Set.insert_subset c (Set.singleton_subset_iff.mpr d)
  rw [Set.sdiff_sdiff_cancel_left sub,← removed] at pair
  have left : C ∈ ({C,D} : Set (Set E)) := .inl rfl
  have right : D ∈ ({C,D} : Set (Set E)) := .inr rfl
  have eq : ({C,D} : Set (Set E)) \ {C} = {D} := by
    ext S
    simp only [Set.mem_sdiff,Set.mem_insert_iff,Set.mem_singleton_iff]
    grind
  have skew := pair.skew C left
  rw [eq,Set.sUnion_singleton] at skew
  refine ⟨removed,?_,skew⟩
  rw [nullity,Set.ncard_union_eq (dir.apart C c D d ne),
    (overlap_zero_iff _ _ _).mp skew,(pair.circuit C left).card_eq,
    (pair.circuit D right).card_eq]
  omega

theorem makeLink : MakeLink := by
  intro E _ U P C D k dir pair test
  let A := (⋃₀ P) \ (C ∪ D)
  have c : C ∈ P := pair.1
  have d : D ∈ P := pair.2.1
  have dis := dir.apart C c D d pair.2.2
  have incl : C ∪ D ⊆ ⋃₀ P :=
    Set.union_subset (Set.subset_sUnion_of_mem c) (Set.subset_sUnion_of_mem d)
  have total : A ∪ (C ∪ D) = ⋃₀ P := Set.sdiff_union_of_subset incl
  obtain ⟨J,link,capacity⟩ := maximumLink (center U A) C D k dis test
  have skew : overlap (center U A) C D = 0 := (testPair U P C D dir pair).2.2
  rw [link.formula,skew,zero_add,← center_union,total] at capacity
  refine ⟨J,?_,capacity,?_,?_⟩
  · have avoid : Disjoint A J := by
      apply Set.disjoint_left.mpr
      intro i ha hj
      have one := Capacity.sub_ind link.ind (Set.singleton_subset_iff.mpr hj)
      have zero := Outside.pin_rank U A {i}
      rw [Set.union_eq_self_of_subset_left (Set.singleton_subset_iff.mpr ha)] at zero
      rw [Set.ncard_singleton] at one
      omega
    exact total ▸ Set.disjoint_union_left.mpr ⟨avoid,link.off⟩
  · have eq : (⋃₀ P) \ C = A ∪ D := by
      ext i
      have inside : i ∈ D → i ∈ ⋃₀ P := fun hi ↦ Set.subset_sUnion_of_mem d hi
      have no : i ∈ D → i ∉ C := fun hi ↦ Set.disjoint_right.mp dis hi
      simp only [A,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [eq,center_union]
    have pin := Outside.pin_rank (center U A) D J
    rw [Set.union_comm,link.right,add_comm] at pin
    exact Nat.add_left_cancel pin
  · have eq : (⋃₀ P) \ D = A ∪ C := by
      ext i
      have inside : i ∈ C → i ∈ ⋃₀ P := fun hi ↦ Set.subset_sUnion_of_mem c hi
      have no : i ∈ C → i ∉ D := fun hi ↦ Set.disjoint_left.mp dis hi
      simp only [A,Set.mem_sdiff,Set.mem_union]
      tauto
    rw [eq,center_union]
    have pin := Outside.pin_rank (center U A) C J
    rw [Set.union_comm,link.left,add_comm] at pin
    exact Nat.add_left_cancel pin

end GroupOptimization.GeneralDeltaIP.Grid
