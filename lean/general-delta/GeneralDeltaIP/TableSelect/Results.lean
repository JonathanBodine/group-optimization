import GeneralDeltaChallenges.TableCluster
import GeneralDeltaIP.TableBest.Results

/-! # Selecting two lists of marks and counting their clusters -/

namespace GroupOptimization.GeneralDeltaIP.TableCluster

open TableCut Binary Function

/-- Removing demands preserves admissibility, so a maximizing record
exists. Its common spanning pins give the required bound on its order. -/
theorem select : Select := by
  intro E W _ U P s L k full bound
  have empty : Allowed s L ∅ ∅ := by simp [Allowed]
  have closed (A B : Set E) (h : Allowed s L A B) (S : Set E) (sa : S ⊆ A)
      (T : Set E) (tb : T ⊆ B) : Allowed s L S T := by
    refine ⟨sa.trans h.1,tb.trans h.2.1,h.2.2.1.mono sa tb,fun i ↦ ?_⟩
    exact (Set.ncard_le_ncard (Set.inter_subset_inter (Set.union_subset_union sa tb)
      Set.Subset.rfl)).trans (h.2.2.2 i)
  obtain ⟨S,T,m,record⟩ := best U P (Allowed s L) full empty closed
  have spans (D : Set E) : Spans U (P ∪ D) :=
    le_antisymm (finrank_project_le U _) (full.ge.trans (Mark.Linking.mono U Set.subset_union_left))
  obtain ⟨H,pins⟩ := expose U P S T m (spans S) (spans T) record.2.2.2.1
  exact ⟨S,T,m,record,bound S T H m record.1 record.2.1 record.2.2.1 pins⟩

/-- Charge each touched cluster to a distinct mark from one of the lists. -/
theorem count : Count := by
  intro E W _ _ P S T s layout
  choose e hit using fun i : touched s S T ↦
    (show ∃ x, x ∈ (S ∪ T) ∩ s i.val from i.property)
  let mark : touched s S T → ↥(S ∪ T) := fun i ↦ ⟨e i,(hit i).1⟩
  have inj : Injective mark := by
    intro i j same
    apply Subtype.ext
    by_contra ne
    have eq : e i = e j := congrArg Subtype.val same
    exact Set.disjoint_left.mp (layout.apart _ _ ne) (hit i).2 (eq.symm ▸ (hit j).2)
  have le := Nat.card_le_card_of_injective mark inj
  rw [Nat.card_coe_set_eq,Nat.card_coe_set_eq] at le
  exact le.trans (Set.ncard_union_le _ _)

end GroupOptimization.GeneralDeltaIP.TableCluster
