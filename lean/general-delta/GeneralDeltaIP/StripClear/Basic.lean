import GeneralDeltaChallenges.StripClear
import GeneralDeltaIP.RepairBasics.Results

/-! # Minimizing the number of edges left while keeping the response -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Strip

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair Replication

variable {E F I J M N L : Type} {A B C D S R X Y H V P Q : Set I}
    {U W : Space I} {x y : Bits I} {k m n r w : ℕ}

theorem choosePins : ChoosePins := by
  intro I _ U S H V P sub
  let F := {C | C ⊆ H ∪ V ∧ response U C S = response U P S}
  obtain ⟨C,⟨le,eq⟩,min⟩ := Set.exists_min_image F
    (fun C ↦ (leftOver H V C).ncard) F.toFinite ⟨P,sub,rfl⟩
  refine ⟨C,eq,le,?_⟩
  intro D small same better
  exact not_lt_of_ge (min D ⟨small,same.trans eq⟩) (Set.ncard_lt_ncard better)

theorem better : Better := by
  intro I H V P D dis sub ne
  have sep := Set.disjoint_left.mp dis
  unfold improves leftOver
  unfold leftOver at sub
  simp only [Set.ssubset_def,Set.subset_def,Set.mem_union,Set.mem_sdiff,Set.mem_inter_iff] at *
  constructor
  · grind
  intro hin
  apply ne
  ext i
  simp only [Set.mem_inter_iff]
  grind

theorem uniqueRemainder : UniqueRemainder := by
  intro I U S H V P dis opt
  have full : (H ∩ P) ∪ (V ∩ P) = P := by
    rw [← Set.union_inter_distrib_right,Set.inter_eq_self_of_subset_right opt.1]
  refine ⟨Set.subset_union_right,?_⟩
  intro D sub same
  by_contra ne
  have left : leftOver H V P ⊆ H ∪ V :=
    Set.union_subset_union Set.sdiff_subset Set.inter_subset_left
  apply opt.2 ((H ∩ P) ∪ D) (Set.union_subset
    (Set.inter_subset_left.trans Set.subset_union_left) (sub.trans left)) _ (better H V P D dis sub ne)
  unfold response at same ⊢
  rwa [← cut_union,← cut_union,full] at same

end GroupOptimization.GeneralDeltaIP.Strip
