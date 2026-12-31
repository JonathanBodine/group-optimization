import GeneralDeltaIP.GridPrepare.Basic
import GeneralDeltaIP.GridClear.Results

/-! # Maximizing contractions within a bundle and deletions outside -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Grid

open Finset Matrix Module Binary Function Relations Mark Block
open scoped Classical

variable {E : Type} [Fintype E] {U : Space E} {X Y J D : Set E} {P : Set (Set E)} {t : ℕ}

theorem LinkedBundle.maximal (net : LinkedBundle U X Y P t) (laws : ClearLaws) :
    ∃ J ⊆ ⋃₀ P, ∃ D ⊆ ordinary X Y P, Prepared (cleared U J D) X Y (shorten P J) t := by
  let choices := {p : Set E × Set E | p.1 ⊆ ⋃₀ P ∧ p.2 ⊆ ordinary X Y P ∧
    Connects (cleared U p.1 p.2) X Y t}
  have init : (∅,∅) ∈ choices :=
    ⟨Set.empty_subset _,Set.empty_subset _,by simpa only [cleared_empty] using net.link⟩
  obtain ⟨⟨J,D⟩,⟨pins,del,con⟩,best⟩ :=
    Set.exists_max_image choices (fun p ↦ p.1.ncard + p.2.ncard) choices.toFinite ⟨_,init⟩
  dsimp only at pins del con best
  refine ⟨J,pins,D,del,net.shorten_at pins del con,?_,?_⟩
  · intro e he good
    rw [sUnion_shorten] at he
    have dis : Disjoint {e} (J ∪ D) := Set.disjoint_singleton_left.mpr
      fun m ↦ m.elim he.2 (fun d ↦ del d (.inr he.1))
    have ok : Connects (cleared U (J ∪ {e}) D) X Y t := by
      intro S sub sep
      rw [cleared_pin laws U dis]
      exact good S sub sep
    have size := best (J ∪ {e},D) ⟨Set.union_subset pins (Set.singleton_subset_iff.mpr he.1),del,ok⟩
    dsimp only at size
    rw [Set.union_comm J,Set.singleton_union,Set.ncard_insert_of_notMem he.2] at size
    omega
  · intro e he good
    by_cases hit : e ∈ J ∪ D
    · exact (laws U J D).2.2 _ hit
    have was : e ∈ ordinary X Y P := by
      unfold ordinary at he
      rw [sUnion_shorten] at he
      exact fun m ↦ he (m.imp_right fun mem ↦ ⟨mem,fun j ↦ hit (.inl j)⟩)
    have ok : Connects (cleared U J (D ∪ {e})) X Y t := by
      rw [cleared,← Set.union_assoc,free_union _ (J ∪ D)]
      exact good
    have size := best (J,D ∪ {e}) ⟨pins,Set.union_subset del (Set.singleton_subset_iff.mpr was),ok⟩
    dsimp only at size
    have miss : e ∉ D := fun d ↦ hit (.inr d)
    rw [Set.union_comm D,Set.singleton_union,Set.ncard_insert_of_notMem miss] at size
    omega

end GroupOptimization.GeneralDeltaIP.Grid
