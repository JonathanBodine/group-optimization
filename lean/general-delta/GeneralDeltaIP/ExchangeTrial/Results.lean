import GeneralDeltaChallenges.ExchangeTrial
import GeneralDeltaIP.PortCutRemove.Results
import GeneralDeltaIP.TableExpose.Results
import GeneralDeltaIP.TableWitnesses.Results
import GeneralDeltaIP.TableLimits.Results

/-! # Retaining a sublist of a pinned trial and splitting it by colors -/

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Module Binary Mark TableCut PotentialTable Switch Relations
open scoped Classical

/-- Removing demands from a tight left list loses exactly their count
in the minimum order. Assigning all physical labels to the right is tight. -/
private theorem thin_minimum {E : Type} [Fintype E] {U : Space E} {P A C : Set E}
    (lower : Lower U P A C A.ncard) (Y : Set E) (sub : Y ⊆ A) :
    MinimumOrder U P Y C Y.ncard := by
  have low : Lower U P Y C Y.ncard := by
    intro D hd
    have cover : A ∪ D ⊆ (Y ∪ D) ∪ (A \ Y) := by
      rintro e (ha|h)
      · by_cases hit : e ∈ Y
        · exact .inl (.inl hit)
        exact .inr ⟨ha,hit⟩
      exact .inl (.inr h)
    have rank := (Linking.mono U cover).trans
      ((Grid.Capacity.subadd U _ _).trans (Nat.add_le_add_left (Grid.Capacity.card U _) _))
    have bound := lower D hd
    have size := Set.ncard_inter_add_ncard_sdiff_eq_ncard A Y
    rw [Set.inter_eq_self_of_subset_right sub] at size
    unfold cost at bound ⊢
    omega
  refine ⟨low,∅,Set.empty_subset _,le_antisymm ?_ (low ∅ (Set.empty_subset _))⟩
  rw [cost,Set.union_empty,add_comm]
  exact Nat.add_le_add (finrank_project_le U _) (Grid.Capacity.card U _)

theorem thinTrial : ThinTrial := by
  intro F V _ _ T A C H B m faith size right pins Y sub
  have full (S : Set (F ⊕ V)) : Spans T (physical F V ∪ S) :=
    le_antisymm (finrank_project_le T _) ((PortCut.spans faith).ge.trans
      (Linking.mono T Set.subset_union_left))
  have lower := converse T _ _ _ H m pins
  rw [← size] at lower
  have opt := thin_minimum lower _ sub
  rw [Set.ncard_image_of_injective _ Sum.inr_injective] at opt
  obtain ⟨Q,showing⟩ := TableCut.expose T _ _ C _ (full _) (full _) opt
  obtain ⟨rank,span,other⟩ := kernel T _ _ _ _ _ showing
  refine ⟨Sum.inl ⁻¹' Q,?_⟩
  have back : Sum.inl '' (Sum.inl ⁻¹' Q) = Q :=
    Set.image_preimage_eq_of_subset showing.1
  rw [back]
  exact ⟨rank,span,le_antisymm (finrank_project_le _ _)
    (other.ge.trans (Linking.mono _ right))⟩

private theorem count_union {V J : Type} [Fintype V] [Fintype J] {m : ℕ}
    (Y : J → Set V) (bound : ∀ j, (Y j).ncard ≤ m) (D : Set J) :
    (⋃ j ∈ D, Y j).ncard ≤ D.ncard * m := by
  induction D,Set.toFinite D using Set.Finite.induction_on with
  | empty => simp
  | @insert j D fresh _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound j) ih)

theorem colorTrials : ColorTrials := by
  intro F V W J _ _ _ T own X B near c m faith color test A C H k allowed size _ pins
  let Y (j : J) := {v : V | Sum.inr v ∈ A ∧ c (own v) = j}
  have small (j : J) : (Y j).ncard ≤ m := by
    refine test (Y j) ?_ ?_ (thinTrial T A C H B k faith size allowed.2 pins _ ?_)
    · intro v hv
      obtain ⟨w,hw,eq⟩ := allowed.1.1 hv.1
      exact Sum.inr.inj eq ▸ hw
    · intro v hv w hw close
      exact allowed.1.2 v w hv.1 hw.1 (color _ _ close (hv.2.trans hw.2.symm))
    rintro _ ⟨v,hv,rfl⟩
    exact hv.1
  have cover : A ⊆ Sum.inr '' (⋃ j ∈ Set.univ, Y j) := by
    intro e he
    obtain ⟨v,_,rfl⟩ := allowed.1.1 he
    exact ⟨v,Set.mem_biUnion (Set.mem_univ (c (own v))) ⟨he,rfl⟩,rfl⟩
  have high := Set.ncard_le_ncard cover
  rw [size,Set.ncard_image_of_injective _ Sum.inr_injective] at high
  have bound := count_union Y small Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at bound
  exact high.trans bound

end GroupOptimization.GeneralDeltaIP.PathExchange
