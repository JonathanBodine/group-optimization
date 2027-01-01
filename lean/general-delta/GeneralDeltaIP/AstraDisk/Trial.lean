import GeneralDeltaChallenges.AstraDiskPatch
import GeneralDeltaIP.ExchangeWindow.Results

/-! # Arbitrary physical pins and thinning a path test -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Module Cap Saturation Replication
open Subdivision Tracks Wall Perimeter PortCut PotentialTable TableRegion TableEdit
open scoped Classical

namespace Patch

variable {F H I V : Type} {r x y n t k h b a : ℕ} {P Q : Site r} {D : Link r → ℕ}
    {T T' : Relations.Rel F (Tracks.Mark D)} {q : F → H} {z : F → H × Bool}
    {B C X : Set (Site r)} {o : Site r}

open PathExchange Mark TableCut Block

lemma thin [Fintype F] [Fintype V] {T : Relations.Rel F V} {A U Y : Set V}
    (k : Faithful T) (t : trial T A Y) (sub : U ⊆ A) : trial T U Y := by
  obtain ⟨H,d,m,l⟩ := t
  let R := (Sum.inl '' H : Set (F ⊕ V))
  obtain ⟨J,s,eq,c⟩ := Grid.Maximum.basis T ∅ R
  rw [Set.empty_union,Set.empty_union] at eq
  have zero : rk T ∅ = 0 := Nat.eq_zero_of_le_zero (by simpa using Grid.Capacity.card T ∅)
  rw [Set.empty_union,zero,zero_add] at c
  have dim : rk T R + finrank (ZMod 2) (Block.center T R) = finrank (ZMod 2) T :=
    finrank_map_add_finrank_inf_ker T (restrictCoords (ZMod 2) R)
  have span (X) (w : Spans (Block.center T R) X) : Spans T (X ∪ J) := by
    have upper : rk T (X ∪ J ∪ R) + rk T ((X ∪ J) ∩ R) ≤ rk T (X ∪ J) + rk T R :=
      finrank_project_submodular T _ _
    rw [Set.union_assoc,Set.union_eq_self_of_subset_left s] at upper
    have lower := Linking.mono T (Set.subset_inter
      (show J ⊆ X ∪ J from Set.subset_union_right) s)
    have pin := Outside.pin_rank T R X
    unfold Spans at w
    rw [← pin,w,add_comm (finrank (ZMod 2) (Block.center T R)),dim] at upper
    refine le_antisymm (finrank_project_le _ _) ?_
    omega
  refine thinTrial T (Sum.inr '' A) (Sum.inr '' Y) J Y A.ncard k
    (Set.ncard_image_of_injective _ Sum.inr_injective) Set.Subset.rfl ?_ U (Set.image_mono sub)
  refine ⟨s.trans (Set.image_subset_range _ _),c,?_,span _ m,span _ l⟩
  rw [eq,← d]
  exact dim

lemma family [Fintype V] [Fintype I] (Y : I → Set V) (bound : ∀ j, (Y j).ncard ≤ h) :
    (⋃ j, Y j).ncard ≤ Fintype.card I * h := by
  suffices u : ∀ D : Set I, (⋃ j ∈ D, Y j).ncard ≤ D.ncard * h by
    simpa [Nat.card_eq_fintype_card] using u Set.univ
  intro D
  induction D,Set.toFinite D using Set.Finite.induction_on with
  | empty => simp
  | @insert j D fresh _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem fresh,Nat.succ_mul,add_comm]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound j) ih)

end Patch

end GroupOptimization.GeneralDeltaIP.Astra.Disk
