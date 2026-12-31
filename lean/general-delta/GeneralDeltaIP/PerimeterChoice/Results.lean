import GeneralDeltaChallenges.PerimeterReady
import GeneralDeltaIP.PerimeterRegion.Results

/-! # Finding a side with enough marks -/

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Tracks
open scoped Classical

private theorem union_bound {V : Type} [Finite V] (B : Side → Set V) (m : ℕ)
    (bound : ∀ e, (B e).ncard ≤ m) (T : Set Side) :
    (⋃ e ∈ T, B e).ncard ≤ T.ncard * m := by
  induction T, Set.toFinite T using Set.Finite.induction_on with
  | empty => simp
  | @insert e T he _ ih =>
    rw [Set.biUnion_insert,Set.ncard_insert_of_notMem he,Nat.succ_mul,add_comm (T.ncard * m)]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (bound e) ih)

theorem sideChoice : SideChoice := by
  intro r h n k D Y size many small
  let I := {v ∈ Y | inside (owner D v) (margin h)}
  let B := fun e ↦ {v ∈ Y | depth e (owner D v) + 2 ≤ stripWidth h}
  have cover : Y ⊆ I ∪ (⋃ e ∈ Set.univ, B e) := by
    intro v hv
    by_cases deep : inside (owner D v) (margin h)
    · exact .inl ⟨hv,deep⟩
    obtain ⟨e,near⟩ := (region r h size (owner D v)).2 deep
    exact .inr (Set.mem_biUnion (Set.mem_univ e) ⟨hv,near⟩)
  by_contra! few
  have bound := union_bound B (2*k) (fun e ↦ (few e).le) Set.univ
  rw [Set.ncard_univ,Nat.card_eq_fintype_card] at bound
  exact many.not_ge ((Set.ncard_le_ncard cover).trans
    ((Set.ncard_union_le _ _).trans (Nat.add_le_add small bound)))

end GroupOptimization.GeneralDeltaIP.Perimeter
