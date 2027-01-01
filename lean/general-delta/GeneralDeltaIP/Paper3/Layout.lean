import GeneralDeltaChallenges.Paper3Layout
import GeneralDeltaIP.PiercingTwo.Results
import GeneralDeltaIP.TrackNetAdd.Results

/-! # Two-interval hitting and track layouts (Lemma 3.22) -/

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open TrackNet
open scoped Classical

theorem trackLayout : TrackLayout := by
  intro K V _ _ G n p b independent cap
  let H := restrictedGraph G p
  have extend (U : Set K) (a : K) : extendsOff (H (insert a U)) (H U) (p a) := by
    have keep (x : V) (hx : x ∉ Set.range (p a)) (hr : retained p (insert a U) x) :
        retained p U x := by
      intro c hc
      rcases hr c hc with (rfl | h)
      · exact (hx hc).elim
      exact h
    rintro u v hu hv ⟨h, h₁, h₂⟩
    exact ⟨h, keep u hu h₁, keep v hv h₂⟩
  have build (U : Set K) : ∃ g, layout (H U) (U.ncard * (2*b+1)) g := by
    induction U, U.toFinite using Set.Finite.induction_on with
    | empty =>
      refine ⟨fun v ↦ ((Fintype.equivFin V) v).val,
        Fin.val_injective.comp (Fintype.equivFin V).injective, fun _ ↦ ⟨∅, by simp, ?_⟩⟩
      rintro u _ v _ ⟨e, hu, hv⟩
      obtain ⟨a, h | h⟩ := independent u v e
      · exact (hu a h).elim
      exact (hv a h).elim
    | @insert a U ha _ ih =>
      obtain ⟨f, old⟩ := ih
      rw [Set.ncard_insert_of_notMem ha, Nat.succ_mul]
      exact addTrack _ _ (p a) f old (extend U a) (cap _ a (Set.mem_insert a U))
  have eq : H Set.univ = G := by
    funext u v
    exact propext ⟨fun h ↦ h.1, fun h ↦
      ⟨h, fun _ _ ↦ Set.mem_univ _, fun _ _ ↦ Set.mem_univ _⟩⟩
  simpa only [eq, Set.ncard_univ, Nat.card_eq_fintype_card] using build Set.univ

theorem hittingLayout : HittingLayout := ⟨Piercing.twoOrders, trackLayout⟩

end GroupOptimization.GeneralDeltaIP.Paper.S3
