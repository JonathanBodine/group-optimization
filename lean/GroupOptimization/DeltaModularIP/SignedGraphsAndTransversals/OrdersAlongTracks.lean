import GroupOptimization.DeltaModularIP.Shared.TrackNet.Cohort
import GroupOptimization.DeltaModularIP.SignedGraphsAndTransversals.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Matrix GroupSFM.Machine ResiduePatterns GainGraphs
open scoped Classical
open SignedCycles

/-- Lemma 13.6 (Orders along tracks). The directed tracks are disjoint with no edges
between them, and the remaining vertices are independent. In the graph induced by any
subfamily and the remaining vertices, at most b vertex-disjoint paths join any prefix
of a selected track to its suffix. There is a vertex order in which each prefix has
its own cover of the crossing edges by at most k(2b+1) vertices. -/
theorem ordersAlongTracks {V : Type} [Fintype V] (H : SimpleGraph V)
    (k b : ℕ) (P : Fin k → Track H)
    (_hdisjoint : Pairwise fun i j ↦ Disjoint (Set.range (P i).p) (Set.range (P j).p))
    (_hbetween : ∀ i j, i ≠ j → ∀ u v, ¬ H.Adj ((P i).p u) ((P j).p v))
    (hfurther : ∀ u v, ¬ onTracks P ∅ u v) (hpath : TrackBound P b) :
    CoveredOrder H (k * (2 * b + 1)) := by
  classical
  have build (U : Set (Fin k)) :
      ∃ g, Shared.TrackNet.layout (onTracks P U) (U.ncard * (2 * b + 1)) g := by
    induction U, U.toFinite using Set.Finite.induction_on with
    | empty =>
      refine ⟨fun v ↦ ((Fintype.equivFin V) v).val,
        Fin.val_injective.comp (Fintype.equivFin V).injective, fun _ ↦ ⟨∅, by simp, ?_⟩⟩
      exact fun u _ v _ h ↦ (hfurther u v h).elim
    | @insert a U ha _ ih =>
      obtain ⟨f, old⟩ := ih
      rw [Set.ncard_insert_of_notMem ha, Nat.succ_mul]
      refine Shared.TrackNet.addTrack _ _ (P a).p f old ?_ ?_
      · intro u v hu hv h
        refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_, h.2.2⟩
        · rcases h.1 j hj with rfl | h'
          · exact (hu hj).elim
          · exact h'
        · rcases h.2.1 j hj with rfl | h'
          · exact (hv hj).elim
          · exact h'
      · exact fun i _ D hD ↦ hpath _ a (Set.mem_insert a U) i D hD
  obtain ⟨f, hf, cuts⟩ := build Set.univ
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at cuts
  refine ⟨f, hf, fun i ↦ ?_⟩
  obtain ⟨X, hX, cover⟩ := cuts i
  exact ⟨X, hX, fun u hu v hv h ↦ cover u hu v hv ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, h⟩⟩

end GroupOptimization.DeltaModularIP
end
