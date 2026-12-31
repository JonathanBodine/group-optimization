import GeneralDeltaChallenges.TrackNetOrder
import GeneralDeltaIP.TrackNetAdd.Results

/-! # Ordering the network by adding one track at a time -/

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open Function
open scoped Classical

theorem order : Order := by
  intro V K _ _ n b G p empty extend cap
  have build (U : Set K) : ∃ g, layout (G U) (U.ncard * (2*b+1)) g := by
    induction U, U.toFinite using Set.Finite.induction_on with
    | empty =>
      refine ⟨fun v ↦ ((Fintype.equivFin V) v).val,
        Fin.val_injective.comp (Fintype.equivFin V).injective, fun _ ↦ ⟨∅, by simp, ?_⟩⟩
      exact fun u _ v _ edge ↦ (empty u v edge).elim
    | @insert a U ha _ ih =>
      obtain ⟨f,old⟩ := ih
      rw [Set.ncard_insert_of_notMem ha, Nat.succ_mul]
      exact addTrack _ _ (p a) f old (extend U a ha) (cap _ a (Set.mem_insert a U))
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using build Set.univ

theorem basic : Basic := by
  intro R C S T K n A L
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro (x | c) (y | d) eq <;> simp only [node, point, Sum.inl.injEq, Sum.inr.injEq,
      Prod.mk.injEq, reduceCtorEq] at eq ⊢
    · exact L.distinct _ _ eq.1 eq.2
    · exact eq
  · rintro (⟨a,i⟩ | c) (⟨b,j⟩ | d) <;> simp [net, leg]
  · rintro U (⟨a,i⟩ | c) (⟨b,j⟩ | d) edge
    · obtain ⟨ha,rfl,step⟩ := edge
      exact ⟨ha,rfl,step.symm⟩
    · exact edge
    · exact edge
    · exact edge
  · intro U a _
    have keep {b : K} {i : Fin (n+1)} (off : point (C := C) b i ∉ Set.range (point a))
        (mem : b ∈ insert a U) : b ∈ U := by
      rcases mem with rfl | h
      · exact (off ⟨i,rfl⟩).elim
      exact h
    rintro (⟨b,i⟩ | c) (⟨d,j⟩ | e) left right edge
    · exact ⟨keep left edge.1, edge.2⟩
    · exact ⟨keep left edge.1, edge.2⟩
    · exact ⟨keep right edge.1, edge.2⟩
    · exact edge

theorem networkLayout : NetworkLayout := by
  intro R C S T K _ _ n b A L cap
  obtain ⟨_,empty,_,off⟩ := basic L
  exact order (net L) point empty off cap

end GroupOptimization.GeneralDeltaIP.TrackNet
