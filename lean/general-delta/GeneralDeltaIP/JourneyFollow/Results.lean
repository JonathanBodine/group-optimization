import GeneralDeltaChallenges.Journey
import GeneralDeltaIP.ExtractPorts.Results

/-! # Following the allowed steps of a successor permutation -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open DirectedPaths
open scoped Classical

theorem follow : Follow := by
  intro V _ D S T n σ starts ends bij perm
  subst n
  let H : Digraph V := ⟨fun x y ↦ D.Adj x y ∧ x ∉ T ∧ y ∉ S ∧ σ x = y⟩
  have step (x : V) (hx : x ∉ T) : σ x ∉ S ∧ (x = σ x ∨ D.Adj x (σ x)) :=
    ((perm x).resolve_left (fun h ↦ hx h.1)).2
  have joins : ∃ L : Linkage H S.card, L.starts ⊆ S ∧ L.ends ⊆ T := by
    apply Flow.ExtractPorts.linkage σ (fun _ _ _ _ eq ↦ bij.1 eq)
      (fun x hx ↦ (step x hx).1)
    intro x hx
    obtain ⟨miss,fixed | arc⟩ := step x hx
    · exact Or.inl fixed
    exact Or.inr ⟨arc,hx,miss,rfl⟩
  obtain ⟨L,left,right,sub⟩ :=
    Flow.ExtractPorts.lift (D := D) joins ends.le (fun _ _ h ↦ h.1)
  exact ⟨L,left,right,fun _ _ arc ↦ (sub arc).2⟩

end GroupOptimization.GeneralDeltaIP.Journey
