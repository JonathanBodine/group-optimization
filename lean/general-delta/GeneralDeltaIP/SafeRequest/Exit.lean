import GeneralDeltaChallenges.Simultaneous
import GeneralDeltaIP.TransferCenter.Paths

/-! # Entering a state and leaving its opposite

Reversing a walk and taking mates leaves its physical sites unchanged.
It also preserves the center at the other endpoint.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

variable {I V : Type} {f : I → Dart V} {R X : Finset V}
    {T : Finset (State V)} {v : State V}

private theorem reverse_inside {x y : State V} (step : (inside f R).Adj x y) :
    (inside f R).Adj (mate y) (mate x) := by
  obtain ⟨hx, hy, i, edge⟩ := step
  refine ⟨hy, hx, i, ?_⟩
  rcases edge with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩
  exact Or.inl ⟨mate_twice _, mate_twice _⟩

theorem exit_of_entry (cen : Center f (R \ X) T)
    (access : ∃ x ∈ T, WalkAvoiding (inside f R) x v (both X)) :
    ∃ y ∈ T, WalkAvoiding (inside f R) (mate v) y (both X) := by
  obtain ⟨x, hx, p, rfl, rfl, safe⟩ := access
  have chain : (p.verts.reverse.map mate).IsChain (inside f R).Adj := by
    rw [List.isChain_map, List.isChain_reverse]
    exact p.chain.imp fun _ _ h ↦ reverse_inside h
  let q : DirWalk (inside f R) := ⟨_, by simp [p.nonempty], chain⟩
  refine ⟨_, cen.stable _ hx, q, ?_, ?_, ?_⟩
  · change (p.verts.reverse.map mate).head _ = _
    rw [List.head_map, List.head_reverse]
    rfl
  · change (p.verts.reverse.map mate).getLast _ = _
    rw [List.getLast_map, List.getLast_reverse]
    rfl
  intro w hw
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hw
  exact fun h ↦ safe _ (List.mem_reverse.mp hu) (in_both.mpr ((in_both (x := mate u)).mp h))

end GroupOptimization.GeneralDeltaIP.Flow
