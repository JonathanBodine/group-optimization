import GeneralDeltaChallenges.CopyStep

/-! # Geometry depends only on the undirected links

Both grounding and the pair graph persist when measurements are
reordered or their endpoints are swapped.
-/

namespace GroupOptimization.GeneralDeltaIP.Gain.Wiring

variable {V : Type} {N n A : ℕ} {D : Wiring V N} {E : Wiring V n}

private theorem adj_iff (D : Wiring V N) (x y : V) :
    D.graph.adj x y ↔ D.rev x ≠ x ∧ D.rev y ≠ y ∧ ∃ i, D.Link i x y := by
  change D.Arc x y ∨ D.Arc y x ↔ _
  simp only [Arc, Link, exists_or]
  tauto

private theorem mirror_eq {G J : Mirror V} (rev : G.rev = J.rev)
    (adj : ∀ x y, G.adj x y ↔ J.adj x y) : G = J := by
  have same : G.adj = J.adj := funext fun x ↦ funext fun y ↦ propext (adj x y)
  cases G
  cases J
  cases rev
  cases same
  rfl

theorem same_links (rev : D.rev = E.rev)
    (links : ∀ x y, (∃ i, D.Link i x y) ↔ ∃ j, E.Link j x y) :
    D.graph = E.graph ∧ (D.Grounded A → E.Grounded A) := by
  constructor
  · apply mirror_eq rev
    intro x y
    rw [adj_iff, adj_iff, rev, links]
  intro ground v
  obtain ⟨k, le, path⟩ := ground v
  refine ⟨k, le, ?_⟩
  clear le
  induction path with
  | root fixed => exact .root (by rwa [← rev])
  | step edge _ ih =>
    obtain ⟨j, hj⟩ := (links _ _).mp ⟨_, edge⟩
    exact .step hj ih

end GroupOptimization.GeneralDeltaIP.Gain.Wiring
