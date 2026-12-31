import GeneralDeltaIP.MatchExterior.Labels

/-! # Restricting contacts with the protected region

At an internal site of a path, the entering arc forces an incoming
reading and the leaving arc forces an outgoing one. Separation of
the terminals rules out simultaneous readings at that site.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.MatchExterior

open Finset Relation
open scoped Classical

variable {I V : Type} {f : I → Dart V} {W : Set V} {D : Digraph (State V)}
  {w : ℕ} {τ : Terminals V w} {L : List (State V)}

theorem path_connect (showD : Displays f D) (chain : L.IsChain D.Adj) (ne : L ≠ []) :
    Connect f (used L) (L.head ne) (L.getLast ne) := by
  have ch : L.IsChain (fun x y ↦ (directed f).Adj x y ∧ y.1 ∈ (used L : Set V)) :=
    chain.imp_of_mem_imp fun _ _ _ m e ↦ ⟨showD.1 e, PlainReturn.on_used m⟩
  refine ⟨PlainReturn.on_used (List.head_mem ne), ?_⟩
  exact ch.induction (Transit f (used L) (L.head ne)) L
    (fun _ _ e h ↦ h.tail e) (fun _ ↦ .refl) _ (List.getLast_mem ne)

theorem ends_only (sep : Separated τ) (ext : External W τ D)
    (chain : L.IsChain D.Adj) (ne : L ≠ []) {v : V} (mem : v ∈ used L) (inside : v ∈ W) :
    v = (L.head ne).1 ∨ v = (L.getLast ne).1 := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  have left : x.1 = (L.head ne).1 ∨ ∃ i, x = mate (τ i) := by
    apply chain.induction
      (fun y ↦ y.1 ∈ W → y.1 = (L.head ne).1 ∨ ∃ i, y = mate (τ i)) L
      (fun _ _ e _ h ↦ Or.inr ((ext e).2 h)) (fun _ _ ↦ Or.inl rfl) x hx inside
  have rev : L.reverse.IsChain (fun y x ↦ D.Adj x y) := List.isChain_reverse.mpr chain
  have right : x.1 = (L.getLast ne).1 ∨ ∃ i, x = τ i := by
    exact rev.induction (fun y ↦ y.1 ∈ W → y.1 = (L.getLast ne).1 ∨ ∃ i, y = τ i) L.reverse
      (fun _ _ e _ h ↦ Or.inr ((ext e).1 h)) (fun _ _ ↦ Or.inl (by rw [List.head_reverse]))
      x (List.mem_reverse.mpr hx) inside
  rcases left with a | ⟨i, a⟩
  · exact Or.inl a
  rcases right with b | ⟨j, b⟩
  · exact Or.inr b
  exact (opposite sep (a.symm.trans b)).elim

end GroupOptimization.GeneralDeltaIP.Flow.MatchExterior
