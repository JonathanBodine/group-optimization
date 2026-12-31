import GeneralDeltaChallenges.RouteCut
import GeneralDeltaIP.SignedIntact.Results
import GeneralDeltaIP.TerminalMatching.Results

/-! # Terminal neighbors and branches avoiding a prescribed set -/

namespace GroupOptimization.GeneralDeltaIP.Routing.Finish

open Signed Terminal
open scoped Classical

variable {I V : Type} [Fintype I] [Fintype V] {C : I → Set V} {G : Net V} {Z : Set V}

/-- At most one branch is lost per excluded vertex. -/
theorem spare (apart : Pairwise (fun i j ↦ Disjoint (C i) (C j)))
    (H : Set V) (t : ℕ) (size : H.ncard + t ≤ Fintype.card I) :
    ∃ f : Fin t ↪ I, ∀ j, Disjoint (C (f j)) H := by
  let A := {i | ¬ Disjoint (C i) H}
  have cost : A.ncard ≤ H.ncard := touched C apart H
  have sum := Set.ncard_add_ncard_compl A
  rw [Nat.card_eq_fintype_card] at sum
  have le : Fintype.card (Fin t) ≤ Fintype.card ↥(Aᶜ) := by
    rw [Fintype.card_fin,← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
    omega
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
  exact ⟨f.trans (Function.Embedding.subtype _),fun j ↦ not_not.mp (f j).property⟩

/-- A deficiency of external neighbors produces a separation of order
strictly smaller than the terminal set, avoiding a whole branch. -/
theorem neighbors (ready : Ready G C Z) (size : 2*Z.ncard ≤ Fintype.card I) :
    ∃ p : V → V, Set.InjOn p Z ∧ ∀ z ∈ Z, p z ∉ Z ∧ ∃ b, G.adj z (p z) b := by
  let N (x : V) := {y | y ∉ Z ∧ ∃ b, G.adj x y b}
  apply matchAll Z N
  intro X sub
  by_contra! short
  let A := Z ∪ hood N X
  have bound : A.ncard < Fintype.card I := by
    have high := Set.ncard_union_le Z (hood N X)
    have low := Set.ncard_le_ncard sub
    unfold A
    omega
  obtain ⟨_,avoid⟩ := spare ready.apart A 1 bound
  have cut : Cut G A Xᶜ := by
    constructor
    · intro x
      by_cases hx : x ∈ X
      · exact .inl (.inl (sub hx))
      exact .inr hx
    intro x y b edge _ hx
    by_cases hy : y ∈ Z
    · exact .inl hy
    exact .inr ⟨x,not_not.mp hx,hy,b,edge⟩
  have low := ready.free A Xᶜ ⟨cut,Set.subset_union_left,_,avoid 0⟩
  have incl : A ∩ Xᶜ ⊆ (Z \ X) ∪ hood N X := by
    rintro x ⟨hx,out⟩
    exact hx.imp_left fun hz ↦ ⟨hz,out⟩
  have high := (Set.ncard_le_ncard incl).trans (Set.ncard_union_le _ _)
  have sum : (Z \ X).ncard + X.ncard = Z.ncard := by
    rw [← Set.ncard_union_eq Set.disjoint_sdiff_left,Set.sdiff_union_of_subset sub]
  omega

end GroupOptimization.GeneralDeltaIP.Routing.Finish
