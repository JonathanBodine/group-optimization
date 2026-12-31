import GeneralDeltaIP.ClipMinimal.Suffix
import GeneralDeltaIP.ClipMinimal.Reverse

/-! # Relative minimality on initial segments by reversing the linkage -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset Clip
open scoped Classical

theorem prefixMinimal {U : Type} [DecidableEq U] {D H : Digraph U} {n : ℕ}
    (P : Linkage D n) (A : Set U) (minimal : RelMinimal P H)
    (closed : ∀ ⦃x y⦄, P.arcGraph.Adj x y → y ∈ A → x ∈ A) :
    ∃ (k : ℕ) (C : Linkage D k), k ≤ n ∧
      (∃ e : Fin k ↪ Fin n, (∀ i x, x ∈ (C.paths i).verts ↔ x ∈ (P.paths (e i)).verts ∧ x ∈ A) ∧
        ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i) ∧
      RelMinimal C (⟨fun x y ↦ H.Adj x y ∧ x ∈ A ∧ y ∈ A⟩ : Digraph U) := by
  obtain ⟨k, C, le, ⟨e, vertices, cover⟩, cut⟩ := suffixMinimal (rev P) A
    (rev_minimal P minimal) (fun _ _ arc ↦ closed ((rev_arcs P).mp arc))
  refine ⟨k, rev C, le, ⟨e, ?_, ?_⟩, ?_⟩
  · intro i x
    change x ∈ (C.paths i).verts.reverse ↔ _
    rw [List.mem_reverse, vertices]
    simp [rev]
  · simpa [rev] using cover
  have eq : opp (⟨fun x y ↦ (opp H).Adj x y ∧ x ∈ A ∧ y ∈ A⟩ : Digraph U) =
      (⟨fun x y ↦ H.Adj x y ∧ x ∈ A ∧ y ∈ A⟩ : Digraph U) := by
    ext x y
    exact and_congr_right fun _ ↦ and_comm
  rw [← eq]
  exact rev_minimal C cut

end GroupOptimization.GeneralDeltaIP.Flow
