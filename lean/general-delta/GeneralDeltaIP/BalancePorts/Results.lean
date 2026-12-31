import GeneralDeltaIP.BalancePorts.Count
import GeneralDeltaIP.BalancePorts.Trace

/-! # Combining port matchings for two disjoint requests

Round the two permutation covers separately. Interpolate between
their matchings, then trace the resulting matching with both groups
of exposed terminals. Only the original two defect budgets are needed.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset BalancePorts
open scoped Classical

theorem balancePorts (p n : ℕ) : ∃ k : ℕ, ∀ {V I : Type} [Fintype V]
    (f : I → Dart V) (D : Digraph (State V)), Displays f D →
    (lift (Set.range f)).Pack univ p → ∀ A B : Finset (State V), Disjoint A B →
    Sheet (A ∪ B) → Joins D A (A.image mate) k → Joins D B (B.image mate) k →
    ∃ S ⊆ A ∪ B, n ≤ (S ∩ A).card ∧ n ≤ (S ∩ B).card ∧ Routes D S (2*p) := by
  refine ⟨2*(n+p), ?_⟩
  intro V I _ f D h pack A B dis sheet left right
  obtain ⟨C, ca, nc, _, pc⟩ := loose_permutation h left
  obtain ⟨F, fb, nf, _, pf⟩ := loose_permutation h right
  obtain ⟨X, _, hx, first⟩ := portRounding f D h p pack _ pc
  obtain ⟨Y, _, hy, second⟩ := portRounding f D h p pack _ pf
  have sep := separate (dis.mono ca fb)
  have csize := nc.trans_eq (port_size C).symm
  have fsize := nf.trans_eq (port_size F).symm
  obtain ⟨Z, pairs, manyC, manyF, rest⟩ := interpolate (no_loop h) first second
    (missing C X) (missing F Y) sep csize fsize hx hy
  have sameC : n ≤ (C.image mate \ Z).card := by
    convert manyC using 1
    congr 3
    exact Subsingleton.elim ..
  have sameF : n ≤ (F.image mate \ Z).card := by
    convert manyF using 1
    congr 3
    exact Subsingleton.elim ..
  have sub : C ∪ F ⊆ A ∪ B := union_subset_union ca fb
  have small : Sheet (C ∪ F) := fun _ m k ↦ sheet _ (sub m) (sub k)
  let S := (C ∪ F).filter fun x ↦ mate x ∉ Z
  refine ⟨S, (filter_subset ..).trans sub, ?_, ?_, BalancePorts.trace h small pairs hx hy rest⟩
  · exact (source_size (T := C ∪ F) subset_union_left sameC).trans
      (card_le_card (inter_subset_inter_left ca))
  exact (source_size (T := C ∪ F) subset_union_right sameF).trans
    (card_le_card (inter_subset_inter_left fb))

end GroupOptimization.GeneralDeltaIP.Flow
