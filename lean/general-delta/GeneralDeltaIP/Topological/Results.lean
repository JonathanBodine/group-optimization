import GeneralDeltaChallenges.Feedback

/-! # Topological orders outside a transversal

Every nonempty region containing no live set has a sink. Removing
it recursively and assigning it a fresh largest index gives an order
which is injective even outside the region. Projecting a transversal
of the two-sheeted lift to sites then gives the required signed order.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Packing BrambleWall
open scoped Classical

theorem topological : Topological := by
  intro V _ D R clear
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl | nonempty
    · exact ⟨fun v ↦ (Fintype.equivFin V v).val,
        fun _ _ eq ↦ (Fintype.equivFin V).injective (Fin.ext eq), by simp⟩
    have sink : ∃ s ∈ R, ∀ y ∈ R, ¬ D.Adj s y := by
      by_contra! live
      exact clear R Subset.rfl ⟨nonempty, live⟩
    obtain ⟨s, hs, stop⟩ := sink
    obtain ⟨τ, inj, order⟩ := ih (R.erase s) (erase_ssubset hs)
      (fun S sub ↦ clear S (sub.trans (erase_subset _ _)))
    obtain ⟨m, _, high⟩ := univ.exists_max_image τ ⟨s, mem_univ _⟩
    have lt (v) : τ v < τ m + 1 := Nat.lt_succ_of_le (high v (mem_univ _))
    refine ⟨fun v ↦ if v = s then τ m + 1 else τ v, ?_, ?_⟩
    · intro x y eq
      dsimp only at eq
      split_ifs at eq with hx hy hy
      · exact hx.trans hy.symm
      · exact ((lt y).ne eq.symm).elim
      · exact ((lt x).ne eq).elim
      exact inj eq
    intro x hx y hy edge
    have ne : x ≠ s := fun eq ↦ stop y hy (eq ▸ edge)
    dsimp only
    rw [ite_eq_right ne]
    split
    · exact lt x
    · next ny => exact order x (mem_erase.mpr ⟨ne, hx⟩) y (mem_erase.mpr ⟨ny, hy⟩) edge

theorem siteOrder : SiteOrder := by
  intro V I _ f X hit
  let R := univ.filter (fun x : State V ↦ x.1 ∉ X)
  have clear (S) (sub : S ⊆ R) (live : Live (directed f) S) : False := by
    apply hit (sites S) ⟨S, live, rfl⟩
    apply disjoint_left.mpr
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hv
    exact (mem_filter.mp (sub hx)).2
  obtain ⟨τ, inj, order⟩ := topological (directed f) R clear
  refine ⟨τ, inj, fun i x y edge hx hy ↦ ?_⟩
  exact order x (mem_filter.mpr ⟨mem_univ _, hx⟩) y (mem_filter.mpr ⟨mem_univ _, hy⟩) ⟨i, edge⟩

theorem ordered_of_clear {V I : Type} [Fintype V] {k : ℕ} {f : I → Dart V}
    (h : Clears (directed f) univ k) : ∃ X : Finset V, X.card ≤ k ∧ Ordered f X := by
  obtain ⟨S, size, hit⟩ := h
  refine ⟨sites S, card_image_le.trans size, siteOrder f _ ?_⟩
  rintro _ ⟨T, live, rfl⟩ apart
  apply hit T (subset_univ T) live
  exact disjoint_left.mpr fun _ ht hs ↦ disjoint_left.mp apart
    (mem_image_of_mem _ ht) (mem_image_of_mem _ hs)

end GroupOptimization.GeneralDeltaIP.Flow
