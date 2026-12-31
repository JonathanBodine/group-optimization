import GeneralDeltaChallenges.SwitchPieces

/-! # Restricting the signed pairs

Deleting darts can only remove walks in the lift. Reindexing the
piece vectors by an injection preserves disjointness and the sums
of all subfamilies, so it also preserves the packing limit.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset

variable {I J V : Type} {L R : Set (Dart V)} {s c : ℕ}

private theorem lift_walk {S : Finset (State V)} {n : ℕ} {x y : State V}
    (sub : R ⊆ L) (walk : (lift R).Walk S n x y) : (lift L).Walk S n x y := by
  induction walk with
  | here mem => exact .here mem
  | step mem edge _ ih =>
    obtain ⟨e, he, dir⟩ := edge
    exact .step mem ⟨e, sub he, dir⟩ ih

theorem lift_pack_mono {S : Finset (State V)} (sub : R ⊆ L) (pack : (lift L).Pack S s) :
    (lift R).Pack S s := by
  intro A good disj
  refine pack A (fun X hx ↦ ?_) disj
  obtain ⟨mem, stable, n, v, ne, k, le, walk⟩ := good X hx
  exact ⟨mem, stable, n, v, ne, k, le, lift_walk sub walk⟩

theorem Limited.reindex {w : I → V → ℤ} (lim : Limited w c) (e : J ↪ I) :
    Limited (w ∘ e) c := by
  classical
  intro A good disj
  have size : (A.image (Finset.map e)).card = A.card :=
    card_image_of_injective _ (Finset.map_injective e)
  rw [← size]
  apply lim
  · intro X hx
    obtain ⟨Y, hy, rfl⟩ := mem_image.mp hx
    refine ⟨(good Y hy).1.map, ?_⟩
    rw [sum_map]
    exact (good Y hy).2
  intro X hx Y hy ne
  obtain ⟨U, hu, rfl⟩ := mem_image.mp hx
  obtain ⟨W, hw, rfl⟩ := mem_image.mp hy
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨u, uU, rfl⟩ := mem_map.mp hi
  obtain ⟨v, vW, eq⟩ := mem_map.mp hj
  exact disjoint_left.mp (disj _ hu _ hw (fun h ↦ ne (h ▸ rfl))) uU (e.injective eq ▸ vW)

end GroupOptimization.GeneralDeltaIP.Flow
