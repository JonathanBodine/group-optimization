import GeneralDeltaIP.BothReadings.Paths

/-! # Transfer the track bound to physical paths

An exceptional physical path accounts for at most two exceptional
readings, since each center is closed under taking mates. A physical
contact occurs in at least one reading, so a path with twice the
contact threshold has a heavy reading.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open DirectedPaths Finset
open scoped Classical

namespace Readings

variable {I V : Type} {D : Digraph (State V)} {f : I → Dart V}
    {r m n b c : ℕ} {L : Fin r → List (State V)} {R : Finset V}
    {Q : Linkage D m} {e : (Fin r × Bool) ≃ Fin m}

theorem anchored (safe : SafePaths f R b c L)
    (eq : ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d) :
    Anchored f R b (2*c) Q := by
  intro X small T center
  let bad := univ.filter fun i ↦ ∃ x ∈ L i, x ∉ T
  have bound : bad.card ≤ c * X.card := safe X small T center
  have size : ((bad ×ˢ (univ : Finset Bool)).image e).card ≤ 2*c * X.card := by
    apply card_image_le.trans
    rw [card_product, card_univ, Fintype.card_bool, Nat.mul_comm bad.card, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ bound
  apply le_trans _ size
  apply card_le_card
  intro i hi
  obtain ⟨⟨j, d⟩, rfl⟩ := e.surjective i
  obtain ⟨_, x, hx, outside⟩ := mem_filter.mp hi
  rw [eq] at hx
  refine mem_image.mpr ⟨(j, d), mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩,
    mem_univ _⟩, rfl⟩
  cases d with
  | false => exact ⟨x, hx, outside⟩
  | true =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact ⟨y, List.mem_reverse.mp hy, fun hit ↦ outside (center.stable y hit)⟩

private theorem contact {P A : List (State V)} (hit : ¬ Disjoint (used P) (used A)) :
    ∃ d, ∃ x ∈ P, x ∈ readPath A d := by
  obtain ⟨v, hv, ha⟩ := not_disjoint_iff.mp hit
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨y, hy, same⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
  rcases mate_cases same.symm with rfl | rfl
  · exact ⟨false, x, hx, hy⟩
  exact ⟨true, _, hx, List.mem_map.mpr ⟨y, List.mem_reverse.mpr hy, rfl⟩⟩

private noncomputable def contacts {U : Type} {G : Digraph U}
    (P : Linkage G n) (Q : Linkage G m) (j : Fin m) :=
  univ.filter fun i ↦ ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts

private theorem mem_contacts {U : Type} {G : Digraph U}
    {P : Linkage G n} {Q : Linkage G m} {j : Fin m} {i : Fin n}
    (hit : ∃ x ∈ (P.paths i).verts, x ∈ (Q.paths j).verts) : i ∈ contacts P Q j :=
  mem_filter.mpr ⟨mem_univ _, hit⟩

theorem count (P : Linkage D n) (z : ℕ)
    (eq : ∀ i d, (Q.paths (e (i, d))).verts = readPath (L i) d) :
    (crowded P L (2*z)).card ≤ (heavy P Q z).card := by
  let track (i : Fin m) := (e.symm i).1
  apply le_trans _ (card_image_le (s := heavy P Q z) (f := track))
  apply card_le_card
  intro j hj
  let hits (d : Bool) := contacts P Q (e (j, d))
  have bound : 2*z ≤ (hits false).card + (hits true).card := by
    apply (mem_filter.mp hj).2.trans
    apply le_trans _ (card_union_le (hits false) (hits true))
    apply card_le_card
    intro i hi
    obtain ⟨d, x, hx, hy⟩ := contact (mem_filter.mp hi).2
    have mem : i ∈ hits d :=
      mem_contacts ⟨x, hx, by rw [eq]; exact hy⟩
    cases d
    · exact mem_union_left _ mem
    exact mem_union_right _ mem
  obtain ⟨d, large⟩ : ∃ d, z ≤ (hits d).card := by
    by_cases h : z ≤ (hits false).card
    · exact ⟨false, h⟩
    exact ⟨true, by omega⟩
  exact mem_image.mpr ⟨e (j, d), mem_filter.mpr ⟨mem_univ _, large⟩, by simp [track]⟩

end Readings

theorem bothReadings : BothReadings := by
  intro V I f R b c z B light D sub display r L paths safe S n sheet joins
  obtain ⟨m, Q, e, eq⟩ := Readings.linkage display paths
  obtain ⟨P, left, right, bound⟩ := light D sub display Q (Readings.symmetric display eq)
    (Readings.anchored safe eq) S n sheet joins
  exact ⟨P, left, right, (Readings.count P z eq).trans bound⟩

end GroupOptimization.GeneralDeltaIP.Flow
