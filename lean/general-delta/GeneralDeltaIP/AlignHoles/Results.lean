import GeneralDeltaIP.AlignHoles.Basic

/-! # Aligning the holes of a partial permutation

Keep all missing domain vertices exposed. Removing a vertex y with
no predecessor moves its missing image slot to its successor v.
If the smaller problem exposes v as a new hole, match y and v.
Otherwise leave y exposed.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A X Y Z : Finset U} {y v : U}

private theorem restore_pair (sym : ∀ ⦃x y⦄, E x y → E y x)
    (hy : y ∈ A) (hv : v ∈ A) (out : y ∉ Z) (m : v ∈ Z) (edge : E y v)
    (cover : Covers E (A.erase y \ Z)) : Covers E (A \ Z.erase v) := by
  have dis : Disjoint (A.erase y \ Z) {y, v} := by
    apply disjoint_left.mpr
    intro z hz h
    obtain ⟨a, b⟩ := mem_sdiff.mp hz
    rcases (show z = y ∨ z = v by simpa using h) with rfl | rfl
    · exact notMem_erase _ _ a
    exact b m
  have eq : A \ Z.erase v = A.erase y \ Z ∪ {y, v} := by
    ext z
    by_cases a : z = y
    · subst z
      simp [out, hy]
    by_cases b : z = v
    · subst z
      simp [hv]
    simp [a, b]
  rw [eq]
  exact cover.add_pairs (Pairs.edge edge (sym edge)) dis

theorem PartialCover.align (cov : PartialCover E A X Y) (sym : ∀ ⦃x y⦄, E x y → E y x)
    (sx : X ⊆ A) (sy : Y ⊆ A) : ∃ Z, X ⊆ Z ∧ Z ⊆ X ∪ Y ∧ Covers E (A \ Z) := by
  induction A using Finset.strongInductionOn generalizing Y with
  | _ A ih =>
    obtain ⟨σ, bij, edge⟩ := cov
    rw [← coe_sdiff, ← coe_sdiff] at bij
    by_cases sub : Y ⊆ X
    · have size : (A \ X).card = (A \ Y).card :=
        card_bij (fun x _ ↦ σ x) (fun _ m ↦ bij.mapsTo m)
          (fun _ h _ k ↦ bij.injOn h k) (fun _ m ↦ by
            obtain ⟨x, hx, e⟩ := bij.surjOn m
            exact ⟨x, hx, e⟩)
      have incl : A \ X ⊆ A \ Y := by
        intro x hx
        obtain ⟨m, n⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨m, fun h ↦ n (sub h)⟩
      have eq := eq_of_subset_of_card_le incl size.ge
      rw [← eq] at bij
      exact ⟨X, le_rfl, subset_union_left, σ, bij, edge⟩
    obtain ⟨y, hy, out⟩ := not_subset.mp sub
    have m := sy hy
    have dom : y ∈ A \ X := mem_sdiff.mpr ⟨m, out⟩
    obtain ⟨hv, miss⟩ := mem_sdiff.mp (show σ y ∈ A \ Y from bij.mapsTo dom)
    have ne : σ y ≠ y := fun h ↦ miss (h.symm ▸ hy)
    have smaller := PartialCover.remove bij edge dom hy
    have sx' : X ⊆ A.erase y := fun z hz ↦
      mem_erase.mpr ⟨fun h ↦ out (h ▸ hz), sx hz⟩
    have sy' : insert (σ y) (Y.erase y) ⊆ A.erase y :=
      insert_subset (mem_erase.mpr ⟨ne, hv⟩) (erase_subset_erase _ sy)
    obtain ⟨Z, incl, allowed, cover⟩ := ih _ (erase_ssubset m) smaller sx' sy'
    have rest : Z.erase (σ y) ⊆ X ∪ Y := by
      intro z hz
      obtain ⟨diff, mem⟩ := mem_erase.mp hz
      rcases mem_union.mp (allowed mem) with h | h
      · exact mem_union_left _ h
      exact mem_union_right _ (mem_erase.mp ((mem_insert.mp h).resolve_left diff)).2
    by_cases need : σ y ∈ Z ∧ σ y ∉ X
    · have outside : y ∉ Z := fun h ↦ notMem_erase y A
        (union_subset sx' sy' (allowed h))
      exact ⟨Z.erase (σ y), fun z hz ↦ mem_erase.mpr
        ⟨fun e ↦ need.2 (e ▸ hz), incl hz⟩, rest,
        restore_pair sym m hv outside need.1 (edge _ dom) cover⟩
    refine ⟨insert y Z, incl.trans (subset_insert ..), insert_subset (mem_union_right _ hy) ?_, ?_⟩
    · intro z hz
      by_cases h : z = σ y
      · subst z
        exact mem_union_left _ (by_contra fun k ↦ need ⟨hz, k⟩)
      exact rest (mem_erase.mpr ⟨h, hz⟩)
    have eq : A \ insert y Z = A.erase y \ Z := by ext; simp [and_assoc, and_left_comm]
    rwa [eq]

theorem alignHoles : AlignHoles := by
  intro U E sym A X Y sx sy cov
  obtain ⟨Z, incl, sub, cover⟩ := cov.align sym sx sy
  exact ⟨Z, sub, card_le_card incl, cover⟩

end GroupOptimization.GeneralDeltaIP.Flow
