import GeneralDeltaIP.OddRemnants.Basic

/-! # Combining matchings with the residual family

An allowed edge between two flexible sets closes their two exposed
vertices. A whole matched set can then be added without changing the
other residual sets.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A S T : Finset U} {B : Finset (Finset U)}

theorem Flexible.connect (sym : ∀ ⦃x y⦄, E x y → E y x) (hs : Flexible E S)
    (ht : Flexible E T) (dis : Disjoint S T) {x y : U} (hx : x ∈ S) (hy : y ∈ T)
    (e : E x y) : Pairs E (S ∪ T) := by
  have rest := (hs.2.2.2 x hx).join (ht.2.2.2 y hy)
    (dis.mono (erase_subset ..) (erase_subset ..))
  have apart : Disjoint (S.erase x ∪ T.erase y) {x, y} := by
    apply disjoint_left.mpr
    intro z hz h
    rcases mem_union.mp hz with hS | hT <;>
      rcases (show z = x ∨ z = y by simpa using h) with rfl | rfl
    · exact notMem_erase _ _ hS
    · exact disjoint_left.mp dis (mem_erase.mp hS).2 hy
    · exact disjoint_left.mp dis hx (mem_erase.mp hT).2
    exact notMem_erase _ _ hT
  have eq : S.erase x ∪ T.erase y ∪ {x, y} = S ∪ T := by
    ext z
    by_cases a : z = x
    · subst z
      simp [hx]
    by_cases b : z = y
    · subst z
      simp [hy]
    simp [a, b]
  rw [← eq]
  exact rest.join (Pairs.edge e (sym e)) apart

namespace Remnants

theorem add_pairs (h : Remnants E A B) (pair : Pairs E S) (dis : Disjoint S A) :
    Remnants E (S ∪ A) B := by
  refine ⟨fun T ht ↦ ⟨(h.1 T ht).1.trans subset_union_right, (h.1 T ht).2⟩, h.2.1, ?_⟩
  have sub : B.biUnion id ⊆ A := by
    intro x hx
    obtain ⟨T, ht, m⟩ := mem_biUnion.mp hx
    exact (h.1 T ht).1 m
  have eq : (S ∪ A) \ B.biUnion id = S ∪ (A \ B.biUnion id) := by
    ext x
    by_cases hx : x ∈ S
    · have out : x ∉ B.biUnion id := fun m ↦ disjoint_left.mp dis hx (sub m)
      simp [hx, out]
    simp [hx]
  rw [eq]
  exact pair.join h.2.2 (dis.mono_right sdiff_subset)

theorem peel (h : Remnants E A B) (ht : T ∈ B) : Remnants E (A \ T) (B.erase T) := by
  refine ⟨?_, fun S hs W hw ↦ h.2.1 S (mem_erase.mp hs).2 W (mem_erase.mp hw).2, ?_⟩
  · intro S hs
    obtain ⟨ne, mem⟩ := mem_erase.mp hs
    exact ⟨subset_sdiff.mpr ⟨(h.1 S mem).1, (h.2.1 S mem T ht ne).1⟩, (h.1 S mem).2⟩
  have eq : B.biUnion id = T ∪ (B.erase T).biUnion id := by
    change B.biUnion id = id T ∪ (B.erase T).biUnion id
    rw [← biUnion_insert, insert_erase ht]
  have same : (A \ T) \ (B.erase T).biUnion id = A \ B.biUnion id := by
    rw [eq]
    ext x
    simp [and_assoc]
  rw [same]
  exact h.2.2

end Remnants

end GroupOptimization.GeneralDeltaIP.Flow
