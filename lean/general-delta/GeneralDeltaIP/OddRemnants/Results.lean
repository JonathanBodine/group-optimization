import GeneralDeltaIP.OddRemnants.Split
import GeneralDeltaIP.OddRemnants.Combine

/-! # Odd remnants of a permutation cover

Process one cycle after the others. If it is odd, either use an edge
to a remaining flexible set and match both completely, or retain the
new set as another isolated remnant.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A S : Finset U} {B : Finset (Finset U)}

private theorem extend (sym : ∀ ⦃x y⦄, E x y → E y x) (h : Remnants E A B)
    (hs : Flexible E S) (dis : Disjoint S A) : ∃ C, Remnants E (S ∪ A) C := by
  have sep (T) (ht : T ∈ B) : Disjoint S T := dis.mono_right (h.1 T ht).1
  by_cases link : ∃ T ∈ B, ∃ x ∈ S, ∃ y ∈ T, E x y
  · obtain ⟨T, ht, x, hx, y, hy, e⟩ := link
    have pair := hs.connect sym (h.1 T ht).2 (sep T ht) hx hy e
    have free : Disjoint (S ∪ T) (A \ T) :=
      disjoint_union_left.mpr ⟨dis.mono_right sdiff_subset, disjoint_sdiff⟩
    have all := (h.peel ht).add_pairs pair free
    rw [union_assoc, union_sdiff_of_subset (h.1 T ht).1] at all
    exact ⟨_, all⟩
  refine ⟨insert S B, ?_, ?_, ?_⟩
  · intro T ht
    rcases mem_insert.mp ht with rfl | m
    · exact ⟨subset_union_left, hs⟩
    exact ⟨(h.1 T m).1.trans subset_union_right, (h.1 T m).2⟩
  · intro T ht W hw ne
    rcases mem_insert.mp ht with rfl | mt <;> rcases mem_insert.mp hw with rfl | mw
    · exact (ne rfl).elim
    · exact ⟨sep W mw, fun x hx y hy e ↦ link ⟨W, mw, x, hx, y, hy, e⟩⟩
    · exact ⟨(sep T mt).symm, fun x hx y hy e ↦ link ⟨T, mt, y, hy, x, hx, sym e⟩⟩
    exact h.2.1 T mt W mw ne
  have eq : (S ∪ A) \ (insert S B).biUnion id = A \ B.biUnion id := by
    rw [biUnion_insert, id_eq]
    ext x
    by_cases m : x ∈ S
    · have out : x ∉ A := fun k ↦ disjoint_left.mp dis m k
      simp [m, out]
    simp [m]
  rw [eq]
  exact h.2.2

theorem oddRemnants : OddRemnants := by
  intro U E sym A cov
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ne
    · exact ⟨∅, by simp [Remnants, Pairs.empty]⟩
    obtain ⟨S, sub, pos, rest, cases⟩ := Remnants.split sym ne cov
    obtain ⟨B, h⟩ := ih _ (sdiff_ssubset sub pos) rest
    have add : ∃ C, Remnants E (S ∪ (A \ S)) C := by
      rcases cases with pair | flex
      · exact ⟨B, h.add_pairs pair disjoint_sdiff⟩
      exact extend sym h flex disjoint_sdiff
    rwa [union_sdiff_of_subset sub] at add

end GroupOptimization.GeneralDeltaIP.Flow
