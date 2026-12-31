import GeneralDeltaChallenges.PortMatching

/-! # Combining disjoint matchings -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset
open scoped Classical

variable {U : Type} {E : U → U → Prop} {A B : Finset U}

theorem Pairs.join (h : Pairs E A) (k : Pairs E B) (dis : Disjoint A B) :
    Pairs E (A ∪ B) := by
  obtain ⟨σ, left⟩ := h
  obtain ⟨τ, right⟩ := k
  refine ⟨fun x ↦ if x ∈ A then σ x else τ x, ?_⟩
  intro x hx
  rcases mem_union.mp hx with ha | hb
  · obtain ⟨m, e, inv⟩ := left x ha
    simp [ha, m, e, inv]
  obtain ⟨m, e, inv⟩ := right x hb
  have out : x ∉ A := fun hy ↦ disjoint_left.mp dis hy hb
  have out' : τ x ∉ A := fun hy ↦ disjoint_left.mp dis hy m
  simp [out, out', m, e, inv]

theorem Pairs.empty : Pairs E ∅ := ⟨id, by simp⟩

theorem Pairs.edge {x y : U} (e : E x y) (rev : E y x) : Pairs E {x, y} := by
  refine ⟨fun z ↦ if z = x then y else x, ?_⟩
  intro z hz
  by_cases same : x = y
  · subst y
    simp only [insert_eq_of_mem, mem_singleton] at hz
    subst z
    simp [e]
  simp only [mem_insert, mem_singleton] at hz
  rcases hz with rfl | rfl <;> simp [same, Ne.symm same, e, rev]

end GroupOptimization.GeneralDeltaIP.Flow
