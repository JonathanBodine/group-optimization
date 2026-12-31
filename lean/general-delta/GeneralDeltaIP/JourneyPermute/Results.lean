import GeneralDeltaChallenges.Journey
import GeneralDeltaIP.CompletePorts.Arcs
import GeneralDeltaIP.LooseCover.Results

/-! # Closing the successor map of a linkage to a permutation -/

namespace GroupOptimization.GeneralDeltaIP.Journey

open Finset DirectedPaths Flow.LinkCover
open scoped Classical

theorem permute : Permute := by
  intro V _ D S T n L starts ends
  subst S T
  have size : Fintype.card ↥L.ends = Fintype.card ↥L.starts := by
    rw [Fintype.card_coe, Fintype.card_coe, Flow.LooseCover.ends_card, starts_card]
  let close := Fintype.equivOfCardEq size
  let τ : V → V := fun x ↦ if hx : x ∈ L.ends then
    (close ⟨x,hx⟩).val else (successor L x hx).choose
  have step (x) (hx : x ∉ L.ends) : Next L x (τ x) := by
    simp only [τ, dite_eq_right hx]
    exact (successor L x hx).choose_spec
  have back (x) (hx : x ∈ L.ends) : τ x = (close ⟨x,hx⟩).val := by
    simp only [τ, dite_eq_left hx]
  have target (x) (hx : x ∈ L.ends) : τ x ∈ L.starts := by
    rw [back x hx]
    exact (close ⟨x,hx⟩).property
  refine ⟨τ, Finite.injective_iff_bijective.mp ?_, ?_, fun x hx ↦ (step x hx).arc, ?_⟩
  · intro x y eq
    by_cases hx : x ∈ L.ends <;> by_cases hy : y ∈ L.ends
    · rw [back x hx, back y hy] at eq
      exact congrArg Subtype.val (close.injective (Subtype.ext eq))
    · exact ((step y hy).not_start (eq ▸ target x hx)).elim
    · exact ((step x hx).not_start (eq.symm ▸ target y hy)).elim
    · exact (step x hx).injective (eq.symm ▸ step y hy)
  · intro x
    by_cases hx : x ∈ L.ends
    · exact .inl ⟨hx,target x hx⟩
    · exact .inr ⟨hx,(step x hx).not_start,(step x hx).adj⟩
  · intro x miss
    have off : x ∉ L.ends := by
      intro hit
      obtain ⟨i,_,rfl⟩ := mem_image.mp hit
      exact miss ⟨i,List.getLast_mem _⟩
    rcases step x off with h | ⟨i,k,hk,eq,_⟩
    · exact h.1.symm
    · exact (miss ⟨i,eq.symm ▸ List.getElem_mem (by omega)⟩).elim

end GroupOptimization.GeneralDeltaIP.Journey
