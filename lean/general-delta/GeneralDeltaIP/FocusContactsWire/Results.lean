import GeneralDeltaIP.FocusContactsWire.Location
import GeneralDeltaIP.FocusContactsWire.Parity

/-! # Three contacts suffice for each packet of the cographic center -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Focus

open Binary Relations Mark Finset Function
open scoped Classical

namespace Wire

variable {M V : Type} [Fintype M] {G : Ends M V} {H : Set V}
    {x : (V ⊕ M) → Bits M} {z : Bits M} {c : V ⊕ M}

omit [Fintype M] in
theorem bound (stars : Stars G H) (c : V ⊕ M) :
    ∃ W : Set (V ⊕ M), Nat.card W ≤ 3 ∧ ∀ i ∈ packet G H c, ∀ d, Place G H i d → d ∈ W := by
  cases c with
  | inl v =>
    by_cases hv : v ∈ H
    · obtain ⟨e,a,_,star⟩ := stars v hv
      let r : Fin 3 → V ⊕ M := fun k ↦ if a k ∈ H then .inr (e k) else .inl (a k)
      refine ⟨Set.range r,(Nat.card_le_card_of_surjective (Set.rangeFactorization r)
        Set.rangeFactorization_surjective).trans_eq (Nat.card_fin _),?_⟩
      intro i hi d hd
      obtain ⟨k,rfl⟩ := star.2.2.2 i (selected hi).2
      exact ⟨k,(place_star hv (star.2.2.1 k) hd).symm⟩
    exact ⟨∅,by simp,fun _ hi ↦ (hv (selected hi).1).elim⟩
  | inr j =>
    let r : Fin 2 → V ⊕ M := ![.inl (G.tail j),.inl (G.head j)]
    refine ⟨Set.range r,(Nat.card_le_card_of_surjective (Set.rangeFactorization r)
      Set.rangeFactorization_surjective).trans (by rw [Nat.card_fin]; decide),?_⟩
    intro i hi d hd
    obtain ⟨rfl,out,_⟩ := unselected hi
    cases d with
    | inl u =>
      rcases hd.2 with eq | eq
      · exact ⟨0,congrArg Sum.inl eq⟩
      exact ⟨1,congrArg Sum.inl eq⟩
    | inr k => exact (out hd.2.1).elim

end Wire

theorem wireContacts : WireContacts := by
  intro M V _ _ G H stars c
  obtain ⟨W,size,cover⟩ := Wire.bound stars c
  refine ⟨W,size,?_⟩
  intro z hz
  refine ⟨?_,Wire.parity G H ?_⟩
  · intro d hd
    obtain ⟨i,hi,place⟩ := Wire.locate hd
    exact cover i hi d place
  intro d
  unfold isolate
  split
  · exact hz
  exact Submodule.zero_mem _

end GroupOptimization.GeneralDeltaIP.Focus
