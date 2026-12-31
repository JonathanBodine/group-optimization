import GeneralDeltaChallenges.Feedback

/-! # Disjoint site words consume disjoint sets of darts -/

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset

theorem limit_words {I V : Type} [Fintype I] [Fintype V] {a : ℕ} {f : I → Dart V}
    (lim : Limited (Values f) a) : Packing.Limit (SiteWord f) a := by
  classical
  intro n R words apart
  choose E nonempty zero ends using words
  have dis : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := by
    intro i j ne
    exact disjoint_left.mpr fun _ hi hj ↦ disjoint_left.mp (apart ne)
      (ends i _ hi).1 (ends j _ hj).1
  have inj : Function.Injective E := by
    intro i j eq
    by_contra ne
    obtain ⟨e, he⟩ := nonempty i
    exact disjoint_left.mp (dis ne) he (eq ▸ he)
  have bound : (univ.image E).card ≤ a := by
    apply lim
    · intro X hX
      obtain ⟨i, _, rfl⟩ := mem_image.mp hX
      exact ⟨nonempty i, zero i⟩
    intro X hX Y hY ne
    obtain ⟨i, _, rfl⟩ := mem_image.mp hX
    obtain ⟨j, _, rfl⟩ := mem_image.mp hY
    exact dis (fun eq ↦ ne (congrArg E eq))
  simpa [card_image_of_injective _ inj] using bound

end GroupOptimization.GeneralDeltaIP.Flow
