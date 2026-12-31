import GeneralDeltaChallenges.PortSubstitute
import GeneralDeltaIP.PortReplace.Results
import GeneralDeltaIP.PortPair.Results
import GeneralDeltaIP.PortEach.Results
import GeneralDeltaIP.Schur.Selection

/-! # Replacing a private block by its three public columns -/

namespace GroupOptimization.GeneralDeltaIP.PortMinor

open Matrix Schur

theorem channelsProfile : ChannelsProfile := profileOf residualSubset residualEach residualPair

private theorem fromCols_range {ι E Y : Type} (M : Matrix ι E ℚ) (C : Matrix ι Y ℚ) :
    Set.range (M.fromCols C).col = Set.range M.col ∪ Set.range C.col := by
  ext x
  constructor
  · rintro ⟨i|j,rfl⟩
    · exact Or.inl ⟨i,rfl⟩
    exact Or.inr ⟨j,rfl⟩
  rintro (⟨i,rfl⟩|⟨j,rfl⟩)
  · exact ⟨.inl i,rfl⟩
  exact ⟨.inr j,rfl⟩

private theorem remainingVolumes {E Y : Type} {p t q : ℕ} (A : Matrix (Fin p) E ℚ)
    (B : Matrix (Fin t) E ℚ) (C : Matrix (Fin t ⊕ Fin q) Y ℚ) (I : Fin p → E) :
    magnitudes (remaining A B C I) =
      volumes (padded t q '' Set.range (residual A B I).col ∪ Set.range C.col) := by
  have eq : (fromRows (residual A B I) (0 : Matrix (Fin q) E ℚ)).col =
      padded t q ∘ (residual A B I).col := by
    funext i j
    cases j <;> rfl
  rw [← volumeRange,remaining,fromCols_range,eq,Set.range_comp]

theorem collapse : Collapse := by
  intro E Y _ p t q A B u v f g ch C
  have prof := mapProfile (channelsProfile ch) (padded t q)
  rw [← volumeRange ((namedMatrix _ _).fromCols C),fromCols_range,
    show (namedMatrix (padded t q u) (padded t q v)).col =
      trio (padded t q u) (padded t q v) from rfl, useProfile prof]
  ext d
  rw [mem_magnitudes_iff ch.unit]
  constructor
  · rintro ⟨I,basis,hd⟩
    rw [remainingVolumes] at hd
    exact ⟨_,⟨_,⟨I,basis,rfl⟩,rfl⟩,hd⟩
  rintro ⟨_,⟨_,⟨I,basis,rfl⟩,rfl⟩,hd⟩
  exact ⟨I,basis,by rwa [remainingVolumes]⟩

end GroupOptimization.GeneralDeltaIP.PortMinor
