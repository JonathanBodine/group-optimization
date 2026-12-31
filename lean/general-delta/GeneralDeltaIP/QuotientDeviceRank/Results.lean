import GeneralDeltaChallenges.QuotientRank
import GeneralDeltaIP.DeviceClip.Results
import GeneralDeltaIP.FocusPieces.Results
import GeneralDeltaIP.QuotientDeviceGraph.Results

/-! # Rank decomposition on a union of whole blocks -/

namespace GroupOptimization.GeneralDeltaIP.QuotientDevice

open Binary Relations Device Focus
open scoped Classical

/-- Restricting to whole blocks commutes with the display. On the
restricted space the kernel consists precisely of the private pieces
retained in those blocks. -/
theorem rank : Rank := by
  intro E M C _ _ _ U t s f shows A
  let P := keep (t ⁻¹' A)
  let Q := keep (s ⁻¹' A)
  have image : (U.map P).map f = (U.map f).map Q := by
    ext y
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨_,⟨x,hx,rfl⟩,(shows.list.blockMap A x (le_product U t hx)).symm⟩
    rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,shows.list.blockMap A x (le_product U t hx)⟩
  have kernel : U.map P ⊓ LinearMap.ker f = (pieces U t).map P := by
    apply le_antisymm
    · rintro _ ⟨⟨x,hx,rfl⟩,zero⟩
      refine ⟨P x,shows.zero.le ⟨shows.list.blocks A x (le_product U t hx),zero⟩,?_⟩
      funext i
      by_cases hi : t i ∈ A <;> simp [P,keep,hi]
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨⟨x,pieces_le U t hx,rfl⟩,
      (shows.zero.ge (pieces_independent U t A x hx)).2⟩
  have eq := finrank_map_add_finrank_inf_ker (U.map P) f
  rw [image,kernel] at eq
  dsimp only [P,Q] at eq
  simp only [finrank_keep] at eq
  exact eq.symm

end GroupOptimization.GeneralDeltaIP.QuotientDevice
