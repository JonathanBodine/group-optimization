import GeneralDeltaChallenges.PacketProject
import GeneralDeltaIP.TrackRetain.Results
import GeneralDeltaIP.TrackParts.Results

/-! # Projecting a family of links through a refinement -/

namespace GroupOptimization.GeneralDeltaIP.Packet

open Track Function

theorem project : Project := by
  intro R C S T K J A n m k L M g H ref p x b fam
  have keep := (retain L M g H ref).1
  have first : start L (g ∘ p) x = start M p x :=
    funext fun i ↦ (ref.gap _ _).symm
  have last : finish L (g ∘ p) x = finish M p x :=
    funext fun i ↦ (ref.gap _ _).symm
  refine ⟨?_,fam.separate,first.symm ▸ fam.first,last.symm ▸ fam.last,?_,?_⟩
  · intro i j
    have hit := fam.visit i j
    exact ⟨(keep _ _ hit.1).1,(keep _ _ hit.2).1⟩
  · rw [first,last]
    exact fam.cross
  intro i
  simpa only [ref.gap,comp_apply] using fam.spans i

theorem survive : Survive := by
  rintro R C S T K J A n m k L M g H ref p x b loop fam ⟨c,hc,⟨i,low⟩,⟨j,high⟩⟩
  have first (u : Fin k) : contacts M (p 0) (x u 0) := (fam.visit 0 u).1
  have last (u : Fin k) : contacts M (p 0) (x u (Fin.last m)) := by
    rw [loop.1]
    exact (fam.visit (Fin.last m) u).2
  simp only [start,finish,comp_apply,← loop.1,← ref.gap] at low high
  obtain ⟨u,hu,le⟩ : ∃ u, contacts M (p 0) u ∧ M.gap (p 0) u ≤ c := by
    rcases min_le_iff.mp low with h | h
    · exact ⟨_,first i,h⟩
    exact ⟨_,last i,h⟩
  obtain ⟨v,hv,ge⟩ : ∃ v, contacts M (p 0) v ∧ c ≤ M.gap (p 0) v := by
    rcases le_max_iff.mp high with h | h
    · exact ⟨_,first j,h⟩
    exact ⟨_,last j,h⟩
  have eq := le_antisymm ((oneSide L M g H ref _ u v hu hv c hc).1.mp le) ge
  exact ((retain L M g H ref).1 _ v hv).2 (eq.symm ▸ hc)

end GroupOptimization.GeneralDeltaIP.Packet
