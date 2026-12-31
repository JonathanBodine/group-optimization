import GeneralDeltaChallenges.WallRegionFringe
import GeneralDeltaIP.WallRegionRestrict.Results
import GeneralDeltaIP.PortCutSquares.Results
import GeneralDeltaIP.PatchworkExterior.Results

/-! # A common potential on the exterior of a translated wall -/

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Relations Subdivision Tracks Wall PortCut Patchwork

theorem Placed.owner_node {r s x y : ℕ} {p : Site s → Site r} {l : Link s → Link r}
    (place : Placed x y p l) (D : Link r → ℕ) (v : Tracks.Mark (D ∘ l)) :
    owner D (node D p l v) = p (owner (D ∘ l) v) := by
  cases v with
  | inl => rfl
  | inr i => exact place.left i.1

theorem shared : Shared := by
  intro r x y t D p l ht place
  have size : 10 ≤ 12*t := by omega
  obtain ⟨o,remote⟩ := corner _ size
  obtain ⟨_,_,left,right,_⟩ := restrict _ _ _ _ D p l place
  let c := node D p l (.inl o)
  refine ⟨c,?_⟩
  rintro u zero _ ⟨v,rfl⟩ away
  let w : Bits (Tracks.Mark (D ∘ l)) := fun a ↦ u (node D p l a) - u c
  apply sub_eq_zero.mp
  refine exterior (12*t) 0 (4*t) (4*t) (D ∘ l) (fun _ : Unit ↦ 10*t) o
    size remote (fun _ ↦ by unfold room; omega) w (sub_self _) ?_ v ?_
  · intro e he
    have free : step D l e ∈ fringe D t l :=
      ⟨e,fun h ↦ he (Set.mem_iUnion.mpr ⟨(),h⟩),rfl⟩
    have eq := zero _ free
    change u (target (hi r) D (step D l e)) - u (source (lo r) D (step D l e)) = 0 at eq
    rw [right,left,sub_eq_zero] at eq
    change w (target (hi (12*t)) (D ∘ l) e) - w (source (lo (12*t)) (D ∘ l) e) = 0
    unfold w
    rw [eq,sub_self]
  intro hit
  obtain ⟨_,near⟩ := Set.mem_iUnion.mp hit
  apply away
  rw [place.owner_node]
  simp only [Set.mem_preimage,hood,Set.mem_ofPred_eq] at near
  simp only [middleBox,square,Set.mem_ofPred_eq,place.column,place.level]
  omega

end GroupOptimization.GeneralDeltaIP.WallRegion
