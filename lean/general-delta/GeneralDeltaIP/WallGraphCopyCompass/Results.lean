import GeneralDeltaChallenges.WallGraphCompass

/-! # Transport of the compass and the four specified corner vertices -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallRegion Clique Compass

variable {M V : Type} {a b : M → V} {X Y B I O J : Set M} {A P D : Set V}

open Interior Subdivision Grid GroupOptimization.GeneralDeltaIP.Wall

variable {E H U : Type} {l r : E → H} {u v x y : V} {S T : Set V}
open Tracks

variable {h g : ℕ} {X₁ X₂ : Set M} {W : Drawing a b X h}

theorem copyCompass_of_transport (carry : CopyTied) (drawing : CopyWall) (ends : EndsInside) : CopyCompass := by
  intro M V K U a b A c d B i j copy P n flat
  obtain ⟨sub,tie,h,high,tall,odd,W,rimW,no⟩ := flat
  have map := copy.bij.1
  have inj := copy.bij.2.1
  have onto := copy.bij.2.2
  have image : i '' (A \ P) = B \ (i '' P) := by
    ext u
    constructor
    · rintro ⟨v,⟨hv,hp⟩,rfl⟩
      refine ⟨map hv,?_⟩
      rintro ⟨w,hw,eq⟩
      exact hp ((inj (sub hw) hv eq) ▸ hw)
    rintro ⟨hb,miss⟩
    obtain ⟨v,hv,rfl⟩ := onto hb
    exact ⟨v,⟨hv,fun h ↦ miss ⟨v,h,rfl⟩⟩,rfl⟩
  obtain ⟨R,eq,corners⟩ := drawing a b A c d B i j copy h (by omega) W
  refine ⟨Set.image_subset_iff.mpr (fun _ hv ↦ map (sub hv)),?_,h,high,tall,odd,R,?_,?_⟩
  · rw [← image]
    exact (carry a b A c d B i j copy _ Set.sdiff_subset).mp tie
  · rw [eq,rimW]
  have atA {k v} (hv : endPoint W k v) : v ∈ A := by
    obtain ⟨q,_,rfl⟩ := hv
    rcases ends a b _ _ W (by omega) (Set.mem_range_self (.inl q)) with
      ⟨e,he,hs⟩|⟨e,he,hs⟩
    · exact hs ▸ he.1
    exact hs ▸ he.2
  have link {S : Set U} (inc : S ⊆ B) {k l} (join : joinsCorners R S k l) :
      joinsCorners W (A ∩ i ⁻¹' S) k l := by
    have same : i '' (A ∩ i ⁻¹' S) = S := by
      refine Set.Subset.antisymm (Set.image_subset_iff.mpr Set.inter_subset_right) ?_
      intro u hu
      obtain ⟨v,hv,rfl⟩ := onto (inc hu)
      exact ⟨v,⟨hv,hu⟩,rfl⟩
    obtain ⟨connect,⟨v,hv,hk⟩,w,hw,hl⟩ := join
    obtain ⟨x,hx,rfl⟩ := (corners _ _).mp hk
    obtain ⟨y,hy,rfl⟩ := (corners _ _).mp hl
    refine ⟨(carry a b A c d B i j copy _ Set.inter_subset_left).mpr ?_,
      ⟨x,⟨atA hx,hv⟩,hx⟩,y,⟨atA hy,hw⟩,hy⟩
    rwa [same]
  rintro ⟨S,hs,T,ht,dis,p,q⟩
  exact no ⟨_,Set.inter_subset_left,_,Set.inter_subset_left,
    Set.disjoint_left.mpr (fun _ h k ↦ Set.disjoint_left.mp dis h.2 k.2),link hs p,link ht q⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
