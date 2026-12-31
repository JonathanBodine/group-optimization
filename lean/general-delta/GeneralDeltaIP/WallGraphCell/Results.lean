import GeneralDeltaChallenges.WallGraphCell
import GeneralDeltaIP.WallGraphCloth.Results
import GeneralDeltaIP.WallGraphRect.Results

/-! # Extending the two strands of a tile and reaching adjacent tiles -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks Wall

variable {M V : Type} {a b : M → V} {X : Set M} {h : ℕ} {W : Drawing a b X h}

private theorem cloth_owner {S : Set (Site h)} {z : Tracks.Mark W.d}
    (mem : W.nodes z ∈ cloth W S) : owner W.d z ∈ S := by
  apply ((anchorRead a b X h W z).2 S).1.mp mem
  cases z with
  | inl => rfl
  | inr => exact .inl rfl

private theorem cloth_site {S : Set (Site h)} {v : Site h} (mem : v ∈ S) :
    W.nodes (.inl v) ∈ cloth W S := ⟨.inl v,mem,rfl⟩

theorem extendTile : ExtendTile := by
  rintro M V a b X h W E x y w ⟨left,top,right,bottom,wide⟩ farX farY
    ⟨H,K,dis,horiz,vert⟩
  let G := cloth W (gapH h x y w)
  let J := cloth W (gapV h x y w)
  let F := cloth W (rect h x (x+w) y (y+w))
  have tg : Tied a b Set.univ G :=
    (clothTied a b X h W _ (by unfold gapH; apply rectConnected <;> omega)).1
  have tj : Tied a b Set.univ J :=
    (clothTied a b X h W _ (by unfold gapV; apply rectConnected <;> omega)).1
  have tf : Tied a b Set.univ F :=
    (clothTied a b X h W _ (by apply rectConnected <;> omega)).1
  obtain ⟨u,cu,hu⟩ := horiz.finish
  obtain ⟨v,rv,hv⟩ := vert.finish
  have lowU : laneH x y w u := horiz.within _ hu
  have lowV : laneV x y w v := vert.within _ hv
  unfold laneH at lowU
  unfold laneV at lowV
  have ug : W.nodes (.inl u) ∈ G := by
    apply cloth_site
    simp only [gapH,rect,Perimeter.box,Set.mem_ofPred_eq]
    omega
  have vj : W.nodes (.inl v) ∈ J := by
    apply cloth_site
    simp only [gapV,rect,Perimeter.box,Set.mem_ofPred_eq]
    omega
  have onF (p : Site h) (bounds : x ≤ col p ∧ col p ≤ x+w ∧ y ≤ row p ∧ row p ≤ y+w) :
      W.nodes (.inl p) ∈ F := cloth_site bounds
  refine ⟨H ∪ G,K ∪ J,F,?_,horiz.tied.merge tg ⟨_,hu,ug⟩,vert.tied.merge tj ⟨_,hv,vj⟩,
    ⟨tf,⟨_,onF u (by omega),.inl hu⟩,⟨_,onF v (by omega),.inl hv⟩⟩,
    Set.image_subset_range _ _,?_,fun _ hit ↦ cloth_owner hit,?_,?_,?_,?_,
    Set.subset_union_right,Set.subset_union_right⟩
  · apply Set.disjoint_left.mpr
    rintro p (ha|ha) (hb|hb)
    · exact Set.disjoint_left.mp dis ha hb
    · obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ hb
      have h1 := horiz.within z ha
      have h2 := cloth_owner hb
      simp only [laneH,gapV,rect,Perimeter.box,Set.mem_ofPred_eq] at h1 h2
      omega
    · obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ ha
      have h1 := cloth_owner ha
      have h2 := vert.within z hb
      simp only [laneV,gapH,rect,Perimeter.box,Set.mem_ofPred_eq] at h1 h2
      omega
    obtain ⟨z,rfl⟩ := Set.image_subset_range _ _ ha
    have h1 := cloth_owner ha
    have h2 := cloth_owner hb
    simp only [gapH,gapV,rect,Perimeter.box,Set.mem_ofPred_eq] at h1 h2
    omega
  · rintro p ((h1|h1)|(h1|h1))
    · exact horiz.uses h1
    · exact .inl (Set.image_subset_range _ _ h1)
    · exact vert.uses h1
    exact .inl (Set.image_subset_range _ _ h1)
  · rintro z (hit|hit)
    · have bounds := horiz.within z hit
      unfold laneH at bounds
      omega
    have bounds := cloth_owner hit
    simp only [gapH,rect,Perimeter.box,Set.mem_ofPred_eq] at bounds
    omega
  · rintro z (hit|hit)
    · have bounds := vert.within z hit
      unfold laneV at bounds
      omega
    have bounds := cloth_owner hit
    simp only [gapV,rect,Perimeter.box,Set.mem_ofPred_eq] at bounds
    omega
  · obtain ⟨p,c,hp⟩ := horiz.start
    exact ⟨p,c,.inl hp⟩
  obtain ⟨p,r,hp⟩ := vert.start
  exact ⟨p,r,.inl hp⟩

theorem neighbors : Neighbors := by
  intro M V a b X h W E E' x y u v w A B F A' B' F' first next
  constructor
  · rintro rfl rfl
    obtain ⟨p,c,hp⟩ := next.firstH
    have bounds := next.rowSpan _ hp
    simp only [owner,Sum.elim_inl,id_eq] at bounds
    refine ⟨_,first.nextH (cloth_site ?_),hp⟩
    simp only [gapH,rect,Perimeter.box,Set.mem_ofPred_eq]
    omega
  rintro rfl rfl
  obtain ⟨p,r,hp⟩ := next.firstV
  have bounds := next.colSpan _ hp
  simp only [owner,Sum.elim_inl,id_eq] at bounds
  refine ⟨_,first.nextV (cloth_site ?_),hp⟩
  simp only [gapV,rect,Perimeter.box,Set.mem_ofPred_eq]
  omega

end GroupOptimization.GeneralDeltaIP.WallGraph
