import GeneralDeltaChallenges.BrickHeight
import GeneralDeltaIP.BrickPlace.Results
import GeneralDeltaIP.BrickCover.Results
import GeneralDeltaIP.BrickHex.Results
import GeneralDeltaIP.BrickMeet.Results
import GeneralDeltaIP.BrickSubdivide.Results
import GeneralDeltaIP.BrickWidth.Results

/-! # Width from a subdivided wall, with an allowance for deleted labels -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Binary Relations Wall
open scoped Classical

theorem wallTangle : WallTangle := by
  intro E _ U r w d f pos high inj eq
  obtain ⟨v,e,placed,drawn⟩ := place r
  have colours : Nat.card (Fin 2 × Fin 2) = 4 := by rw [Nat.card_prod,Nat.card_fin]
  unfold height at high
  have room : Nat.card (Fin 2 × Fin 2) * w < r-1 := by rw [colours]; omega
  have size (j : Tile r) : (Set.range (e j)).ncard ≤ 6 := by
    rw [← Set.image_univ]
    exact le_trans Set.ncard_image_le (by rw [Set.ncard_univ,Nat.card_fin])
  have large : 3 * allowance w < Nat.card (Link r) := by
    apply lt_of_lt_of_le _ (many r v e placed drawn)
    have margin : 20*w < r-1 := by omega
    unfold allowance limit
    nlinarith [Nat.mul_self_lt_mul_self margin]
  unfold allowance at large ⊢
  rw [← colours] at large ⊢
  refine subdivide U (lo r) (hi r) d f (r-1) (r-1) 6 w _ shade inj eq
    (meet r v e placed drawn) size (cover r (by omega) v e placed drawn)
    (hex _ _ e v shade (colour r v e placed drawn)) room room ?_ large
  rw [colours]
  unfold limit
  exact Nat.succ_le_of_lt (by positivity)

theorem interiorWidth : InteriorWidth := by
  intro E _ U r w pos high onWall
  rcases onWall with ⟨d,f,inj,eq⟩ | ⟨d,f,inj,eq⟩
  · exact (wallTangle U r w d f pos high inj eq).2
  rw [← branchWidth_dual U]
  exact (wallTangle (dual U) r w d f pos high inj eq).2

theorem outside : Outside := by
  intro E _ U r w n S pos high size onWall
  have lower := interiorWidth U r (w+n) (by omega) high onWall
  have upper := reattach U S
  omega

end GroupOptimization.GeneralDeltaIP.Brick
