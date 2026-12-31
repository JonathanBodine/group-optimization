import GeneralDeltaChallenges.WallGraphSelect
import GeneralDeltaIP.WallGraphTranslate.Results
import GeneralDeltaIP.WallGraphCoordinates.Results
import GeneralDeltaIP.WallGraphVents.Results

/-! # A good test in a protected array -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks

private theorem sameLine {p d w : ℕ} {x : Fin p → ℕ} (line : Lineup x w)
    {i j : Fin p} {u v : ℕ} (left : x i + d < u) (right : u ≤ x i + w)
    (left' : x j + d < v) (right' : v ≤ x j + w) (near : close d u v) : i = j := by
  unfold close at near
  rcases lt_trichotomy i j with lt | eq | lt
  · have := line.1 i j lt
    omega
  · exact eq
  have := line.1 j i lt
  omega

theorem findTest_of_array (crossing : BadTile) (exclude : TiledClique) : FindTest := by
  intro M V _ a b X h g W D p d t l w x y lacks secure room arr
  have place (k : Requests p) :
      ∃ R : Drawing a b X g, Aligned W R (x k.2 + 8 + d) (y k.1 + 8 + d) := by
    have fit := arr.fits k.1 k.2
    have bx := fit.bigX
    have by' := fit.bigY
    have cx := arr.coverX k.2
    have cy := arr.coverY k.1
    exact translate a b X h W g _ _ fit.high fit.odd (by omega) (by omega) (by omega)
      (by omega) fit.parity
  choose R aligned using place
  have bounds (k : Requests p) (z : Tracks.Mark W.d)
      (hz : W.nodes z ∈ Set.range (R k).nodes) :
      x k.2 + d < col (owner W.d z) ∧ col (owner W.d z) ≤ x k.2 + w ∧
      y k.1 + d < row (owner W.d z) ∧ row (owner W.d z) ≤ y k.1 + w := by
    have inside := (coordinates a b X h g _ _ W (R k) (aligned k)).2.1 hz
    rw [patchRead] at inside
    have bx := (arr.fits k.1 k.2).bigX
    have by' := (arr.fits k.1 k.2).bigY
    omega
  have covered (k : Requests p) : Set.range (R k).nodes ⊆ patch W t t l := by
    intro v hv
    obtain ⟨z, rfl⟩ := (aligned k).sub hv
    have bnd := bounds k z hv
    have cx := arr.coverX k.2
    have cy := arr.coverY k.1
    rw [patchRead]
    omega
  by_cases some : ∃ k, Good W (R k) D
  · obtain ⟨k, good⟩ := some
    refine ⟨k.1, R k, good, (aligned k).stays, (aligned k).sub, ?_⟩
    intro z hz
    have := bounds k z hz
    omega
  let E (k : Requests p) := vents W D (Set.range (R k).nodes)
  exfalso
  apply lacks.1
  apply exclude a b X h W p w x y E arr.horizontal arr.vertical
  · intro i j diff
    apply ventGap a b X h W _ D _ _ d secure (covered i) (covered j) (aligned i).sub (aligned j).sub
    intro u v hu hv near
    obtain ⟨ui, ui', vi, vi'⟩ := bounds i u hu
    obtain ⟨uj, uj', vj, vj'⟩ := bounds j v hv
    exact diff (Prod.ext (sameLine arr.vertical vi vi' vj vj' near.2)
      (sameLine arr.horizontal ui ui' uj uj' near.1))
  intro k
  have cx := arr.coverX k.2
  have cy := arr.coverY k.1
  have fit := arr.fits k.1 k.2
  exact ⟨fit.toSquare, by omega, by omega, crossing a b X h g W (R k) _ D d _ _ _ _ _
    fit (aligned k) secure (covered k) (fun good ↦ some ⟨k, good⟩)⟩

end GroupOptimization.GeneralDeltaIP.WallGraph
