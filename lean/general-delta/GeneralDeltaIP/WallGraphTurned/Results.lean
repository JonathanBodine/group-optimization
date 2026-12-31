import GeneralDeltaChallenges.WallGraphBars
import GeneralDeltaIP.WallGraphRect.Results

/-! # A horizontal barrier with one vertical step at an omitted corner -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open GroupOptimization.GeneralDeltaIP.Wall Tracks

/-- The two horizontal segments are joined by the wall link in column
`c` between rows `r` and `r+1`. -/
private theorem stepTied {h x y w c r : ℕ} (sq : Square h x y w)
    (left : x < c) (right : c < x+w) (top : y ≤ r) (bottom : r+1 ≤ y+w)
    (odd : (c+r)%2 = 1) :
    BoxGrid.Tied (lo h) (hi h)
      (rect h x c (r+1) (r+1) ∪ rect h c (x+w) r r) := by
  obtain ⟨xl, yt, xr, yb, _⟩ := sq
  obtain ⟨p, cp, rp⟩ := atSite h c r (by omega) (by omega) (by omega) (by omega)
  obtain ⟨q, cq, rq⟩ := atSite h c (r+1) (by omega) (by omega) (by omega) (by omega)
  have hp : p ∈ rect h c (x+w) r r := ⟨by omega, by omega, by omega, by omega⟩
  have hq : q ∈ rect h x c (r+1) (r+1) := ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨e, src, dst⟩ := (wallSteps h p q).mpr
    (.inr ⟨cp.trans cq.symm, by omega, by omega⟩)
  intro b eq
  have bridge : b p = b q := by
    rw [← src, ← dst]
    exact eq e (Or.inr (src.symm ▸ hp)) (Or.inl (dst.symm ▸ hq))
  have same (v) (hv : v ∈ rect h x c (r+1) (r+1) ∪ rect h c (x+w) r r) : b p = b v := by
    rcases hv with hv | hv
    · exact bridge.trans (rectConnected h x c (r+1) (r+1) xl left (by omega)
        (by omega) le_rfl (by omega) b (fun i a z ↦ eq i (.inl a) (.inl z)) q hq v hv)
    exact rectConnected h c (x+w) r r (by omega) right xr (by omega) le_rfl (by omega) b
      (fun i a z ↦ eq i (.inr a) (.inr z)) p hp v hv
  exact fun u hu v hv ↦ (same u hu).symm.trans (same v hv)

/-- Wings in opposite quadrants avoid both horizontal segments. -/
private theorem stepped {h x y w c r : ℕ} (sq : Square h x y w)
    (left : x+6 ≤ c) (right : c+6 ≤ x+w) (top : y+4 ≤ r) (bottom : r+5 ≤ y+w)
    (odd : (c+r)%2 = 1) (v z : Site h)
    (hold : (v ∈ rect h (x+4) (c-1) y r ∧ z ∈ rect h (c+1) (x+w-4) (r+1) (y+w)) ∨
      (v ∈ rect h (c+1) (x+w-4) (r+1) (y+w) ∧ z ∈ rect h (x+4) (c-1) y r)) :
    AcrossH x y w v z := by
  have tied := stepTied (c := c) (r := r) sq (by omega) (by omega) (by omega) (by omega) odd
  obtain ⟨xl, yt, xr, yb, _⟩ := sq
  refine ⟨_, _, _, ?_, ⟨tied, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, hold⟩⟩
  · apply Set.disjoint_left.mpr
    intro t ht hm
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht hm
    omega
  · intro t ht
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht
    unfold sideH
    omega
  · obtain ⟨t, a, b⟩ := atSite h x (r+1) xl (by omega) (by omega) (by omega)
    exact ⟨t, Or.inl ⟨by omega, by omega, by omega, by omega⟩, a⟩
  · obtain ⟨t, a, b⟩ := atSite h (x+w) r (by omega) xr (by omega) (by omega)
    exact ⟨t, Or.inr ⟨by omega, by omega, by omega, by omega⟩, a⟩
  · exact rectConnected h _ _ _ _ (by omega) (by omega) (by omega) yt (by omega) (by omega)
  · exact rectConnected h _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega) yb
  · intro t ht
    simp only [Set.mem_union, rect, Perimeter.box, Set.mem_ofPred_eq] at ht
    unfold sideV
    omega
  · obtain ⟨t, a, b⟩ := atSite h (x+4) y (by omega) (by omega) yt (by omega)
    exact ⟨t, Or.inl ⟨by omega, by omega, by omega, by omega⟩, b⟩
  obtain ⟨t, a, b⟩ := atSite h (c+1) (y+w) (by omega) (by omega) (by omega) yb
  exact ⟨t, Or.inr ⟨by omega, by omega, by omega, by omega⟩, b⟩

theorem turned : Turned := by
  intro h x y w i j g d fit v z hv _ corner
  obtain ⟨sq, sx, sy, bx, by', parity, high, odd⟩ := fit
  simp only [centerBox, rect, Perimeter.box, Set.mem_ofPred_eq] at hv
  rcases corner with tl | br
  · apply stepped (c := i+2) (r := j+1) sq (by omega) (by omega) (by omega) (by omega) (by omega)
    right
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq]
    omega
  apply stepped (c := i+2*g-1) (r := j+g-1) sq (by omega) (by omega) (by omega) (by omega) (by omega)
  left
  simp only [rect, Perimeter.box, Set.mem_ofPred_eq]
  omega

end GroupOptimization.GeneralDeltaIP.WallGraph
