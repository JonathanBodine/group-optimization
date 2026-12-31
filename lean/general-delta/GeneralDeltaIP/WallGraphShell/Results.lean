import GeneralDeltaChallenges.WallGraphShell
import GeneralDeltaIP.WallGraphCore.Results

/-! # Connecting the frame around a translated wall -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

open Tracks GroupOptimization.GeneralDeltaIP.Wall Perimeter

private theorem frameTied {h t g : ℕ} (wide : 4 ≤ t) (room : t + g + 4 ≤ h) :
    BoxGrid.Tied (lo h) (hi h) (frame h t g) := by
  intro w step
  have strip (l r b d : ℕ) (bounds : 1 ≤ l ∧ l+3 ≤ r ∧ r ≤ 2*h ∧ 1 ≤ b ∧ b ≤ d ∧ d ≤ h)
      (side : r ≤ t ∨ d ≤ t ∨ t + 2*g < l ∨ t + g < b) :
      ∀ u ∈ box (col (r := h)) row l r b d, ∀ v ∈ box col row l r b d, w u = w v := by
    have sub : box (col (r := h)) row l r b d ⊆ frame h t g := by
      intro v hv
      simp only [box, frame, Set.mem_ofPred_eq] at hv ⊢
      omega
    exact rectTied h l r b d (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) w (fun e a z ↦ step e (sub a) (sub z))
  have left := strip 1 t 1 h (by omega) (by omega)
  have bottom := strip 1 (2*h) 1 t (by omega) (by omega)
  have right := strip (t+2*g+1) (2*h) 1 h (by omega) (by omega)
  have top := strip 1 (2*h) (t+g+1) h (by omega) (by omega)
  obtain ⟨sw, sx, sy⟩ := (wallPoints h).2.1 2 2 (by unfold Point; split_ifs <;> omega)
  obtain ⟨se, ex, ey⟩ := (wallPoints h).2.1 (2*h) 2 (by unfold Point; split_ifs <;> omega)
  obtain ⟨nw, nx, ny⟩ := (wallPoints h).2.1 2 h (by unfold Point; split_ifs <;> omega)
  have across : w se = w sw := by
    apply bottom <;> simp only [box, Set.mem_ofPred_eq] <;> omega
  have up : w nw = w sw := by
    apply left <;> simp only [box, Set.mem_ofPred_eq] <;> omega
  have same (v : Site h) (hv : v ∈ frame h t g) : w v = w sw := by
    obtain ⟨_, _, _, _, _⟩ := (wallPoints h).1 v
    rcases hv with side | side | side | side
    · apply left <;> simp only [box, Set.mem_ofPred_eq] <;> omega
    · apply bottom <;> simp only [box, Set.mem_ofPred_eq] <;> omega
    · refine (right v ?_ se ?_).trans across <;> simp only [box, Set.mem_ofPred_eq] <;> omega
    refine (top v ?_ nw ?_).trans up <;> simp only [box, Set.mem_ofPred_eq] <;> omega
  exact fun u hu v hv ↦ (same u hu).trans (same v hv).symm

theorem surround : Surround := by
  intro M V a b X h W t g wide room
  have mem (z : Tracks.Mark W.d) : W.nodes z ∈ shell W t g ↔ owner W.d z ∈ frame h t g := by
    constructor
    · rintro ⟨y, hy, eq⟩
      exact W.vertices eq ▸ hy
    exact fun hz ↦ ⟨z, hz, rfl⟩
  constructor
  · let W' : Drawing a b (Set.range W.steps) h :=
      ⟨W.d, W.nodes, W.steps, W.vertices, W.edges, Set.mem_range_self, W.reads⟩
    exact liftTied W' _ (frame h t g) {i | lo h i ∈ frame h t g}
      (Set.image_subset_range _ _) (fun v ↦ mem (.inl v)) (fun i j ↦ mem (.inr ⟨i,j⟩))
      (fun _ l _ ↦ l) (fun _ l ↦ .inl l) (frameTied wide room)
  intro R aligned
  have out (v : Site g) (u : Site h) (x : col u = t + col v) (y : row u = t + row v) :
      u ∉ frame h t g := by
    have valid := (wallPoints g).1 v
    unfold Point at valid
    simp only [frame, Set.mem_ofPred_eq]
    omega
  apply Set.disjoint_left.mpr
  rintro _ ⟨v | ⟨e,k⟩, rfl⟩ inside
  · obtain ⟨u, x, y, eq⟩ := aligned.sites v
    rw [eq] at inside
    exact out v u x y ((mem _).mp inside)
  obtain ⟨f, x, y, _, _, matchNodes⟩ := aligned.links e
  obtain ⟨j, eq⟩ := matchNodes k
  rw [eq] at inside
  exact out _ _ x y ((mem _).mp inside)

end GroupOptimization.GeneralDeltaIP.WallGraph
