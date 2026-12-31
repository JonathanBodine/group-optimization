import GeneralDeltaChallenges.WallGraphArray

/-! # Combining the rows and columns of a tile array -/

namespace GroupOptimization.GeneralDeltaIP.WallGraph

private theorem sameIndex {p w : ℕ} {x : Fin p → ℕ} (arr : Lineup x w) {i j : Fin p}
    (left : x i ≤ x j + w + 3) (right : x j ≤ x i + w + 3) : i = j := by
  rcases lt_trichotomy i j with lt | eq | lt
  · have := arr.1 i j lt
    omega
  · exact eq
  have := arr.1 j i lt
  omega

theorem tiledClique_of_cells (extend : ExtendTile) (touch : Neighbors)
    (link : Chain) (make : CrissCross) : TiledClique := by
  intro M V a b X h W p w x y E cols rows off tiles
  choose A B F cell using fun i : Requests p ↦
    extend a b X h W (E i) (x i.2) (y i.1) w (tiles i).1 (tiles i).2.1
      (tiles i).2.2.1 (tiles i).2.2.2
  let R (i : Fin p) := ⋃ j, A (i,j)
  let C (j : Fin p) := ⋃ i, B (i,j)
  have common (i j : Requests p) (v : V) (hi : v ∈ A i ∪ B i) (hj : v ∈ A j ∪ B j) :
      i = j ∨ v ∈ Set.range W.nodes := by
    by_cases eq : i = j
    · exact .inl eq
    right
    by_contra outside
    exact Set.disjoint_left.mp (off eq) (((cell i).support hi).resolve_left outside)
      (((cell j).support hj).resolve_left outside)
  have rowRow (i j : Requests p) (v : V) (hi : v ∈ A i) (hj : v ∈ A j) : i.1 = j.1 := by
    rcases common i j v (.inl hi) (.inl hj) with rfl | ⟨z, rfl⟩
    · rfl
    have l := (cell i).rowSpan z hi
    have r := (cell j).rowSpan z hj
    apply sameIndex rows <;> omega
  have colCol (i j : Requests p) (v : V) (hi : v ∈ B i) (hj : v ∈ B j) : i.2 = j.2 := by
    rcases common i j v (.inr hi) (.inr hj) with rfl | ⟨z, rfl⟩
    · rfl
    have l := (cell i).colSpan z hi
    have r := (cell j).colSpan z hj
    apply sameIndex cols <;> omega
  have rowCol (i j : Requests p) (v : V) (hi : v ∈ A i) (hj : v ∈ B j) : False := by
    have eq : i = j := by
      rcases common i j v (.inl hi) (.inr hj) with eq | ⟨z, rfl⟩
      · exact eq
      have l := (cell i).rowSpan z hi
      have r := (cell j).colSpan z hj
      exact Prod.ext (sameIndex rows (by omega) (by omega)) (sameIndex cols (by omega) (by omega))
    subst j
    exact Set.disjoint_left.mp (cell i).separate hi hj
  refine make a b p R C F ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    apply link a b p (fun j ↦ A (i,j)) (fun j ↦ (cell (i,j)).across)
    intro j k next
    exact (touch a b X h W _ _ _ _ _ _ _ _ _ _ _ _ _
      (cell (i,j)) (cell (i,k))).1 (cols.2 j k next) rfl
  · intro j
    apply link a b p (fun i ↦ B (i,j)) (fun i ↦ (cell (i,j)).along)
    intro i k next
    exact (touch a b X h W _ _ _ _ _ _ _ _ _ _ _ _ _
      (cell (i,j)) (cell (k,j))).2 (rows.2 i k next) rfl
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact ne (rowRow (i,k) (j,l) v hk hl)
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact ne (colCol (k,i) (l,j) v hk hl)
  · intro i j
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv
    obtain ⟨l, hl⟩ := Set.mem_iUnion.mp hv'
    exact rowCol (i,k) (l,j) v hk hl
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, rfl⟩ := (cell i).ordinary hv
    have l := (cell i).bounds z hv
    have r := (cell j).bounds z hv'
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l r
    exact ne (Prod.ext (sameIndex rows (by omega) (by omega)) (sameIndex cols (by omega) (by omega)))
  · intro i
    obtain ⟨tied, ⟨u, uf, ua⟩, ⟨v, vf, vb⟩⟩ := (cell i).joins
    exact ⟨tied, ⟨u, uf, Set.mem_iUnion.mpr ⟨i.2, ua⟩⟩,
      ⟨v, vf, Set.mem_iUnion.mpr ⟨i.1, vb⟩⟩⟩
  · intro i j ne
    refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
    obtain ⟨z, rfl⟩ := (cell i).ordinary hv
    obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
    have l := (cell i).bounds z hv
    have r := (cell (j,k)).rowSpan z hk
    dsimp only at r
    simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l
    exact ne (sameIndex rows (by omega) (by omega))
  intro i j ne
  refine Set.disjoint_left.mpr fun v hv hv' ↦ ?_
  obtain ⟨z, rfl⟩ := (cell i).ordinary hv
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hv'
  have l := (cell i).bounds z hv
  have r := (cell (k,j)).colSpan z hk
  dsimp only at r
  simp only [rect, Perimeter.box, Set.mem_ofPred_eq] at l
  exact ne (sameIndex cols (by omega) (by omega))

end GroupOptimization.GeneralDeltaIP.WallGraph
