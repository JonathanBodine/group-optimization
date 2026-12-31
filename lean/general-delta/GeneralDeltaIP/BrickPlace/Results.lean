import GeneralDeltaChallenges.BrickWall
import GeneralDeltaIP.TrackWall.Results

/-! # Placing six-edge bricks and separating equal shades -/

namespace GroupOptimization.GeneralDeltaIP.Brick

open Tracks Wall

private theorem offsets : ∀ i, dx i ≤ 2 ∧ dy i ≤ 1 := by decide

private theorem corner {r : ℕ} (j : Tile r) (i : Fin 6) :
    Point r (x j + dx i) (y j + dy i) := by
  have := offsets i
  unfold Point x y
  split <;> omega

private theorem stride : ∀ i,
    (dx (start i) + 1 = dx (finish i) ∧ dy (start i) = dy (finish i)) ∨
    (dx (start i) = dx (finish i) ∧ dy (start i) + 1 = dy (finish i) ∧
      dx (start i) % 2 = 0 ∧ dy (start i) = 0) := by decide

theorem place : Place := by
  intro r
  choose v placed using fun (j : Tile r) i ↦ (wallPoints r).2.1 _ _ (corner j i)
  have step (j : Tile r) (i : Fin 6) :
      ∃ e, lo r e = v j (start i) ∧ hi r e = v j (finish i) := by
    rw [wallSteps,(placed j (start i)).1,(placed j (start i)).2,
      (placed j (finish i)).1,(placed j (finish i)).2]
    rcases stride i with h|h
    · exact .inl (by omega)
    right
    unfold x y
    omega
  choose e drawn using step
  exact ⟨v,e,placed,drawn⟩

theorem colour : Colour := by
  intro r v e placed drawn
  have corners (j : Tile r) : Function.Injective (v j) := by
    intro i k eq
    have X := congrArg col eq
    have Y := congrArg row eq
    rw [(placed j i).1,(placed j k).1] at X
    rw [(placed j i).2,(placed j k).2] at Y
    exact (by decide : ∀ i k, dx i = dx k → dy i = dy k → i = k)
      i k (Nat.add_left_cancel X) (Nat.add_left_cancel Y)
  refine ⟨?_,corners,?_,?_⟩
  · intro j i k eq
    have low := (drawn j i).1.symm.trans ((congrArg (lo r) eq).trans (drawn j k).1)
    have high := (drawn j i).2.symm.trans ((congrArg (hi r) eq).trans (drawn j k).2)
    exact (by decide : ∀ i k, start i = start k → finish i = finish k → i = k)
      i k (corners j low) (corners j high)
  · intro j i
    by_cases h : i.val ≤ 2
    · exact .inl (by simpa [start,finish,h] using drawn j i)
    exact .inr (by simpa [start,finish,h] using drawn j i)
  intro j l same i k eq
  have X := congrArg col eq
  have Y := congrArg row eq
  rw [(placed j i).1,(placed l k).1] at X
  rw [(placed j i).2,(placed l k).2] at Y
  have rows : j.1.val % 2 = l.1.val % 2 := congrArg (fun t ↦ t.1.val) same
  have cols : j.2.val % 2 = l.2.val % 2 := congrArg (fun t ↦ t.2.val) same
  have := offsets i
  have := offsets k
  unfold x y at *
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

end GroupOptimization.GeneralDeltaIP.Brick
