import GeneralDeltaChallenges.ReturnPanel
import GeneralDeltaIP.Connections.Results
import GeneralDeltaIP.OrderedTracks.Results

/-! # Lifting a track to the room of a panel

A track has just one vertex in the first row, so every step enters a
cell below that row. Keeping the top root alone therefore suffices.
-/

namespace GroupOptimization.GeneralDeltaIP.Flow.PanelInterior

open Relation FenceClosure

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}
  {A B : Set V} {x y : State V}

/-- A connection survives if each of its possible intermediate sites is retained. -/
theorem keep (path : Connect f A x y)
    (all : ∀ z, Connect f A x z → Connect f A z y → z.1 ∈ B) :
    Connect f B x y := by
  have walk (z) (front : Transit f A x z) (back : Connect f A z y) : Transit f B x z := by
    induction front with
    | refl => exact .refl
    | @tail v u pre edge ih =>
      have left : Connect f A x v := ⟨path.1, pre⟩
      have link : Connect f A v u := ⟨left.last, .single edge⟩
      exact (ih (link.trans back)).tail ⟨edge.1, all u (left.trans link) back⟩
  exact ⟨all x (Connect.refl f path.1) path, walk y path.2 (Connect.refl f path.last)⟩

variable (P : Panel h w m n) (M : Mesh f h w) {S : Set (Fin m × Fin n)}
    {i j : Fin m × Fin n}

theorem mapped (edge : (lattice m n).Adj i j) :
    (lattice h w).Adj (P.index i) (P.index j) := by
  rcases edge with ⟨col, down⟩ | ⟨row, _, dir⟩ | ⟨_, _, impossible⟩
  · exact Or.inl ⟨congrArg P.atCol col, by simp [Panel.index, Panel.atRow]; omega⟩
  · refine Or.inr (Or.inl ⟨congrArg P.atRow row, trivial, ?_⟩)
    have even := P.even
    simp only [Panel.index, Panel.atCol, Panel.atRow]
    rcases dir with ⟨parity, step⟩ | ⟨parity, step⟩
    · left; constructor <;> omega
    right; constructor <;> omega
  exact impossible.elim

private theorem enters {c : Fin n} (top : ∀ u ∈ S, u.1.val = 0 → u.2 = c)
    (hi : i ∈ S) (hj : j ∈ S) (edge : (lattice m n).Adj i j) : j.1.val ≠ 0 := by
  intro zero
  rcases edge with ⟨_, down⟩ | ⟨row, _, dir⟩ | ⟨_, _, impossible⟩
  · omega
  · rw [top i hi (row ▸ zero), top j hj zero] at dir
    omega
  exact impossible

theorem lift {c : Fin n} (top : ∀ u ∈ S, u.1.val = 0 → u.2 = c)
    (start : i ∈ S) (path : Route (lattice m n) S i j) :
    Connect f (P.region M S) (M.root (P.index i)) (M.root (P.index j)) := by
  suffices j ∈ S ∧ Connect f (P.region M S) (M.root (P.index i)) (M.root (P.index j)) from
    this.2
  induction path with
  | refl =>
    exact ⟨start, Connect.refl f ⟨i, start, M.mem _, fun _ ↦ rfl⟩⟩
  | @tail u v _ step ih =>
    have below := enters top ih.1 step.2 step.1
    have sub : M.cell (P.index v) ⊆ P.region M S :=
      fun _ h ↦ ⟨v, step.2, h, fun e ↦ (below e).elim⟩
    exact ⟨step.2, ih.2.1, ih.2.2.trans (move_mono (M.step (mapped P step.1)) sub)⟩

theorem protect (path : Connect f (P.region M S) (M.root (P.index i)) (M.root (P.index j))) :
    Connect f (P.region M S ∩ P.room M) (M.root (P.index i)) (M.root (P.index j)) := by
  have sub : P.region M S ⊆ P.zone M := by
    rintro _ ⟨u, _, mem, first⟩
    exact ⟨u, Set.mem_univ _, mem, first⟩
  exact keep path fun z left right ↦ ⟨left.last, i, j, z, rfl, left.mono sub, right.mono sub⟩

end GroupOptimization.GeneralDeltaIP.Flow.PanelInterior
