import GeneralDeltaChallenges.TerraceMove

/-! # Combining the preserved rows and the preserved inside model -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

theorem moveAllOf (moveRows : MoveRows) (moveRoots : MoveRoots)
    (movePaths : MovePaths) : MoveAll := by
  intro E V M n G S p H U f o t R c Z lv m rim
  obtain ⟨route,rows⟩ := moveRows G H U f n c Z m lv.net.route lv.net.rows
  have deep : 3*n ≤ f o := lv.net.grid.deep _ _ lv.net.grid.apex
  have fix := m.high o (by omega)
  refine ⟨⟨fun _ he ↦ lv.net.edges he.1,?_,route,rows,
    moveRoots G H f o t R c Z m lv.net.grid,
    movePaths G H U f _ n c Z m lv.paths⟩,?_,lv.margin.roots,?_⟩
  · rintro ⟨x,hx,eq⟩
    have he := m.level x
    rw [eq] at he
    have ho := (m.high x (by omega)).symm.trans eq
    exact lv.net.ordinary (ho ▸ hx)
  · intro v hv
    rcases lv.margin.border hv with rfl | ⟨hu,zero⟩
    · exact .inl rfl
    · exact .inr ⟨⟨v,hu,rim v hv⟩,zero⟩
  · rintro e ⟨he,off⟩
    rcases lv.margin.outer e ⟨he,by simp⟩ with edge | ha | hb
    · exact .inl ⟨edge,off⟩
    · exact .inr (.inl ((congrArg c ha).trans fix))
    · exact .inr (.inr ((congrArg c hb).trans fix))

end GroupOptimization.GeneralDeltaIP.Terrace
