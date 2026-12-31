import GeneralDeltaIP.WalkCode.Arc

/-! # Root and arc rows at a fixed pair of endpoints -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Stable.WalkLP

open Finset
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP TrimodularIP.Margin

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ}
    {G : ∀ i, Graph (Fin (n i))} {A : ∀ i, Finset (Fin (n i))}
    {w : ∀ i, Fin (n i) → ℤ}
variable {z : ∀ i, Fin (n i)} {u v : ∀ i, Node (Fin (n i))}

theorem differences
    (h : SP E (fun i ↦ .idx (n i)))
    (hz : SP E (fun i ↦ .idx (z i).val))
    (p : SP E (fun i ↦ (states (n i)).key (u i)))
    (q : SP E (fun i ↦ (states (n i)).key (v i))) :
    SP E (fun i ↦ (places (n i)).table fun y ↦
      .rat ((unit (z i,u i) y - unit (z i,v i) y : ℤ) : ℚ)) := by
  have a := (statesCount h).packIndex hz p
  have b := (statesCount h).packIndex hz q
  refine (placesCount h).vec fun _ l j ↦ ?_
  let L := fun i : Steps (fun k ↦ (places (n k)).n) ↦ places (n i.1)
  let y := fun i ↦ (L i).e i.2
  have code : SP _ (fun i ↦ (L i).key (y i)) := j.congr (fun i ↦ by simp only [Numbering.key, y, Equiv.symm_apply_apply])
  have left := unitCode L (x := fun i ↦ (z i.1,u i.1)) (a.pull l) code
  have right := unitCode L (x := fun i ↦ (z i.1,v i.1)) (b.pull l) code
  exact (left.subQ right).congr fun _ ↦ by rw [← Int.cast_sub]

theorem rootCode
    (h : SP E (fun i ↦ .idx (n i)))
    (hz : SP E (fun i ↦ .idx (z i).val)) :
    SP E (fun i ↦ (columns (n i)).table fun j ↦ .rat (entries (G i) (A i) (.inl (z i)) j)) := by
  refine NumberLP.sumTable (fun i ↦ vertices (n i)) (fun i ↦ places (n i))
    (fun i j ↦ .rat (entries (G i) (A i) (.inl (z i)) j)) ?_ ?_
  · exact h.vec fun D _ _ ↦ (Run.zeroQ D).congr fun _ ↦ by simp [entries]
  exact differences h hz (nodeKey hz true) (nodeKey hz false)

end GroupOptimization.GeneralDeltaIP.Stable.WalkLP
