import GeneralDeltaIP.FringeEdit.Results
import GeneralDeltaIP.FringeMask.Results
import GeneralDeltaIP.FringeProtects.Results
import GeneralDeltaIP.FringeRelabel.Results

/-! # The full display needs at most one extra dimension -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Fringe

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PartialDevice PotentialTable TableRegion Subdivision Patchwork

variable {E I F V H : Type} {U Z : Space E} {A S B : Set E}
    {a z : E → V} {T : Relations.Rel F V} {q : F → H} {o : V}

theorem oneEdit : OneEdit := by
  intro E F V H _ _ _ _ a z T q o M L B N c faith even parts rim
  refine edit _ _ _ (Set.Subset.trans (Set.image_mono rim.subset) Set.subset_union_right) ?_
  intro x hx y hy ox oy
  obtain ⟨u,gu,sol,dif⟩ := ground T a z o even x hx
  obtain ⟨v,gv,sol',dif'⟩ := ground T a z o even y hy
  have zero (i) (hi : i ∈ B) := ox _ (Set.mem_image_of_mem Sum.inr hi)
  have zero' (i) (hi : i ∈ B) := oy _ (Set.mem_image_of_mem Sum.inr hi)
  have applyMask := mask a z T q o M L B N c faith parts rim
  by_cases h : u c = 0
  · exact Or.inl (applyMask x u gu h sol dif zero)
  by_cases k : v c = 0
  · exact Or.inr (Or.inl (applyMask y v gv k sol' dif' zero'))
  refine Or.inr (Or.inr (applyMask (x+y) (u+v) ?_ ?_ ?_ ?_ ?_))
  · simp only [Pi.add_apply,gu,gv,add_zero]
  · exact (by decide : ∀ x y : ZMod 2, x ≠ 0 → y ≠ 0 → x+y = 0) _ _ h k
  · have eq : Sum.elim (phys F E (x+y)) (u+v) =
        Sum.elim (phys F E x) u + Sum.elim (phys F E y) v := by
      ext (i | i) <;> simp
    rw [eq]
    exact (dual T).add_mem sol sol'
  · rw [map_add,dif,dif',map_add]
  intro i hi
  simp only [Pi.add_apply,zero i hi,zero' i hi,add_zero]

theorem protect : Protect := by
  intro E I F V H _ _ _ _ _ a z T q o M L B N c U e b faith even parts rim near A dis
  obtain ⟨Z,_,cost,eq,ok⟩ := oneEdit a z T q o M L B N c faith even parts rim
  apply relabel U Z e _ _ _ (b+1) ((distance_triangle _ _ _).trans (Nat.add_le_add near cost))
  rw [← eq]
  exact protects _ _ _ (Set.Subset.trans (Set.image_mono rim.subset) Set.subset_union_right)
    ok A dis

end GroupOptimization.GeneralDeltaIP.Fringe
