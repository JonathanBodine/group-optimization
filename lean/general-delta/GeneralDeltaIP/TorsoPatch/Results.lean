import GeneralDeltaChallenges.TorsoPatch
import GeneralDeltaIP.TorsoChosen.Results
import GeneralDeltaIP.TorsoAgree.Results
import GeneralDeltaIP.FlapsScene.Results

/-! # Enumerating node pairs and compressing the chosen components -/

namespace GroupOptimization.GeneralDeltaIP.Torso

open Scenery
open scoped Classical

theorem enumerate : Enumerate := by
  intro V C _ _ N
  let f := Fintype.equivFin V
  let M := {t : C × V × V // t.2.1 ∈ N t.1 ∧ t.2.2 ∈ N t.1 ∧ f t.2.1 < f t.2.2}
  let s (i : M) := i.val.1
  let l (i : M) := i.val.2.1
  let r (i : M) := i.val.2.2
  have lt (i) : f (l i) < f (r i) := i.property.2.2
  refine ⟨M,inferInstance,s,l,r,?_,?_,?_⟩
  · exact fun i ↦ ⟨i.property.1,i.property.2.1,fun eq ↦ (lt i).ne (congrArg f eq)⟩
  · intro c x hx y hy ne
    rcases lt_or_gt_of_ne (f.injective.ne ne) with h | h
    · exact ⟨⟨(c,x,y),hx,hy,h⟩,rfl,rfl⟩
    exact ⟨⟨(c,y,x),hy,hx,h⟩,rfl,Set.pair_comm _ _⟩
  intro i j same eq
  have first (k : M) (x : V) (hx : x ∈ ({l k,r k} : Set V)) : f (l k) ≤ f x ∧ f x ≤ f (r k) := by
    rcases hx with rfl | rfl
    · exact ⟨le_rfl,(lt k).le⟩
    exact ⟨(lt k).le,le_rfl⟩
  have ll := first j (l i) (by rw [← eq]; simp)
  have lr := first j (r i) (by rw [← eq]; simp)
  have rl := first i (l j) (by rw [eq]; simp)
  have rr := first i (r j) (by rw [eq]; simp)
  exact Subtype.ext (Prod.ext same (Prod.ext (f.injective (le_antisymm rl.1 ll.1))
    (f.injective (le_antisymm lr.2 rr.2))))

theorem patch : Patch := by
  intro E V _ _ _ G H A Z U sub inside uz small clean
  let S := chosen G.a G.b H A Z U
  obtain ⟨D,nodes,placed,joined⟩ := install G H A Z U sub inside small clean
  obtain ⟨M,inst,s,l,r,comp⟩ := enumerate (boundary G.a G.b H A Z U)
  have complete : Flaps.Complete D.nodes s l r := by rwa [nodes]
  obtain ⟨F,replaced,compression⟩ :=
    Flaps.compress G S D Subtype.val s l r placed joined complete
  exact ⟨Flaps.Out S M,inferInstance,F,compression,replaced.rim,
    agree G H A Z U sub inside uz clean s l r F comp replaced⟩

end GroupOptimization.GeneralDeltaIP.Torso
