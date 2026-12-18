module

import all GroupOptimization.WallSweep.Paths
public import GroupOptimization.WallSweep.Choice
public import GroupOptimization.WallSweep.Parameters
import all GroupOptimization.WallContacts.Sample
import all GroupOptimization.EP.MinimalLinkageWall
import all GroupOptimization.Digraph.OrderedTraversalFence

/-!
# Paper II, Lemma C.2, by a single scan of minimum contacts

Apply the same residual order as in WallVisits.Residual. Distinct
columns have distinct minimum marks on each row, even for repeated
contacts. Avoiding exceptional vertices gives stability on whole
columns. The selected orientation now yields the original Supply
certificate, with all spare paths retained whole.
-/

namespace GroupOptimization.WallBridge.Sweep

open DirectedPaths OrderedReturns FenceTraversals LinkageWall Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {D : Digraph V}
    {r n u v s : ℕ}

/-- Either the rows or the columns supply the u lines. Only the v
traversals can be shortened, and the s other paths avoid the inclusive
hulls of the lines. This permits s = 0. See `growth` for the elementary
primitive recursive thresholds z and K. -/
public theorem ordered_intersections (hu : 1 ≤ u) (hv : 1 ≤ v)
    (R : Linkage D r) (F : Linkage D n) (h : RelMinimal R F.arcGraph)
    (P : Linkage D (z (u,v,s))) (Q : Linkage D (K (u,v,s)*r))
    (hp : Contacts.Pieces P R) (hq : Contacts.Pieces Q F) (met : Contacts.Crosses P Q) :
    Contacts.Supply P Q u v s ∨ Contacts.Supply Q P u v s := by
  classical
  obtain ⟨β,ho⟩ := residualOrdering D _ R F.arcGraph (arcs_le _) h
  choose x row col least using Contacts.minimum met (residualTime β)
  let A : Marks P Q (residualTime β) := ⟨x,row,col,least⟩
  have mono := Contacts.row_mono ho hp
  obtain ⟨e,he⟩ := hp
  obtain ⟨w,hw⟩ := hq
  have hr := (e ⟨0,(positive hu hv).1⟩).pos
  have inj (i) : Function.Injective (A.times i) := by
    intro j k eq
    have onRow l := (he i).sublist.subset (row i l)
    have onCol l := (hw l).sublist.subset (col i l)
    exact w.injective (same_column ho (onRow j) (onCol j) (onRow k) (onCol k) eq)
  let bad t := univ.filter fun j ↦ ¬ (Q.paths j).toDirWalk.Avoids (residualCut β t)
  have hs (t) : (bad t).card ≤ r := (bad_paths Q _).trans (ho.2.2 t).1
  have good (t) (j) (hj : j ∉ bad t) :
      Stable (Q.paths j) (fun y ↦ residualTime β y ≤ t) := by
    apply stable_of_avoids ho _ (fun arc ↦ ⟨w j,Contacts.belongs (hw j) arc⟩)
    exact of_not_not fun hn ↦ hj (mem_filter.mpr ⟨mem_univ j,hn⟩)
  rcases selection A.times inj bad hs hu (h := v+s) (by omega) le_rfl le_rfl
      (enough (u,v,s) hr) with ⟨S,safe⟩|⟨S,safe⟩
  · exact .inl (on_rows A S hu mono (fun i ↦ good _ _ (safe i).1)
      (fun i ↦ good _ _ (safe i).2))
  exact .inr (on_columns A S hu mono (fun i j ↦ good _ _ (safe i j)))

end GroupOptimization.WallBridge.Sweep
