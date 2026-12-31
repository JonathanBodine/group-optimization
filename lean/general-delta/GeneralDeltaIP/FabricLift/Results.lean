import GeneralDeltaChallenges.FabricPins
import GeneralDeltaIP.FabricLocal.Results
import GeneralDeltaIP.Replication.Read

/-! # Extending one kernel word across the tree -/

namespace GroupOptimization.GeneralDeltaIP.Fabric

open Finset Function
open GroupConstrainedIP Assembly
open PortChart (Bin)
open scoped Classical

variable {n b k : ℕ} {S : SignedTree n b k}

private theorem transfer {e d : ℕ} (s : Slot e) (t : Slot d)
    (size : Signed.arity s = Signed.arity t) (dist : t.distinct) (y : Fin e → Bin) :
    ∃ z : Fin d → Bin, marker z t = marker y s := by
  cases s <;> cases t <;> simp [Signed.arity] at size
  · exact ⟨0,rfl⟩
  · rename_i i _
    exact ⟨fun _ ↦ y i,rfl⟩
  rename_i f g
  change Injective g at dist
  exact ⟨Function.extend g (y ∘ f) 0,funext (dist.extend_apply (y ∘ f) 0)⟩

private theorem splice {J : Finset (Fin k)} {j : Fin k} (fresh : j ∉ J)
    {x y : Words S} (hx : x ∈ lanes S true J) (hy : y ∈ lanes S true J)
    (eq : endWord S (S.tree.parent j) j x = endWord S (S.tree.child j) j y) :
    ∃ z ∈ lanes S true (insert j J), ∀ v,
      atNode S v z = atNode S v (if v ∈ S.tree.branch j then y else x) := by
  let z : Words S := fun s ↦ if s.1 ∈ S.tree.branch j then y s else x s
  have node (v : Fin b) :
      atNode S v z = atNode S v (if v ∈ S.tree.branch j then y else x) := by
    funext i
    by_cases h : v ∈ S.tree.branch j <;> simp [atNode,z,h]
  rw [mem_lanes] at hx hy
  refine ⟨z,mem_lanes.mpr ⟨?_,?_⟩,node⟩
  · intro v
    rw [node]
    split
    · exact hy.1 v
    exact hx.1 v
  intro l hl
  simp only [endWord,LinearMap.comp_apply,node]
  rcases mem_insert.mp hl with rfl|hl
  · rw [ite_eq_right (S.tree.outside _),ite_eq_left (S.tree.inside _)]
    exact eq
  have ne : j ≠ l := fun e ↦ fresh (e.symm ▸ hl)
  simp only [S.tree.cut j l ne]
  split
  · exact hy.2 l hl
  exact hx.2 l hl

private theorem partialLift (tree : GroupConstrainedIP.BinaryTree S) (J : Finset (Fin k)) :
    ∀ u, ∀ y ∈ bag S true u, ∃ x ∈ lanes S true J, atNode S u x = y := by
  induction J using Finset.induction_on with
  | empty =>
    intro u y hy
    let x : Words S := fun s ↦ if h : s.1 = u then y (h ▸ s.2) else 0
    have here : atNode S u x = y := by funext i; simp [atNode,x]
    refine ⟨x,mem_lanes.mpr ⟨?_,by simp⟩,here⟩
    intro v
    by_cases e : v = u
    · subst v
      rwa [here]
    have zero : atNode S v x = 0 := by funext i; simp [atNode,x,e]
    rw [zero]
    exact Submodule.zero_mem _
  | @insert j J fresh ih =>
    intro u y hy
    obtain ⟨x,hx,here⟩ := ih u y hy
    -- Extend a second word anchored at the opposite endpoint of the new edge.
    have matchAt (v w : Fin b) (size : Signed.arity (S.slot v j) = Signed.arity (S.slot w j)) :
        ∃ z ∈ lanes S true J, endWord S w j z = endWord S v j x := by
      obtain ⟨a,ha⟩ := transfer _ _ size (tree.distinct w j) (atNode S v x)
      obtain ⟨c,hc,eq⟩ := tree.surjective w j a
      obtain ⟨z,hz,atw⟩ := ih w c ((cycles_spec _ _).mpr hc)
      refine ⟨z,hz,?_⟩
      rw [endWord,LinearMap.comp_apply,atw]
      exact eq.trans ha
    by_cases side : u ∈ S.tree.branch j
    · obtain ⟨z,hz,eq⟩ := matchAt _ _ (tree.paired j).symm
      obtain ⟨w,hw,nodes⟩ := splice fresh hz hx eq
      exact ⟨w,hw,by rw [nodes,ite_eq_left side,here]⟩
    obtain ⟨z,hz,eq⟩ := matchAt _ _ (tree.paired j)
    obtain ⟨w,hw,nodes⟩ := splice fresh hx hz eq.symm
    exact ⟨w,hw,by rw [nodes,ite_eq_right side,here]⟩

theorem liftCycle : LiftCycle := by
  intro n b k S tree
  exact partialLift tree univ

end GroupOptimization.GeneralDeltaIP.Fabric
