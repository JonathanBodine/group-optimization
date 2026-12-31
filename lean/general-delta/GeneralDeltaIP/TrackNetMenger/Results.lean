import GeneralDeltaChallenges.TrackNetCut
import GroupOptimization.Digraph.Menger

namespace GroupOptimization.GeneralDeltaIP.TrackNet

open DirectedPaths Finset
open scoped Classical

private theorem travel {V : Type} {G : V → V → Prop} {D : Set V} {l : List V}
    (ne : l ≠ []) (steps : l.IsChain G) (sub : ∀ x ∈ l, x ∈ D) :
    Relation.ReflTransGen (link G D) (l.head ne) (l.getLast ne) := by
  induction l with
  | nil => exact (ne rfl).elim
  | cons x l ih =>
    cases l with
    | nil => exact .refl
    | cons y l =>
      obtain ⟨edge, rest⟩ := List.isChain_cons_cons.mp steps
      have tail (v) (hv : v ∈ y :: l) := sub v (List.mem_cons_of_mem _ hv)
      have first : link G D x y :=
        ⟨sub x List.mem_cons_self, tail y List.mem_cons_self, edge⟩
      exact .head first (ih (by simp) rest tail)

theorem menger : Menger := by
  intro V _ G X Y b cap
  let N : Digraph V := ⟨G⟩
  rcases linkage_or_barrier N X.toFinset Y.toFinset (b+1) with
    ⟨L, start, stop⟩ | ⟨P, C, start, stop, sub, step, small⟩
  · let D (i : Fin (b+1)) := {x | x ∈ (L.paths i).verts}
    exfalso
    apply (Nat.not_succ_le_self b)
    apply cap D
    refine ⟨fun i j ne ↦ Set.disjoint_left.mpr fun _ hi hj ↦ L.disjoint ne hi hj, ?_⟩
    intro i
    have first : (L.paths i).start ∈ X :=
      Set.mem_toFinset.mp (start (mem_image_of_mem _ (mem_univ i)))
    have last : (L.paths i).finish ∈ Y :=
      Set.mem_toFinset.mp (stop (mem_image_of_mem _ (mem_univ i)))
    exact ⟨_, first, _, last, List.head_mem _, List.getLast_mem _,
      travel _ (L.paths i).chain (fun _ h ↦ h)⟩
  refine ⟨C, (P : Set V)ᶜ, ⟨?_, fun x hx ↦ start (Set.mem_toFinset.mpr hx),
    fun y hy py ↦ disjoint_left.mp stop py (Set.mem_toFinset.mpr hy), ?_⟩, ?_⟩
  · apply Set.eq_univ_of_forall
    intro x
    exact (em (x ∈ P)).imp (fun h ↦ sub h) id
  · intro u v hu hv edge
    exact hv (step u (by_contra hu) v edge)
  · have eq : (C : Set V) ∩ (P : Set V)ᶜ = (↑(C \ P) : Set V) := by
      ext x
      exact mem_sdiff.symm
    rw [eq, Set.ncard_coe_finset]
    exact Nat.le_of_lt_succ small

end GroupOptimization.GeneralDeltaIP.TrackNet
