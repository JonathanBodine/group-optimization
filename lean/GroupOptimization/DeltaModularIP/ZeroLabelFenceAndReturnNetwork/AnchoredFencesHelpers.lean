import GroupOptimization.DeltaModularIP.ZeroLabelFenceAndReturnNetwork.ZeroLabelFenceFromRootedWallHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

theorem anchoredFences_aux_fst (h : Reaches H Y x y) : x.1 ∉ Y := by
  obtain ⟨M,rfl,rfl,h⟩ := h
  exact h _ List.mem_cons_self

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

theorem anchoredFences_aux_away {O : Fence.Box} {S : Set (Cell r w)}
    (h : zeroLabelFenceFromRootedWall_aux_safe F Y S) (off : Disjoint S (O.cells r w)) :
    zeroLabelFenceFromRootedWall_aux_safe F (Y ∪ forbidden F O) S := by
  intro x hx del
  obtain ⟨_,a,ha,mem,hit⟩ := zeroLabelFenceFromRootedWall_aux_forbidden (del.resolve_left (h _ hx))
  obtain ⟨b,hb,hs,ht,hv⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F hx
  rw [marking_aux_partition ha hb mem hv] at hit
  exact hit.elim (Set.disjoint_left.mp off hs) (Set.disjoint_left.mp off ht)

theorem anchoredFences_aux_row (F : Alternating Ξ r w) (X : Finset V)
    (l : ℕ) (fit : l + 2*(X.card+1) ≤ r) (j k : Fin w) :
    ∃ i : Fin r, l ≤ i.val ∧ i.val < l + 2*(X.card+1) ∧
      zeroLabelFenceFromRootedWall_aux_safe F X {u | u.1 = i} ∧ (if i.val%2 = 0 then j ≤ k else k ≤ j) := by
  let b := if j ≤ k then l%2 else 1-l%2
  have hb : b ≤ 1 := by unfold b; split <;> omega
  let idx (t : Fin (X.card+1)) : Fin r := ⟨l + 2*t.val+b,by omega⟩
  obtain ⟨t,free⟩ := zeroLabelFenceFromRootedWall_aux_spare X (Nat.lt_succ_self _) (fun t ↦ {u | u.1 = idx t})
    (fun i m ne ↦ Set.disjoint_left.mpr fun _ h g ↦ ne (Fin.ext (by
      have := congrArg Fin.val (Eq.trans (Eq.symm h) g : idx i = idx m)
      simp only [idx] at this
      omega))) F
  refine ⟨idx t,by simp only [idx]; omega,by simp only [idx]; omega,free,?_⟩
  simp only [idx,b]
  split_ifs <;> omega

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

theorem anchoredFences_aux_sides (x y : State V) (e : x.1 = y.1) :
    x = y ∨ x = mate y := by
  by_cases h : x.2 = y.2
  · exact .inl (Prod.ext e h)
  right
  refine Prod.ext e ?_
  change x.2 = -y.2
  rcases Int.units_eq_one_or x.2 with i|i <;>
    rcases Int.units_eq_one_or y.2 with j|j <;> simp_all

theorem anchoredFences_aux_narrow {S T : Set (Cell r w)}
    (h : zeroLabelFenceFromRootedWall_aux_safe F Y T) (sub : S ⊆ T) : zeroLabelFenceFromRootedWall_aux_safe F Y S := by
  rintro x (⟨u,hu,m⟩|⟨d,s,t,m⟩)
  · exact h _ (.inl ⟨u,sub hu,m⟩)
  · exact h _ (.inr ⟨d,sub s,sub t,m⟩)

end

section

omit [Fintype V] [Fintype E]

open Finset

variable {H : SignedGraph V E} {Ξ : OneState H} {r w Q : ℕ} {p : Parameters G}
  {Y : Set V} {x y z : State V} {F : Alternating Ξ r w} {Ω : Finset V → Set (State V)}

theorem anchoredFences_aux_hits {I : Type} [Fintype I] (F : Alternating Ξ r w)
    (X : Finset V) (S : I → Set (Cell r w))
    (disj : Pairwise fun i j ↦ Disjoint (S i) (S j)) :
    #{i | ¬ zeroLabelFenceFromRootedWall_aux_safe F X (S i)} ≤ X.card := by
  let D := univ.filter fun i ↦ ¬ zeroLabelFenceFromRootedWall_aux_safe F X (S i)
  have hit (i : D) : ∃ x ∈ F.states (S i.val), x.1 ∈ X := by
    by_contra! h
    exact (mem_filter.mp i.property).2 h
  choose x hx hx' using hit
  have inj : Function.Injective (fun i ↦ (⟨(x i).1,hx' i⟩ : X)) := by
    intro i j eq
    obtain ⟨a,ha,s,_,u⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F (hx i)
    obtain ⟨b,hb,t,_,v⟩ := zeroLabelFenceFromRootedWall_aux_stateAtom F (hx j)
    have e : (x i).1 = (x j).1 := congrArg Subtype.val eq
    rw [← e] at v
    rw [marking_aux_partition ha hb u v] at s
    exact Subtype.ext (Classical.byContradiction fun ne ↦ Set.disjoint_left.mp (disj ne) s t)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ inj

end
end GroupOptimization.DeltaModularIP
end
