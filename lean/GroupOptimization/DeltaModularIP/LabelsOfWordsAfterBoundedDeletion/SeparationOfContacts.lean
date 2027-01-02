import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.StatesCrossingLevelHelpers

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

variable {Ψ : Subgraph H}

variable {q d b₀ r₀ : ℕ} {η : ℝ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

open private LinkedFence.join LinkedFence.join_start LinkedFence.join_finish from GroupOptimization.EP.WellLinkedFence
open Shared

/-- (T4) (Separation of contacts). Under the assumptions of Lemma K.5 with least
residual weights θ, two contacts in path order with distinct references have
a time gap of at least one. -/
theorem separationOfContacts (D : DenseContacts H q d b₀ r₀ n k η) (θ : Node V → ℝ)
    (hθ : LeastWeights D θ) (i : Fin n) (j j' : Fin k) (hne : j ≠ j')
    (l m : Fin ((D.P i).length + 1)) (hlm : l < m)
    (hx : ((D.P i).vertex l).1 ∈ (D.R j).vertices)
    (hy : ((D.P i).vertex m).1 ∈ (D.R j').vertices) :
    tPlus θ ((D.P i).vertex l) + 1 ≤ tMinus θ ((D.P i).vertex m) := by
  let L := Finset.univ.filter fun r ↦ r ≤ m ∧ ((D.P i).vertex r).1 ∈ (D.R j).vertices
  have hl : l ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlm.le, hx⟩
  let r := L.max' ⟨l,hl⟩
  have hr := (Finset.mem_filter.mp (L.max'_mem ⟨l,hl⟩)).2
  have lr : l ≤ r := Finset.le_max' _ _ hl
  have rm : r < m := lt_of_le_of_ne hr.1 (fun e ↦
    Set.disjoint_left.mp (D.references.2.1 hne) (e ▸ (show ((D.P i).vertex r).1 ∈
      (D.R j).vertices from hr.2)) hy)
  let t : Fin (D.P i).length := ⟨r.val, by omega⟩
  have ts : t.succ ≤ m := by exact rm
  have rt : r < t.succ := by exact Nat.lt_succ_self r.val
  have no : ((D.P i).vertex t.succ).1 ∉ (D.R j).vertices := by
    intro h
    exact rt.not_ge (Finset.le_max' L _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ts,h⟩))
  have off : ¬ OnTraversal D.R ((D.P i).edge t) ((D.P i).vertex t.castSucc)
      ((D.P i).vertex t.succ) := by
    rintro ⟨a,ha⟩
    have both : ((D.P i).vertex r).1 ∈ (D.R a).vertices ∧
        ((D.P i).vertex t.succ).1 ∈ (D.R a).vertices := by
      rcases ha with ⟨u,_,hu,hv⟩ | ⟨u,_,hu,hv⟩
      · exact ⟨⟨_, Set.mem_range_self _, congrArg Prod.fst hu⟩,
          ⟨_, Set.mem_range_self _, congrArg Prod.fst hv⟩⟩
      · exact ⟨⟨_, Set.mem_range_self _, (congrArg Prod.fst hv).trans rfl⟩,
          ⟨_, Set.mem_range_self _, (congrArg Prod.fst hu).trans rfl⟩⟩
    by_cases h : j = a
    · exact no (h.symm ▸ both.2)
    exact Set.disjoint_left.mp (D.references.2.1 h) hr.2 both.1
  have jump := statesCrossingLevel_aux_step D θ hθ i t
  rw [weight, ite_eq_right off, Nat.cast_one] at jump
  have left : tPlus θ ((D.P i).vertex l) ≤ tPlus θ ((D.P i).vertex r) := by
    rcases lr.eq_or_lt with h | h
    · rw [h]
    exact (statesCrossingLevel_aux_order D θ hθ i _ _ h).trans
      ((timesAlongLinkage D θ hθ).2 i _ (Set.mem_range_self r))
  have right : tMinus θ ((D.P i).vertex t.succ) ≤ tMinus θ ((D.P i).vertex m) := by
    rcases ts.eq_or_lt with h | h
    · rw [h]
    exact ((timesAlongLinkage D θ hθ).2 i _ (Set.mem_range_self t.succ)).trans
      (statesCrossingLevel_aux_order D θ hθ i _ _ h)
  exact (add_le_add_left left _).trans (jump.trans right)

end
end GroupOptimization.DeltaModularIP.Words
end
