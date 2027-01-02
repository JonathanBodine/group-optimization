import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.TimesAlongLinkage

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

lemma statesCrossingLevel_aux_step (D : DenseContacts H q d b₀ r₀ n k η)
    (θ : Node V → ℝ) (hθ : LeastWeights D θ) (i : Fin n) (j : Fin (D.P i).length) :
    tPlus θ ((D.P i).vertex j.castSucc) +
      (weight D.R ((D.P i).edge j) ((D.P i).vertex j.castSucc) ((D.P i).vertex j.succ) : ℝ) ≤
        tMinus θ ((D.P i).vertex j.succ) :=
  (timesAlongLinkage D θ hθ).1 i (.step _ _ _) ⟨j,rfl,rfl,rfl⟩

lemma statesCrossingLevel_aux_order (D : DenseContacts H q d b₀ r₀ n k η)
    (θ : Node V → ℝ) (hθ : LeastWeights D θ) (i : Fin n)
    (l m : Fin ((D.P i).length + 1)) (hlm : l < m) :
    tPlus θ ((D.P i).vertex l) ≤ tMinus θ ((D.P i).vertex m) := by
  have step (j : Fin (D.P i).length) :
      tPlus θ ((D.P i).vertex j.castSucc) ≤ tMinus θ ((D.P i).vertex j.succ) :=
    le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
      (statesCrossingLevel_aux_step D θ hθ i j)
  have mono : Monotone fun j ↦ tMinus θ ((D.P i).vertex j) :=
    Fin.monotone_iff_le_succ.mpr fun j ↦
      ((timesAlongLinkage D θ hθ).2 i _ (Set.mem_range_self j.castSucc)).trans (step j)
  let j : Fin (D.P i).length := ⟨l.val, by omega⟩
  exact (step j).trans (mono (show j.succ ≤ m by exact hlm))

end
end GroupOptimization.DeltaModularIP.Words
end
