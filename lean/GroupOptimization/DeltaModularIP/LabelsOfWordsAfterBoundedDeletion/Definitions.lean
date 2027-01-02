import GroupOptimization.DeltaModularIP.LabelsOfWordsAfterBoundedDeletion.SplitNetwork
import GroupOptimization.DeltaModularIP.Defs
import GroupOptimization.DeltaModularIP.Shared.WalkIndices
import GroupOptimization.Digraph.OrderedTraversalFence
import GroupOptimization.EP.OuterThirdsFence

/-!
# Appendix K. Labels of words after bounded deletion

The states of the double cover retain their signs. An arc also remembers its edge of H,
so a walk chooses a particular arc even when several have the same ends. We record a
strong component by its states, with all arcs of the ambient graph between them.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP.Words

open SignedGraph
open scoped Classical

variable {V E U G : Type} {H : SignedGraph V E} {a b n k : ℕ}

/-! ## Statements -/

section

variable [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

variable {A : Finset V} {Ω : Finset V → Set (State V)} {M : Path (cover H)}

omit [Fintype V] in
lemma signsAlongTheDoubleCover_aux_mate (x : State V) :
    mate (mate x) = x := by simp [mate]

omit [Fintype V] [Fintype E] in
lemma signsAlongTheDoubleCover_aux_join {x y : State V} {e : E}
    (he : H.CoverArc e x y) : H.Joins e x.1 y.1 ∧ H.σ e = x.2 * y.2 := by
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Joins, mate, σ, mul_comm]

lemma signsAlongTheDoubleCover_aux_next {m : ℕ} (i : Fin m) :
    SignedGraph.next i = finRotate m i := by
  cases m with
  | zero => exact i.elim0
  | succ m =>
    apply Fin.ext
    rw [coe_finRotate]
    split
    · subst i
      simp [SignedGraph.next]
    · rename_i h
      exact Nat.mod_eq_of_lt (Nat.succ_lt_succ (Fin.val_lt_last h))

omit [Fintype V] in
lemma signsAlongTheDoubleCover_aux_distinct (x : State V) : x ≠ mate x := by
  intro h
  have he := congrArg Prod.snd h
  change x.2 = -x.2 at he
  rcases Int.units_eq_one_or x.2 with e | e <;> rw [e] at he <;> norm_num at he

end
end GroupOptimization.DeltaModularIP.Words
end
