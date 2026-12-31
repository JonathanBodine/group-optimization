import GeneralDeltaIP.ClauseWeights.Rewards
import GeneralDeltaIP.WalkCode.Matrix

/-! # Reading the assignment and testing completeness

An original variable is true exactly when the vertex in the first
block is present. A missing true vertex must have every copy in its row.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Clause

open Finset GroupSFM.Machine
open scoped Classical

variable {Ω : Type} {E : Env Ω} {n : Ω → ℕ} {S : ∀ i, Finset (Point (Fin (n i)))}

private theorem present {u : ∀ i, Point (Fin (n i))}
    (bits : SP E (fun i ↦ (points (n i)).bits (S i)))
    (key : SP E (fun i ↦ (points (n i)).key (u i))) :
    SP E (fun i ↦ .bit (decide (u i ∈ S i))) := by
  refine (bits.get (i := fun i ↦ (points (n i)).e.symm (u i)) key).congr fun i ↦ ?_
  simp

theorem readCode (size : SP E (fun i ↦ .idx (n i)))
    (bits : SP E (fun i ↦ (points (n i)).bits (S i))) :
    SP E (fun i ↦ (Numbering.fin (n i)).bits (univ.filter (fun u ↦ read (S i) u = true))) := by
  simp_rw [bits_mask]
  refine size.mask fun _ l j ↦ ?_
  exact (present (u := fun i : Steps n ↦ .inl i.2) (bits.pull l) j).iff fun _ ↦ by simp [read]

private theorem rowComplete {u : ∀ i, Fin (n i)} (size : SP E (fun i ↦ .idx (n i)))
    (bits : SP E (fun i ↦ (points (n i)).bits (S i)))
    (index : SP E (fun i ↦ .idx (u i).val)) :
    SP E (fun i ↦ .bit (decide (∀ y, Sum.inl (u i) ∈ S i ∨ Sum.inr (u i,y) ∈ S i))) := by
  let R := fun i ↦ (Numbering.fin (n i)).node
  have count := WalkLP.statesCount size
  have left := present (u := fun i ↦ .inl (u i)) bits index
  refine (count.all (R := fun i t ↦ Sum.inl (u i) ∈ S i ∨ Sum.inr (u i,(R i).e t) ∈ S i)
    ?_).iff fun i ↦ ?_
  · intro F l j
    have k := WalkLP.atKey (E := F) (fun i ↦ R i.1) j
    refine (left.pull l).disj (present (E := F)
      (u := fun i ↦ .inr (u i.1,(R i.1).e i.2)) (bits.pull l) ?_)
    exact (size.pull l).add ((count.pull l).packIndex (index.pull l) k)
  exact ⟨fun h y ↦ by simpa using h ((R i).e.symm y), fun h t ↦ h ((R i).e t)⟩

theorem completeCode (size : SP E (fun i ↦ .idx (n i)))
    (bits : SP E (fun i ↦ (points (n i)).bits (S i))) :
    SP E (fun i ↦ .bit (decide (Complete (S i)))) := by
  refine (size.all (R := fun i u ↦ ∀ y, Sum.inl u ∈ S i ∨ Sum.inr (u,y) ∈ S i)
    ?_).congr fun i ↦ ?_
  · exact fun _ l j ↦ rowComplete (size.pull l) (bits.pull l) j
  exact congrArg Value.bit (congrArg (@decide (Complete (S i))) (Subsingleton.elim _ _))

end GroupOptimization.GeneralDeltaIP.Stable.Clause
