import GeneralDeltaChallenges.LabelledStable
import GeneralDeltaIP.StableBranch.Results

/-! # Extending a labelled solution of a branch

The selected vertices contribute the same label and weight to every
candidate in this branch. Subtracting their label gives the target for
the recursive call.
-/

namespace GroupOptimization.GeneralDeltaIP.Stable.Labelled

open Finset GroupSFM GroupConstrainedIP
open scoped Classical

theorem liftReply {n : ℕ} {G : Graph (Fin n)} {A : Finset (Fin n)}
    {L : Labelling.{0} n} {w : Fin n → ℤ} {a : Cut (Fin n)} {b : Reply (Fin n)}
    (inside : a.block ⊆ A) (part : a.chosen ⊆ a.block) (on : enabled G a)
    (opt : optimal G (rest G A a) (less L a.chosen) w b) :
    valid G A L (extend a.chosen b) ∧
      ∀ Y, accepts G A L Y → Y ∩ a.block = a.chosen → succeeds w (extend a.chosen b) Y := by
  have ext := (branchFacts inside part on.2).extend
  have restrict := (branchFacts inside part on.2).restrict
  have dec : (fun a b : Fin n ↦ Classical.propDecidable (a = b)) =
      (inferInstance : DecidableEq (Fin n)) := Subsingleton.elim _ _
  rw [dec] at ext restrict
  constructor
  · intro ok
    obtain ⟨sub,ind,tag⟩ := opt.1 ok
    obtain ⟨ha,hi,dis⟩ := ext b.chosen sub ind
    refine ⟨ha,hi,?_⟩
    change (∑ i ∈ b.chosen, L.γ i) = L.r - ∑ i ∈ a.chosen, L.γ i at tag
    change (∑ i ∈ a.chosen ∪ b.chosen, L.γ i) = L.r
    rw [sum_union dis, tag, add_comm, sub_add_cancel]
  intro Y hy eq
  obtain ⟨sub,ind⟩ := restrict Y hy.1 hy.2.1 eq
  have le : a.chosen ⊆ Y := eq ▸ inter_subset_left
  have tag : (∑ i ∈ Y \ a.chosen, L.γ i) = L.r - ∑ i ∈ a.chosen, L.γ i :=
    eq_sub_iff_add_eq.mpr ((sum_sdiff le).trans hy.2.2)
  obtain ⟨ok,best⟩ := opt.2 _ ⟨sub,ind,tag⟩
  have dis := (ext b.chosen (opt.1 ok).1 (opt.1 ok).2.1).2.2
  refine ⟨ok,?_⟩
  change (∑ i ∈ Y, w i) ≤ ∑ i ∈ a.chosen ∪ b.chosen, w i
  rw [sum_union dis, add_comm, ← sum_sdiff le]
  exact add_le_add_left best _

end GroupOptimization.GeneralDeltaIP.Stable.Labelled
