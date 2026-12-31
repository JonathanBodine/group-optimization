import GeneralDeltaChallenges.GridPrefix
import GeneralDeltaIP.GridFree.Results

/-! # Adjacent tight cuts at a critical label

After a pin the singleton has order zero, and the same holds after a
padded deletion by duality. Both placements of the label in a deficient
cut therefore stay deficient. Restoring the label can raise the order by
at most one, forcing equality with the terminal connectivity bound.
-/

namespace GroupOptimization.GeneralDeltaIP.Grid

open Relations Binary Block Mark

namespace TightStep

variable {E : Type} [Fintype E] {U V : Space E} {S T : Set E} {k : ℕ} {e : E}

theorem zero (U : Space E) (e : E) : cutOrder (center U {e}) {e} = 0 := by
  have pin := Outside.pin_rank U {e} {e}
  rw [Set.union_self] at pin
  have le : cutOrder (center U {e}) {e} ≤ rk (center U {e}) {e} :=
    cutOrder_le_finrank_project _ _
  omega

theorem paired (con : Connects U S T k) (out : e ∉ S ∪ T)
    (fail : ¬ Connects V S T k) (trivial : cutOrder V {e} = 0)
    (loss : ∀ A, cutOrder U A ≤ cutOrder V A + 1) : PairedCuts U S T k e := by
  unfold Connects at fail
  push Not at fail
  obtain ⟨A,sub,sep,low⟩ := fail
  have tight (B) (sb : S ⊆ B) (bt : Disjoint B T) (le : cutOrder V B ≤ cutOrder V A) :
      Tight U S T k B := by
    have upper := loss B
    exact ⟨sb,bt,le_antisymm (by omega) (con B sb bt)⟩
  let D := A \ {e}
  have sd : S ⊆ D := fun x hx ↦ ⟨sub hx,fun eq ↦ out (.inl ((show x = e from eq) ▸ hx))⟩
  have dt : Disjoint D T := sep.mono_left Set.sdiff_subset
  have le : cutOrder V D ≤ cutOrder V A := by
    simpa [D,trivial] using cutOrder_diff_le V A {e}
  refine ⟨D,fun h ↦ h.2 rfl,tight D sd dt le,
    tight (insert e D) (sd.trans (Set.subset_insert e D)) ?_ ?_⟩
  · apply Set.disjoint_left.mpr
    rintro _ (rfl|hit) ht
    · exact out (.inr ht)
    exact Set.disjoint_left.mp dt hit ht
  have union : insert e D = {e} ∪ D := by ext; simp
  rw [union]
  exact (cutOrder_union_le V {e} D).trans (by rwa [trivial,zero_add])

end TightStep

theorem tightStep : TightStep := by
  intro E _ U S T k e _ con out fail
  rcases fail with pin | del
  · exact TightStep.paired con out pin (TightStep.zero U e)
      (fun A ↦ by simpa using Padded.loss U {e} A)
  apply TightStep.paired con out del
  · rw [free,cutOrder_dual,TightStep.zero]
  intro A
  simpa [free] using Padded.loss (dual U) {e} A

end GroupOptimization.GeneralDeltaIP.Grid
