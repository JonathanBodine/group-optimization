import GeneralDeltaIP.RobustMarks.Dense
import GeneralDeltaIP.NegativeTrail.Results
import GeneralDeltaIP.MarkIntervals.Results

/-! # A marked path from the centers that survive all small deletions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix Module Cap
open scoped Classical

open Packing BrambleWall DirectedPaths

variable {I V : Type} {f : I → Dart V}
    {R H X : Finset V} {S T : Finset (State V)} {x y : State V} {k t : ℕ}
variable {L : List (State V)} {B : Finset (Finset (State V))}

theorem denseTrail : DenseTrail := dense_of_negative negativeTrail

theorem robustMarks : RobustMarks := by
  intro V I _ f R p d _ pack family
  let B := univ.filter fun S ↦ ∃ H ⊆ R, Center f H S
  have centers (S) : S ∈ B ↔ ∃ H ⊆ R, Center f H S := by simp [B]
  have cluster : Cluster f R B := by
    constructor
    · intro S mem
      obtain ⟨_,_,c⟩ := (centers S).mp mem
      exact c.strong
    · intro S mem
      obtain ⟨_,le,c⟩ := (centers S).mp mem
      exact c.sub.trans le
    intro S mem
    obtain ⟨_,_,c⟩ := (centers S).mp mem
    exact c.stable
  have eludes : Eludes B ((p+1)*(2*d*(d+1))) := by
    intro X small
    obtain ⟨S,c⟩ := family X small
    exact ⟨S,(centers S).mpr ⟨_,sdiff_subset,c⟩,disjoint_left.mpr fun _ h ↦
      (mem_sdiff.mp (c.sub h)).2⟩
  obtain ⟨L,trail,rich⟩ := denseTrail f R B p _ cluster (pack.mono (subset_univ _)) eludes
  exact markIntervals f R B L d (fun S ↦ (centers S).mp) trail rich

end GroupOptimization.GeneralDeltaIP.Flow
