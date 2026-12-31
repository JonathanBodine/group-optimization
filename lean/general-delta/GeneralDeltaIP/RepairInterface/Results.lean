import GeneralDeltaChallenges.RepairInterface
import GeneralDeltaIP.RepairJoin.Results
import GeneralDeltaIP.RepairDual.Results
import GeneralDeltaIP.RepairProduct.Results
import GeneralDeltaIP.RepairEdge.Results
import GeneralDeltaIP.RepairUniform.Results

/-! # Passing exterior error bounds through a fixed interface -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PairRepair

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block

variable {I J E M : Type} {U V W L : Space I} {A B D K O S : Set I}
    {x y z : Bits I} {m n k r s t : ℕ} {T R Q : Relations.Rel E M}

theorem coeffTest : CoeffTest := coeffTest_of_product generatedDual

theorem edgePairs : EdgePairs := edgePairs_of_test coeffTest

theorem vertexJoin : VertexJoin := by
  intro E M I _ _ _ a b p S R k right near
  let T := edgeSide a b p S
  have left := (edgeSide_spec a b p S).1
  have even := edgePairs a b p S
  have fixed : repair (coeff T S) 0 := ⟨_,even.1,even.2,(distance_self _).le⟩
  rw [dualMatch T R S left right]
  simpa only [zero_add] using matchNear _ _ S 0 k (coeffBasics T S).1
    (coeffBasics R Sᶜ).1 fixed near

theorem domain_gaps (T : Relations.Rel E M) (d : Bits M →ₗ[ZMod 2] Bits J) :
    domain (gaps T d) = domain T := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨y,hy,rfl⟩
  rintro ⟨y,hy,rfl⟩
  exact ⟨_,⟨y,hy,rfl⟩,rfl⟩

theorem gapJoin : GapJoin := by
  intro E M J _ _ _ T R S d k left right inv kernel even gen near
  have eq : matching (gaps T d) (gaps R d) = matching T R :=
    gapMatch T R (boundaryMap E d) d (fun _ ↦ rfl) (fun _ ↦ rfl) kernel inv
  rw [← eq]
  have fixed : repair (gaps T d) 0 := ⟨_,even,gen,(distance_self _).le⟩
  simpa only [zero_add] using matchNear (gaps T d) (gaps R d) S 0 k
    (by rwa [domain_gaps]) (by rwa [domain_gaps]) fixed near

theorem vertexTable : VertexTable := by
  intro E M I _ _ _ a b p S R k right inv free cost
  obtain ⟨_,parity,faithful⟩ := coeffBasics R Sᶜ
  exact vertexJoin a b p S R _ right (tableRepair _ _ (faithful free) (parity inv) cost)

end GroupOptimization.GeneralDeltaIP.PairRepair
