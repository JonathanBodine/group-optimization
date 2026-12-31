import GeneralDeltaChallenges.CylinderTest
import GeneralDeltaIP.CylinderGraph.Results
import GeneralDeltaIP.CylinderTransfer.Results
import GeneralDeltaIP.CylinderGrouped.Results
import GeneralDeltaIP.CylinderFold.Results
import GeneralDeltaIP.LinkedDisk.Results
import GeneralDeltaIP.LinkedSpoke.Results

/-! # Applying the two linked grid tests -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

theorem sample : Sample := by
  intro E _ d m k T small u
  obtain ⟨p,groups⟩ := groupGaps (m := 4*m+3) u
  refine ⟨p,groups,?_⟩
  have collapse := transfer T _ _ _ _ _ _ _ (contacts (m+1) ∘ p) k
    (grouped (m+1) u p groups) (fun _ ↦ ⟨rfl,rfl⟩) small
  have reduced := identify T _ _ _ p k collapse
  exact flatTest _ (transfer _ _ _ _ _ _ _ _ _ k (shellModel m).1 (shellModel m).2 reduced)

theorem disk : Disk := by
  intro k
  obtain ⟨e,m,large,ready⟩ := diskRepair k
  refine ⟨e,m,large,?_⟩
  intro E I V _ _ d T a b u inv free small links
  apply ready T inv free
  intro pick
  have size := Fintype.card_le_of_injective pick pick.injective
  simp only [Rim,Fintype.card_fin] at size
  obtain ⟨R,model,root⟩ := links (by omega)
  exact sample (m := m) T (transfer T a b _ _ _ _ u _ k model root small) pick

theorem spoked : Spoked := by
  intro k
  obtain ⟨e,ready⟩ := spokeRepair k
  refine ⟨e,?_⟩
  rintro E M I V _ _ _ T a b u inv free small ⟨n,R,j,inj,model,root⟩
  exact ready T j inj inv free (fanTest _ j inv
    (transfer T a b _ _ _ _ u _ k model root small))

end GroupOptimization.GeneralDeltaIP.Cylinder
