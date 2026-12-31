import GeneralDeltaChallenges.PathBundleCode
import GeneralDeltaIP.PathPositionCode.Results

/-! # Reading the old coordinates at the tails of the added edges -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

theorem anchorsCode : AnchorsCode := by
  intro Ω E r d T rows extra data
  have all := positionCode (T := T) data
  refine extra.vec fun _ l j ↦ ?_
  have t := (data.fst.pull l).get (i := fun i ↦ i.2.natAdd (r i.1)) ((rows.pull l).add j)
  have v := (all.pull l).get (i := fun i ↦ (T i.1).tail (i.2.natAdd (r i.1))) t
  refine (rows.pull l).vec fun _ m k ↦ ?_
  exact (v.pull m).get (i := fun i ↦ i.2.castAdd (d i.1.1)) k

end GroupOptimization.GeneralDeltaIP.PathBundle
