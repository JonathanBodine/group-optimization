import GeneralDeltaIP.PathBundleWitness.Results
import GeneralDeltaIP.PathBundleDecode.Results

/-! # Recognizing simultaneous positions by adding one new edge per base -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathBundle

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest TreePaths Polyhedra PathCube
open scoped Classical

theorem equivalence : Equivalence := by
  intro r n m d U Z c
  refine ⟨?_, witness U Z c⟩
  rintro ⟨T,P,tree,eq⟩
  obtain ⟨X,h⟩ := PathBundle.decode U Z c T P tree eq
  exact ⟨_,X,h⟩

end GroupOptimization.GeneralDeltaIP.PathBundle
