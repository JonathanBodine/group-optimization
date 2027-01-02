import GroupOptimization.DeltaModularIP.Shared.Transfer.Switch
import GroupOptimization.DeltaModularIP.UniqueMinorPartitions.Definitions

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Function Matrix Module
open scoped Classical
open UniqueMinor

/-- The local tests used in D.39 also give the singleton test with the roles
of rows and columns interchanged, needed when propagating a match in D.41. -/
theorem switchesOnInducedPaths_aux_local {R C S T : Type} [Fintype S] [Fintype T]
    (P : Data R C S T) (hP : Admissible P) : Shared.Alignment.Local (asTimed P) :=
  Shared.Alignment.localTests Shared.Alignment.contactBound
    Shared.Alignment.singleTest (asTimed P) (admissibleTimed P hP)

end GroupOptimization.DeltaModularIP
end
