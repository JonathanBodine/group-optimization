import GeneralDeltaIP.PartialDeviceMove.Results
import GeneralDeltaIP.PartialDeviceAlign.Results
import GeneralDeltaIP.PartialDevicePreserve.Results
import GeneralDeltaIP.PartialDeviceAppend.Results
import GeneralDeltaIP.TableLabels.Results
import GeneralDeltaIP.QuotientPieces.Results

/-! # Compressing a union of pieces of a projection in the full space -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

theorem compress : Compress := by
  intro E M C F _ _ _ _ t s Y f U V W Z h X j fr real pol dist inj agr
  obtain ⟨I,inst,e,back⟩ := PotentialTable.completion j inj
  have sh := (align U _ Z j e back).mpr agr
  obtain ⟨real',sh'⟩ := preserve t s Y f U fr real X _ sh
  refine ⟨I,inst,e,_,back,rfl,?_,sh'⟩
  exact moveStep _ _ _ _ V W Z h e
    (append _ _ _ _ (subframe t s Y f fr X)) pol dist real'

theorem quotient_realizes [Fintype E] (h : QuotientDevice.Shows U t s f) :
    Realizes (QuotientDevice.product U t) f U :=
  ⟨QuotientDevice.le_product U t, h.zero.le.trans (Focus.pieces_le U t)⟩

end GroupOptimization.GeneralDeltaIP.PartialDevice
