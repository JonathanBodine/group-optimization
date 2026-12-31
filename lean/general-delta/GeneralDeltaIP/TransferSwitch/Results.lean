import GeneralDeltaIP.TransferSwitch.Basic
import GeneralDeltaIP.TransferSteps.Results
import GeneralDeltaIP.TransferAlong.Results
import GeneralDeltaIP.TransferLink.Results
import GeneralDeltaIP.TransferTerminal.Results
import GeneralDeltaIP.TransferAccess.Results
import GeneralDeltaIP.TransferImplement.Results
import GeneralDeltaIP.TransferOrient.Results
import GeneralDeltaIP.TransferLine.Results
import GeneralDeltaIP.ExchangeFinite.Results

/-! # The singleton test on the infinite path -/

namespace GroupOptimization.GeneralDeltaIP.Transfer

theorem route : Route := fun P q h hp par ↦ alongOfLinks P _ h (linkMove P q h hp par)

theorem implement : Implement := implementOf access

theorem switchSignals : Switch := switchOf implement sequence

theorem finiteSingle : FiniteSingle := finiteSingleOf Console.noSwap route node orient switchSignals

end GroupOptimization.GeneralDeltaIP.Transfer

namespace GroupOptimization.GeneralDeltaIP.Alignment

theorem singleTest : SingleTest := Transfer.singleTestOf Transfer.finiteSingle

end GroupOptimization.GeneralDeltaIP.Alignment
