## Appendix B. Proofs of the binary tools of Part II

The pairing results in the Note column concern integral lifts at p = 2. For every TU matrix `T`,
the results cited for Lemma B.1 show that `row T` is a signed lift of `row₂ T` and that their
projections onto any coordinate set have equal dimension. Lemma B.1 uses
[`BinaryTools.SignedLift`](../Shared/SignedLifts.lean).

| Statement | Declaration | Status | Note | Challenge |
|---|---|---|---|---|
| **Claim B.A**<br>Lifts of cycles<br>`claim:app:cyclelift` | `GroupOptimization.DeltaModularIP.liftsOfCycles`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinaryTools.lean#L137) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Triangular.pairing_eq_of_twice`<br>`GroupOptimization.DeltaModularIP.Shared.Triangular.pairing_eq_div_two` | [Statement](../Lemmas/BinaryTools.lean#L30) · [Configuration](../Lemmas/BinaryTools/LiftsOfCycles.json) |
| **Claim B.B**<br>Changes of columns<br>`claim:app:colchange` | `GroupOptimization.DeltaModularIP.changesOfColumns`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinaryTools.lean#L201) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Triangular.CycleMap.transfer` | [Statement](../Lemmas/BinaryTools.lean#L42) · [Configuration](../Lemmas/BinaryTools/ChangesOfColumns.json) |
| **Claim B.C**<br>Bilinearity on rectangles<br>`claim:app:rectangle` | `GroupOptimization.DeltaModularIP.bilinearityOnRectangles`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinaryTools.lean#L269) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Triangular.pairing_add_left`<br>`GroupOptimization.DeltaModularIP.Shared.Triangular.pairing_add_right` | [Statement](../Lemmas/BinaryTools.lean#L57) · [Configuration](../Lemmas/BinaryTools/BilinearityOnRectangles.json) |
| **Lemma B.1**<br>Signed lifts<br>`lem:app:signedlift` | `GroupOptimization.DeltaModularIP.signedLifts`<br>[Proof](../../../GroupOptimization/DeltaModularIP/BinaryTools.lean#L605) | proved (library source) | `GroupOptimization.DeltaModularIP.Shared.Binary.tu_lift`<br>`GroupOptimization.DeltaModularIP.Shared.SignLift.unitLift`<br>`GroupOptimization.DeltaModularIP.Shared.Saturation.finrank_modTwo`<br>`GroupOptimization.DeltaModularIP.Shared.Saturation.project_modTwo_of_atMost_one` | [Statement](../Lemmas/BinaryTools.lean#L70) · [Configuration](../Lemmas/BinaryTools/SignedLifts.json) |
