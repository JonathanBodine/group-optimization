import TrimodularChallenges.Rounding
import TrimodularIP.Caps.Integral
import TrimodularIP.Rounding.RealPacking
import TrimodularIP.Structure.Extreme
import TrimodularIP.Rounding.Deletion

/-! # Lemmas 8.1–8.3 under their manuscript hypotheses -/

namespace GroupOptimization.TrimodularIP

theorem sixfoldRounding : SixfoldRounding := by
  intro ι κ _ _ n D F γ h u hu
  exact sixfoldRandomRounding h.rounding hu

theorem formOnPacking : FormOnPacking := by
  obtain ⟨R,hR⟩ := Caps.integral
  refine ⟨R,?_⟩
  intro ι κ _ _ n D F γ h
  have hI := hR D F γ h
  refine ⟨hI,?_⟩
  intro L H z s a b hL hno _ hz hl hs hle _ hb _ hr hc
  exact realPackingBound h.rounding h.tu hI hL hno hz hl hs hle hb.le
    (fun r hq hf ↦ (hr r ((positionRay_iff h.rounding).mp hq) hf).symm) hc

theorem positionDeletion : PositionDeletion := by
  intro ι _ n D ht _ old V φ β hv hb h
  exact finiteFormPositionDeletion ht old V hv φ β hb h

end GroupOptimization.TrimodularIP
