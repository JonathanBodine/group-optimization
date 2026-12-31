import GeneralDeltaChallenges.SwitchSeparated
import GeneralDeltaIP.SwitchAllStrips.Results
import GeneralDeltaIP.SwitchChanges.Results
import GeneralDeltaIP.SwitchColumns.Results
import GeneralDeltaIP.SwitchStar.Results
import GeneralDeltaIP.SwitchStrip.Results

/-! # Bounding the size of a movable boundary strip -/

namespace GroupOptimization.GeneralDeltaIP.Switch

/-- Select a square minor on the movable columns and choose a switch making it
invertible. The fixed vertices retain the independence needed by the strip bound. -/
theorem borderBound : BorderBound := by
  intro m h k sparse I E V J _ _ _ _ a z A X Y x even excluded ix iy size inj sub border
  obtain ⟨F,W,_,_,l,r,o,q,u,fixed,mobile,scheme⟩ := border
  obtain ⟨f,one,ind⟩ := basisColumns A Y x iy size inj sub
  let B := A ∘ f
  have ev : Even B := fun i ↦ even (f i)
  have rows := rowMinor a z A f one
  obtain ⟨b,bij⟩ := pickSquare B x (stripMap B u) ind (by
    intro b i j
    convert changes a z l r o q x u inj scheme B b i j using 1 <;> congr!)
  have minor := rows.trans (allStrips a z l r o q x u scheme B b)
  exact stripLimit m h k sparse l r (collect B q) (q '' X) (stripMap B u b) bij
    ((collectRows B q).2 ev) (transfer B q X fixed (ix.comp f one)) mobile
    (fun hit ↦ excluded (minor.trans hit))

end GroupOptimization.GeneralDeltaIP.Switch
