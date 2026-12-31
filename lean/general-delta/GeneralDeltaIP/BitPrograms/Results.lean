import GeneralDeltaChallenges.BitPrograms
import TrimodularIP.SearchCode.Compose

/-! # Interoperability with binary program composition in the trimodular project -/

namespace GroupOptimization.GeneralDeltaIP

open TrimodularIP.Margin GroupSFM.Machine

variable {Ω : Type} {x y : Ω → Value} {ok : Ω → Value → Prop}

theorem bitRun_iff : BitRun x ok ↔ Procedure x ok := Iff.rfl

theorem bitData_iff : BitData x y ↔ Binary x y := by
  constructor
  · rintro ⟨q,d,e,h⟩
    exact Binary.of_runs (q := q) (d := d) (e := e) h
  exact fun h ↦ h.finish

end GroupOptimization.GeneralDeltaIP
