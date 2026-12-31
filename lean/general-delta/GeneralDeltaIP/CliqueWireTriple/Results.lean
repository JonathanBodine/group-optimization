import GeneralDeltaIP.CliqueWireTriple.Local
import GeneralDeltaIP.CliqueWire.Results

/-! # Three exact lists of wires agreeing with all prescribed bits -/

namespace GroupOptimization.GeneralDeltaIP.Clique

open Binary

theorem wireTriple_of_minor (h : WireMinor) : WireTriple := by
  intro E M _ _ _ k l U A W Q tag f g β a r disp roots lifts
  choose q spec using fun i ↦
    WireTriple.local_release disp i (r i) (roots i) β (a i) (lifts i)
  have eq : dual U = A ⊓ LinearMap.ker f ⊓ LinearMap.ker g := by
    rw [disp.extra,disp.visible]
  choose J lists using fun t ↦
    h A U tag f g r (fun i ↦ q i t) eq disp.cells.1 (fun i ↦ (spec i).1 t)
  exact ⟨J,fun t i ↦ q i t,lists,fun i ↦ (spec i).2⟩

theorem wireTriple : WireTriple := wireTriple_of_minor wireMinor

end GroupOptimization.GeneralDeltaIP.Clique
