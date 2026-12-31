import GeneralDeltaIP.InteriorContract.Results
import GeneralDeltaIP.InteriorThin.Results
import GeneralDeltaIP.InteriorDraw.Results
import GeneralDeltaIP.InteriorUnit.Results
import GeneralDeltaIP.InteriorSeries.Results

/-! # Lifting any chosen subcubic part of the inner grid -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Interior

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Grid Replication

variable {E M I J C V : Type} {U W : Space E} {Z : Space M} {X : Space I}
    {S T P D : Set E} {f : I → E} {x : Bits E} {n k m d : ℕ}
    {a z : E → V} {q : V → J} {g : I → V}

theorem lift : Lift := by
  rintro E I _ _ _ m X ⟨V,_,a,z,rfl⟩ minor take
  obtain ⟨P,f,inj,off,free,read⟩ := independent_pins minor
  obtain ⟨eq,pin⟩ := contract a z P f
  let q := signatures a z P
  obtain ⟨l,mono,thin,range⟩ := thinInside _ _ m X (draw _ _ (eq.symm.trans read)) take
  have same : pinRead (LinearMap.range (Clique.cuts a z)) P (f ∘ l) = X :=
    (contract a z P (f ∘ l)).1.trans range.symm
  rw [← same]
  exact seriesOfUnits _ _ _ (inj.comp mono) (fun i ↦ off _) (liftUnit a z P (f ∘ l) q pin thin free)

end GroupOptimization.GeneralDeltaIP.Interior
