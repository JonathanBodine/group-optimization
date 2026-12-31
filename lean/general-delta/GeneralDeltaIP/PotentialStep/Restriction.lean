import GeneralDeltaIP.PotentialStep.Basis
import GeneralDeltaIP.WireRestriction.Results
import GeneralDeltaIP.WireQuotient.Results
import GeneralDeltaIP.MirrorContraction.Results
import GeneralDeltaIP.ShortPins.Results

/-! # Zero pins preserve grounding and cannot increase the packing number -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix Module Cap
open scoped Classical

variable {V : Type} {N h d A l : ℕ} {D : Wiring V N}
  {B : Finset (Fin N)} {T : Matrix (Fin h) (Fin N) ℤ} {p : V → ℝ} {x : Fin N → ℝ}
variable {q k : ℕ}

theorem Wired.restrict (h : Wired T q A) (F : Finset (Fin N)) :
    Wired (restrictCols F T) q A := by
  obtain ⟨V,t,D,B,rep,gr,pack⟩ := h
  obtain ⟨U,s,E,π,f,contract⟩ := wireQuotient D F
  exact ⟨U,s,E,Wiring.keep F B,wireRestriction D F E π f T B rep,
    wireGround D F E π f gr,packingContraction D.graph E.graph π contract q
      (pack.mono (subset_univ _))⟩

theorem potentialRestriction : PotentialRestriction := by
  intro q A N h T fit F
  exact ((wired_of_fit fit).restrict F).fit

theorem potentialShort : PotentialShort := by
  intro N h q A K V _ D T B rep gr pack short
  obtain ⟨S,size,kill⟩ := shortPins D short
  let F := (univ : Finset (Fin N)) \ S
  obtain ⟨U,s,E,π,f,contract⟩ := wireQuotient D F
  have dis : Disjoint S F := disjoint_left.mpr fun _ hi he ↦ (mem_sdiff.mp he).2 hi
  exact ⟨S,size,U,s,E,Wiring.keep F B,wireRestriction D F E π f T B rep,
    wireGround D F E π f gr,packingContraction D.graph E.graph π contract q
      (kill F E π f dis q pack)⟩

end GroupOptimization.GeneralDeltaIP.Gain
