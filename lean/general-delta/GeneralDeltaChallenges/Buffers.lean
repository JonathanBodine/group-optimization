import GeneralDeltaChallenges.Trips
import GeneralDeltaChallenges.ReturnPanel

/-! # Clean rows and two exterior ends of a column -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

variable {I V : Type} {f : I → Dart V} {h w m n : ℕ}

def Mesh.line (M : Mesh f h w) (v : Fin w) : Set V :=
  {x | ∃ i, x ∈ M.cell (i,v)}

def Mesh.level (M : Mesh f h w) (r : Fin h) : Set V :=
  {x | ∃ j, x ∈ M.cell (r,j)}

def Mesh.foot (M : Mesh f h w) (pos : 2 ≤ h) (v : Fin w) : Bool → State V
  | false => mate (M.root (⟨0,by omega⟩,v))
  | true => M.root (⟨h-1,by omega⟩,v)

def Panel.Padded (P : Panel h w m n) (l : ℕ) : Prop :=
  2*(l+1) ≤ P.top ∧ P.top + m + 2*(l+1) ≤ h ∧ l < n

end GroupOptimization.GeneralDeltaIP.Flow
