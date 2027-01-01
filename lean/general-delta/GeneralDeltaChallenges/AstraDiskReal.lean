import GeneralDeltaChallenges.AstraDiskSheet
import GeneralDeltaChallenges.AstraDiskApex
import GeneralDeltaChallenges.AstraDiskDeep

/-! # The two actual configurations produced by the compression in 8.16 -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

namespace Levels

/-- The ordinary outside vertices are O. Their top slice is nonempty
and is exactly the ordinary interface. The vertex set of the inside
graph consists of its endpoints, the top slice, and the apex. -/
def DrawnApex {E : Type} (m : ℕ) (W : Relations.Space E) (S : Set E) :=
  ∃ (n : ℕ) (V : Type) (_ : Fintype V) (G : Scenery.Scene E V) (O : Set V) (f : V → ℕ)
    (o : V) (π : V → V) (g : Option (Grid.Vertex n) → V) (P : Fin (n+1) → Set V),
    m = n+1 ∧ W = Scenery.total G ∧ Outside G S O f o n ∧
    (∀ v, f v ≤ 3*m) ∧ (Terrace.slice O f (3*m)).Nonempty ∧ Contracted G S O f o π g P

end Levels

open Binary Paper.S3

namespace Extraction

/-- All labels including the extra elements are kept. The disk includes
its actual rim edges, and the apex alternative includes the specified
contraction of the inside edges. We also retain the dual incidence
certificates for subsequent applications. -/
def Realized {E : Type} [Fintype E] (U : Space E) (disk : Bool) (m : ℕ) :=
  ∃ (I C : Type) (_ : Fintype I) (_ : Fintype C) (W : Space I) (t : E → C)
    (S : Set I) (n : ℕ),
    CompressionOn t U W ∧ (∀ c, m < branchWidth (project U (t ⁻¹' {c})ᶜ)) ∧
    m+1 ≤ n ∧ Configured disk n W S ∧
    (if disk then Rings.DrawnDisk n W S else Levels.DrawnApex n W S) ∧
    m < branchWidth (project W S) ∧ m < branchWidth (project W Sᶜ)

end Extraction

end GroupOptimization.GeneralDeltaIP.Astra.Disk
