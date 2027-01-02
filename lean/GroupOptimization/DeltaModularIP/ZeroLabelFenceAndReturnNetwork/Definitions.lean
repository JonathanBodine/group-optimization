import Challenges.DeltaModularIP.Shared.Fence
import GroupOptimization.DeltaModularIP.Defs

/-!
# Appendix J. The zero-label fence and the return network

The double cover uses the arc-indexed walks and paths of Paper II. The edge identity
stays fixed when a potential changes its label. We describe both grids by the paths
of their crossings and gaps. This keeps whole crossings when rows are trimmed and
distinguishes the two nails of a subdivided crossing.
-/

noncomputable section

namespace GroupOptimization.DeltaModularIP

open Fence
open GainGraphs hiding Character

/-! ## Statements -/

variable {V E G : Type} [Fintype V] [Fintype E] [AddCommGroup G] [Fintype G]

open SignedGraph
open scoped Classical

omit [Fintype V] [Fintype E] [Fintype G] in
theorem shifts_aux_arc (H : SignedGraph V E) (γ : E → G) {φ : State V → G}
    (hφ : Potential φ) (e : E) (x y : State V) (h : H.CoverArc e x y) :
    shift H γ φ e = γ e - φ y + φ x := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  change γ e - φ (mate (H.right e, H.ε' e)) + φ (H.left e, H.ε e) = _
  rw [hφ, hφ]
  abel

end GroupOptimization.DeltaModularIP
end
