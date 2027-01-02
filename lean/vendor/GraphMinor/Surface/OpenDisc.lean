-- Trimmed from upstream commit 6b9cb9dd for this release.
module

public import GraphMinor.Surface.DiscMerge
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Open sets in which every `O`-arc bounds a closed disc

`open_disc : OpenDiscStatement`: Graph Minors VII, (4.2). Let `S` be a connected closed surface and
`Y ⊆ S` connected and open, such that every `O`-arc in `Y` bounds a closed disc in `Y`. Then `S` is a
sphere and `Y = S`, or `Y` is an open disc.

The route. By `exists_disc_merge`, `Y` is exhausted by closed discs `D₀ ⊆ D₁ ⊆ ⋯`, each in the inside
of the next. We then map them into the plane, one after the other. A map of `D_n` has as image a
closed domain of the plane, and by the Schoenflies theorem the map on the boundary of `D_n` extends to
a homeomorphism of the plane (`exists_extension_step`). So the map extends to `D_{n+1}`, and no
annulus theorem is needed. A push of the plane that is the identity on the image of `D_n` makes the
image of `D_{n+1}` contain any given ball, so the limit map is onto the plane.
-/

@[expose] public section

namespace GraphMinor.Surface

open Set Topology Metric Filter

universe u

/-! ### Radial pushes of the plane -/

/-! ### Extending a map of a closed disc to a larger closed disc -/

variable {S : Type u} [TopologicalSpace S]

/-- A homeomorphism of the plane that sends the unit circle onto `F` sends the closed unit disc
onto the closed domain of `F`. -/
theorem image_closedBall_of_homeomorph (G : ℂ ≃ₜ ℂ) {F : Set ℂ} (hF : Nonempty (Circle ≃ₜ F))
    (h : G '' sphere 0 1 = F) : G '' closedBall 0 1 = closedInner F := by
  obtain ⟨h1, h2⟩ := isClosedDisc_closedBall.1.image (f := G) (f' := G.symm)
    G.continuous.continuousOn G.symm.continuous.continuousOn fun z _ => G.symm_apply_apply z
  rw [isClosedDisc_closedBall.2, h] at h2
  exact eq_closedInner_of_discBd hF h1 h2

theorem BdMatch.trans {A B C : Set ℂ} {f f' k k' : ℂ → ℂ} (m : BdMatch A B f f')
    (m' : BdMatch B C k k') : BdMatch A C (fun z => k (f z)) (fun z => f' (k' z)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := m
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := m'
  refine ⟨h1'.comp h1, h2.comp h2', ?_, ?_, h5'.comp h5 h1, h6.comp h6' h2'⟩
  · intro z hz
    show f' (k' (k (f z))) = z
    rw [h3' (h1 hz), h3 hz]
  · intro z hz
    show k (f (f' (k' z))) = z
    rw [h4 (h2' hz), h4' hz]

/-! ### The chain of discs -/


/-! ### The limit map -/

end GraphMinor.Surface
