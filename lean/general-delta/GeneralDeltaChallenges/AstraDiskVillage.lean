import GeneralDeltaChallenges.AstraDiskReal
import GeneralDeltaChallenges.AstraDiskFlaps

/-! # Rural incidence drawings with four boundary points in cyclic order -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

open Paper.S3

namespace Village

variable {V E : Type} {p : Fin 4 → V} {H : Set E} {t : E → Set V}

/-- C is a Jordan circle, with the first and third points cutting off
one arc through the second and another through the fourth. -/
structure Four (C : Set Sphere) (x : Fin 4 → Sphere) : Prop where
  points : Injective x
  pieces : ∃ A B, Arc (x 0) (x 2) A ∧ Arc (x 0) (x 2) B ∧ A ∪ B = C ∧
    A ∩ B = {x 0,x 2} ∧ x 1 ∈ A ∧ x 3 ∈ B

/-- The node set and flap set are the two sides. -/
def population (H : Set E) (t : E → Set V) :=
  Sum.inl '' nodes H t ∪ Sum.inr '' (t '' H)

abbrev Flag (H : Set E) (t : E → Set V) := {i : Set V × V // i.1 ∈ t '' H ∧ i.2 ∈ i.1}

def src (i : Flag H t) : Flap.Node V := .inr i.val.1
def dst (i : Flag H t) : Flap.Node V := .inl i.val.2

/-- No smoothness, polygonality or restriction on other contacts
with the boundary. A disk is the closure of a Jordan side in the
sphere. The ordinary closed unit disk is one such model. -/
structure Net (H : Set E) (t : E → Set V) (p : Fin 4 → V)
    (C U : Set Sphere) (v : Flap.Node V → Sphere)
    (J : Flag H t → Set Sphere) : Prop where
  disk : Jordan C
  side : Region Cᶜ U
  order : Four C (v ∘ Sum.inl ∘ p)
  placed : MapsTo v (population H t) (closure U)
  inj : InjOn v (population H t)
  arc : ∀ i, Arc (v (src i)) (v (dst i)) (J i)
  within : ∀ i, J i ⊆ closure U
  vertices : ∀ i, ∀ x ∈ population H t, v x ∈ J i → x = src i ∨ x = dst i
  meet : ∀ i j, i ≠ j → J i ∩ J j ⊆ v '' population H t

structure RuralDivision (a b : E → V) (H : Set E) (p : Fin 4 → V) (t : E → Set V) : Prop where
  drawing : ∃ C U v J, Net H t p C U v J
  pieces : ∀ S ∈ t '' H, let L := piece H t S
    Flap.boundary a b H (range p) L = S ∧ S.ncard ≤ 3 ∧
    Flap.Linked a b H S (range p) ∧ Flap.Internal a b L S
  overlap : ∀ S T, S ≠ T →
    WallGraph.vertices a b (piece H t S) ∩ WallGraph.vertices a b (piece H t T) ⊆ S ∩ T

end Village

end GroupOptimization.GeneralDeltaIP.Astra.Disk
