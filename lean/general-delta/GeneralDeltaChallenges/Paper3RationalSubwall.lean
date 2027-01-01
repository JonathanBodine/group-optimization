import GeneralDeltaChallenges.WallGraphMap
import GeneralDeltaChallenges.RationalWallOrientation
import GeneralDeltaChallenges.Paper3GridWall

/-!
# Theorem 3.16(3), physical subwalls and exact rational gradients
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

open Binary Relations Block Clique Function GroupOptimization.GeneralDeltaIP.Flag
open Module (finrank)
open scoped Classical


namespace Subwall

open WallGraph Subdivision Wall

/-- A subgraph of the actual given graph. The map on vertices is
injective, and steps have the original edge labels with no repetitions. -/
def Extracts {E V : Type} (a b : E → V) (L : Submodule ℚ (E → ℚ)) (r : ℕ) :=
  ∃ M : Mapping a b Set.univ (lo r) (hi r),
    ∃ s, Replication.copies L M.steps = RationalWall.signed M.d s

/-- Identify the chosen step labels with their coordinates in the full
space. No operation is made on the coordinates outside this image. -/
def FromGraph {I V : Type} [Fintype I] (a b : I → V) (d B t : ℕ) :=
  ∀ {E : Type} [Fintype E] (L : Submodule ℚ (E → ℚ)) (f : I → E),
    Cap.rho L ≤ d → Injective f →
    distance (Replication.copies (Saturation.modTwo L) f) (WallGraph.graph a b) ≤ B →
      Extracts a b (Replication.copies L f) t

/-- A linear loss of order with constants depending only on the cap and
the binary distance. The conclusion allows every smaller requested order. -/
def LinearOrder : Prop :=
  ∀ d B : ℕ, ∃ C : ℕ, 0 < C ∧ ∀ r t : ℕ, 2 ≤ t → C*t ≤ r →
    (∀ D : Link r → ℕ, FromGraph (source (lo r) D) (target (hi r) D) d B t) ∧
    (∀ D : Grid.Edge r → ℕ, FromGraph (source Interior.left D) (target Interior.right D) d B t) ∧
    FromGraph (Interior.left : Grid.Edge r → Grid.Vertex r) Interior.right d B t

end Subwall

end GroupOptimization.GeneralDeltaIP.Paper.S3
