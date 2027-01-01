import GeneralDeltaChallenges.Paper3WallSearch

/-!
# Theorem 3.16. Uniform extraction in the finite-table model
-/

noncomputable section

set_option autoImplicit false

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

namespace Subwall.Search

open Binary Relations Function Saturation Cap Replication WallGraph Subdivision Wall
open Module (finrank)
open scoped Classical

variable {E V I : Type} {a b : E → V} {L : Submodule ℚ (E → ℚ)} {m n r t d B k : ℕ}


def Install : Prop :=
  ∀ r n : ℕ, n + 3 ≤ r →
    (∀ D : Link r → ℕ,
      Nonempty (Square (source (lo r) D) (target (hi r) D) n)) ∧
    (∀ D : Grid.Edge r → ℕ,
      Nonempty (Square (source Interior.left D) (target Interior.right D) n)) ∧
    Nonempty (Square (Interior.left : Grid.Edge r → Grid.Vertex r) Interior.right n)

/-- For fixed d and B, both the depth and the number of branches are
bounded by constants. The threshold is linear in the requested order t.
An Answer contains a physical embedding, the signs and the verified
equality of the rational projection on the original labels. -/
def Correct : Prop :=
  ∀ (ops : Choices) (d B t : ℕ) (ht : 2 ≤ t)
    {E I V : Type} [Fintype E] [Fintype I] [Fintype V]
    (L : Submodule ℚ (E → ℚ)) (f : I → E) (a b : I → V)
    (G : Square a b (stage t (2*d+2*B))),
    rho L ≤ d → Injective f →
    distance (copies (modTwo L) f) (WallGraph.graph a b) ≤ B →
    let rep := run ops t ht (2*d+2*B) (copies L f) G
    rep.answer.isSome = true ∧ rep.calls ≤ limit t (2*d+2*B) (Fintype.card I)

/-- The specialized algebra primitives are resaturation at bounded cap
and the orientation test. The search is correct for every tie policy. -/
def Polynomial : Prop :=
  RecoverRegular.SaturatedCode ∧ OrientationTest ∧ Install ∧ Nonempty Choices ∧ Correct

end Subwall.Search

end GroupOptimization.GeneralDeltaIP.Paper.S3

namespace GroupOptimization.GeneralDeltaIP.Paper.S3

def GridProjections : Prop := BinaryWall ∧ Subwall.LinearOrder ∧ Subwall.Search.Polynomial

end GroupOptimization.GeneralDeltaIP.Paper.S3
