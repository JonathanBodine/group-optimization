import GeneralDeltaChallenges.LinkedSpoke
import GeneralDeltaChallenges.LinkedDisk
import GeneralDeltaChallenges.WallGraphModel

/-! # Linked graph minors with a retained exterior -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

def graphTest [Fintype E] [Fintype I] (T : Relations.Rel E M) (a b : I → V)
    (u : M → V) (k : ℕ) :=
  limit T (fun x : Bits V ↦ x ∘ u) (Clique.cuts a b) k

def Transfer : Prop :=
  ∀ {E I M J V H : Type} [Fintype E] [Fintype I] [Fintype J]
    (T : Relations.Rel E M) (a b : I → V) (S : Set I)
    (l r : J → H) (R : H → Set V) (u : M → V) (v : M → H) (k : ℕ),
    Model a b S l r R → (∀ i, u i ∈ R (v i)) → graphTest T a b u k → graphTest T l r v k

def Identify : Prop :=
  ∀ {E M N I V : Type} [Fintype E] [Fintype I] (T : Relations.Rel E M) (a b : I → V)
    (u : N → V) (v : M → N) (k : ℕ),
    graphTest T a b (u ∘ v) k → graphTest (restrictTo v T) a b u k

abbrev Fan (n : ℕ) := Fin (n+1) ⊕ Edge n

def src : Fan n → Option (Vertex n) :=
  Sum.elim (fun _ ↦ none) (some ∘ left)

def dst : Fan n → Option (Vertex n) :=
  Sum.elim (fun i ↦ some (i,0)) (some ∘ right)

def post : Option (Fin (n+1)) → Option (Vertex n) :=
  Option.map (fun i ↦ (i,0))

def FanTest : Prop :=
  ∀ {E M : Type} [Fintype E] {n k : ℕ} (T : Relations.Rel E M)
    (j : M → Option (Fin (n+1))), translation T →
    graphTest T src dst (post ∘ j) k → limit T (axle j) spokeGrid k

def FlatTest : Prop :=
  ∀ {E : Type} [Fintype E] {m k : ℕ} (T : Relations.Rel E (Rim m)),
    graphTest T left right (boundary (n := m)) k →
    limit T edges (difference (m+1)) k

end GroupOptimization.GeneralDeltaIP.Cylinder
