import Mathlib
import Challenges.Model
import Challenges.GroupConstrainedIP.Minimizer
import Challenges.GroupConstrainedIP.Lemmas.TreeData
import Challenges.GroupConstrainedIP.Lemmas.TableData

noncomputable section

namespace GroupOptimization.GroupConstrainedIP

open Polyhedra Matrix IP GroupSFM GroupSFM.Machine
open scoped Classical

open Assembly Signed Circuits Ports ResiduePatterns

variable {n b k : ℕ}

/-- Section 5.2. Common coordinates for a subtree. Unused coordinates are ignored. -/
abbrev Coordinates (n k : ℕ) := Fin n ⊕ Fin k × Fin 3

/-- Section 5.2. Keep the original elements and one trace per internal or outgoing edge. -/
def scope (S : SignedTree n b k) (U : Finset (Fin b)) : Set (Coordinates n k) :=
  {a | ∃ u ∈ U, Sum.elim (fun i ↦ (S.pos u i).isSome = true)
    (fun j ↦ S.incident u j.1) a}

/-- Section 5.2. Match traces precisely where both ends belong to U.
For a singleton the last two entries are redundant and for an empty marker all are zero. -/
def Joint {R : Type} [CommRing R] (S : SignedTree n b k) (U : Finset (Fin b))
    (x : Coordinates n k → R) :=
  ∀ u ∈ U, ∃ y, Kernel (S.display u) y ∧
    (∀ a i, S.pos u a = some i → y i = x (.inl a)) ∧
    ∀ j, S.incident u j → ∀ i, (S.slot u j).trace y i = x (.inr (j,i))

/-- Lemma 5.3. Connected by tree edges within U, expressed by the absence of a cut. -/
def Subtree (S : SignedTree n b k) (U : Finset (Fin b)) :=
  U.Nonempty ∧ ∀ W : Finset (Fin b), W ⊂ U → W.Nonempty →
    ∃ j, S.tree.parent j ∈ U ∧ S.tree.child j ∈ U ∧
      ¬(S.tree.parent j ∈ W ↔ S.tree.child j ∈ W)

/-- Lemma 5.3. Project the joint solutions onto the retained coordinates I. -/
def jointImage (S : SignedTree n b k) (U : Finset (Fin b)) (I : Set (Coordinates n k))
    {R : Type} [CommRing R] (y : I → R) :=
  ∃ x, Joint S U x ∧ ∀ i : I, x i.val = y i

/-- Lemma 5.3. Projection onto J is bijective on the real image. -/
def ImageBasis (S : SignedTree n b k) (U : Finset (Fin b)) (I : Set (Coordinates n k))
    (J : Finset I) :=
  ∀ z : J → ℝ, ∃! y, jointImage S U I y ∧ ∀ i : J, y i.val = z i

end GroupOptimization.GroupConstrainedIP
