import GeneralDeltaChallenges.TerraceLayered

/-! # Uniform vertex repair and pair joins in the levels case -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Terrace

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open WallGraph Traversal Grid Scenery Linkage Strip Cylinder

variable {I J K X Y E M N F R C S T W V H L : Type}
    {d h k m n p r s t l b : ℕ}

open Relations Block PairRepair Exterior ReturnTest GroupOptimization.GeneralDeltaIP.Flag

def Test : Prop :=
  ∀ s : ℕ, ∃ w : ℕ, ∀ {E M : Type} [Fintype E] [Fintype M] {k m e : ℕ},
    Prices k e m → ∀ (T : Relations.Rel E M) (o : M),
    strips T (fun A B P ↦ fanCut T A B P k) s w → levelTests T o s s e

def Pin : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (T : Relations.Rel E M) (S : Set E) (b : ℕ),
    repair (dual T) b → repair (coeff T S) b

def Uniform : Prop :=
  ∀ k : ℕ, ∃ N b : ℕ, ∀ {E V M : Type} [Fintype E] [Fintype V] [Fintype M] [Nonempty M]
    {n : ℕ} (G : Scene E V) (S : Set E) (p : M → V) (D : Set V)
    (H : Set E) (U : Set V) (f : V → ℕ) (o : V)
    (t : Fin (n+1) → V) (R : Option (Grid.Vertex n) → Set V),
    Divide G S p D → Layered G S p H U f o t R → N ≤ n →
    nonregularity (total G) ≤ k → repair (dual (shore G S p)) b

def Joins : Prop :=
  ∀ k : ℕ, ∃ N b : ℕ, ∀ {E : Type} [Fintype E] {n : ℕ} (W : Space E) (S : Set E),
    Placed W S n → N ≤ n → nonregularity W ≤ k →
      ∃ Z, Pair.Join Z S ∧ distance (dual W) Z ≤ b

end GroupOptimization.GeneralDeltaIP.Terrace
