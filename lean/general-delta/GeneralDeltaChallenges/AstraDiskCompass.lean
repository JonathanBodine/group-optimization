import GeneralDeltaChallenges.Paper3WallReduction
import GeneralDeltaChallenges.Paper3WallRural

/-! # The first of the two wall compressions (8.14) -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Binary Relations Function Replication DeviceClique
open Paper.S3 Subdivision Tracks Wall PortCut Perimeter Patchwork PotentialTable TableRegion
open scoped Classical

namespace Extraction

variable {E I F H : Type} {p a b n r x y h t : ℕ}
    {D : Link r → ℕ} {T : Relations.Rel F (Tracks.Mark D)} {q : F → H}
    {o : Site r} {X Y : Set (Site r)}

/-- Deleting arbitrary steps outside the square is permitted. For a
wholly omitted elementary edge one can take length one in the completed
wall and delete its unique step. The physical labels and all steps
originating in the square are retained. -/
def Survives (D : Link r → ℕ) (j : E → F ⊕ Steps D) (X : Set (Site r)) :=
  Injective j ∧ Set.range Sum.inl ⊆ Set.range j ∧ Sum.inr '' pathsAt D X ⊆ Set.range j

def Input [Fintype E] (U : Space E) (a b n : ℕ) :=
  ∃ (F H : Type) (_ : Fintype F) (_ : Fintype H) (r x y : ℕ) (D : Link r → ℕ)
    (j : E → F ⊕ Steps D) (T : Relations.Rel F (Tracks.Mark D)) (q : F → H) (o : Site r),
    x+n ≤ 2*r+1 ∧ y+n ≤ r+1 ∧ Survives D j (square r x y n) ∧
    Faithful T ∧ EvenMarks T ∧ Supports T q ∧
    PortCut.Patch D T q (square r x y n) o a ∧ distance U (copies (wallSpace D T) j) ≤ b ∧
    Regular (project (wallSpace D T) (region D T q (square r x y n)))

/-- The ordinary graph is the compass. Loops at the apex, if present
in the indexing, can be treated as identically zero extra labels. A
wall of even height h uses h+1 rows. The division includes an incidence
certificate with the four ordered corners. -/
def Rural [Fintype I] (V : Space I) (h : ℕ) :=
  2 ≤ h ∧ Even h ∧
  ∃ (J W : Type) (_ : Fintype J) (_ : Fintype W) (i : J → I) (u v : J → W)
    (o : W) (P : Set W),
    Injective i ∧ o ∉ P ∧ Compass.Reads V i u v (insert o P) ∧
    WallGraph.Tied u v Set.univ ({o}ᶜ \ P) ∧
    ∃ G : WallGraph.Drawing u v (WallGraph.insideEdges u v {o}ᶜ) (h+1),
      WallGraph.outline G = P ∧ ¬ WallGraph.Cross G {o}ᶜ ∧
      ∃ p : Fin 4 → W, Injective p ∧ (∀ j, WallGraph.endPoint G j (p j)) ∧
        Flap.Division u v (WallGraph.insideEdges u v {o}ᶜ) p

def First [Fintype E] (U : Space E) (flip : Bool) (b m : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (T V : Space I) (h : ℕ),
    WideRound (if flip then dual U else U) T b m ∧ distance T V ≤ b ∧
    m ≤ h ∧ Rural V h

end Extraction

def FindCompass : Prop :=
  ∀ p a b : ℕ, 5 ≤ p → ∀ {E : ℕ → Type} [∀ i, Fintype (E i)] (U : ∀ i, Space (E i))
    (side : ℕ → ℕ), (∀ i, Lacks p (U i)) → (∀ i, Extraction.Input (U i) a b (side i)) →
    (∀ n : ℕ, ∃ N : ℕ, ∀ i ≥ N, n ≤ side i) →
    ∃ (s : ℕ → ℕ) (flip : Bool) (B : ℕ), StrictMono s ∧
      ∀ m, Extraction.First (U (s m)) flip B m

end GroupOptimization.GeneralDeltaIP.Astra.Disk
