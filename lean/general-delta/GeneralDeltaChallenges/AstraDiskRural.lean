import GeneralDeltaChallenges.AstraDiskVillage

/-! # An actual rural incidence drawing and the two compression statements -/

set_option autoImplicit false
noncomputable section
namespace GroupOptimization.GeneralDeltaIP.Astra.Disk

open Set Function Relations
open scoped Classical

open Binary Paper.S3 DeviceClique

/-- Structural part of 8.10. -/
def TopologicalDivision : Prop :=
  ∀ h : ℕ, 2 ≤ h → Even h → ∀ {E V : Type} [Fintype E] [Fintype V]
    (a b : E → V) (g : WallGraph.Drawing a b univ (h+1)),
    ¬ WallGraph.Cross g (WallGraph.yard g ∅) →
    ∃ (p : Fin 4 → V) (t : E → Set V), Injective p ∧
      (∀ i, WallGraph.endPoint g i (p i)) ∧
      Village.RuralDivision a b (WallGraph.insideEdges a b (WallGraph.yard g ∅)) p t

namespace Extraction

/-- Deleting the apex leaves the entire compass. An index with both
ends at the apex contributes a zero reading, hence can equivalently
be viewed as a zero extra element. No flatness hypothesis. -/
def Topological {I : Type} [Fintype I] (V : Space I) (h : ℕ) :=
  2 ≤ h ∧ Even h ∧
  ∃ (J W : Type) (_ : Fintype J) (_ : Fintype W) (i : J → I) (u v : J → W)
    (o : W) (P : Set W),
    Injective i ∧ o ∉ P ∧ Compass.Reads V i u v (insert o P) ∧
    WallGraph.Tied u v univ ({o}ᶜ \ P) ∧
    ∃ G : WallGraph.Drawing u v (WallGraph.insideEdges u v {o}ᶜ) (h+1),
      WallGraph.outline G = P ∧
      ∃ (p : Fin 4 → W) (t : J → Set W), Injective p ∧
        (∀ j, WallGraph.endPoint G j (p j)) ∧
        Village.RuralDivision u v (WallGraph.insideEdges u v {o}ᶜ) p t

def FirstDrawn {E : Type} [Fintype E] (U : Space E) (flip : Bool) (b m : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (T V : Space I) (h : ℕ),
    WideRound (if flip then dual U else U) T b m ∧ distance T V ≤ b ∧
    m ≤ h ∧ Topological V h

end Extraction

def DrawCompass : Prop :=
  ∀ p a b : ℕ, 5 ≤ p → ∀ {E : ℕ → Type} [∀ i, Fintype (E i)] (U : ∀ i, Space (E i))
    (side : ℕ → ℕ), (∀ i, Lacks p (U i)) → (∀ i, Extraction.Input (U i) a b (side i)) →
    (∀ n : ℕ, ∃ N : ℕ, ∀ i ≥ N, n ≤ side i) →
    ∃ (s : ℕ → ℕ) (flip : Bool) (B : ℕ), StrictMono s ∧
      ∀ m, Extraction.FirstDrawn (U (s m)) flip B m

def DrawConfiguration : Prop :=
  ∀ {E : ℕ → Type} [∀ i, Fintype (E i)] (U : ∀ i, Space (E i))
    (h : ℕ → ℕ), (∀ i, Extraction.Topological (U i) (h i)) →
    (∀ n : ℕ, ∃ N : ℕ, ∀ i ≥ N, n ≤ h i) →
    ∃ (s : ℕ → ℕ) (disk : Bool), StrictMono s ∧ ∀ m, Extraction.Realized (U (s m)) disk m

end GroupOptimization.GeneralDeltaIP.Astra.Disk
