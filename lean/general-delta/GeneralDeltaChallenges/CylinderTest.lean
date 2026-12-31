import GeneralDeltaChallenges.CylinderShell

/-! # Uniform repair from either linked grid model -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Cylinder

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Block PairRepair SquareTest Exterior Readout LinkedTest
open Grid Interior WallGraph

variable {I J K X Y E M F R C S T W V H : Type}
    {d h k m n p r s t l b : ℕ}

def Sample : Prop :=
  ∀ {E : Type} [Fintype E] {d m k : ℕ} (T : Relations.Rel E (Fin (d+1))),
    graphTest T origin dest (contacts (m+1)) k → square T m k

def linkedDisk (a b : I → V) (u : Fin (d+1) → V) (m : ℕ) :=
  4*m+3 ≤ d → ∃ R : Site d (m+1) → Set V,
    Model a b Set.univ origin dest R ∧ ∀ i, u i ∈ R (contacts (m+1) i)

def linkedFan (a b : I → V) (u : M → V) :=
  ∃ (n : ℕ) (R : Option (Vertex n) → Set V) (j : M → Option (Fin (n+1))),
    Injective j ∧ Model a b Set.univ src dst R ∧ ∀ i, u i ∈ R (post (j i))

def Disk : Prop :=
  ∀ k, ∃ e m : ℕ, 2 ≤ m ∧
    ∀ {E I V : Type} [Fintype E] [Fintype I] {d : ℕ} (T : Relations.Rel E (Fin (d+1)))
      (a b : I → V) (u : Fin (d+1) → V),
    translation T → freeInput T → graphTest T a b u k → linkedDisk a b u m → within T e

def Spoked : Prop :=
  ∀ k : ℕ, ∃ e : ℕ, ∀ {E M I V : Type} [Fintype E] [Fintype M] [Fintype I]
    (T : Relations.Rel E M) (a b : I → V) (u : M → V),
    translation T → freeInput T → graphTest T a b u k → linkedFan a b u → repair (dual T) e

end GroupOptimization.GeneralDeltaIP.Cylinder
