import GeneralDeltaChallenges.PathTimes

/-! # Cutting a linkage on either side of time zero -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Flow

open Finset Matrix
open scoped Classical

open DirectedPaths

variable {U V : Type}

/-- Record the vertex sets of the nonempty intersections, one per surviving path. -/
def OnSide {D : Digraph U} {n k : ℕ} (P : Linkage D n) (A : Set U) (Q : Linkage D k) : Prop :=
  ∃ e : Fin k ↪ Fin n, (∀ i x, x ∈ (Q.paths i).verts ↔ x ∈ (P.paths (e i)).verts ∧ x ∈ A) ∧
    ∀ i, (∃ x ∈ (P.paths i).verts, x ∈ A) → ∃ j, e j = i

def spanIn (G : Digraph U) (A : Set U) : Digraph U :=
  ⟨fun x y ↦ G.Adj x y ∧ x ∈ A ∧ y ∈ A⟩

def side (u : State V → ℤ) (positive : Bool) : Set (State V) :=
  if positive then {x | 0 < tin u x} else {x | tout u x < 0}

def TwoCuts : Prop :=
  ∀ {V : Type} [Fintype V] {D H : Digraph (State V)} {u : State V → ℤ}
    {n : ℕ} {L : Linkage D n}, Timed H u L → ∀ a : ℤ,
    (univ.filter (fun x ↦ tin u x ≤ a ∧ a < tout u x)).card ≤ n ∧
    (univ.filter (fun x ↦ tin u x < a ∧ a ≤ tout u x)).card ≤ n

def SideMinimal : Prop :=
  ∀ {V : Type} {D H G : Digraph (State V)} {u : State V → ℤ} {n : ℕ} (P : Linkage D n),
    Timed H u P → RelMinimal P G → ∀ b, let A := side u b
    (∀ x ∈ A, mate x ∉ A) ∧ ∃ k, ∃ Q : Linkage D k,
      k ≤ n ∧ OnSide P A Q ∧ RelMinimal Q (spanIn G A)

end GroupOptimization.GeneralDeltaIP.Flow
