import GeneralDeltaChallenges.AstraWalksAlternating

/-! # A directed naming of undirected perfect matchings -/

noncomputable section
namespace GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
open GeneralDeltaIP.Flow Wick Equality Matrix Finset
open scoped Classical

variable {K E U : Type} [Field K] {l r : E → U} {x y z : U}
  {A : Finset U} {S T : Finset E} {e f : E} {L X Y : List U}

def nodes (l r : E → U) (e : E) : Finset U := {l e,r e}

def Perfect (l r : E → U) (A : Finset U) (S : Finset E) :=
  S.biUnion (nodes l r) = A ∧
    ∀ e ∈ S, ∀ f ∈ S, e ≠ f → Disjoint (nodes l r e) (nodes l r f)

def matchings [Fintype E] (l r : E → U) (A : Finset U) :=
  univ.filter (Perfect l r A)

def matrix [Fintype E] (l r : E → U) (w : E → K) := ∑ e, alt (l e) (r e) (w e)

def Signed (F : Finset (Finset E)) (g : (E → K) → K) :=
  ∃ σ : Finset E → K, (∀ S ∈ F, σ S = 1 ∨ σ S = -1) ∧
    ∀ w : E → K, g w = ∑ S ∈ F, σ S * ∏ e ∈ S, w e

def Expansion : Prop :=
  ∀ {K E U : Type} [Field K] [Fintype E] (l r : E → U), (∀ e, l e ≠ r e) →
    ∀ L : List U, L.Nodup →
      Signed (matchings l r L.toFinset) (fun w : E → K ↦ pf (fun x y ↦ matrix l r w x y) L)

end GroupOptimization.GeneralDeltaIP.AstraWalks.Pairings
