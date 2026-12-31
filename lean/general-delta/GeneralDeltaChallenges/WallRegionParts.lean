import GeneralDeltaChallenges.WallRegionFit

/-! # Choosing connected physical parts before placing the rectangle -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.WallRegion

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication PotentialTable TableRegion Subdivision Tracks Wall PortCut Perimeter
open Patchwork Fringe

variable {E F H I : Type} {r s n x y k h : ℕ} {D : Link r → ℕ} {T : Relations.Rel F (Mark D)}
    {q : F → H} {o : Site r} {p : Site s → Site r} {l : Link s → Link r}

open Block

def Connected {V : Type} (T : Relations.Rel F V) (q : F → H) :=
  ∀ i, Clique.Component (T.map (phys F V)) (fiber q (q i))

def Refine : Prop :=
  ∀ {F H V : Type} [Fintype F] (T : Relations.Rel F V) (q : F → H), Supports T q →
    ∃ t : F → F, Clique.Refines t q ∧ Supports T t ∧ Connected T t ∧
      ∀ i v, meets T t (t i) v → meets T q (q i) v

def RefineSquare : Prop :=
  ∀ {F H : Type} [Fintype F] (r : ℕ) (D : Link r → ℕ)
    (T : Relations.Rel F (Mark D)) (q : F → H) (X : Set (Site r)) (o : Site r) (k : ℕ),
    Faithful T → Supports T q → Patch D T q X o k → Regular (project (wallSpace D T) (region D T q X)) →
    ∃ t : F → F, Supports T t ∧ Connected T t ∧ Patch D T t X o k ∧
      Regular (project (wallSpace D T) (region D T t X))

end GroupOptimization.GeneralDeltaIP.WallRegion
