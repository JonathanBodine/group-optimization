import GeneralDeltaChallenges.PotentialTable
import GeneralDeltaChallenges.WallGeometry

/-! # Dual incidence equations and the original wall coordinates -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E F I V M W : Type} {a z : I → V} {T S : Relations.Rel F V} {U : Relations.Rel F I}
    {d : I → ℕ} {w : Bits F} {u : Bits V} {x : Bits I} {y : Bits (F ⊕ V)}

def incidence [Fintype I] (a z : I → V) := collapse a + collapse z

def DegreeSum : Prop :=
  ∀ {I V : Type} [Fintype I] [Fintype V] (a z : I → V) (x : Bits I) (u : Bits V),
    incidence a z x ⬝ᵥ u = x ⬝ᵥ diff (ZMod 2) a z u

def DualDisplay : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I]
    (a z : I → V) (T : Relations.Rel F V) (w : Bits F) (x : Bits I),
      Sum.elim w x ∈ dual (display a z T) ↔ Sum.elim w (incidence a z x) ∈ T

def Supply [Fintype E] [Fintype V] [Fintype I] (U : Space E) (a z : I → V) :=
  ∃ (F : Type) (_ : Fintype F) (e : F ⊕ I ≃ E) (T : Relations.Rel F V),
    Faithful T ∧ Balanced a z T ∧ EvenMarks T ∧ copies U e = display a z T

def Completion : Prop :=
  ∀ {E I : Type} [Fintype E] (f : I → E), Injective f →
    ∃ (F : Type) (_ : Fintype F) (e : F ⊕ I ≃ E), ∀ i, e (.inr i) = f i

def Labelling : Prop :=
  ∀ {E V I : Type} [Fintype E] [Fintype V] [Fintype I] (U : Space E) (a z : I → V),
    Supply U a z ↔ ∃ (f : I → E), Injective f ∧ copies U f = tension (ZMod 2) a z

def WallData : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (r : ℕ),
    Wall.WallOn U r ↔ ∃ d, Supply U (source (Wall.lo r) d) (target (Wall.hi r) d)

end GroupOptimization.GeneralDeltaIP.PotentialTable
