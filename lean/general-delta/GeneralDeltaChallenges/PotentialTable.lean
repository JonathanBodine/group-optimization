import GeneralDeltaChallenges.SubdivisionPaths
import GeneralDeltaChallenges.RelationReduced

/-! # Full potential displays with a table of physical and vertex labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PotentialTable

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision

variable {E F I V M W : Type} {a z : I → V} {T S : Relations.Rel F V} {U : Relations.Rel F I}
    {d : I → ℕ} {w : Bits F} {u : Bits V} {x : Bits I} {y : Bits (F ⊕ V)}

/-- Keep the physical coordinates and replace potentials by their differences. -/
def emit (F : Type) (a z : I → V) : Bits (F ⊕ V) →ₗ[ZMod 2] Bits (F ⊕ I) where
  toFun t := Sum.elim (phys F V t) (diff (ZMod 2) a z (marks F V t))
  map_add' x y := by ext (i|i) <;> simp
  map_smul' c x := by ext (i|i) <;> simp

variable [Fintype F] [Fintype V]

/-- A table word is an equation, with its physical entries first. -/
def display (a z : I → V) (T : Relations.Rel F V) : Relations.Rel F I := (dual T).map (emit F a z)

def canonical (a z : I → V) (U : Relations.Rel F I) : Relations.Rel F V := dual (U.comap (emit F a z))

def Balanced (a z : I → V) (T : Relations.Rel F V) :=
  ∀ t ∈ T, ∀ u, diff (ZMod 2) a z u = 0 → marks F V t ⬝ᵥ u = 0

def Equations : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] (a z : I → V) (T : Relations.Rel F V)
    (w : Bits F) (x : Bits I),
      Sum.elim w x ∈ display a z T ↔ ∃ u, diff (ZMod 2) a z u = x ∧
        ∀ t ∈ T, phys F V t ⬝ᵥ w = marks F V t ⬝ᵥ u

def Recovery : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] (a z : I → V) (U : Relations.Rel F I),
    U.map (marks F I) = tension (ZMod 2) a z →
      Faithful (canonical a z U) ∧ Balanced a z (canonical a z U) ∧
        EvenMarks (canonical a z U) ∧ display a z (canonical a z U) = U

def Uniqueness : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] (a z : I → V) (T : Relations.Rel F V),
    canonical a z (display a z T) = T ↔ Balanced a z T

def Projection : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] (a z : I → V) (T : Relations.Rel F V),
    Faithful T → (display a z T).map (marks F I) = tension (ZMod 2) a z

def Stability : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I] (a z : I → V) (T S : Relations.Rel F V),
    distance (display a z T) (display a z S) ≤ distance T S

def Isometry : Prop :=
  ∀ {F V I : Type} [Fintype F] [Fintype V] [Fintype I] (a z : I → V) (T S : Relations.Rel F V),
    Balanced a z T → Balanced a z S →
      distance (display a z T) (display a z S) = distance T S

end GroupOptimization.GeneralDeltaIP.PotentialTable
