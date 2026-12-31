import GeneralDeltaChallenges.DetourReduce

/-! # Separating the vertices and steps of one path from the rest of a graph -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathExchange

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Subdivision Detour

variable {F E V X I J W : Type} {a z : E → V} {f : E} {C : I → V → ℚ}
    {n k d m b p h : ℕ} {K : Type} [Field K]

variable {D : E → ℕ}

def shorten (D : E → ℕ) (f : E) (i : E) := if i = f then 0 else D i

def direct (D : E → ℕ) (f : E) : Steps (shorten D f) := ⟨f,0⟩

def nodes (V : Type) (D : E → ℕ) (f : E) :
    Nodes V (shorten D f) → Nodes V D :=
  Sum.map id (fun t ↦ ⟨t.1,Fin.castLE (by unfold shorten; split <;> omega) t.2⟩)

def other (D : E → ℕ) (f : E) : Others (direct D f) → Steps D :=
  fun t ↦ ⟨t.val.1,Fin.castLE (by unfold shorten; split <;> omega) t.val.2⟩

def onPath (D : E → ℕ) (f : E) : Fin (D f + 1) → Steps D := fun i ↦ ⟨f,i⟩

def internal (V : Type) (D : E → ℕ) (f : E) : Fin (D f) → Nodes V D :=
  fun i ↦ .inr ⟨f,i⟩

def Labels : Prop :=
  ∀ {E V : Type} (D : E → ℕ) (f : E),
    Bijective (Sum.elim (nodes V D f) (internal V D f)) ∧
    Bijective (Sum.elim (other D f) (onPath D f))

def Ends : Prop :=
  ∀ {E V : Type} (a z : E → V) (D : E → ℕ) (f : E),
    let g := direct D f
    let a' := source a (shorten D f)
    let z' := target z (shorten D f)
    a' g = .inl (a f) ∧ z' g = .inl (z f) ∧
    ∀ k : Others g, source a D (other D f k) = nodes V D f (a' k.val) ∧
      target z D (other D f k) = nodes V D f (z' k.val)

open Tracks Wall Perimeter PortCut

variable {r : ℕ} {l : Link r} {P Q : Site r}

def Owners : Prop :=
  ∀ r (D : Link r → ℕ) (l : Link r) v,
    owner D (nodes (Site r) D l v) = owner (shorten D l) v

end GroupOptimization.GeneralDeltaIP.PathExchange
