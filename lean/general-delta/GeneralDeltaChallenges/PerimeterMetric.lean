import GeneralDeltaChallenges.PerimeterReady

/-! # Uniform bounds for corner exceptions and repeated colors -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Perimeter

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations BoxGrid Subdivision Switch Tracks

variable {E V W R J I : Type} {a z : E → V} {s t : V → ℕ}
    {N A B m n p k h d : ℕ} {u : PairIndex J → ℕ} {i : PairIndex J} {v : V}

open Wall

variable {r : ℕ} {P Q : Site r} {D : Link r → ℕ}

variable {e : Side} {x : PairIndex J → Mark D} {X Y : Set (Mark D)}

open TableRegion

abbrev Shade (k : ℕ) := Fin (2*k+1) × Fin (2*k+1)

def shade (k : ℕ) (P : Site r) : Shade k :=
  (⟨col P % (2*k+1), Nat.mod_lt _ (by omega)⟩,
   ⟨row P % (2*k+1), Nat.mod_lt _ (by omega)⟩)

def Colors : Prop :=
  ∀ r k, Coloring (far k) (shade (r := r) k)

abbrev CornerCode (h : ℕ) := Side × Fin (stripWidth h + 1) × Bool × Fin 13

def FewCorners : Prop :=
  ∀ r h, 2*spacing h ≤ r →
    ((usable r h)ᶜ : Set (Site r)).Nonempty ∧
    ((usable r h)ᶜ : Set (Site r)).ncard ≤ Fintype.card (CornerCode h)

def center (r : ℕ) :=
  {P : Site r | within (r / 1000) (col P) (row P) r (r/2)}

def Central : Prop :=
  ∀ r h, 10*(spacing h+1) ≤ r → center r ⊆ deep r h

end GroupOptimization.GeneralDeltaIP.Perimeter
