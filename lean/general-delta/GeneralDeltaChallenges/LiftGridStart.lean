import GeneralDeltaChallenges.LiftGridGround

/-! # A prepared array and the two possibilities for the marked regions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.LiftGrid

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations WallGraph Scenery Rooms Rectangle

variable {E V F I : Type} {h n m k r i j x y u v : ℕ} {a b : E → V} {H : Set E}
  {A B C D R S T Z U X Y : Set V} {P : ℕ → ℕ → Set V} {o : V} {G : Scene E V}
  {c d : E → F} {p : Fin (m+1) → V} {q : Fin (m+1) → F}

def RimArray : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {h : ℕ} {p : Fin 4 → V}
    {W : Drawing G.a G.b (Torso.ordinary G o) h},
    Torso.CompassData G o h W p → ∀ n, 2*n+4 ≤ h →
    ∃ L, Rim G o L p (double (raw W)) n

def Shrink : Prop :=
  ∀ {E V : Type} {G : Scene E V} {o : V} {p : Fin 4 → V} {L Z : Set V}
    {P : ℕ → ℕ → Set V} {n : ℕ}, Rim G o L p P n → Paired G o Z P n →
    ∀ x k, x+k ≤ n → Rim G o L p (shift P x 0) k ∧ Paired G o Z (shift P x 0) k

def Start : Prop :=
  ∀ {E V : Type} [Fintype V] {G : Scene E V} {o : V} {h : ℕ} {p : Fin 4 → V}
    {W : Drawing G.a G.b (Torso.ordinary G o) h} {Z : Set V},
    Torso.CompassData G o h W p → Torso.Core G o p Z → ∀ n, 4*n+8 ≤ h →
    ∃ (F : Type) (_ : Fintype F) (_ : Nonempty F) (L : Set V)
      (c d : V × V → F) (q : Fin 4 → F) (P : ℕ → ℕ → Set V),
      Sheet G o L Z p c d q P n

def pitch (N k : ℕ) := roomSize N k + 4

def Marked : Prop :=
  ∀ {E V F : Type} [Fintype V] [Fintype F] [Nonempty F] {G : Scene E V} {o : V} {L Z : Set V} {p : Fin 4 → V}
    {c d : V × V → F} {q : Fin 4 → F} {P : ℕ → ℕ → Set V} {n N k : ℕ},
    Sheet G o L Z p c d q P n → ¬ Torso.Either G o Z N k → Ground G o L P n (pitch N k)

def Dense : Prop :=
  ∀ N k w : ℕ, ∃ n, ∀ {E V : Type} [Fintype E] [Fintype V] {G : Scene E V} {o : V}
    {L : Set V} {P : ℕ → ℕ → Set V}, Ground G o L P n w → Torso.Levels G N k

def Finish : Prop := Dense → Torso.Config

end GroupOptimization.GeneralDeltaIP.LiftGrid
