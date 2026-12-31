import GeneralDeltaChallenges.ConsoleSites

/-! # Path readings with additional rows -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Board (n : ℕ) (E C S T : Type) := Data (Rows (n+1) E) C S T

def road (P : Board n E C S T) (q : Fin n → C) : Road n S T := sub P Sum.inl q

def start [Fintype E] [Fintype T] (P : Board n E C S T) (q : Fin n → C) :
    Offset (Rows (n+1) E) T :=
  fun x z ↦ Sum.elim (integrate fun j ↦ evaluate P.base x (q j) + (z ⬝ᵥ P.feed (q j))) 0

def OnRoad : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Board n E C S T)
    (q : Fin n → C), path (road P q) → ∀ x z a (j : Fin n),
      value P (start P q) x z a (q j) = sites a j.castSucc + sites a j.succ +
        evaluate (P.jump ∘ Sum.inr) (extras a) (q j)

def Links : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Board n E C S T)
    (q : Fin n → C), path (road P q) → links P (start P q)

def Endpoints : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Board n E C S T)
    (q : Fin n → C) (x : Bits (Rows (n+1) E)) z, extras x = 0 →
    together (sites (start P q x z)) (sites (start P q x z + x)) = ends (road P q) (sites x) z ∧
    evaluate P.out x = evaluate (road P q).out (sites x)

def Conflict : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Board n E C S T)
    (q : Fin n → C), admissible P → ∀ D : Anchors.Panel n, Anchors.solves (road P q) D →
      ¬allows P (start P q) (fun a b ↦ Anchors.agrees D (together a b))

end GroupOptimization.GeneralDeltaIP.Console
