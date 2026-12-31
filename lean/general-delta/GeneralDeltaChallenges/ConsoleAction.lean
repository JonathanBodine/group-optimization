import GeneralDeltaChallenges.SignalGuard
import GeneralDeltaChallenges.WiringGap

/-! # Commands implemented by schedules in both directions -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

abbrev Command (R T : Type) := Bits R → Bits T → Bits R → Bits R

def reverseRule (G : Rule R T) : Rule R T := fun x z a b ↦ G x z b a

def graph (f : Command R T) : Rule R T := fun x z a b ↦ b = f x z a

def both [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (G : Rule R T) (flag : Bool) :=
  realizes P o G flag ∧ realizes P o (reverseRule G) flag

def action [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T) (f : Command R T) :=
  both P o (graph f) false

def thenDo (f g : Command R T) : Command R T := fun x z a ↦ g x z (f x z a)

def beforeTest (f : Command R T) (G : Rule R T) : Rule R T := fun x z a b ↦ G x z (f x z a) b

def Act : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (f : Command R T) (G : Rule R T) (flag : Bool), action P o f → both P o G flag →
    both P o (beforeTest f G) flag

def Chain : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (f g : Command R T), action P o f → action P o g → action P o (thenDo f g)

def specifies [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (D : Set R) (H : Set C) (f : Command R T) :=
  ∀ x z a b, ((∀ i ∉ D, b i = a i) ∧ ∀ c ∈ H, value P o x z b c = 0) ↔ b = f x z a

def Simultaneous : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (D : Set R) (H : Set C) (f : Command R T), H.Finite → specifies P o D H f → action P o f

def restrictStart [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (c : C) (G : Rule R T) : Rule R T := fun x z a b ↦ value P o x z a c = 0 ∧ G x z a b

def Restrict : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (c : C) (G : Rule R T), both P o G true → both P o (restrictStart P o c G) true

end GroupOptimization.GeneralDeltaIP.Console
