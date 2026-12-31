import GeneralDeltaChallenges.ExchangeLine

/-! # An exchange with one extra row -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Transfer

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring Console Exchange GroupOptimization.GeneralDeltaIP.Alignment GroupOptimization.GeneralDeltaIP.Cross

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

structure Registers where
  far : ZMod 2
  mid : ZMod 2
  near : ZMod 2
  across : ZMod 2
  store : ZMod 2
  extra : ZMod 2

abbrev Step := Registers → Registers

def save (d : ZMod 2) : Step := fun a ↦ { a with across := a.extra + d * a.near }
def stash : Step := fun a ↦ { a with store := a.across }
def restore : Step := fun a ↦ { a with across := a.store }
def loadExtra : Step := fun a ↦ { a with extra := a.near }
def unloadExtra : Step := fun a ↦ { a with near := a.extra }
def inward : Step := fun a ↦ { a with near := a.mid }
def outward : Step := fun a ↦ { a with mid := a.near }
def moveFar : Step := fun a ↦ { a with far := a.mid }
def sendRight (d : ZMod 2) : Step := fun a ↦ { a with across := a.near + d * a.extra }
def sendLeft (d : ZMod 2) : Step := fun a ↦ { a with near := a.across + d * a.extra }

structure Operations (use : Step → Prop) (d : ZMod 2) : Prop where
  chain : ∀ {f g}, use f → use g → use (g ∘ f)
  keep : use (save d)
  park : use stash
  fetch : use restore
  put : use loadExtra
  get : use unloadExtra
  inside : use inward
  outside : use outward
  further : use moveFar
  right : use (sendRight d)
  left : use (sendLeft d)

def swapsValues (f : Step) :=
  ∀ a, (f a).far = a.near ∧ (f a).mid = a.mid ∧ (f a).extra = a.extra

def Sequence : Prop :=
  ∀ (use : Step → Prop) (d : ZMod 2), Operations use d → ∃ f, use f ∧ swapsValues f

end GroupOptimization.GeneralDeltaIP.Transfer
