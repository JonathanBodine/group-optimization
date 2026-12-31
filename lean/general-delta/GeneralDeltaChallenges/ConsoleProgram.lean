import GeneralDeltaChallenges.ConsoleSites

/-! # Programming a single row from a column reading -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Console

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Border Timed Signal Wiring

variable {I J K L R C S T E F V W X Y : Type}
    {a b k m n r s t h d l : ℕ}

def ValueChange : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (x : Bits R) (z : Bits T) (a b : Bits R) (c : C),
    value P o x z a c + value P o x z b c = evaluate P.jump (a+b) c

def setOne [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (r : R) (c : C) : Command R T :=
  fun x z a i ↦ if i = r then a r + value P o x z a c else a i

def SetOne : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (r : R) (c : C), P.jump r c = 1 →
    specifies P o {r} {c} (setOne P o r c) ∧ action P o (setOne P o r c)

def Program : Prop :=
  ∀ {R C S T : Type} [Fintype R] [Fintype T] (P : Data R C S T) (o : Offset R T)
    (r : R) (c : C), P.jump r c = 1 →
    performs P o (fun x z a b ↦ (∀ i, i ≠ r → b i = a i) ∧ value P o x z b c = 0)

def Copy : Prop :=
  ∀ {n : ℕ} {E C S T : Type} [Fintype E] [Fintype T] (P : Data (Rows n E) C S T)
    (o : Offset (Rows n E) T), links P o → ∀ i j : Fin n,
    (i.val + 1 = j.val ∨ j.val + 1 = i.val) → moves P o (fun a b ↦ b = a ∘ overwrite i j)

end GroupOptimization.GeneralDeltaIP.Console
