import GroupOptimization.CongruencySubmodular.RequestMasks
import GroupOptimization.CongruencySubmodular.Families

/-!
# Testing one pair of requirements

Replies are used only through emptiness and their reported optimal values.
No consistency between two choices of minimizing sets is required.
-/

noncomputable section
namespace GroupOptimization.CongruencySubmodular.Requests
open GroupSFM GroupSFM.Machine GroupOptimization.Positive
open scoped Classical

variable {n h k : ℕ} {x y : Value} {p : Code} {L : Finset (Finset (Fin n))}
    {P Q S : Finset (Fin n)} {f : Finset (Fin n) → ℚ}

def masks (a : Pins (Fin n)) : Value := .pair (.mask a.1) (.mask a.2)

def isEmpty (p : Code) := op .eq (len p) (zero (len p))
def value (p : Code) : Code := .comp (op .get p (zero (len p))) right
def compareReply : Code :=
  .branch (isEmpty right) (truth (len right))
    (.comp (op .leQ (value right) (value left)) (.prim .not))

def answerList (L : Finset (Finset (Fin n))) (f : Finset (Fin n) → ℚ) (a : Pins (Fin n)) :=
  if e : ∃ S, LeastOptimizer (pin L a.1 a.2) f S then [e.choose] else []

end GroupOptimization.CongruencySubmodular.Requests
