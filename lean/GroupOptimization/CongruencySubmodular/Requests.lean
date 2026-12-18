import Mathlib
import Challenges.Model

/-!
# Bounds on the number of requests

A deterministic result can be specified even when several replies are legal.
The loop rule sums a separate request budget for each iteration.
-/

namespace GroupOptimization.CongruencySubmodular.Requests
open GroupSFM.Machine

abbrev Calls := Value → Cost → Value → Prop

variable {c : Calls} {p q r : Code} {x y z : Value} {k m n : ℕ}

def op (o : Prim) (p q : Code) : Code := .comp (.pair p q) (.prim o)
def len (p : Code) : Code := .comp p (.prim .len)
def zero (p : Code) : Code := op .sub p p
def truth (p : Code) : Code := op .eq p p
def one (p : Code) : Code := op .sub p (.loop p p (.comp (.prim .snd) (.prim .fst)))

end GroupOptimization.CongruencySubmodular.Requests
