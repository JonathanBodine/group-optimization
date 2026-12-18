import GroupOptimization.CongruencySubmodular.Requests

/-! # Vectors of encoded list entries -/

namespace GroupOptimization.CongruencySubmodular.Requests
open GroupSFM.Machine
variable {α β : Type} {c : Calls} {p q r : Code} {x y : Value} {k m n : ℕ}

abbrev left : Code := .prim .fst
abbrev right : Code := .prim .snd
def nil (p : Code) : Code := .tab (zero p) left
def single (p q : Code) : Code := .tab p (.comp left q)
def cat (p q : Code) : Code :=
  .comp (.pair p q) (.tab (op .add (len left) (len right))
    (.branch (op .lt right (.comp left (len left)))
      (op .get (.comp left left) right)
      (op .get (.comp left right) (op .sub right (.comp left (len left))))))
def transform (p q : Code) : Code :=
  .tab (len p) (.comp (.pair left (op .get (.comp left p) right)) q)
def collect (p q : Code) : Code :=
  .loop (len p) (nil (len p)) (cat (.comp right right)
    (.comp (.pair left (op .get (.comp left p) (.comp right left))) q))

end GroupOptimization.CongruencySubmodular.Requests
