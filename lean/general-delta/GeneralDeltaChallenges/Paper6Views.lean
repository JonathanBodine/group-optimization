import GeneralDeltaChallenges.SignedBox
import GeneralDeltaChallenges.Numbering

/-! # Signed potential readings and the encoded inequality array for Theorem 6.7 -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Paper.S6.Potential

open Stable Stable.Box
open Stable.Clause (Literal)
open GroupSFM GroupSFM.Machine

variable {n : ℕ}

abbrev Site (n : ℕ) := Option (Literal (Fin n))
abbrev Reading (n : ℕ) := Site n × Site n

def value (x : Fin n → ℤ) : Site n → ℤ
  | none => 0
  | some i => atLit x i

def diff (p : Reading n) (x : Fin n → ℤ) := value x p.1 - value x p.2

def raw (C : Stable.Box.System (Fin n)) : Value :=
  let L := (Numbering.fin n).node
  .pair (.rat C.k) (.pair (L.weights C.upper) (L.loads C.bound))

def site : Site n → Value
  | none => .pair (.idx 0) (.bit false)
  | some i => .pair (.idx (i.1.val+1)) (.bit i.2)

end GroupOptimization.GeneralDeltaIP.Paper.S6.Potential
