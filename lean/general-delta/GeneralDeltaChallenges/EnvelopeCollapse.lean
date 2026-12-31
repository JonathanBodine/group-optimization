import GeneralDeltaChallenges.EnvelopeTags

/-! # Turning exceptional vertices into a single ground vertex -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Envelope

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP Subdivision BinaryCode PathTest
open scoped Classical

variable {r n m p b : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {V W Q : Submodule (ZMod 2) (Fin n → ZMod 2)} {a c : Fin n → Fin m}
    {S : Finset (Fin m)}

def merged (S : Finset (Fin m)) (v : Fin m) : Fin (m+1) :=
  if v ∈ S then 0 else v.succ

def Collapse : Prop :=
  ∀ {n m : ℕ} (a c : Fin n → Fin m) (S : Finset (Fin m))
    (U : Submodule (ZMod 2) (Fin n → ZMod 2)),
    (∀ v, v ∉ S → diff (ZMod 2) a c (point v) ∈ U) →
    let W := tension (ZMod 2) a c
    let Y := tension (ZMod 2) (merged S ∘ a) (merged S ∘ c)
    Y ≤ W ∧ Y ≤ U ∧ finrank (ZMod 2) W ≤ finrank (ZMod 2) Y + S.card

end GroupOptimization.GeneralDeltaIP.Envelope
