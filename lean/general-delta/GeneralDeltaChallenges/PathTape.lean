import GeneralDeltaChallenges.PathTest

/-! # Transferring signed path recognition to the integer machine -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathTest

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP TreePaths Polyhedra Subdivision
open scoped Classical

variable {r n m : ℕ} {A : Matrix (Fin r) (Fin n) (ZMod 2)}
    {B : Matrix (Fin r) (Fin n) ℤ} {T : TreeEdges r} {P : ColumnPairs r n}

def word (xs : List Bool) := Value.vec xs.length fun i ↦ .bit (xs.get i)

def numbers (xs : List ℚ) := Value.vec xs.length fun i ↦ .rat (xs.get i).num

def witness (B : Matrix (Fin r) (Fin n) ℤ) (o : TreePaths.Output) :=
  (¬ TreePaths.Realizable B ∧ o.1.headD false = false) ∨
    ∃ (T : TreeEdges r) (P : ColumnPairs r n),
      T.Tree ∧ pathMatrix T P = B ∧ o = ([true],TreePaths.endpoints T P)

def Machine : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {B : ∀ i, Matrix (Fin (r i)) (Fin (n i)) ℤ},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ .integerMatrix (B i)) →
    (∀ i j k, Ternary (B i j k)) →
    ∃ o : Ω → TreePaths.Output, SP E (fun i ↦ word (outputBits (o i))) ∧
      ∀ i, witness (B i) (o i)

def ReadOutput : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {o : Ω → TreePaths.Output},
    SP E (fun i ↦ word (outputBits (o i))) →
    SP E (fun i ↦ .bit ((o i).1.headD false)) ∧ SP E (fun i ↦ numbers (o i).2)

def Endpoints : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n : Ω → ℕ}
    {T : ∀ i, TreeEdges (r i)} {P : ∀ i, ColumnPairs (r i) (n i)},
    SP E (fun i ↦ .idx (r i)) → SP E (fun i ↦ .idx (n i)) →
    SP E (fun i ↦ numbers (TreePaths.endpoints (T i) (P i))) →
    SP E (fun i ↦ encode (T i) (P i))

end GroupOptimization.GeneralDeltaIP.PathTest
