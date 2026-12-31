import GeneralDeltaChallenges.PortMarks
import GeneralDeltaChallenges.BinaryDual

/-! # Private and residual coordinate bases -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PortChart

open Finset Matrix Module Function
open Binary PortMinor PortSign Saturation PortMap
open scoped Classical

open GroupSFM GroupSFM.Machine GroupConstrainedIP BinaryCode

variable {q p n : ℕ}

abbrev Data (r n : ℕ) := Matrix (Fin r) (Fin n) Bin

def extra (A : Data q n) (B : Data p n) : Data p n :=
  Matrix.of fun i ↦ residual (table A) (B i)

def axis (B : Data p n) (i : ℕ) : Fin n → Bin :=
  if h : i < p then B ⟨i,h⟩ else 0

def makeTable (A : Data q n) (B : Data p n) : Table (Fin n) (keys A).card Bin :=
  let D := basis (extra A B)
  ⟨basis A,axis D 0,axis D 1⟩

def Extra : Prop :=
  ∀ {q p n : ℕ} (A : Data q n) (B : Data p n), space A ≤ space B →
    space A ⊔ space (extra A B) = space B ∧ Disjoint (space A) (space (extra A B)) ∧
    (∀ z ∈ space (extra A B), ∀ i, z (order A i) = 0) ∧
    (keys (extra A B)).card + finrank Bin (space A) = finrank Bin (space B)

def MakeTable : Prop :=
  ∀ {q p n : ℕ} (A : Data q n) (B : Data p n), space A ≤ space B →
    finrank Bin (space B) ≤ finrank Bin (space A) + 2 →
    (makeTable A B).valid ∧ (makeTable A B).spans (space A) (space B)

def encoded (T : Table (Fin n) p Bin) :=
  Value.pair (matrix T.T) (.pair (vector T.a) (vector T.b))

def Tabulate : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {q p n : Ω → ℕ}
    {A : ∀ i, Data (q i) (n i)} {B : ∀ i, Data (p i) (n i)},
    SP E (fun i ↦ .idx (n i)) → SP E (fun i ↦ matrix (A i)) →
    SP E (fun i ↦ matrix (B i)) → SP E (fun i ↦ encoded (makeTable (A i) (B i)))

end GroupOptimization.GeneralDeltaIP.PortChart
