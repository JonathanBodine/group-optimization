import GeneralDeltaChallenges.Wiring
import GeneralDeltaChallenges.PatchScores

/-! # Bounded-distance potentials on a regular core -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Gain

open Finset Matrix

def RaiseSheet : Prop :=
  ∀ {N h d l H : ℕ} (T : Matrix (Fin h) (Fin N) ℤ) (F : Finset (Fin N)),
    SheetModel (restrictCols F T) univ d l H → Nonempty (SheetModel T F d l H)

def WiredSheet : Prop :=
  ∀ {N h d l A : ℕ} {V : Type} [Fintype V]
    (D : Wiring V N) (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N)),
    D.Represents T B → D.Grounded A → (∃ y, InFace T univ d y) →
    ∀ E : Patch V l, E.arc = D.Arc → E.blocked = D.Blocked →
      E.Good (fraction d) (A+1 : ℝ) → (∀ i, D.graph.Coherent (E.sheet i)) →
      Nonempty (SheetModel T univ d l (A+1))

def LongSheets : Prop :=
  ∀ d q A : ℕ, ∃ l K : ℕ, ∀ {N h : ℕ} {V : Type} [Fintype V]
    (D : Wiring V N) (T : Matrix (Fin h) (Fin N) ℤ) (B : Finset (Fin N)),
    D.Represents T B → D.Grounded A → (∃ y, InFace T univ d y) →
    D.graph.Pack univ q → ¬ D.graph.Short univ K →
      Nonempty (SheetModel T univ d l (A+1))

end GroupOptimization.GeneralDeltaIP.Gain
