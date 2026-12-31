import GeneralDeltaChallenges.PathOptions
import GeneralDeltaChallenges.PathPlacementGoal

/-! # Computing the local tests and writing out a complete chart -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathPlacement

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode
open scoped Classical

def CellsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)},
    SP E (fun i ↦ input (D i) (P i)) →
    SP E (fun i ↦ .vec (r i) fun j ↦ .mask (cell (D i) (P i) j))

def TestsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)},
    SP E (fun i ↦ input (D i) (P i)) →
    SP E (fun i ↦ PathSlots.input (groups (P i)) (tests (D i) (P i)))

def PaintCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r n k p : Ω → ℕ}
    {D : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)} {P : ∀ i, Plan (n i) (k i) (p i)}
    {x : ∀ i, Fin (r i) → Fin (1+(n i+n i)) → Bits (r i)},
    SP E (fun i ↦ input (D i) (P i)) → SP E (fun i ↦ PathSlots.positions (x i)) →
    SP E (fun i ↦ BinaryCode.matrix (paint (D i) (P i) (x i)))

def AfterSlots : Prop := PathSlots.Program → Program

end GroupOptimization.GeneralDeltaIP.PathPlacement
