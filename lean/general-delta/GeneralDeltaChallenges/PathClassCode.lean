import GeneralDeltaChallenges.PathClassPlan
import GeneralDeltaChallenges.PathPlacementCode

/-! # Enumerating the possible corrections and endpoint assignments -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathClass

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathPlacement
open scoped Classical

variable {r n s t h : ℕ} {F Y : Matrix (Fin r) (Fin n) (ZMod 2)}
    {R : Matrix (Fin s) (Fin n) (ZMod 2)} {B : Finset (Fin r)} {E : Finset (Fin n)}
    {X : Finset (Bits r)} {a c : Fin n → Bits r}

def tableIndex (t : ℕ) (T : Table t) := Value.idx ((Fintype.equivFin (Table t)) T).val

def PadCode : Prop :=
  ∀ (t : ℕ) {Ω : Type} {D : Env Ω} {n : Ω → ℕ} {x : ∀ i, Bits (n i)},
    SP D (fun i ↦ vector (x i)) → SP D (fun i ↦ vector (pad t (x i)))

def PlanCode : Prop :=
  ∀ (t : ℕ) {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
    {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    {B : ∀ i, Finset (Fin (r i))} {T : Ω → Table t},
    SP D (fun i ↦ PathShift.input (F i) (R i)) → SP D (fun i ↦ .mask (B i)) →
    SP D (fun i ↦ tableIndex t (T i)) →
    SP D (fun i ↦ (plan t (F i) (R i) (B i) (T i)).encode)

def VoteCode : Prop :=
  ∀ {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
    {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)}
    {E : ∀ i, Finset (Fin (n i))},
    SP D (fun i ↦ PathShift.input (F i) (R i)) → SP D (fun i ↦ .mask (E i)) →
    SP D (fun i ↦ matrix (Matrix.of fun j l ↦ fixCol (F i) (R i) (E i) l j))

def ListCode : Prop :=
  ∀ (t : ℕ) {Ω : Type} {D : Env Ω} {r n s : Ω → ℕ}
    {F : ∀ i, Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)}
    {R : ∀ i, Matrix (Fin (s i)) (Fin (n i)) (ZMod 2)},
    SP D (fun i ↦ PathShift.input (F i) (R i)) → (∀ i, s i ≤ t) →
    ∃ (l : Ω → ℕ) (P : ∀ i, Fin (l i) → Plan (n i) (groups t) (parts t))
      (Y : ∀ i, Fin (l i) → Matrix (Fin (r i)) (Fin (n i)) (ZMod 2)),
      SP D (fun i ↦ .vec (l i) fun j ↦ PathPlacement.input (Y i j) (P i j)) ∧
      (∀ i j, good (F i) (Y i j) (P i j)) ∧
      ∀ i, PathShift.fits (F i) (R i) → ∃ j, possible (Y i j) (P i j)

def Reduction : Prop :=
  ∀ t, Solve (groups t) (parts t) → PathShift.ShiftAt t (2 * groups t)

def Budget : Prop := (∀ k p, Solve k p) → RecoverGraph.Recovery

end GroupOptimization.GeneralDeltaIP.PathClass
