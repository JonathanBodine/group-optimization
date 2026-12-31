import GeneralDeltaChallenges.SlotTrial
import GeneralDeltaChallenges.SlotRead

/-! # Machine access to a bounded number of sample marks and trials -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}

structure Available (E : Env Ω) (p : ∀ i, Advice (s i) k (m i)) : Prop where
  lone : SP E (fun i ↦ .idx (p i).lone.val)
  cls : ∀ u, SP E (fun i ↦ .idx ((p i).ties.cls u).val)
  root : ∀ u, SP E (fun i ↦ .idx ((p i).ties.root u).val)
  used : ∀ u e, SP E (fun i ↦ .bit (decide (e ∈ (p i).ties.used u)))
  first : ∀ e, SP E (fun i ↦ .idx ((p i).ties.first e).val)
  last : ∀ e, SP E (fun i ↦ .idx ((p i).ties.last e).val)
  origin : SP E (fun i ↦ .idx (p i).o.val)
  base : ∀ u, SP E (fun i ↦ .idx ((p i).base u).val)
  ref : ∀ u, SP E (fun i ↦ .idx ((p i).hint u).ref.val)
  side : ∀ u, SP E (fun i ↦ .bit ((p i).hint u).side)
  meet : ∀ u e, SP E (fun i ↦ .bit (decide (e ∈ ((p i).hint u).pairs.meet)))
  left : ∀ u e, SP E (fun i ↦ .idx (((p i).hint u).pairs.a e).val)
  right : ∀ u e, SP E (fun i ↦ .idx (((p i).hint u).pairs.b e).val)
  guess : ∀ u, SP E (fun i ↦ .idx ((p i).hint u).guess.val)
  fixed : ∀ u, SP E (fun i ↦ .bit ((p i).hint u).fixed)

def designs {s r n m k : ℕ} (g : Fin m → Fin k) (T : Task s r n m) (G : Guide s k m) (b : Bool) :=
  Value.vec s fun i ↦ trialInput g (T i b) (design g T G i b)

def ActiveCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {z : ∀ i, Fin (m i) → Bits (r i)},
    SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
    ∀ A, SP E (fun i ↦ .bit (decide (active (g i) (z i) = A)))

def ChartCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
    {p : ∀ i, Advice (s i) k (m i)} {j : ∀ i, Fin (s i)}
    {z : ∀ i, Fin (m i) → Bits (r i)},
    SP E (fun i ↦ input (g i) (T i)) → Available E p →
    SP E (fun i ↦ .idx (j i).val) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
    ∀ A, SP E (fun i ↦ ((p i).chart (g i) (T i) A (j i) (z i)).encode)

def DesignsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {s r n m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {T : ∀ i, Task (s i) (r i) (n i) (m i)}
    {G : ∀ i, Guide (s i) k (m i)},
    SP E (fun i ↦ input (g i) (T i)) → (∀ A, Available E (fun i ↦ G i A)) →
    ∀ b, SP E (fun i ↦ designs (g i) (T i) (G i) b)

end GroupOptimization.GeneralDeltaIP.PathSlots
