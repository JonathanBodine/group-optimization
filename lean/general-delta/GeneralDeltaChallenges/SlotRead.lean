import GeneralDeltaChallenges.SlotAdvice

/-! # Reading mark coincidences and choosing a covering position -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

def grid {m : ℕ} (R : Fin m → Fin m → Prop) :=
  Value.vec m fun i ↦ .vec m fun j ↦ .bit (decide (R i j))

def CopiesCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {m : Ω → ℕ} {B : ∀ i, Finset (Fin (m i))}
    {R S : ∀ i, Fin (m i) → Fin (m i) → Prop} {d : ∀ i, Fin (m i)},
    SP E (fun i ↦ .mask (B i)) → SP E (fun i ↦ grid (R i)) → SP E (fun i ↦ grid (S i)) →
    SP E (fun i ↦ .idx (d i).val) →
    SP E (fun i ↦ .idx (copies (B i) (R i) (S i) (d i)).val)

def ContactsCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {z : ∀ i, Fin (m i) → Bits (r i)}
    {p : ∀ i, Contacts k (m i)},
    SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
    (∀ e, SP E (fun i ↦ .bit (decide (e ∈ (p i).meet)))) →
    (∀ e, SP E (fun i ↦ .idx ((p i).a e).val)) →
    (∀ e, SP E (fun i ↦ .idx ((p i).b e).val)) →
    SP E (fun i ↦ grid ((p i).ker (g i) (z i)))

end GroupOptimization.GeneralDeltaIP.PathSlots
