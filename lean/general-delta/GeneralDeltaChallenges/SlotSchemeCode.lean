import GeneralDeltaChallenges.SlotAdvice

/-! # Computing an exceptional chart and testing group differences -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PathSlots

open Finset Matrix Module Function
open GroupSFM GroupSFM.Machine GroupConstrainedIP PathCube PathTest BinaryCode PathMarks
open scoped Classical

variable {s r n m k : ℕ} {g : Fin m → Fin k} {T : Task s r n m}
    {b : Fin s → Bool} {x : Fin s → Fin m → Bits r}

def Schema.encode (p : Schema r k m) := Value.pair (points p.group) (matrix (Matrix.of p.w))

def LinksCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {z : ∀ i, Fin (m i) → Bits (r i)}
    {h : ∀ i, Links k (m i)},
    SP E (fun i ↦ .idx (r i)) →
    SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
    (∀ u, SP E (fun i ↦ .idx ((h i).cls u).val)) →
    (∀ u, SP E (fun i ↦ .idx ((h i).root u).val)) →
    (∀ u e, SP E (fun i ↦ .bit (decide (e ∈ (h i).used u)))) →
    (∀ e, SP E (fun i ↦ .idx ((h i).first e).val)) →
    (∀ e, SP E (fun i ↦ .idx ((h i).last e).val)) →
    SP E (fun i ↦ Schema.encode ⟨(h i).cls ∘ g i,(h i).relative (g i) (z i)⟩)

def AgreesCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
    {g : ∀ i, Fin (m i) → Fin k} {z y : ∀ i, Fin (m i) → Bits (r i)},
    SP E (fun i ↦ points (g i)) → SP E (fun i ↦ matrix (Matrix.of (z i))) →
    SP E (fun i ↦ matrix (Matrix.of (y i))) →
    SP E (fun i ↦ .bit (decide (agrees (g i) (z i) (y i))))

def ApplyCode : Prop :=
  ∀ {Ω : Type} {E : Env Ω} {r m : Ω → ℕ} {k : ℕ}
    {p : ∀ i, Schema (r i) k (m i)} {v : ∀ i, Fin k → Bits (r i)},
    SP E (fun i ↦ (p i).encode) → SP E (fun i ↦ matrix (Matrix.of (v i))) →
    SP E (fun i ↦ matrix (Matrix.of ((p i).apply (v i))))

end GroupOptimization.GeneralDeltaIP.PathSlots
