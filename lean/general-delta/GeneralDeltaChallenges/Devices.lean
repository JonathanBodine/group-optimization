import GeneralDeltaChallenges.Arms
import GeneralDeltaChallenges.QuietPacking

/-!
# The local marked packing problem

A device supplies one transfer and a tag consisting of its group label
and integer value. Its lift can use arbitrary auxiliary coordinates.
Only the binary coordinates have capacities. On the contracted node,
the weights using any particular low nonzero transfer are bounded.
-/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Packing

open Finset Matrix Assembly StarRefinement

variable {I G : Type} [AddCommGroup G] {a : ℕ}

abbrev Tag (G : Type) := G × ℤ

structure Slots (I : Type) (a : ℕ) where
  slot : I → Slot a
  distinct : ∀ i, (slot i).distinct
  apart : ∀ i j, i ≠ j → Disjoint (slot i).uses (slot j).uses
  cover : ∀ l, ∃ i, l ∈ (slot i).uses

namespace Slots

variable (P : Slots I a)

def read (z : Fin a → ℤ) (i : I) : Transfer := (P.slot i).trace z

def Shape (d : Display a) : Prop :=
  Ports.Shape (I := I) (n := 1) ⟨P.slot, fun _ _ ↦ 0, fun _ _ ↦ True⟩ d

def Fits (i : I) (t : Transfer) : Prop := ∃ z, P.read z i = t

end Slots

/-- Each device may have its own equation matrix, binary positions,
pins and labels. -/
structure Devices (I : Type) (a : ℕ) (G : Type) [AddCommGroup G] extends Slots I a where
  arm : I → Arm G
  quiet : ∀ i, (arm i).Quiet
  fits : ∀ i t, (arm i).Can t → toSlots.Fits i t

namespace Devices

variable [Fintype I] (P : Devices I a G) (d : Display a)

def Accept (z : Fin a → ℤ) (τ : I → Tag G) : Prop :=
  Kernel d z ∧ ∀ i, (P.arm i).Attains (P.read z i) (τ i).1 (τ i).2

def Rule : Prop :=
  ∀ z τ, P.Accept d z τ → (∑ i, (τ i).1) = 0 → (∑ i, (τ i).2) = 0

def Estimate (p m : ℕ) (L b : ℕ) : Prop :=
  ∀ {H : Type} [Fintype H] (z : H → Fin a → ℤ) (τ : H → I → Tag G) (w : H → ℝ),
    (∀ h, P.Accept d (z h) (τ h)) → (∀ h i, Tiny (P.read (z h) i)) →
    (∀ h, ¬ (p : ℤ) ∣ ∑ i, (τ h i).2) → (∀ h, 0 ≤ w h) →
    (∀ i t, Root t → ¬ (P.arm i).High m t →
      (∑ h, if P.read (z h) i = t then w h else 0) ≤ (L : ℝ)) →
    (∑ h, w h) ≤ (b : ℝ)

end Devices

def DevicePacking : Prop :=
  ∀ q p : ℕ, p.Prime → ∃ m : ℕ, 0 < m ∧ ∀ L : ℕ, ∃ b : ℕ,
    ∀ {G : Type} [AddCommGroup G] [Fintype G], Fintype.card G ≤ q →
      p.Coprime (Fintype.card G) →
    ∀ {I : Type} [Fintype I] {a : ℕ} (P : Devices I a G) (d : Display a),
      P.Shape d → P.Rule d → P.Estimate d p m L b

def DeviceReduction : Prop := DevicePacking → QuietPacking

end GroupOptimization.GeneralDeltaIP.Packing
