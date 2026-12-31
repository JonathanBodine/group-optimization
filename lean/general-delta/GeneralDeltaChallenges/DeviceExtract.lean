import GeneralDeltaChallenges.DeviceSlots

/-! # The compressed space as a physical minor followed by free-star replacements -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.Device

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations GroupOptimization.GeneralDeltaIP.Flag Block

variable {E M T V C : Type} {A B D S Q P : Set E} {X U W H : Space E}
    {e : Fin 3 → E} {x y : Bits E} {k b n d : ℕ}
    {r : C → Fin 3 → E} {J : Finset C}
    {t : E → C} {s : M → C} {Y : Space E} {V' : Space M}
    {f : Bits E →ₗ[ZMod 2] Bits M} {c : C}

def decode (a : Option (Fin 3 → M)) : Bits M →ₗ[ZMod 2] Bits M :=
  a.elim LinearMap.id omitOne

structure Positions (t : E → C) (s : M → C) (Y : Space E)
    (f : Bits E →ₗ[ZMod 2] Bits M) (c : C) (P : Set E)
    (l : ↥(s ⁻¹' {c}) → E) (a : Option (Fin 3 → M)) : Prop where
  pins : P ⊆ t ⁻¹' {c}
  inside : Set.range l ⊆ t ⁻¹' {c}
  apart : Disjoint P (Set.range l)
  injective : Injective l
  triple : ∀ e, a = some e → Injective e ∧ Set.range e = s ⁻¹' {c} ∧
    ∀ y ∈ Y, parity e (f y) = 0
  values : ∀ y ∈ Y, ∀ w : Bits M,
    (∃ x ∈ center Y P, f x = f y ∧ x ∘ l = w ∘ Subtype.val) ↔
    Set.EqOn (decode a w) (f y) (s ⁻¹' {c})

def ChoosePositions : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ c, ∃ P l a, Positions t s Y f c P l a

def Extract : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U →
    ∃ (I : Type) (_ : Fintype I) (r : I → Fin 3 → M) (P : Set E) (l : M → E),
      Apart r Finset.univ ∧ Even (U.map f) r Finset.univ ∧ Injective l ∧ Disjoint P (Set.range l) ∧
      Replication.copies (center U P) l = (U.map f).comap (turn r Finset.univ)

def ReadMinor : Prop :=
  ∀ {E M : Type} [Fintype E] [Fintype M] (U : Space E) (P : Set E) (l : M → E),
    Injective l → Disjoint P (Set.range l) →
    nonregularity (Replication.copies (center U P) l) ≤ nonregularity U ∧
      regularDistance (Replication.copies (center U P) l) ≤ regularDistance U

def CompressionFlags : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ U, Realizes Y f U → nonregularity (U.map f) ≤ nonregularity U

end GroupOptimization.GeneralDeltaIP.Device
