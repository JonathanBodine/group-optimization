import GeneralDeltaChallenges.DeviceJoin

/-! # Binary spaces close to products on blocks of at most three labels -/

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

def Pieces (U : Space E) :=
  ∃ (C : Type) (_ : Fintype C) (t : E → C), Clique.Independent U t ∧
    ∀ c, (t ⁻¹' {c}).ncard ≤ 3

def Near (U : Space E) (a : ℕ) :=
  ∃ R, Pieces R ∧ distance U R ≤ a

def Tight [Fintype E] (U : Space E) (a : ℕ) :=
  finrank (ZMod 2) U ≤ a ∨ Fintype.card E ≤ finrank (ZMod 2) U + a

def SmallProduct : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E), Pieces U → Regular U

def NearLaws : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (b : ℕ), Near U b →
    regularDistance U ≤ b ∧ Near (dual U) b ∧
      (∀ S : Set E, Near (project U S) b) ∧
      ∀ {M : Type} [Fintype M] (l : M → E), Injective l → Near (Replication.copies U l) b

def RankLaws : Prop :=
  ∀ {E : Type} [Fintype E] (U : Space E) (b : ℕ), Tight U b →
    Near U b ∧ Tight (dual U) b ∧
      (∀ S : Set E, Tight (project U S) b) ∧
      ∀ V d, distance U V ≤ d → Tight V (b+d)

end GroupOptimization.GeneralDeltaIP.Device
