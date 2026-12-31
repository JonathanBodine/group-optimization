import GeneralDeltaChallenges.BlockWidthRestrict

/-! # Removing whole devices and retaining ordinary labels -/

noncomputable section

namespace GroupOptimization.GeneralDeltaIP.PartialDevice

open Finset Matrix Module Binary Function Cap Saturation
open scoped Classical

open Relations Replication Block Device BlockWidth

variable {E M C I F J : Type} {S T : Set E} {X : Set C} {U Y W : Space E}
    {t : E → C} {s : M → C} {f : Bits E →ₗ[ZMod 2] Bits M} {x : Bits E}

def embed (S : Set E) : Bits S →ₗ[ZMod 2] Bits E where
  toFun x i := if h : i ∈ S then x ⟨i,h⟩ else 0
  map_add' x y := by ext i; by_cases h : i ∈ S <;> simp [h]
  map_smul' a x := by ext i; by_cases h : i ∈ S <;> simp [h]

def narrow (t : E → C) (s : M → C) (X : Set C) (f : Bits E →ₗ[ZMod 2] Bits M) :=
  (restrictCoords (ZMod 2) (s ⁻¹' X)).comp (f.comp (embed (t ⁻¹' X)))

def plus (I : Type) (f : Bits E →ₗ[ZMod 2] Bits M) :
    Bits (I ⊕ E) →ₗ[ZMod 2] Bits (I ⊕ M) where
  toFun x := Sum.elim (phys I E x) (f (marks I E x))
  map_add' x y := by ext (i|j) <;> simp
  map_smul' a x := by ext (i|j) <;> simp

def Narrow : Prop :=
  ∀ {E M C : Type} [Fintype E] [Fintype M] [Fintype C]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ X : Set C,
      Frame (within t X) (within s X) (project Y (t ⁻¹' X)) (narrow t s X f)

def Append : Prop :=
  ∀ {E M C I : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype I]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f →
      Frame (Sum.map (id : I → I) t) (Sum.map (id : I → I) s)
        (directSum ⊤ Y) (plus I f)

def Change : Prop :=
  ∀ {E M C F : Type} [Fintype E] [Fintype M] [Fintype C] [Fintype F]
    (t : E → C) (s : M → C) (Y : Space E) (f : Bits E →ₗ[ZMod 2] Bits M),
    Frame t s Y f → ∀ e : F ≃ E,
      Frame (t ∘ e) s (copies Y e) (f.comp (read (ZMod 2) e.symm))

end GroupOptimization.GeneralDeltaIP.PartialDevice
